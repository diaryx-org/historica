//! The readable documents a history is stored as, and the digests that name them.
//!
//! A revision is one text file, specified by `docs/decisions/0002-revision-document.md`
//! and made strict by `docs/decisions/0004-parser-contract.md`:
//!
//! ```text
//! historica
//! change qpvuntsmwlrkzxonmvtplsyq
//! author Adam Harris <adam@example.com>
//! when 2025-08-19T00:47:11-06:00
//!
//! Start the readable core
//! ```
//!
//! The parser accepts exactly what [`RevisionDocument::write`] emits, so
//! exactly one byte sequence parses per set of facts. That is what lets the
//! digest cover the file's bytes — see [`digest`] — without a canonical
//! re-serialisation step existing anywhere.
//!
//! Authorship lives here rather than in [`crate::core`] because no part of
//! causality reads it, for the reasons in `docs/decisions/0005-authorship.md`.
//!
//! [`OperationDocument`] is the format's second document, specified by
//! `docs/decisions/0007-content-and-merge.md`: what one revision did to one
//! file. It opens with the same preamble and reads under the same contract, so
//! a person learns one shape and a parser reads a preamble the same way in
//! both.
//!
//! There is a third thing a revision may name and this module does not read: a
//! **payload**, which decision 0017 makes the content a file arrives with. It
//! has no preamble and no grammar, because it is the file itself — see
//! [`crate::store`], which is where bytes with no format of their own live.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use sha2::{Digest, Sha256};
use unicode_normalization::{IsNormalized, UnicodeNormalization};

use crate::core::{CHANGE_ID_LEN, ChangeId, FileId, Revision, RevisionId};

mod error;
mod operations;
mod order;
mod payload;
#[cfg(verus_keep_ghost)]
pub(crate) mod proof;
mod resolution;
mod timestamp;

pub use error::{ParseError, ParseErrorKind};
pub use operations::{
    FORGOTTEN, Item, NO_NEWLINE, Operation, OperationDocument, OperationKind, stand_in,
};
pub use payload::{ForgottenPayload, is_forgotten_payload};
pub use resolution::{
    NOTHING, Piece, ResolutionDocument, is_resolution, stand_in as stand_in_resolution,
};
pub use timestamp::{MalformedTimestamp, Timestamp};

/// The preamble every document opens with.
///
/// Not a header: it carries no value, so nothing can read it as `key value`.
/// One spelling, unnumbered, because this format is 1.0's promise kept: the
/// grammar below it does not change. A future format that must break that
/// promise takes a new spelling, and this reader refuses it at this line
/// rather than guessing at what it would be leaving out.
pub const PREAMBLE: &str = "historica";

/// The prefix every preamble spelling shares, used to tell a document in a
/// format this reader lacks apart from a file that is not a document at all.
///
/// The pre-1.0 formats spelled it `historica-v0` through `historica-v5`, one
/// number per grammar change; those read only under a 0.x release.
const PREAMBLE_PREFIX: &str = "historica-";

/// Whether a file can be run.
///
/// Decision 0034 carries one bit and spells it as a word, because `executable`
/// is what the line means and `100755` is a file format's internal constant
/// wearing a document's clothes. Every other POSIX mode bit is deliberately
/// absent: a umask is a fact about a machine rather than about a history, and
/// a format that could say `setuid` would have a merge algorithm with a
/// privilege question in it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub enum Mode {
    /// An ordinary file. What every file with no `mode` line anywhere in its
    /// history is, which is every file in every store written before 0034.
    #[default]
    Plain,
    /// A file that can be run.
    Executable,
}

impl Mode {
    /// The word this is written as.
    pub const fn spelling(self) -> &'static str {
        match self {
            Mode::Plain => "plain",
            Mode::Executable => "executable",
        }
    }

    /// Whether this is the bit set.
    pub const fn is_executable(self) -> bool {
        matches!(self, Mode::Executable)
    }

    /// The mode a filesystem's answer means.
    pub const fn of(executable: bool) -> Self {
        if executable {
            Mode::Executable
        } else {
            Mode::Plain
        }
    }
}

impl fmt::Display for Mode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.spelling())
    }
}

/// The prefix that tells a link's two spellings apart.
///
/// Decision 0024's spelling, in the format itself and for the same reason it
/// exists in the front end: a position that holds every string a person may
/// name needs a prefix no path a person would write is.
pub const FILE_PREFIX: &str = "file:";

/// What a link points at.
///
/// Decision 0040's two spellings, and the recorder chooses between them by
/// resolution rather than by preference. A target that resolves to a file this
/// history already holds is that file — an identity, which survives the
/// rename that makes every other tool's symlink dangle. Everything else is the
/// string a person chose, recorded as the string it is, because the store
/// knows nothing it could be a reference to.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LinkTarget {
    /// A file in this history, whatever path it is at now.
    Reference(FileId),
    /// A string, exactly as the folder holds it.
    Verbatim(String),
}

impl LinkTarget {
    /// The file this names, where it names one.
    pub const fn reference(&self) -> Option<FileId> {
        match self {
            LinkTarget::Reference(file) => Some(*file),
            LinkTarget::Verbatim(_) => None,
        }
    }

    /// The string this is written as, which is what the header carries.
    pub fn spelling(&self) -> Cow<'_, str> {
        match self {
            LinkTarget::Reference(file) => Cow::Owned(format!("{FILE_PREFIX}{file}")),
            LinkTarget::Verbatim(target) => Cow::Borrowed(target.as_str()),
        }
    }
}

impl fmt::Display for LinkTarget {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.spelling())
    }
}

/// Whether a string can stand in a `link` header as a verbatim target.
///
/// Decision 0040 refuses three targets by name, and this is where the refusal
/// is decided so that `record` can name the file and the fix rather than a
/// parser meeting bytes nobody has written yet. Two of them — a newline, and
/// the padding that would not survive a round trip — are decision 0002's rules
/// for any header value, met here by a string that came from a folder rather
/// than from a document.
pub fn check_link_target(value: &str) -> Result<(), MalformedTarget> {
    let refuse = |because: &'static str| Err(MalformedTarget(because));
    if value.is_empty() {
        return refuse("it is empty, and a link with no target is not a link");
    }
    if value.starts_with(FILE_PREFIX) {
        return refuse(
            "it begins with `file:`, which is how this format spells a link to a file \
             it holds; rename it, or point it somewhere else",
        );
    }
    if value.starts_with(' ') || value.ends_with(' ') {
        return refuse("it has leading or trailing space, which a header value cannot keep");
    }
    if value.chars().any(char::is_control) {
        return refuse("it holds a control character, and a header is one line");
    }
    Ok(())
}

/// Why a string cannot be a link's target.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MalformedTarget(
    /// What is wrong with it, as a sentence a person can act on.
    pub &'static str,
);

impl fmt::Display for MalformedTarget {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)
    }
}

impl std::error::Error for MalformedTarget {}

/// Whether a key and a value can stand as a header some other tool wrote.
///
/// Decision 0065 made the tool boundary the parser's business: a key with a dot
/// in it is another tool's, and a key without one is this format's to define.
/// This is that rule read by a writer, so that [`record`](crate::record::record)
/// can name the key and the fix rather than filing a document its own parser
/// would refuse — which is the one way a store could come to hold bytes nothing
/// can read back.
///
/// The value's three rules are decision 0002's for any header value, met here
/// by a string that came from a caller rather than from a document.
pub fn check_extension(key: &str, value: &str) -> Result<(), MalformedExtension> {
    let refuse = |because: &'static str| Err(MalformedExtension(because));
    if key.is_empty() {
        return refuse("it is empty, and a header with no key is not a header");
    }
    if !key
        .bytes()
        .all(|b| b.is_ascii_lowercase() || b == b'-' || b == b'.')
    {
        return refuse(
            "a key is lowercase letters, hyphens and dots, and this holds something else",
        );
    }
    if key.split('.').any(str::is_empty) {
        return refuse(
            "a dot separates a tool's name from what it named, so it has something on \
             both sides of it",
        );
    }
    if !key.contains('.') {
        return refuse(
            "a key with no dot in it is this format's own, and this format does not \
             define this one; qualify it with the name of the tool it belongs to, as \
             `tool.fact`",
        );
    }
    if value.is_empty() {
        return refuse("it has no value, and an absent fact is an absent line");
    }
    if value.starts_with(' ') || value.ends_with(' ') {
        return refuse("it has leading or trailing space, which a header value cannot keep");
    }
    if value.chars().any(char::is_control) {
        return refuse("it holds a control character, and a header is one line");
    }
    Ok(())
}

/// Why a key and value cannot be a header another tool wrote.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MalformedExtension(&'static str);

impl fmt::Display for MalformedExtension {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)
    }
}

impl std::error::Error for MalformedExtension {}

/// Characters in a change ID's readable spelling.
pub const CHANGE_ID_CHARS: usize = CHANGE_ID_LEN * 2;

/// The SHA-256 of `bytes`, which is the revision ID of a revision document.
///
/// This is what `shasum -a 256` prints, which is the whole point: verification
/// needs no Historica.
pub fn digest(bytes: &[u8]) -> RevisionId {
    let mut hasher = Hasher::new();
    hasher.update(bytes);
    hasher.finish()
}

/// The same digest, over bytes that arrive in pieces.
///
/// What [`digest`] is, with the one buffer left out: a caller that would have
/// concatenated its bytes into a `Vec` purely to hash them can hand them over
/// as they come. The answer is identical — this is SHA-256 either way, and
/// `shasum -a 256` still prints it.
pub struct Hasher(Sha256);

impl Hasher {
    /// A hasher over nothing yet.
    pub fn new() -> Self {
        Self(Sha256::new())
    }

    /// Take the next run of bytes.
    pub fn update(&mut self, bytes: &[u8]) {
        self.0.update(bytes);
    }

    /// The digest of everything taken.
    pub fn finish(self) -> RevisionId {
        let mut out = [0u8; 32];
        out.copy_from_slice(&self.0.finalize());
        RevisionId::from_bytes(out)
    }
}

impl Default for Hasher {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for Hasher {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Hasher")
    }
}

/// The revision a document states, read without interpreting the rest of it.
///
/// Decision 0061. [`RevisionDocument::parse`] turns a document into every fact
/// it holds, and opening a store did that to every document in `revisions/` in
/// order to ask questions of the graph. But the graph is [`Revision`], and
/// every field of a `Revision` is a header of rank 0 to 2 or the verbatim
/// message: the author, the moment, the rewriting stamps and the whole of the
/// tree were being read for nobody. Reading a document whole costs what the
/// revision *did* — one line per file it touched — where reading the revision
/// costs the same for every document there has ever been.
///
/// So this walks the header block, holds it to every rule that compares a key
/// or a raw value (`check_order`, and the required headers below), reads the
/// values of `change`, `parent` and `supersedes`, and steps over the rest. A
/// document accepted here may still be refused by [`RevisionDocument::parse`],
/// and only ever for what a value *means*: a `when` that is not RFC 3339, a
/// path 0008 refuses, a file ID outside its alphabet, a `mode` that is neither
/// word, a `link` that parses as neither spelling, or two tree facts
/// contradicting each other about one file. Those reach a reader at the moment
/// it asks what the revision did, which is 0058's rule for `operations/` and
/// 0002's strictness in the place that decision put it. `check` reads every
/// document whole and reports all of it regardless.
pub fn revision(bytes: &[u8]) -> Result<Revision, ParseError> {
    revision_named(bytes, digest(bytes))
}

/// The same, for a caller that has already hashed these bytes.
///
/// 0043's shape, one level up: a store believes a document by hashing it, and
/// hashing it a second time to name what it says would be paying twice for one
/// answer. `id` must be `digest(bytes)` — nothing here checks it, exactly as
/// nothing checks the digest a caller of [`Store::insert_at`] filed a document
/// under.
///
/// [`Store::insert_at`]: crate::store::Store::insert_at
pub fn revision_named(bytes: &[u8], id: RevisionId) -> Result<Revision, ParseError> {
    let mut parser = Parser::new(bytes)?;
    parser.preamble()?;

    let mut change: Option<ChangeId> = None;
    let mut parents = BTreeSet::new();
    let mut supersedes = BTreeSet::new();
    let mut author: Option<&str> = None;
    let mut when = false;
    let mut revised = false;
    let mut revised_by: Option<&str> = None;
    let mut message = String::new();
    let mut previous: Option<(u8, &str, &str)> = None;

    while let Some((line, terminated)) = parser.next_line() {
        let at = parser.lines.line;
        if line.is_empty() {
            // The separator, and everything after it is the message — which
            // `Revision` holds, so this is the one part of the document past
            // the headers that is read here.
            let rest = parser.lines.rest();
            if rest.is_empty() {
                return Err(ParseError::new(at, ParseErrorKind::EmptyBodyAfterSeparator));
            }
            message = rest.to_owned();
            break;
        }
        if !terminated {
            return Err(ParseError::new(at, ParseErrorKind::UnterminatedLine));
        }
        let (key, value) = split_header(line, at)?;
        let Some(this_rank) = rank(key) else {
            return Err(ParseError::new(
                at,
                ParseErrorKind::UnknownHeader {
                    key: key.to_owned(),
                },
            ));
        };
        check_order(previous, this_rank, key, value, at)?;
        previous = Some((this_rank, key, value));

        match key {
            "change" => change = Some(parse_change_id(value, at)?),
            "parent" => {
                parents.insert(parse_digest(value, at, "parent")?);
            }
            "supersedes" => {
                supersedes.insert(parse_digest(value, at, "supersedes")?);
            }
            // Presence, which is a fact about the block rather than about the
            // value, and so is this reading's to settle.
            "author" => author = Some(value),
            "when" => when = true,
            "revised" => revised = true,
            "revised-by" => revised_by = Some(value),
            _ => {}
        }
    }

    let last = parser.lines.line;
    let change = change
        .ok_or_else(|| ParseError::new(last, ParseErrorKind::MissingHeader { key: "change" }))?;
    let author = author
        .ok_or_else(|| ParseError::new(last, ParseErrorKind::MissingHeader { key: "author" }))?;
    if !when {
        return Err(ParseError::new(
            last,
            ParseErrorKind::MissingHeader { key: "when" },
        ));
    }
    if supersedes.is_empty() {
        for (present, key) in [(revised, "revised"), (revised_by.is_some(), "revised-by")] {
            if present {
                return Err(ParseError::new(
                    last,
                    ParseErrorKind::RevisionMetadataWithoutSupersedes { key },
                ));
            }
        }
    } else if !revised {
        return Err(ParseError::new(
            last,
            ParseErrorKind::MissingHeader { key: "revised" },
        ));
    }
    if revised_by == Some(author) {
        return Err(ParseError::new(last, ParseErrorKind::RedundantRevisedBy));
    }

    Ok(Revision {
        id,
        change,
        parents,
        supersedes,
        message,
    })
}

/// The revision a document states, read from the lines that state it.
///
/// Decision 0098. [`revision_named`] reads three headers and walks every
/// line of the block to do it, holding each to the rules 0061 lists; on a
/// document that touched thirty files that walk is most of the reading, and
/// opening a store pays it for every document there has ever been. This
/// reads `change`, `parent` and `supersedes`, which the fixed order puts
/// first, steps to the separator without looking at a line between, and
/// takes the message.
///
/// Two promises, and [`RevisionDocument::parse`] is the other half of both.
/// What the whole reading accepts, this accepts, and the two agree about
/// every field of the [`Revision`]. What this accepts and [`revision_named`]
/// would have refused, the whole reading refuses: a key no `rank` knows, a
/// key out of order, a missing `author`, a control character in a value. So
/// such a document is refused when something asks what that revision did, as
/// 0061 already has it for what a value means, and `check`, which reads
/// every document whole, reports it regardless.
///
/// Anything unexpected in the lines this does read is handed to
/// [`revision_named`], so a refusal made here is one that function words.
/// `id` must be `digest(bytes)`, as it must there.
pub fn revision_graph(bytes: &[u8], id: RevisionId) -> Result<Revision, ParseError> {
    match graph(bytes, id) {
        Some(revision) => Ok(revision),
        None => revision_named(bytes, id),
    }
}

/// [`revision_graph`]'s reading, or `None` where the strict one should speak.
fn graph(bytes: &[u8], id: RevisionId) -> Option<Revision> {
    let mut rest = bytes
        .strip_prefix(PREAMBLE.as_bytes())?
        .strip_prefix(b"\n")?;
    let mut change = None;
    let mut parents = BTreeSet::new();
    let mut supersedes = BTreeSet::new();
    loop {
        let end = line_feed(rest)?;
        let line = &rest[..end];
        if let Some(value) = line.strip_prefix(b"change ") {
            // Once, and before either of the others.
            if change.is_some() || !parents.is_empty() || !supersedes.is_empty() {
                return None;
            }
            change = Some(parse_change_id(std::str::from_utf8(value).ok()?, 0).ok()?);
        } else if let Some(value) = line.strip_prefix(b"parent ") {
            if !supersedes.is_empty() {
                return None;
            }
            let parent = parse_digest(std::str::from_utf8(value).ok()?, 0, "parent").ok()?;
            // Stated twice is a fault, and the strict reading's to name.
            if !parents.insert(parent) {
                return None;
            }
        } else if let Some(value) = line.strip_prefix(b"supersedes ") {
            let superseded =
                parse_digest(std::str::from_utf8(value).ok()?, 0, "supersedes").ok()?;
            if !supersedes.insert(superseded) {
                return None;
            }
        } else {
            break;
        }
        rest = &rest[end + 1..];
    }
    let change = change?;
    // A block that ends here states no author, which every revision has.
    if rest.first() == Some(&b'\n') {
        return None;
    }
    // No header line is empty, so the first empty line is the separator.
    let mut message = String::new();
    let mut from = 0;
    while let Some(found) = line_feed(&rest[from..]) {
        let at = from + found;
        if rest.get(at + 1) == Some(&b'\n') {
            let body = std::str::from_utf8(&rest[at + 2..]).ok()?;
            if body.is_empty() {
                return None;
            }
            message = body.to_owned();
            break;
        }
        from = at + 1;
    }
    Some(Revision {
        id,
        change,
        parents,
        supersedes,
        message,
    })
}

/// Every file a revision document's `edit` and `text` lines name, with the
/// digest each names for it, read from those lines and no others.
///
/// What a store asks of every document it holds to learn whether it holds
/// the content they name (decision 0089) and which revisions state each
/// file's content (0081), without reading what else each says: both lines
/// are a key, a file and a digest, each of one length, so a line is
/// ninety-four bytes and each field is where it always is.
///
/// `None` where the header block holds such a line of any other shape, or
/// does not end, which hands the document to [`RevisionDocument::parse`] to
/// accept or refuse in its own words. As with [`revision_graph`], a document
/// this reads and the whole reading would refuse is refused when something
/// asks what that revision did.
pub fn content_named(bytes: &[u8]) -> Option<Vec<(FileId, RevisionId)>> {
    use crate::core::{FILE_ID_LEN, REVISION_ID_LEN};
    const LINE: usize = 4 + 1 + FILE_ID_LEN * 2 + 1 + REVISION_ID_LEN * 2;
    let mut rest = bytes
        .strip_prefix(PREAMBLE.as_bytes())?
        .strip_prefix(b"\n")?;
    let mut named = Vec::new();
    while !rest.is_empty() {
        let end = line_feed(rest)?;
        let line = &rest[..end];
        // The separator: everything after it is the message.
        if line.is_empty() {
            break;
        }
        if line.starts_with(b"edit ") || line.starts_with(b"text ") {
            if line.len() != LINE || line[LINE - REVISION_ID_LEN * 2 - 1] != b' ' {
                return None;
            }
            let file = std::str::from_utf8(&line[5..5 + FILE_ID_LEN * 2]).ok()?;
            let digest = std::str::from_utf8(&line[LINE - REVISION_ID_LEN * 2..]).ok()?;
            named.push((file.parse().ok()?, digest.parse().ok()?));
        }
        rest = &rest[end + 1..];
    }
    Some(named)
}

/// Where the first line feed in `bytes` is.
///
/// Eight bytes at a time, because [`revision_graph`] steps over every header
/// line of every document a store holds to reach the message, and asking one
/// byte at a time was most of what that reading cost. A word with the line
/// feed taken out of each byte holds a zero byte exactly where one was, and
/// the lowest byte the subtraction marks is always a true one: a borrow only
/// travels upward, from a byte that was zero.
fn line_feed(bytes: &[u8]) -> Option<usize> {
    const ONES: u64 = u64::from_ne_bytes([0x01; 8]);
    const TOPS: u64 = u64::from_ne_bytes([0x80; 8]);
    const FEEDS: u64 = u64::from_ne_bytes([b'\n'; 8]);
    let (words, rest) = bytes.as_chunks::<8>();
    for (at, word) in words.iter().enumerate() {
        let without = u64::from_le_bytes(*word) ^ FEEDS;
        let zeroes = without.wrapping_sub(ONES) & !without & TOPS;
        if zeroes != 0 {
            return Some(at * 8 + (zeroes.trailing_zeros() / 8) as usize);
        }
    }
    rest.iter()
        .position(|byte| *byte == b'\n')
        .map(|at| words.len() * 8 + at)
}

/// One revision document: every header, and the verbatim message.
///
/// Repeated facts are held in sorted sets and a tool's own headers in a sorted
/// map,
/// which is lossless precisely because the parser rejects any other order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RevisionDocument {
    /// The change this revision is a version of.
    pub change: ChangeId,
    /// Causal parents, by digest. Empty means a root.
    pub parents: BTreeSet<RevisionId>,
    /// Revisions this one replaces, by digest.
    pub supersedes: BTreeSet<RevisionId>,
    /// Who did the work. Copied forward across rewrites.
    pub author: String,
    /// When the work was done. Copied forward across rewrites.
    pub when: Timestamp,
    /// Who produced this revision, when that is not the author.
    pub revised_by: Option<String>,
    /// When this revision was produced. Present exactly when `supersedes` is.
    pub revised: Option<Timestamp>,
    /// Files this revision brings into existence, and where it puts them.
    pub added: BTreeMap<FileId, String>,
    /// Files this revision moves, and where to.
    pub moved: BTreeMap<FileId, String>,
    /// Files whose mode this revision changes, and what to.
    ///
    /// Decision 0034: a tree fact stated by the revision that changes it, as
    /// `move` states a path that changed. A file named by no `mode` line
    /// anywhere in its history is [`Mode::Plain`].
    pub modes: BTreeMap<FileId, Mode>,
    /// Files this revision removes.
    pub dropped: BTreeSet<FileId>,
    /// The operation document this revision contributed to each file it edited.
    pub edited: BTreeMap<FileId, RevisionId>,
    /// The payload each file this revision added arrives as, read as lines.
    ///
    /// Decision 0017: exactly the operation document that inserts every line
    /// at 0, spelled as the file itself. Only a file this revision `add`s may
    /// appear here.
    pub text: BTreeMap<FileId, RevisionId>,
    /// The payload that is each named file's whole content, which has no lines.
    ///
    /// Decisions 0008 and 0017: such a file never merges, and two concurrent
    /// `bytes` lines for one file are a divergence to report.
    pub bytes: BTreeMap<FileId, RevisionId>,
    /// How many bytes each payload `bytes` names holds.
    ///
    /// Decision 0083: the third word of a `bytes` line, so that a copy which
    /// holds the history of a photograph without the photograph can still say
    /// how big it is. Decision 0102: every line states one, so the keys here
    /// are the keys of [`bytes`](Self::bytes) in every document that parsed.
    /// The size is written on that file's line and nowhere else, so a size
    /// for a file this revision states no payload for is not written at all,
    /// and a payload given no size here is written as a line no reader
    /// accepts.
    pub sizes: BTreeMap<FileId, u64>,
    /// What each link this revision states points at.
    ///
    /// Decision 0040: stated by the revision that adds the file, where `text`
    /// or `bytes` would have stated content, and restated by any revision that
    /// changes the target — exactly as `move` restates a path that changed.
    /// A file this names is a link and nothing else, for its whole life.
    pub links: BTreeMap<FileId, LinkTarget>,
    /// Advisory headers some other tool wrote, keyed by their whole spelling,
    /// dot and all.
    pub extensions: BTreeMap<String, String>,
    /// The message, verbatim. Empty means the file had no separator at all.
    pub message: String,
}

impl RevisionDocument {
    /// Parse one revision document from the bytes of a `.rev` file.
    ///
    /// Every rejection names the line and says what to do about it, because a
    /// strict parser that cannot explain itself is only an obstacle.
    pub fn parse(bytes: &[u8]) -> Result<Self, ParseError> {
        Parser::new(bytes)?.run()
    }

    /// The exact bytes of this document.
    ///
    /// `write(parse(bytes)) == bytes` for every input `parse` accepts.
    pub fn write(&self) -> Vec<u8> {
        let mut out = String::new();
        out.push_str(PREAMBLE);
        out.push('\n');
        out.push_str(&format!("change {}\n", self.change));
        for parent in &self.parents {
            out.push_str(&format!("parent {parent}\n"));
        }
        for superseded in &self.supersedes {
            out.push_str(&format!("supersedes {superseded}\n"));
        }
        out.push_str(&format!("author {}\n", self.author));
        out.push_str(&format!("when {}\n", self.when));
        if let Some(revised_by) = &self.revised_by {
            out.push_str(&format!("revised-by {revised_by}\n"));
        }
        if let Some(revised) = &self.revised {
            out.push_str(&format!("revised {revised}\n"));
        }
        for (file, path) in &self.added {
            out.push_str(&format!("add {file} {path}\n"));
        }
        for (file, path) in &self.moved {
            out.push_str(&format!("move {file} {path}\n"));
        }
        for (file, mode) in &self.modes {
            out.push_str(&format!("mode {file} {mode}\n"));
        }
        for file in &self.dropped {
            out.push_str(&format!("drop {file}\n"));
        }
        for (file, document) in &self.edited {
            out.push_str(&format!("edit {file} {document}\n"));
        }
        for (file, payload) in &self.text {
            out.push_str(&format!("text {file} {payload}\n"));
        }
        for (file, payload) in &self.bytes {
            match self.sizes.get(file) {
                Some(size) => out.push_str(&format!("bytes {file} {payload} {size}\n")),
                None => out.push_str(&format!("bytes {file} {payload}\n")),
            }
        }
        for (file, target) in &self.links {
            out.push_str(&format!("link {file} {target}\n"));
        }
        for (key, value) in &self.extensions {
            out.push_str(&format!("{key} {value}\n"));
        }
        if !self.message.is_empty() {
            out.push('\n');
            out.push_str(&self.message);
        }
        out.into_bytes()
    }

    /// This document's revision ID: the digest of the bytes it writes.
    pub fn id(&self) -> RevisionId {
        digest(&self.write())
    }

    /// The causal facts, as the pure core models them.
    ///
    /// Authorship is dropped deliberately: nothing in head discovery or change
    /// resolution reads it.
    pub fn to_revision(&self) -> Revision {
        Revision {
            id: self.id(),
            change: self.change,
            parents: self.parents.clone(),
            supersedes: self.supersedes.clone(),
            message: self.message.clone(),
        }
    }
}

/// Where a key may appear in the fixed order.
///
/// A tool's own headers share the last rank and are ordered against each other
/// by key.
fn rank(key: &str) -> Option<u8> {
    match key {
        "change" => Some(CHANGE_RANK),
        "parent" => Some(PARENT_RANK),
        "supersedes" => Some(SUPERSEDES_RANK),
        "author" => Some(AUTHOR_RANK),
        "when" => Some(WHEN_RANK),
        "revised-by" => Some(REVISED_BY_RANK),
        "revised" => Some(REVISED_RANK),
        // Decision 0008's tree facts: existence first, then content, each
        // sorted by file because the file comes first on the line. That order
        // is what gives 0007 the total order operation identity needs.
        "add" => Some(ADD_RANK),
        "move" => Some(MOVE_RANK),
        // Decision 0034: where a file is, then what it is, then whether it is
        // still here. A mode is a fact about the file rather than its content,
        // so it reads with the facts about the file.
        "mode" => Some(MODE_RANK),
        "drop" => Some(DROP_RANK),
        "edit" => Some(EDIT_RANK),
        // Decision 0017's payloads follow the operation document they stand in
        // for, so a file's content is read after its existence either way.
        "text" => Some(TEXT_RANK),
        "bytes" => Some(BYTES_RANK),
        // Decision 0040: a link's target stands where its content would have,
        // because for a link that is what it is instead of content.
        "link" => Some(LINK_RANK),
        // Decision 0065: a key with a dot in it is some tool's own, and the dot
        // is what says so. No key this format defines holds one.
        key if key.contains('.') => Some(EXTENSION_RANK),
        _ => None,
    }
}

/// Each key's place in the fixed order, named so that the reading which has
/// ranked a key can say which key it was without comparing its spelling again.
const CHANGE_RANK: u8 = 0;
const PARENT_RANK: u8 = 1;
const SUPERSEDES_RANK: u8 = 2;
const AUTHOR_RANK: u8 = 3;
const WHEN_RANK: u8 = 4;
const REVISED_BY_RANK: u8 = 5;
const REVISED_RANK: u8 = 6;
const ADD_RANK: u8 = 7;
const MOVE_RANK: u8 = 8;
const MODE_RANK: u8 = 9;
const DROP_RANK: u8 = 10;
const EDIT_RANK: u8 = 11;
const TEXT_RANK: u8 = 12;
const BYTES_RANK: u8 = 13;
const LINK_RANK: u8 = 14;

/// The rank a tool's own headers share, which sort against each other by key.
const EXTENSION_RANK: u8 = 15;

/// The rules that hold between one header line and the one before it.
///
/// Shared by the two readings of a revision document, so that the one taking
/// only the revision (decision 0061) refuses a document's *shape* in exactly
/// the places the one taking all of it does. Every rule here compares a key or
/// a raw value and interprets neither, which is why the cheaper reading can
/// afford all of them.
fn check_order(
    previous: Option<(u8, &str, &str)>,
    this_rank: u8,
    key: &str,
    value: &str,
    at: usize,
) -> Result<(), ParseError> {
    let Some((last_rank, last_key, last_value)) = previous else {
        return Ok(());
    };
    if this_rank < last_rank {
        return Err(ParseError::new(
            at,
            ParseErrorKind::KeysOutOfOrder {
                key: key.to_owned(),
                after: last_key.to_owned(),
            },
        ));
    }
    if this_rank != last_rank {
        return Ok(());
    }
    if !repeatable(this_rank) {
        return Err(ParseError::new(
            at,
            ParseErrorKind::RepeatedHeader {
                key: key.to_owned(),
            },
        ));
    }
    // Repeated facts sort by digest, and a tool's own headers by key, so that a
    // deterministic rewrite is deterministic in bytes.
    let (this_sort, last_sort) = if this_rank == EXTENSION_RANK {
        (key, last_key)
    } else {
        (value, last_value)
    };
    if this_sort == last_sort {
        return Err(ParseError::new(
            at,
            ParseErrorKind::DuplicateFact {
                key: key.to_owned(),
            },
        ));
    }
    if this_sort < last_sort {
        return Err(ParseError::new(
            at,
            ParseErrorKind::RepeatedKeyOutOfOrder {
                key: key.to_owned(),
            },
        ));
    }
    Ok(())
}

/// Whether a rank may appear more than once.
fn repeatable(rank: u8) -> bool {
    matches!(
        rank,
        PARENT_RANK
            | SUPERSEDES_RANK
            | ADD_RANK
            | MOVE_RANK
            | MODE_RANK
            | DROP_RANK
            | EDIT_RANK
            | TEXT_RANK
            | BYTES_RANK
            | LINK_RANK
            | EXTENSION_RANK
    )
}

/// One header line, kept with its position so an error can name it.
struct Header<'a> {
    at: usize,
    key: &'a str,
    value: &'a str,
}

/// A cursor over a document's lines, shared by the format's two parsers.
///
/// Every line comes back with whether it was terminated, because a file that
/// stops mid-line is a fault rather than a shorter last line.
struct Lines<'a> {
    text: &'a str,
    cursor: usize,
    /// The 1-based number of the line last returned, or 0 before the first.
    line: usize,
}

impl<'a> Lines<'a> {
    fn new(text: &'a str) -> Self {
        Self {
            text,
            cursor: 0,
            line: 0,
        }
    }

    /// The next line and whether it was terminated, or `None` at end of input.
    fn next(&mut self) -> Option<(&'a str, bool)> {
        if self.cursor >= self.text.len() {
            return None;
        }
        let rest = &self.text[self.cursor..];
        self.line += 1;
        match rest.find('\n') {
            Some(index) => {
                self.cursor += index + 1;
                Some((&rest[..index], true))
            }
            None => {
                self.cursor = self.text.len();
                Some((rest, false))
            }
        }
    }

    /// Everything after the last line returned, unread and uninterpreted.
    fn rest(&self) -> &'a str {
        &self.text[self.cursor..]
    }

    /// Where the cursor stands, so that a lookahead can be undone.
    fn mark(&self) -> (usize, usize) {
        (self.cursor, self.line)
    }

    fn reset(&mut self, (cursor, line): (usize, usize)) {
        self.cursor = cursor;
        self.line = line;
    }
}

/// Refuse a byte order mark, which is part of the digest and invisible.
fn check_byte_order_mark(bytes: &[u8]) -> Result<(), ParseError> {
    if bytes.starts_with(&[0xEF, 0xBB, 0xBF]) {
        return Err(ParseError::new(1, ParseErrorKind::ByteOrderMark));
    }
    Ok(())
}

/// Hold a document's first line to the preamble.
///
/// Both documents in the format open this way, for decision 0004's reasons: a
/// file says how to hash itself, and can be identified by content rather than
/// by the extension it happens to carry.
fn check_preamble(line: &str, terminated: bool) -> Result<(), ParseError> {
    if line != PREAMBLE {
        let kind = if let Some(version) = line.strip_prefix(PREAMBLE_PREFIX) {
            ParseErrorKind::UnknownVersion {
                found: version.to_owned(),
            }
        } else {
            ParseErrorKind::MissingPreamble
        };
        return Err(ParseError::new(1, kind));
    }
    if !terminated {
        return Err(ParseError::new(1, ParseErrorKind::UnterminatedLine));
    }
    Ok(())
}

struct Parser<'a> {
    lines: Lines<'a>,
}

impl<'a> Parser<'a> {
    fn new(bytes: &'a [u8]) -> Result<Self, ParseError> {
        check_byte_order_mark(bytes)?;
        // A carriage return is rejected wherever it appears, body included: it
        // would let an editor silently change a revision's identity.
        // Asked of the slice as a whole first, which is a search the library
        // makes a word at a time, and located only where there is one.
        if bytes.contains(&b'\r') {
            let offset = bytes
                .iter()
                .position(|byte| *byte == b'\r')
                .unwrap_or(bytes.len());
            let line = 1 + bytes[..offset].iter().filter(|b| **b == b'\n').count();
            return Err(ParseError::new(line, ParseErrorKind::CarriageReturn));
        }
        let text =
            std::str::from_utf8(bytes).map_err(|_| ParseError::new(0, ParseErrorKind::NotUtf8))?;
        Ok(Self {
            lines: Lines::new(text),
        })
    }

    fn next_line(&mut self) -> Option<(&'a str, bool)> {
        self.lines.next()
    }

    fn run(mut self) -> Result<RevisionDocument, ParseError> {
        self.preamble()?;
        let (headers, message) = self.headers_and_message()?;
        self.assemble(headers, message)
    }

    fn preamble(&mut self) -> Result<(), ParseError> {
        let Some((line, terminated)) = self.next_line() else {
            return Err(ParseError::new(1, ParseErrorKind::Empty));
        };
        check_preamble(line, terminated)
    }

    /// Read the header block, then take the message verbatim to the last byte.
    fn headers_and_message(&mut self) -> Result<(Vec<Header<'a>>, String), ParseError> {
        let mut headers = Vec::new();
        while let Some((line, terminated)) = self.next_line() {
            let at = self.lines.line;
            if line.is_empty() {
                // The separator. Everything after it is the message, and there
                // must be some, or an empty message would have two spellings.
                let message = self.lines.rest();
                if message.is_empty() {
                    return Err(ParseError::new(at, ParseErrorKind::EmptyBodyAfterSeparator));
                }
                return Ok((headers, message.to_owned()));
            }
            if !terminated {
                return Err(ParseError::new(at, ParseErrorKind::UnterminatedLine));
            }
            let (key, value) = split_header(line, at)?;
            headers.push(Header { at, key, value });
        }
        Ok((headers, String::new()))
    }

    fn assemble(
        self,
        headers: Vec<Header<'a>>,
        message: String,
    ) -> Result<RevisionDocument, ParseError> {
        let mut change: Option<ChangeId> = None;
        let mut parents = BTreeSet::new();
        let mut supersedes = BTreeSet::new();
        let mut author: Option<String> = None;
        let mut when: Option<Timestamp> = None;
        let mut revised_by: Option<String> = None;
        let mut revised: Option<Timestamp> = None;
        let mut added: BTreeMap<FileId, String> = BTreeMap::new();
        let mut moved: BTreeMap<FileId, String> = BTreeMap::new();
        let mut modes: BTreeMap<FileId, Mode> = BTreeMap::new();
        let mut dropped: BTreeSet<FileId> = BTreeSet::new();
        let mut edited: BTreeMap<FileId, RevisionId> = BTreeMap::new();
        let mut text: BTreeMap<FileId, RevisionId> = BTreeMap::new();
        let mut bytes: BTreeMap<FileId, RevisionId> = BTreeMap::new();
        let mut sizes: BTreeMap<FileId, u64> = BTreeMap::new();
        let mut links: BTreeMap<FileId, LinkTarget> = BTreeMap::new();
        let mut extensions: BTreeMap<String, String> = BTreeMap::new();

        let mut previous: Option<(u8, &str, &str)> = None;

        for Header { at, key, value } in headers {
            let Some(this_rank) = rank(key) else {
                return Err(ParseError::new(
                    at,
                    ParseErrorKind::UnknownHeader {
                        key: key.to_owned(),
                    },
                ));
            };

            check_order(previous, this_rank, key, value, at)?;
            previous = Some((this_rank, key, value));

            // By the rank [`rank`] just found for it, which is the key
            // compared once rather than against every spelling again.
            match this_rank {
                CHANGE_RANK => change = Some(parse_change_id(value, at)?),
                PARENT_RANK => {
                    parents.insert(parse_digest(value, at, "parent")?);
                }
                SUPERSEDES_RANK => {
                    supersedes.insert(parse_digest(value, at, "supersedes")?);
                }
                AUTHOR_RANK => author = Some(value.to_owned()),
                WHEN_RANK => when = Some(Timestamp::parse(value, at)?),
                REVISED_BY_RANK => revised_by = Some(value.to_owned()),
                REVISED_RANK => revised = Some(Timestamp::parse(value, at)?),
                ADD_RANK | MOVE_RANK => {
                    let adding = this_rank == ADD_RANK;
                    let key = if adding { "add" } else { "move" };
                    let (file, path) = split_entry(value, at, key)?;
                    let file = parse_file_id(file, at)?;
                    let path = parse_path(path, at)?;
                    let seen = if adding {
                        added.insert(file, path)
                    } else {
                        moved.insert(file, path)
                    };
                    if seen.is_some() {
                        return Err(ParseError::new(
                            at,
                            ParseErrorKind::FileStatedTwice {
                                key,
                                file: file.to_string(),
                            },
                        ));
                    }
                }
                MODE_RANK => {
                    let (file, spelling) = split_entry(value, at, "mode")?;
                    let file = parse_file_id(file, at)?;
                    let mode = match spelling {
                        "plain" => Mode::Plain,
                        "executable" => Mode::Executable,
                        other => {
                            return Err(ParseError::new(
                                at,
                                ParseErrorKind::UnknownMode {
                                    found: other.to_owned(),
                                },
                            ));
                        }
                    };
                    if modes.insert(file, mode).is_some() {
                        return Err(ParseError::new(
                            at,
                            ParseErrorKind::FileStatedTwice {
                                key: "mode",
                                file: file.to_string(),
                            },
                        ));
                    }
                }
                DROP_RANK => {
                    let file = parse_file_id(value, at)?;
                    if !dropped.insert(file) {
                        return Err(ParseError::new(
                            at,
                            ParseErrorKind::FileStatedTwice {
                                key: "drop",
                                file: file.to_string(),
                            },
                        ));
                    }
                }
                EDIT_RANK | TEXT_RANK | BYTES_RANK => {
                    let key: &'static str = match this_rank {
                        EDIT_RANK => "edit",
                        TEXT_RANK => "text",
                        _ => "bytes",
                    };
                    let (file, named) = split_entry(value, at, key)?;
                    let file = parse_file_id(file, at)?;
                    // Decisions 0083 and 0102: a payload stated whole says how
                    // big it is, as a third word, and a `bytes` line without
                    // one is refused. Only `bytes` has one; on `edit` and
                    // `text` a second space is a malformed digest, as it was.
                    let named = if this_rank == BYTES_RANK {
                        let Some((named, size)) = named.split_once(' ') else {
                            return Err(ParseError::new(at, ParseErrorKind::MissingSize));
                        };
                        sizes.insert(file, parse_size(size, at)?);
                        named
                    } else {
                        named
                    };
                    let named = parse_digest(named, at, key)?;
                    let into = match this_rank {
                        EDIT_RANK => &mut edited,
                        TEXT_RANK => &mut text,
                        _ => &mut bytes,
                    };
                    if into.insert(file, named).is_some() {
                        return Err(ParseError::new(
                            at,
                            ParseErrorKind::FileStatedTwice {
                                key,
                                file: file.to_string(),
                            },
                        ));
                    }
                }
                LINK_RANK => {
                    let (file, target) = split_entry(value, at, "link")?;
                    let file = parse_file_id(file, at)?;
                    // Decision 0040: the target is the rest of the line, so a
                    // target holding a space is a target rather than a
                    // malformed pair. The one string the two spellings cannot
                    // share a column with is the one the prefix claims.
                    let target = match target.strip_prefix(FILE_PREFIX) {
                        Some(named) => LinkTarget::Reference(parse_file_id(named, at)?),
                        None => LinkTarget::Verbatim(target.to_owned()),
                    };
                    if links.insert(file, target).is_some() {
                        return Err(ParseError::new(
                            at,
                            ParseErrorKind::FileStatedTwice {
                                key: "link",
                                file: file.to_string(),
                            },
                        ));
                    }
                }
                _ => {
                    extensions.insert(key.to_owned(), value.to_owned());
                }
            }
        }

        let last = self.lines.line;
        let change = change.ok_or_else(|| {
            ParseError::new(last, ParseErrorKind::MissingHeader { key: "change" })
        })?;
        let author = author.ok_or_else(|| {
            ParseError::new(last, ParseErrorKind::MissingHeader { key: "author" })
        })?;
        let when = when
            .ok_or_else(|| ParseError::new(last, ParseErrorKind::MissingHeader { key: "when" }))?;

        // `revised-by` and `revised` describe this revision, so they appear
        // only once a revision has predecessors.
        if supersedes.is_empty() {
            if revised.is_some() {
                return Err(ParseError::new(
                    last,
                    ParseErrorKind::RevisionMetadataWithoutSupersedes { key: "revised" },
                ));
            }
            if revised_by.is_some() {
                return Err(ParseError::new(
                    last,
                    ParseErrorKind::RevisionMetadataWithoutSupersedes { key: "revised-by" },
                ));
            }
        } else if revised.is_none() {
            return Err(ParseError::new(
                last,
                ParseErrorKind::MissingHeader { key: "revised" },
            ));
        }

        // A fact equal to another fact is a second spelling of it.
        if revised_by.as_deref() == Some(author.as_str()) {
            return Err(ParseError::new(last, ParseErrorKind::RedundantRevisedBy));
        }

        // Decision 0008: one revision says one thing about one file's
        // existence. `add` with `move` states a path twice, `drop` with
        // anything else contradicts itself.
        let contradiction = |first: &'static str, second: &'static str, file: &FileId| {
            ParseError::new(
                last,
                ParseErrorKind::ContradictoryFileFacts {
                    first,
                    second,
                    file: file.to_string(),
                },
            )
        };
        for file in added.keys() {
            if moved.contains_key(file) {
                return Err(contradiction("add", "move", file));
            }
            if dropped.contains(file) {
                return Err(contradiction("add", "drop", file));
            }
            // Decision 0017: an `edit`'s positions are counted into the file at
            // this revision's parents, and a file added here is not there.
            if edited.contains_key(file) {
                return Err(contradiction("add", "edit", file));
            }
        }
        for file in moved.keys() {
            if dropped.contains(file) {
                return Err(contradiction("move", "drop", file));
            }
        }
        for file in &dropped {
            if edited.contains_key(file) {
                return Err(contradiction("drop", "edit", file));
            }
            if bytes.contains_key(file) {
                return Err(contradiction("drop", "bytes", file));
            }
            // Decision 0034: a file leaving the file set has no mode to have.
            // `add` with `mode` is the one pairing that is not a
            // contradiction, because a file may be created executable.
            if modes.contains_key(file) {
                return Err(contradiction("drop", "mode", file));
            }
            // Decision 0040: a file leaving the file set points nowhere.
            if links.contains_key(file) {
                return Err(contradiction("drop", "link", file));
            }
        }
        // Decision 0040: a link is a third kind of file, so a revision that
        // says a file is a link and in the same breath states its content, or
        // its mode, has said two things about what kind of file it is. A link
        // has no bytes to hold and no bit to run.
        for file in links.keys() {
            if text.contains_key(file) {
                return Err(contradiction("link", "text", file));
            }
            if bytes.contains_key(file) {
                return Err(contradiction("link", "bytes", file));
            }
            if edited.contains_key(file) {
                return Err(contradiction("link", "edit", file));
            }
            if modes.contains_key(file) {
                return Err(contradiction("link", "mode", file));
            }
        }
        // Decision 0017: a file's content is stated once, one way. `text`
        // states the lines a creation arrives with, so it says nothing about a
        // file this revision does not add.
        for file in text.keys() {
            if bytes.contains_key(file) {
                return Err(contradiction("text", "bytes", file));
            }
            if !added.contains_key(file) {
                return Err(ParseError::new(
                    last,
                    ParseErrorKind::TextWithoutAdd {
                        file: file.to_string(),
                    },
                ));
            }
        }
        for file in bytes.keys() {
            if edited.contains_key(file) {
                return Err(contradiction("edit", "bytes", file));
            }
        }

        Ok(RevisionDocument {
            change,
            parents,
            supersedes,
            author,
            when,
            revised_by,
            revised,
            added,
            moved,
            modes,
            dropped,
            edited,
            text,
            bytes,
            sizes,
            links,
            extensions,
            message,
        })
    }
}

/// Whether a key is spelled the way this format spells one.
///
/// Lowercase letters, hyphens and dots, and — decision 0065 — a dot separates a
/// tool's name from what it named, so it has something on both sides. `.a`,
/// `a.`, and `a..b` name no tool. The parser and [`check_extension`] share it,
/// so the one rule about characters has one spelling.
fn shaped_key(key: &str) -> bool {
    // One pass. A dot with nothing before it stands first or follows another
    // dot, and a dot with nothing after it is the last byte; an empty key
    // ends, as it begins, on the dot that stands for "nothing yet".
    let mut before = b'.';
    for byte in key.bytes() {
        let dot = byte == b'.';
        if !(byte.is_ascii_lowercase() || byte == b'-' || dot) || (dot && before == b'.') {
            return false;
        }
        before = byte;
    }
    before != b'.'
}

/// Whether a value holds a control character, asked of its bytes.
///
/// What `char::is_control` says of each character, without decoding any of
/// them, because every header of every revision document is asked this each
/// time the document is read. The controls are U+0000 to U+001F and U+007F,
/// one byte each, and U+0080 to U+009F, each the byte `0xC2` and then a byte
/// of the character's own value. In UTF-8 `0xC2` is only ever the first byte
/// of a two-byte character, so that pair is never the inside of another.
fn holds_control(value: &str) -> bool {
    // A word at a time first, since nearly every value is plain ASCII with
    // nothing to find: a word holding no byte below a space, no delete, and
    // no byte of a longer character holds no control. Any word that might
    // sends the whole value to the reading by bytes, which is the rule.
    const ONES: u64 = u64::from_ne_bytes([0x01; 8]);
    const TOPS: u64 = u64::from_ne_bytes([0x80; 8]);
    const SPACES: u64 = u64::from_ne_bytes([0x20; 8]);
    const DELETES: u64 = u64::from_ne_bytes([0x7f; 8]);
    let (words, rest) = value.as_bytes().as_chunks::<8>();
    for word in words {
        let word = u64::from_ne_bytes(*word);
        let below_space = word.wrapping_sub(SPACES) & !word;
        let no_delete = word ^ DELETES;
        let delete = no_delete.wrapping_sub(ONES) & !no_delete;
        if (below_space | delete | word) & TOPS != 0 {
            return control_among(value.as_bytes());
        }
    }
    control_among(rest)
}

/// [`holds_control`], a byte at a time.
fn control_among(bytes: &[u8]) -> bool {
    let mut after_c2 = false;
    for byte in bytes {
        if *byte < 0x20 || *byte == 0x7f || (after_c2 && (0x80..=0x9f).contains(byte)) {
            return true;
        }
        after_c2 = *byte == 0xc2;
    }
    false
}

/// Split `key value`, enforcing the key's shape and the value's.
fn split_header(line: &str, at: usize) -> Result<(&str, &str), ParseError> {
    let Some(space) = line.find(' ') else {
        // `author` with nothing after it: an absent fact is an absent line.
        return Err(ParseError::new(at, ParseErrorKind::EmptyValue));
    };
    let (key, value) = (&line[..space], &line[space + 1..]);

    if !shaped_key(key) {
        return Err(ParseError::new(
            at,
            ParseErrorKind::MalformedKey {
                key: key.to_owned(),
            },
        ));
    }
    if value.is_empty() {
        return Err(ParseError::new(at, ParseErrorKind::EmptyValue));
    }
    if value.starts_with(' ') || value.ends_with(' ') {
        return Err(ParseError::new(at, ParseErrorKind::PaddedValue));
    }
    if holds_control(value) {
        return Err(ParseError::new(at, ParseErrorKind::ControlCharacter));
    }
    Ok((key, value))
}

/// Split `<file> <rest>`, which every tree header but `drop` is shaped like.
fn split_entry<'a>(
    value: &'a str,
    at: usize,
    key: &'static str,
) -> Result<(&'a str, &'a str), ParseError> {
    value
        .split_once(' ')
        .ok_or_else(|| ParseError::new(at, ParseErrorKind::MalformedFileEntry { key }))
}

fn parse_file_id(value: &str, at: usize) -> Result<FileId, ParseError> {
    value.parse().map_err(|_| {
        ParseError::new(
            at,
            ParseErrorKind::MalformedFileId {
                found: value.to_owned(),
            },
        )
    })
}

/// A path under decision 0008: UTF-8, relative, and with no escape.
fn parse_path(value: &str, at: usize) -> Result<String, ParseError> {
    check_path(value).map_err(|because| {
        ParseError::new(
            at,
            ParseErrorKind::MalformedPath {
                found: value.to_owned(),
                because: because.0,
            },
        )
    })?;
    Ok(value.to_owned())
}

/// One path, in Unicode normal form C.
///
/// The store's spelling, per decision 0033. Applied wherever a path arrives
/// from outside — a directory listing, an argument a person typed — so that
/// two replicas whose filesystems disagree about how to spell a name record
/// one path rather than two files.
///
/// Borrowed where the path is already normalised, which is every ASCII path
/// and therefore very nearly all of them.
pub fn nfc(value: &str) -> Cow<'_, str> {
    if value.is_ascii() || unicode_normalization::is_nfc_quick(value.chars()) == IsNormalized::Yes {
        return Cow::Borrowed(value);
    }
    Cow::Owned(value.nfc().collect())
}

/// Whether `value` is a path a revision document may name.
///
/// Decision 0008's rules, and 0002's rules for any header value. A writer
/// checks a path here before composing a document, so that a filename the
/// format cannot hold is refused where a person can still see which file it
/// was — rather than inside a parser reading bytes nobody has written yet.
pub fn check_path(value: &str) -> Result<(), MalformedPath> {
    let refuse = |because: &'static str| Err(MalformedPath(because));
    if value.is_empty() {
        return refuse("it is empty");
    }
    if value.starts_with('/') {
        return refuse("it begins with `/`, and a path is relative to the repository root");
    }
    if value.ends_with('/') {
        return refuse("it ends with `/`, and a path names a file rather than a directory");
    }
    if value.starts_with(' ') || value.ends_with(' ') {
        return refuse("it has leading or trailing space");
    }
    if value.chars().any(char::is_control) {
        return refuse("it holds a control character");
    }
    for component in value.split('/') {
        if component.is_empty() {
            return refuse("it has an empty component");
        }
        if component == "." || component == ".." {
            return refuse("`.` and `..` are not components");
        }
    }
    // Decision 0033: the store spells a path one way, so that a name a
    // filesystem hands back decomposed is the same path it was written as.
    if nfc(value) != value {
        return refuse(
            "it is not in Unicode normal form C, which is the one spelling a store records",
        );
    }
    Ok(())
}

/// A path the format cannot hold, and why.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MalformedPath(&'static str);

impl MalformedPath {
    /// The sentence this refusal carries, for a caller stating its own error.
    ///
    /// Decision 0071: a bookmark's name is a path, so `store::check_name`
    /// refuses one with this rule and this wording rather than a second
    /// spelling of both.
    pub const fn because(self) -> &'static str {
        self.0
    }
}

impl fmt::Display for MalformedPath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)
    }
}

impl std::error::Error for MalformedPath {}

fn parse_change_id(value: &str, at: usize) -> Result<ChangeId, ParseError> {
    value.parse().map_err(|_| {
        ParseError::new(
            at,
            ParseErrorKind::MalformedChangeId {
                found: value.to_owned(),
            },
        )
    })
}

/// A size, in the one spelling `write` produces: decimal digits, with no sign,
/// no separator and no leading zero, so that `write(parse(bytes)) == bytes`
/// holds for a size as it does for everything else on the line.
fn parse_size(value: &str, at: usize) -> Result<u64, ParseError> {
    let canonical = !value.is_empty()
        && value.bytes().all(|byte| byte.is_ascii_digit())
        && (value == "0" || !value.starts_with('0'));
    canonical
        .then(|| value.parse().ok())
        .flatten()
        .ok_or_else(|| {
            ParseError::new(
                at,
                ParseErrorKind::MalformedSize {
                    found: value.to_owned(),
                },
            )
        })
}

fn parse_digest(value: &str, at: usize, key: &'static str) -> Result<RevisionId, ParseError> {
    value.parse().map_err(|_| {
        ParseError::new(
            at,
            ParseErrorKind::MalformedDigest {
                key,
                found: value.to_owned(),
            },
        )
    })
}

impl fmt::Display for RevisionDocument {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&String::from_utf8_lossy(&self.write()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const CHANGE: &str = "change qpvuntsmwlrkzxonmvtplsyq";
    const AUTHOR: &str = "author Adam Harris <adam@example.com>";
    const WHEN: &str = "when 2025-08-19T00:47:11-06:00";
    const A: &str = "1e4e224e93380a25d4cd1be85d35db37f4064be4388822eba250894c6d6daa0d";
    const B: &str = "35a85a359d0efae6e402a700a38d32ab57a7efc846e6fba6e88229d9663573eb";

    /// Assemble a file from header lines and an optional message.
    fn file(headers: &[&str], message: Option<&str>) -> Vec<u8> {
        let mut out = format!("{PREAMBLE}\n");
        for header in headers {
            out.push_str(header);
            out.push('\n');
        }
        if let Some(message) = message {
            out.push('\n');
            out.push_str(message);
        }
        out.into_bytes()
    }

    fn refuse(headers: &[&str], message: Option<&str>) -> ParseErrorKind {
        RevisionDocument::parse(&file(headers, message))
            .expect_err("should be refused")
            .kind
    }

    fn accept(headers: &[&str], message: Option<&str>) -> RevisionDocument {
        RevisionDocument::parse(&file(headers, message)).expect("should parse")
    }

    #[test]
    fn the_minimal_revision_is_a_change_an_author_and_a_time() {
        let document = accept(&[CHANGE, AUTHOR, WHEN], Some("Start"));
        assert!(document.parents.is_empty());
        assert_eq!(document.message, "Start");
        assert!(document.revised.is_none());
    }

    #[test]
    fn a_missing_required_header_names_the_one_that_is_missing() {
        assert_eq!(
            refuse(&[AUTHOR, WHEN], Some("m")),
            ParseErrorKind::MissingHeader { key: "change" }
        );
        assert_eq!(
            refuse(&[CHANGE, WHEN], Some("m")),
            ParseErrorKind::MissingHeader { key: "author" }
        );
        assert_eq!(
            refuse(&[CHANGE, AUTHOR], Some("m")),
            ParseErrorKind::MissingHeader { key: "when" }
        );
    }

    #[test]
    fn a_value_is_neither_padded_nor_full_of_control_characters() {
        assert_eq!(
            refuse(&[CHANGE, "author  Adam", WHEN], Some("m")),
            ParseErrorKind::PaddedValue
        );
        assert_eq!(
            refuse(&[CHANGE, "author Adam ", WHEN], Some("m")),
            ParseErrorKind::PaddedValue
        );
        assert_eq!(
            refuse(&[CHANGE, "author Ad\u{7}am", WHEN], Some("m")),
            ParseErrorKind::ControlCharacter
        );
        // One of the controls that is two bytes long, and the character that
        // shares its first byte without being one.
        assert_eq!(
            refuse(&[CHANGE, "author Ad\u{85}am", WHEN], Some("m")),
            ParseErrorKind::ControlCharacter
        );
        accept(&[CHANGE, "author Ad\u{a0}am", WHEN], Some("m"));
    }

    /// The reading by bytes says of every character what `char` says of it,
    /// alone and after each character that could be mistaken for its start.
    #[test]
    fn a_control_character_is_found_by_its_bytes() {
        let mut value = String::new();
        for character in (0..=0x10_ffff_u32).filter_map(char::from_u32) {
            for before in [
                "",
                "a",
                "\u{c2}",
                "\u{a0}",
                "\u{2c2}",
                "seven a",
                "eight ab",
                "a long plain value ",
            ] {
                value.clear();
                value.push_str(before);
                value.push(character);
                assert_eq!(
                    holds_control(&value),
                    character.is_control(),
                    "U+{:04X} after {before:?}",
                    u32::from(character)
                );
            }
        }
    }

    /// The search by words finds what the search by bytes finds, wherever the
    /// line feed falls in a word and whatever stands around it.
    #[test]
    fn a_line_feed_is_found_a_word_at_a_time() {
        let fill = [0u8, 0x09, 0x0b, 0x8a, 0x0a ^ 0x80, 0xff, b'a'];
        for length in 0..40 {
            for at in 0..=length {
                for byte in fill {
                    let mut bytes = vec![byte; length];
                    assert_eq!(line_feed(&bytes), None, "{length} of {byte:#x}");
                    if at < length {
                        bytes[at] = b'\n';
                        assert_eq!(line_feed(&bytes), Some(at));
                        // A second one later changes nothing.
                        if let Some(last) = bytes.last_mut() {
                            *last = b'\n';
                        }
                        assert_eq!(line_feed(&bytes), Some(at));
                    }
                }
            }
        }
    }

    /// The lines that name content are read alone as the whole reading reads
    /// them, and a message that looks like one is not a line.
    #[test]
    fn the_content_a_document_names_is_read_from_the_lines_naming_it() {
        let one_file = "kkkkkkkkkkkkkkkkkkkkkkkk";
        let other = "llllllllllllllllllllllll";
        let one = "1".repeat(64);
        let two = "2".repeat(64);
        let add = format!("add {one_file} a.txt");
        let add_other = format!("add {other} b.txt");
        let edit = format!("edit {one_file} {one}");
        let text = format!("text {other} {two}");
        let message = format!("edit {one_file} {two}\n");
        let bytes = file(
            &[CHANGE, AUTHOR, WHEN, &add_other, &edit, &text],
            Some(&message),
        );
        let whole = RevisionDocument::parse(&bytes).expect("a document the parser accepts");
        let named: Vec<(FileId, RevisionId)> = whole
            .edited
            .iter()
            .chain(&whole.text)
            .map(|(file, digest)| (*file, *digest))
            .collect();
        assert_eq!(content_named(&bytes), Some(named));

        // A document with no message ends with its headers.
        let bare = file(&[CHANGE, AUTHOR, WHEN, &add], None);
        assert_eq!(content_named(&bare), Some(Vec::new()));

        // A line of another shape is the whole reading's to refuse.
        for broken in [
            format!("edit {one_file} {}", &one[1..]),
            format!("edit {one_file}  {}", &one[1..]),
            format!("edit {one_file} {}", "g".repeat(64)),
            format!("edit {} {one}", "a".repeat(24)),
        ] {
            let bytes = file(&[CHANGE, AUTHOR, WHEN, &broken], Some("m\n"));
            assert_eq!(content_named(&bytes), None, "{broken}");
            assert!(RevisionDocument::parse(&bytes).is_err(), "{broken}");
        }
    }

    /// The same for a key, against the rule spelled the long way.
    #[test]
    fn a_key_is_shaped_as_its_rule_says() {
        let rule = |key: &str| {
            !key.is_empty()
                && key
                    .bytes()
                    .all(|byte| byte.is_ascii_lowercase() || byte == b'-' || byte == b'.')
                && !key.split('.').any(str::is_empty)
        };
        let letters = ['a', '-', '.', 'A', ' '];
        let mut keys = vec![String::new()];
        for _ in 0..5 {
            for key in keys.clone() {
                for letter in letters {
                    keys.push(format!("{key}{letter}"));
                }
            }
            keys.sort();
            keys.dedup();
        }
        for key in &keys {
            assert_eq!(shaped_key(key), rule(key), "{key:?}");
        }
    }

    #[test]
    fn a_key_is_lowercase_letters_hyphens_and_dots() {
        assert!(matches!(
            refuse(&[CHANGE, "author-2 Adam", WHEN], Some("m")),
            ParseErrorKind::MalformedKey { .. }
        ));
        assert!(matches!(
            refuse(&[CHANGE, "Author Adam", WHEN], Some("m")),
            ParseErrorKind::MalformedKey { .. }
        ));
        // A dot names a tool, so it has a tool on one side and what the tool
        // named on the other. None of these name one.
        for key in [".a one", "a. one", "a..b one", ". one"] {
            assert!(
                matches!(
                    refuse(&[CHANGE, AUTHOR, WHEN, key], Some("m")),
                    ParseErrorKind::MalformedKey { .. }
                ),
                "`{key}` is not a key"
            );
        }
        // The preamble is not a header: it carries no value, and it is not a
        // key the grammar defines.
        assert_eq!(rank(PREAMBLE), None);
    }

    #[test]
    fn one_fact_may_not_be_stated_twice() {
        assert_eq!(
            refuse(&[CHANGE, AUTHOR, WHEN, WHEN], Some("m")),
            ParseErrorKind::RepeatedHeader {
                key: "when".to_owned()
            }
        );
        let parent = format!("parent {A}");
        assert_eq!(
            refuse(&[CHANGE, &parent, &parent, AUTHOR, WHEN], Some("m")),
            ParseErrorKind::DuplicateFact {
                key: "parent".to_owned()
            }
        );
    }

    #[test]
    fn advisory_headers_come_last_and_sort_by_key() {
        let headers = [CHANGE, AUTHOR, WHEN, "diaryx.a one", "sign.b two"];
        let document = accept(&headers, Some("m"));
        assert_eq!(document.extensions.len(), 2);
        assert_eq!(document.write(), file(&headers, Some("m")));

        assert_eq!(
            refuse(
                &[CHANGE, AUTHOR, WHEN, "sign.b two", "diaryx.a one"],
                Some("m")
            ),
            ParseErrorKind::RepeatedKeyOutOfOrder {
                key: "diaryx.a".to_owned()
            }
        );
        assert!(matches!(
            refuse(&[CHANGE, "diaryx.a one", AUTHOR, WHEN], Some("m")),
            ParseErrorKind::KeysOutOfOrder { .. }
        ));
        // A key with no dot in it is this format's to define, so one it does
        // not define is refused rather than carried.
        assert!(matches!(
            refuse(&[CHANGE, AUTHOR, WHEN, "review-url one"], Some("m")),
            ParseErrorKind::UnknownHeader { .. }
        ));
    }

    #[test]
    fn rewrite_metadata_appears_only_on_a_rewrite() {
        let supersedes = format!("supersedes {A}");
        let revised = "revised 2025-08-20T08:14:33+02:00";

        // Present together, this is an ordinary amendment.
        accept(&[CHANGE, &supersedes, AUTHOR, WHEN, revised], Some("m"));

        assert_eq!(
            refuse(&[CHANGE, AUTHOR, WHEN, revised], Some("m")),
            ParseErrorKind::RevisionMetadataWithoutSupersedes { key: "revised" }
        );
        assert_eq!(
            refuse(&[CHANGE, &supersedes, AUTHOR, WHEN], Some("m")),
            ParseErrorKind::MissingHeader { key: "revised" }
        );
        // A reviewer who is the author is a fact spelled twice.
        assert_eq!(
            refuse(
                &[
                    CHANGE,
                    &supersedes,
                    AUTHOR,
                    WHEN,
                    "revised-by Adam Harris <adam@example.com>",
                    revised
                ],
                Some("m")
            ),
            ParseErrorKind::RedundantRevisedBy
        );
    }

    #[test]
    fn a_timestamp_has_exactly_one_spelling() {
        let bad = [
            "when 2025-08-19T00:47:11.5-06:00", // fractional seconds
            "when 2025-08-19T00:47:11Z",        // `Z` is not a spelling
            "when 2025-08-19T00:47:11-00:00",   // RFC 3339: offset unknown
            "when 2025-13-19T00:47:11-06:00",   // no such month
            "when 2025-02-30T00:47:11-06:00",   // no such day
            "when 2025-08-19T24:47:11-06:00",   // no such hour
            "when 2025-08-19 00:47:11-06:00",   // no `T`
        ];
        for header in bad {
            assert!(
                matches!(
                    refuse(&[CHANGE, AUTHOR, header], Some("m")),
                    ParseErrorKind::MalformedTimestamp { .. }
                ),
                "{header} should be refused"
            );
        }
        // A leap day is a real day.
        accept(
            &[CHANGE, AUTHOR, "when 2024-02-29T00:47:11+00:00"],
            Some("m"),
        );
    }

    #[test]
    fn digests_and_change_ids_keep_disjoint_alphabets() {
        assert!(matches!(
            refuse(
                &[CHANGE, "parent qpvuntsmwlrkzxonmvtplsyq", AUTHOR, WHEN],
                Some("m")
            ),
            ParseErrorKind::MalformedDigest { .. }
        ));
        assert!(matches!(
            refuse(
                &["change 1a4f9c2e0b7d6533a8c1f40e", AUTHOR, WHEN],
                Some("m")
            ),
            ParseErrorKind::MalformedChangeId { .. }
        ));
    }

    #[test]
    fn the_file_itself_must_be_well_formed() {
        assert_eq!(
            RevisionDocument::parse(b"").expect_err("empty").kind,
            ParseErrorKind::Empty
        );
        assert_eq!(
            RevisionDocument::parse("\u{feff}historica\n".as_bytes())
                .expect_err("bom")
                .kind,
            ParseErrorKind::ByteOrderMark
        );
        assert_eq!(
            RevisionDocument::parse(b"historica")
                .expect_err("no newline")
                .kind,
            ParseErrorKind::UnterminatedLine
        );
        // A header line that runs to the end of the file without a newline.
        let truncated = format!("{PREAMBLE}\n{CHANGE}\n{AUTHOR}\n{WHEN}");
        assert_eq!(
            RevisionDocument::parse(truncated.as_bytes())
                .expect_err("truncated")
                .kind,
            ParseErrorKind::UnterminatedLine
        );
        assert!(matches!(
            RevisionDocument::parse(&[0xffu8, 0xfe])
                .expect_err("not utf-8")
                .kind,
            ParseErrorKind::NotUtf8
        ));
    }

    #[test]
    fn parents_are_written_in_digest_order_whatever_order_they_arrive_in() {
        // Two replicas that rebase onto the same parents must write one file,
        // which is what makes the result merge by union rather than diverge.
        let one = accept(
            &[
                CHANGE,
                &format!("parent {A}"),
                &format!("parent {B}"),
                AUTHOR,
                WHEN,
            ],
            Some("m"),
        );
        let mut other = one.clone();
        other.parents = one.parents.iter().rev().copied().collect();
        assert_eq!(one.write(), other.write());
        assert_eq!(one.id(), other.id());
    }

    const FILE: &str = "lqxstvnmpkwyzrolvtsqnkxm";
    const OTHER_FILE: &str = "ptkwnrvzlmyxqsotnkwlpvzr";

    #[test]
    fn a_revision_says_what_it_did_to_the_file_set() {
        let headers = [
            CHANGE,
            AUTHOR,
            WHEN,
            &format!("add {FILE} notes/2025-08-19.md"),
            &format!("move {OTHER_FILE} notes/archive/2025-08-01.md"),
            &format!("drop {}", "wnkyzrtlmqvsxopwnztkylrv"),
            &format!("edit {OTHER_FILE} {A}"),
            &format!("text {FILE} {B}"),
        ]
        .map(String::from);
        let lines: Vec<&str> = headers.iter().map(String::as_str).collect();

        let document = accept(&lines, Some("m"));
        assert_eq!(
            document.added.values().next().map(String::as_str),
            Some("notes/2025-08-19.md")
        );
        assert_eq!(document.moved.len(), 1);
        assert_eq!(document.dropped.len(), 1);
        assert_eq!(document.edited.len(), 1);
        assert_eq!(document.text.len(), 1);
        assert_eq!(document.write(), file(&lines, Some("m")));
    }

    #[test]
    fn tree_headers_sort_the_way_a_file_identifier_reads() {
        // The alphabet runs backwards against the bytes it encodes, so a map
        // ordered by bytes would write these two lines in the order the parser
        // refuses. This is that trap, held open.
        let first = "k".repeat(CHANGE_ID_CHARS);
        let last = "z".repeat(CHANGE_ID_CHARS);
        let document = accept(
            &[
                CHANGE,
                AUTHOR,
                WHEN,
                &format!("add {first} a.md"),
                &format!("add {last} b.md"),
            ],
            Some("m"),
        );
        let written = String::from_utf8(document.write()).expect("UTF-8");
        assert!(
            written.find(&first) < written.find(&last),
            "written in the order the parser reads: {written}"
        );
        RevisionDocument::parse(&document.write()).expect("what it writes, it reads");
    }

    #[test]
    fn one_revision_says_one_thing_about_one_files_existence() {
        let add = format!("add {FILE} a.md");
        let moved = format!("move {FILE} b.md");
        let dropped = format!("drop {FILE}");
        let edited = format!("edit {FILE} {A}");

        let text = format!("text {FILE} {A}");
        let bytes = format!("bytes {FILE} {A} 7");

        // Creating a file with content, and moving one while editing it, are
        // the ordinary combinations. Decision 0017: a creation states its
        // content rather than inserting every line of it.
        accept(&[CHANGE, AUTHOR, WHEN, &add, &text], Some("m"));
        accept(&[CHANGE, AUTHOR, WHEN, &add, &bytes], Some("m"));
        accept(&[CHANGE, AUTHOR, WHEN, &moved, &edited], Some("m"));
        accept(&[CHANGE, AUTHOR, WHEN, &moved, &bytes], Some("m"));

        // A file added here did not exist at the parent to be edited, which is
        // what version 0 spelled a creation as and version 1 refuses.
        assert_eq!(
            refuse(&[CHANGE, AUTHOR, WHEN, &add, &edited], Some("m")),
            ParseErrorKind::ContradictoryFileFacts {
                first: "add",
                second: "edit",
                file: FILE.to_owned(),
            }
        );
        assert_eq!(
            refuse(&[CHANGE, AUTHOR, WHEN, &add, &text, &bytes], Some("m")),
            ParseErrorKind::ContradictoryFileFacts {
                first: "text",
                second: "bytes",
                file: FILE.to_owned(),
            }
        );
        assert_eq!(
            refuse(&[CHANGE, AUTHOR, WHEN, &edited, &bytes], Some("m")),
            ParseErrorKind::ContradictoryFileFacts {
                first: "edit",
                second: "bytes",
                file: FILE.to_owned(),
            }
        );
        assert_eq!(
            refuse(&[CHANGE, AUTHOR, WHEN, &dropped, &bytes], Some("m")),
            ParseErrorKind::ContradictoryFileFacts {
                first: "drop",
                second: "bytes",
                file: FILE.to_owned(),
            }
        );
        // `text` states the lines a file arrives with, so it says nothing
        // about a file this revision does not add.
        assert_eq!(
            refuse(&[CHANGE, AUTHOR, WHEN, &moved, &text], Some("m")),
            ParseErrorKind::TextWithoutAdd {
                file: FILE.to_owned(),
            }
        );

        assert_eq!(
            refuse(&[CHANGE, AUTHOR, WHEN, &add, &moved], Some("m")),
            ParseErrorKind::ContradictoryFileFacts {
                first: "add",
                second: "move",
                file: FILE.to_owned(),
            }
        );
        assert_eq!(
            refuse(&[CHANGE, AUTHOR, WHEN, &add, &dropped], Some("m")),
            ParseErrorKind::ContradictoryFileFacts {
                first: "add",
                second: "drop",
                file: FILE.to_owned(),
            }
        );
        assert_eq!(
            refuse(&[CHANGE, AUTHOR, WHEN, &dropped, &edited], Some("m")),
            ParseErrorKind::ContradictoryFileFacts {
                first: "drop",
                second: "edit",
                file: FILE.to_owned(),
            }
        );
        // The same header twice for one file states one fact twice.
        assert_eq!(
            refuse(
                &[CHANGE, AUTHOR, WHEN, &add, &format!("add {FILE} zz.md")],
                Some("m")
            ),
            ParseErrorKind::FileStatedTwice {
                key: "add",
                file: FILE.to_owned(),
            }
        );
    }

    #[test]
    fn a_pre_1_0_document_is_refused_at_the_preamble_by_name() {
        // The pre-1.0 formats numbered their preambles `historica-v0` through
        // `historica-v5`, one number per grammar change. This reader refuses
        // them at the first line rather than guessing at what it would be
        // leaving out; a 0.x release still reads them.
        let older = format!(
            "historica-v0\nchange {}\nauthor {}\nwhen {}\nadd {FILE} a.md\nedit {FILE} {A}\n\nm",
            &CHANGE[7..],
            &AUTHOR[7..],
            &WHEN[5..],
        );
        assert_eq!(
            RevisionDocument::parse(older.as_bytes())
                .expect_err("a pre-1.0 format")
                .kind,
            ParseErrorKind::UnknownVersion {
                found: "v0".to_owned()
            }
        );
        // A format newer than this reader is refused on the same terms.
        let newer = format!("historica-2\nchange {}\n\nm", &CHANGE[7..]);
        assert_eq!(
            RevisionDocument::parse(newer.as_bytes())
                .expect_err("a later format")
                .kind,
            ParseErrorKind::UnknownVersion {
                found: "2".to_owned()
            }
        );
        // And the spelling 0017 retired — a creation as `add` with `edit` —
        // is a contradiction here, whatever it once was.
        let retired = format!(
            "{PREAMBLE}\nchange {}\nauthor {}\nwhen {}\nadd {FILE} a.md\nedit {FILE} {A}\n\nm",
            &CHANGE[7..],
            &AUTHOR[7..],
            &WHEN[5..],
        );
        assert_eq!(
            RevisionDocument::parse(retired.as_bytes())
                .expect_err("add with edit contradicts itself")
                .kind,
            ParseErrorKind::ContradictoryFileFacts {
                first: "add",
                second: "edit",
                file: FILE.to_owned(),
            }
        );
    }

    #[test]
    fn a_path_is_relative_utf_8_with_no_escape() {
        let good = [
            "a.md",
            "notes/2025-08-19.md",
            "notes/deeply/nested/entry.md",
            "a file with spaces.md",
            "\\backslash-is-an-ordinary-character.md",
            "curly “quotes” and 🌛.md",
        ];
        for path in good {
            accept(
                &[CHANGE, AUTHOR, WHEN, &format!("add {FILE} {path}")],
                Some("m"),
            );
        }

        let bad = [
            "/absolute.md",
            "trailing/",
            "double//slash.md",
            "./relative.md",
            "../escape.md",
            "notes/../escape.md",
            " leading-space.md",
            // Decision 0033: `café` with a combining acute, which is the same
            // name and not the spelling a store records it under.
            "cafe\u{301}.md",
        ];
        for path in bad {
            assert!(
                matches!(
                    refuse(
                        &[CHANGE, AUTHOR, WHEN, &format!("add {FILE} {path}")],
                        Some("m")
                    ),
                    ParseErrorKind::MalformedPath { .. }
                ),
                "`{path}` should be refused"
            );
        }
    }

    /// Decision 0033: one spelling per path, so that two replicas whose
    /// filesystems disagree about how to write a name record one file.
    #[test]
    fn a_path_is_spelled_in_normal_form_c() {
        // The two spellings of `café`: precomposed, and `e` with a combining
        // acute accent. They are the same name and different bytes.
        let composed = "caf\u{e9}.md";
        let decomposed = "cafe\u{301}.md";
        assert_ne!(composed, decomposed);
        assert_eq!(nfc(decomposed), composed);
        assert!(check_path(composed).is_ok());
        assert!(check_path(decomposed).is_err());

        // An ASCII path is already normalised, and normalising it copies
        // nothing — which is very nearly every path there is.
        assert!(matches!(nfc("notes/2026-08-19.md"), Cow::Borrowed(_)));
        assert!(matches!(nfc(composed), Cow::Borrowed(_)));
        assert!(matches!(nfc(decomposed), Cow::Owned(_)));

        // Normalising is idempotent, which is what lets it happen at every
        // boundary without anyone tracking whether it already has.
        for path in ["a.md", composed, decomposed, "🌛/\u{1e9b}\u{323}.md"] {
            let once = nfc(path).into_owned();
            assert_eq!(nfc(&once), once, "{path:?}");
            assert!(check_path(&once).is_ok(), "{path:?}");
        }
    }

    #[test]
    fn a_tree_header_names_a_file_and_one_other_thing() {
        assert_eq!(
            refuse(&[CHANGE, AUTHOR, WHEN, &format!("add {FILE}")], Some("m")),
            ParseErrorKind::MalformedFileEntry { key: "add" }
        );
        assert_eq!(
            refuse(&[CHANGE, AUTHOR, WHEN, &format!("edit {FILE}")], Some("m")),
            ParseErrorKind::MalformedFileEntry { key: "edit" }
        );
        assert!(matches!(
            refuse(&[CHANGE, AUTHOR, WHEN, &format!("drop {A}")], Some("m")),
            ParseErrorKind::MalformedFileId { .. }
        ));
        // A digest where a file ID belongs, and the other way round.
        assert!(matches!(
            refuse(
                &[CHANGE, AUTHOR, WHEN, &format!("edit {FILE} {OTHER_FILE}")],
                Some("m")
            ),
            ParseErrorKind::MalformedDigest { .. }
        ));
    }

    #[test]
    fn the_digest_is_the_digest_of_the_file() {
        // Known-answer check against `shasum -a 256` output for the empty input.
        assert_eq!(
            digest(b"").to_string(),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        let document = accept(&[CHANGE, AUTHOR, WHEN], Some("m"));
        assert_eq!(document.id(), digest(&document.write()));
    }
}
