//! The store: a directory of revision documents.
//!
//! Specified by `docs/decisions/0003-store.md` and completed by
//! `docs/decisions/0006-store-questions.md`. Decision 0025 makes the directory
//! one the caller supplies — a [`Store`] holds a [`crate::fs::Filesystem`] and
//! reads through it, and `std::fs` is what [`crate::fs::Disk`] is. One rule
//! governs everything here:
//!
//! > Identity comes from content. Filenames are presentation.
//!
//! Loading reads files and never their names, so renaming a revision breaks
//! nothing and an arranged store is as valid as a digest-named one. The
//! writer still names files by digest, because that default is self-verifying
//! and cannot conflict under any file sync — but nothing depends on it.
//!
//! ```text
//! history/
//! ├── historica.txt   # the version, and a note saying what this folder is
//! ├── revisions/      # one revision document per file, under any name, at
//! │                   #   any depth — written under `YYYY-MM/` (decision 0041)
//! ├── operations/     # what each revision did, per file — decisions 0007, 0017
//! ├── names/          # bookmarks, `<name>.txt` at any depth (0071) — the only
//! │                   #   mutable files: one line and an optional `private` (0062)
//! └── skipped/       # what recording does not take, one rule to a file:
//!                     #   four keys on two axes (0045, 0051)
//! ```
//!
//! A directory here that is not one of those belongs to whichever tool wrote
//! it (decision 0046). A reservation declares how the directory travels
//! (decision 0053), and `export` and `receive` act on that class rather than
//! on which tool wrote it. [`RESERVED_DIRS`] is the registry — `claims/`
//! travels and unions, `trust/` never crosses a boundary — and anything
//! unreserved travels nowhere, because leaving something behind is the
//! recoverable way to be wrong about it.
//!
//! `operations/` holds two kinds of file, on the rule `revisions/` already
//! keeps: only a name ending `.ops.txt` is an operation document, and every
//! other file is a payload — decision 0017's content that arrives whole,
//! carrying no format of its own and identified by the digest of its bytes.
//!
//! Nothing in `operations/` is read when a store is opened. A history with
//! photographs in it must not cost a full hash to run `log`, and the reason
//! does not stop at the payloads: those documents are what a revision *did*,
//! and `log`, `files` and `names` ask only what a revision *is*. So the
//! directory is read on first need — indexed by digest for the payloads,
//! parsed for the documents — and `check` is where all of it is read
//! deliberately, which is why an unreadable file there is that command's
//! finding and not a failure to open.

use std::cell::{Cell, OnceCell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fmt;
use std::io;
use std::path::{Component, Path, PathBuf};
use std::rc::Rc;

use crate::cache::{Cache, NoCache};
use crate::core::{ChangeId, FileId, History, Revision, RevisionId};
use crate::format::{
    self, ForgottenPayload, Item, OperationDocument, ParseError, ResolutionDocument,
    RevisionDocument, digest,
};
// `fs` here is `crate::fs`, never `std::fs` — this module reaches the folder
// only through the trait, and the qualified form is what keeps that visible.
use crate::diff;
use crate::fs::{self, Disk, Entry, Filesystem, read_to_string};
use crate::merge::{self, Merged};
use crate::naming;
use crate::replay::{self, ReplayError, State};
use crate::tree::{self, Kind, MergedTree, Stater, Tree, TreeError};
use crate::working::{MalformedSkip, Rule, SKIPPED_DIR, Skipped};

mod arrange;
mod catalogue;
mod check;
mod elsewhere;
mod evict;
mod export;
mod fetch;
mod forget;
mod moving;
mod offer;
mod prune;
mod receive;
mod revisions;
#[cfg(test)]
mod stating_tests;

pub use arrange::{ArrangeError, Arranged, Arrangement, Filed, Occupied, Placement, Rename, Tally};
use catalogue::Catalogue;
pub use check::{Finding, Report, Severity};
pub use elsewhere::TextElsewhere;
pub use evict::{EvictError, Eviction};
pub use export::{ExportError, ExportPlan, Exported, Writes};
pub use fetch::{Declined, FetchError, FetchPlan, Fetched, Fetching, Source, Unreachable};
pub use forget::{Extent, ForgetError, Forgetting, Forgotten};
pub use moving::{Keeping, KeptName, MovedName};
pub use offer::{
    Manifest, OFFER_HEADER, Offer, OfferError, OfferKind, Offered, PAGE_HEADER, PAGED_HEADER, Page,
    PageRef, Published, Tip,
};
pub use prune::Pruned;
pub use receive::{MutableConflict, ReceiveError, ReceivePlan, Received};

/// The directory a store lives in, relative to the repository root.
pub const STORE_DIR: &str = "history";
/// The file that marks a directory as a store, and states its format.
pub const HEADER_FILE: &str = "historica.txt";
/// Revision documents. Only `*.rev.txt` files here are read as revisions.
pub const REVISIONS_DIR: &str = "revisions";
/// Operation documents, per decision 0007.
pub const OPERATIONS_DIR: &str = "operations";
/// Bookmarks: the only mutable files in a store.
pub const NAMES_DIR: &str = "names";
/// Where a store written before decision 0078 has its caches.
///
/// A store holds no cache: a host names a directory of its own, on
/// [`Store::open_caching_on`], and a store opened without one caches nothing.
/// The name stays reserved, as [`Travel::Derived`], because stores written
/// before 0078 have one, and opening such a store deletes it.
pub const CACHE_DIR: &str = "cache";

/// How a directory at the store root crosses a store boundary.
///
/// Decision 0053. Decision 0046 reserves two directory names for a tool
/// outside historica and tolerates the rest, which is enough for as long as
/// nothing moves: `check` walks the directories it names and says nothing
/// about the others. When a store crosses a boundary — an assembled copy at
/// one end, a `receive` at the other — transport has to decide what becomes
/// of a directory whose grammar historica has refused to learn, and the
/// answer cannot be per tool without historica learning them all.
///
/// So a reservation declares a class, and `export` and `receive` act on the
/// class. They never learn a tool's name, its grammar, or how it names files.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum Travel {
    /// Immutable files, named for their contents, that cross a boundary freely.
    ///
    /// `export` carries the directory into the copy, less the files naming a
    /// revision it leaves out (decision 0103), and `receive` unions it,
    /// add-only. That is decision 0003's concurrency story applied to files
    /// nothing here reads: two stores holding one name hold one file, so
    /// there is no merge rule to get wrong and none to write down.
    ///
    /// Add-only in both directions and at every run, which is decision 0054:
    /// an `export` onto a copy it already made carries what the copy lacks
    /// and withdraws nothing, however much else that run withdraws. A rule
    /// keyed on absence would be a merge rule after all — it would read a name
    /// present here and missing there as *deleted* — and this is the one class
    /// whose promise is that no such reading is needed.
    TravelsAndUnions,
    /// Never crosses a store boundary, in either direction, by any operation.
    ///
    /// Decision 0046's argument for `trust/`: a claim is a fact and trust is
    /// an opinion, and the judgment file is the one thing in a store another
    /// store must never write.
    LocalOnly,
    /// Nobody's, never travels, and deletable without loss.
    ///
    /// What parts this from [`LocalOnly`](Travel::LocalOnly) is not where it
    /// goes, since neither goes anywhere, but what its absence costs: time,
    /// and never information.
    Derived,
}

/// Every directory at the store root reserved for a tool that is not
/// historica, and how each one travels.
///
/// Decision 0053, and the whole of the registry: two names, both decision
/// 0046's. It is short because each entry is an argument somebody wrote down,
/// and it grows the way everything else here does — when a tool exists that
/// wants one, with a decision behind it.
///
/// Historica's own [`CACHE_DIR`], where a store written before decision 0078
/// has its caches, is the [`Derived`](Travel::Derived) example and is not
/// listed, because this table is what transport consults about directories it
/// does not otherwise know.
pub const RESERVED_DIRS: [(&str, Travel); 2] = [
    ("claims", Travel::TravelsAndUnions),
    ("trust", Travel::LocalOnly),
];

/// How a directory at the store root travels, asked of a name this store does
/// not read.
///
/// [`Travel::LocalOnly`] for anything unreserved, which is the default rather
/// than a refusal: an unclassified directory is somebody's, this store does
/// not know whose, and the two ways to be wrong are not symmetrical. Leaving
/// it behind costs a copy something that can be given again; carrying it
/// discloses a file nobody said could travel.
///
/// The directories historica reads — [`REVISIONS_DIR`], [`OPERATIONS_DIR`],
/// [`NAMES_DIR`] and `skipped/` — are outside this question. What becomes of
/// each of those is its own account, argued in decisions 0042, 0045, 0051 and
/// 0062, and reached by reading a grammar this store owns.
pub fn travel(directory: &str) -> Travel {
    match RESERVED_DIRS
        .iter()
        .find(|(name, _)| *name == directory)
        .map(|(_, travel)| *travel)
    {
        Some(travel) => travel,
        None if directory == CACHE_DIR => Travel::Derived,
        None => Travel::LocalOnly,
    }
}
/// The suffix a writer puts on a revision document.
///
/// Decision 0020: the claim that says which kind of document this is comes
/// first, and the claim that says it is text comes last, where an operating
/// system reads it.
pub const REVISION_SUFFIX: &str = ".rev.txt";
/// The suffix a writer puts on an operation document.
pub const OPERATION_SUFFIX: &str = ".ops.txt";
/// The suffix a bookmark file carries, per decision 0021.
///
/// A bookmark's name is its path below `names/`, minus this: `names/main.txt`
/// is the bookmark `main`, and decision 0071 makes `names/feature/x.txt` the
/// bookmark `feature/x`.
pub const NAME_SUFFIX: &str = ".txt";
/// Every suffix that is a file's claim to be a revision document.
///
/// One entry (decision 0021): a payload has only this to avoid, so a
/// repository file called `notes.ops` keeps its own name.
pub const REVISION_SUFFIXES: [&str; 1] = [REVISION_SUFFIX];
/// Every suffix that is a file's claim to be an operation document.
pub const OPERATION_SUFFIXES: [&str; 1] = [OPERATION_SUFFIX];

/// The file `init` writes the readable format into.
///
/// Not hashed and referenced by nothing, exactly as [`HEADER_FILE`] is not.
/// A store whose claim is that it needs no tool should carry the description
/// of itself that makes the claim true, rather than leaving a person to find
/// it in a repository they may not have.
pub const FORMAT_FILE: &str = "format.txt";

/// What `init` writes into [`FORMAT_FILE`]: every grammar in this store, and
/// how to materialise a file from them by hand.
pub const FORMAT_NOTE: &str = include_str!("format.txt");

/// What `init` writes into [`HEADER_FILE`], below the format line and the
/// blank line under it.
///
/// Decision 0021: a person who opens `history/` should not have to be told
/// what they are looking at by somebody who already knows. Nothing hashes this
/// file and no document references it, so a reader takes the header block —
/// which decision 0069 reserves and leaves empty — and leaves the note under
/// it to whoever is reading.
pub const HEADER_NOTE: &str = "\
This folder is a Historica store: the recorded history of the files beside it.

Everything in it is text you can read, and none of it needs Historica to read.
Identity comes from content — a document is named by the SHA-256 of its own
bytes, which `shasum -a 256` prints — so a filename here is only ever
presentation. Renaming anything in this folder breaks nothing, and filing it
into directories of your own breaks nothing either.

  revisions/      one file per revision: who recorded what, when, and why, and
                  which revisions came before it, filed under the year and
                  month it was recorded in.
  operations/     what each revision did, filed under the revision that did it,
                  at the path the file had, under that same year and month. A
                  `.ops.txt` file lists the lines that revision deleted and
                  inserted; every other file there is a file's own content,
                  stored whole.
  names/          bookmarks, one line each, and at most one more: a second
                  line saying `private` keeps the bookmark's own name out of
                  an `export`. A bookmark's name is its path below here
                  without `.txt`, so a name may have directories in it —
                  `names/feature/x.txt` is the bookmark `feature/x`. The only
                  files here that change.
  skipped/        what recording does not take, one rule to a file. A rule
                  is a key, a space, and a value: `skip <path>` and `skip
                  <path>/`, or `skip-name <name>` and `skip-name <name>/`,
                  where the name is one path component and `*` is any run of
                  characters in it. `private` and `private-name` say the same
                  things and are not written into an `export`.
  format.txt      every grammar above, spelled out: what each line of each
                  document means, and how to materialise a file from them
                  with an editor and `shasum`. Read that one if you have no
                  Historica and want your files back.

The first line of this file states the format. A reader that does not know
that format refuses the store rather than guessing at what it would be
leaving out.

Under that line is a blank one, and under that this note, which is for you and
which nothing reads. The gap between them is reserved: it is where a later
Historica will state what a store uses that this one had no name for, so that
an older reader is told it is old rather than left to read the store wrong. It
is empty in every store this release writes, and a reader meeting anything
there refuses the store and says so. Keep the blank line if you write a note
of your own here.

Whether this copy is whole is a different question from whether it contradicts
itself, and `historica check --complete` asks both. Plain `check` fails only on
a store that disagrees with itself; `--complete` also fails where a revision
names bytes this copy does not hold, which is what a backup about to be trusted
— or a sync that should have finished — is asking.

`historica help` lists what the tool can do with all of this.
";

/// Names the store does not own, matched on a file's last component.
///
/// Decision 0022: payloads have the names their files have (0018), and a name
/// is a thing other writers use. A file browser writes `.DS_Store` into every
/// folder it displays and does not ask, which would overwrite a payload of
/// that name. Inside the store such a file is somebody else's; on the way in,
/// a payload is never filed under one.
///
/// A blocklist, and it will need adding to. The failure modes are not
/// symmetrical: a name missing from it costs a payload, and a name on it that
/// need not be costs a digest suffix on one filename — and, since `check`
/// skips these names wherever it walks, one foreign file it will never
/// mention. Still asymmetrical, so the list may lean long.
///
/// Decision 0044 gives the criterion an addition has to meet, so that the
/// list grows by argument rather than by anecdote: **a name a program writes
/// into every directory it touches, unprompted.** That is what `.DS_Store`
/// and `._` have in common, and what a sync tool's once-per-root marker does
/// not. `@eaDir` is a Synology NAS doing Finder's trick under another name.
///
/// The list is not gated by the platform it runs on. `naming` consults it to
/// decide what a payload is *filed* as, so a gate would make one store put
/// one payload at two paths depending on the machine that recorded it; and
/// stores travel, so the folders a copy passes through are not ones the
/// recorder knows. `Thumbs.db` on macOS is the same rule.
pub const PLATFORM_NAMES: [&str; 6] = [
    ".DS_Store",
    "Thumbs.db",
    "desktop.ini",
    ".localized",
    ".directory",
    "@eaDir",
];
/// The prefix macOS puts on the file it writes beside every other file when a
/// folder is copied to a drive that cannot hold a resource fork.
pub const PLATFORM_PREFIX: &str = "._";

/// Whether a name is one the platform writes rather than one the store owns.
pub fn platform_name(name: &str) -> bool {
    PLATFORM_NAMES.contains(&name) || name.starts_with(PLATFORM_PREFIX)
}

/// Whether a path's last component is a name the store does not own.
fn platform_file(path: &Path) -> bool {
    path.file_name()
        .and_then(|name| name.to_str())
        .is_some_and(platform_name)
}

/// Whether a file's name claims it is one of this format's documents.
pub fn claims(path: &Path, suffixes: &[&str]) -> bool {
    let Some(name) = path.file_name().and_then(|name| name.to_str()) else {
        return false;
    };
    suffixes.iter().any(|suffix| name.ends_with(suffix))
}

/// What a bookmark points at.
///
/// Decision 0006: one line, never two. `change` follows amend and rebase
/// automatically and is the default; `revision` is the exact pin for the rare
/// reference that must not move. `file` (decision 0024) has no second key to
/// choose between — a file identifier is minted once and survives rename and
/// amendment alike, so there is nothing for a pin to mean.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Name {
    /// Follows the change through every rewrite.
    Change(ChangeId),
    /// Pinned to one revision, which cannot move.
    Revision(RevisionId),
    /// One file, whatever it is called now.
    File(FileId),
}

impl Name {
    /// Parse the one line that states a bookmark's target.
    ///
    /// The line, not the file: decision 0062 lets a bookmark file carry a
    /// second line, and [`Bookmark::parse`] is what reads one. Unlike a
    /// revision document, a bookmark is not named by a digest of its bytes, so
    /// a second spelling here cannot create a second identity — the strictness
    /// that protects a revision would only be pedantry.
    pub fn parse(line: &str) -> Result<Self, MalformedName> {
        if line.contains('\n') {
            return Err(MalformedName::TARGET);
        }
        let (key, value) = line.split_once(' ').ok_or(MalformedName::TARGET)?;
        match key {
            "change" => value
                .parse()
                .map(Name::Change)
                .map_err(|_| MalformedName::TARGET),
            "revision" => value
                .parse()
                .map(Name::Revision)
                .map_err(|_| MalformedName::TARGET),
            "file" => value
                .parse()
                .map(Name::File)
                .map_err(|_| MalformedName::TARGET),
            _ => Err(MalformedName::TARGET),
        }
    }

    /// What kind of thing this bookmark names, as a person would say it.
    pub fn kind(&self) -> &'static str {
        match self {
            Name::Change(_) => "change",
            Name::Revision(_) => "revision",
            Name::File(_) => "file",
        }
    }
}

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Name::Change(change) => write!(f, "change {change}"),
            Name::Revision(revision) => write!(f, "revision {revision}"),
            Name::File(file) => write!(f, "file {file}"),
        }
    }
}

/// What a bookmark is, and whether its own name travels.
///
/// Decision 0062 gives a bookmark the axis a rule has (0051): an export is a
/// replica and `receive` is its pull, so a name withheld from a copy comes
/// straight back the moment the copy meets its origin, and an exclusion that
/// binds only where it is useless is a gap rather than a protection. So a
/// shared bookmark travels. What stays behind is a private one:
/// `fix-acme-layoffs` states in its own filename the fact
/// `private clients/acme-layoffs/` exists to withhold.
///
/// The axis is a **field** rather than a fourth key, where a rule's is a key
/// (0051), and the difference is the container. A rule lives in an order-free
/// set (0045), where a flag on an element makes element identity ambiguous
/// and any answer union gives is a precedence rule. A bookmark lives in a map
/// with a name for a key and a disagreement rule (0006), so there is one
/// `main`, one file stating it, and nothing for a flag to be ambiguous about.
/// `receive` compares targets and joins axes: asked-to-withhold and
/// did-not-ask union to asked, which is the same union every other set here
/// performs and the direction this design never fails in.
///
/// And it is a **second line** rather than a sixth key, because the pointing
/// vocabulary is open: decision 0024 added `file` to 0006's two. 0051's own
/// test — a cross product is affordable only where the vocabulary on each
/// side is small and closed — is what refuses `private-change`,
/// `private-revision` and `private-file`. 0006 refuses a second line that
/// could *disagree* with the first, which would need a precedence rule every
/// reader has to know; a travel axis makes no claim about the target and
/// cannot disagree with it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Bookmark {
    /// What it points at.
    pub target: Name,
    /// Whether its own name stays out of an export.
    pub private: bool,
}

impl Bookmark {
    /// The whole of the second line a bookmark file may carry.
    pub const AXIS: &'static str = "private";

    /// A bookmark whose name an export carries.
    pub fn shared(target: Name) -> Self {
        Self {
            target,
            private: false,
        }
    }

    /// A bookmark whose name stays behind.
    pub fn private(target: Name) -> Self {
        Self {
            target,
            private: true,
        }
    }

    /// Whether `export` writes this bookmark into the copy.
    ///
    /// Whether it *does* also asks whether the copy holds what it points at,
    /// which is [`Store::export_plan`]'s question rather than this one's.
    pub fn travels(&self) -> bool {
        !self.private
    }

    /// The same bookmark, with the axis two replicas' readings union to.
    ///
    /// Decision 0062: the flag is an assertion that somebody asked for this
    /// name to be withheld, and the union of asked and did-not-ask is asked.
    pub fn joined(self, other: Self) -> Self {
        Self {
            target: self.target,
            private: self.private || other.private,
        }
    }

    /// Read a bookmark file: one line, and at most one more.
    pub fn parse(text: &str) -> Result<Self, MalformedName> {
        let text = text.strip_suffix('\n').unwrap_or(text);
        let mut lines = text.split('\n');
        let target = Name::parse(lines.next().unwrap_or_default())?;
        let private = match lines.next() {
            None => false,
            Some(Self::AXIS) => true,
            // The one thing a grammar can do about a reader being old rather
            // than a file being wrong: a first line that parses and a second
            // that does not is diagnosably the work of a newer historica,
            // where an unknown key on the only line is a typo.
            Some(_) => return Err(MalformedName::AXIS),
        };
        if lines.next().is_some() {
            return Err(MalformedName::AXIS);
        }
        Ok(Self { target, private })
    }

    /// The bytes of the file that states it.
    pub fn write(&self) -> String {
        match self.private {
            true => format!("{}\n{}\n", self.target, Self::AXIS),
            false => format!("{}\n", self.target),
        }
    }
}

impl fmt::Display for Bookmark {
    /// One line, for a person: the file's own two-line form would make a
    /// conflict message unreadable, and a conflict between a private bookmark
    /// and a shared one over a single target would otherwise print one text
    /// twice.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.target)?;
        match self.private {
            true => f.write_str(" (private)"),
            false => Ok(()),
        }
    }
}

/// What a set of revision documents holds, asked by a bookmark.
///
/// Decision 0062 gives `export` one rule and takes it from `check`: **an
/// export never manufactures a finding the origin did not have.** A bookmark
/// travels only where the copy holds what it points at, and *holds* is the
/// same question `check` asks before calling one dangling — so the two ask it
/// through one type, over their own documents.
pub(super) struct Pointed {
    changes: BTreeSet<ChangeId>,
    revisions: BTreeSet<RevisionId>,
    /// Decision 0024: what makes an identifier known is that some revision
    /// says anything at all about it. `added` alone would call a bookmark
    /// dangling in a store whose transport has delivered the rename and not
    /// yet the creation.
    files: BTreeSet<FileId>,
}

impl Pointed {
    /// What these revision documents, and no others, point at.
    pub(super) fn over<'a>(
        documents: impl IntoIterator<Item = (&'a RevisionId, &'a RevisionDocument)>,
    ) -> Self {
        let mut pointed = Self {
            changes: BTreeSet::new(),
            revisions: BTreeSet::new(),
            files: BTreeSet::new(),
        };
        for (id, document) in documents {
            pointed.revisions.insert(*id);
            pointed.changes.insert(document.change);
            pointed.files.extend(
                document
                    .added
                    .keys()
                    .chain(document.moved.keys())
                    .chain(document.dropped.iter())
                    .chain(document.edited.keys())
                    .chain(document.text.keys())
                    .chain(document.bytes.keys()),
            );
        }
        pointed
    }

    /// Whether a bookmark pointing here would find what it names.
    pub(super) fn holds(&self, target: Name) -> bool {
        match target {
            Name::Change(change) => self.changes.contains(&change),
            Name::Revision(revision) => self.revisions.contains(&revision),
            Name::File(file) => self.files.contains(&file),
        }
    }
}

/// A bookmark file was not one valid line, or one valid line and `private`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub struct MalformedName {
    because: &'static str,
}

impl MalformedName {
    /// The target line is not one of the three spellings.
    const TARGET: Self = Self {
        because: "a bookmark is one line: `change` and a change ID, `revision` \
                  and a digest, or `file` and a file identifier",
    };
    /// The target line read and what follows it did not.
    const AXIS: Self = Self {
        because: "a bookmark is one line, and at most one more, which is \
                  `private`; a file stating anything else below its target may \
                  have been written by a newer Historica than this one",
    };
}

impl fmt::Display for MalformedName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.because)
    }
}

impl std::error::Error for MalformedName {}

/// Whether a string can be a bookmark's name.
///
/// Decision 0071: a name may have structure in it — `feature/x` is a bookmark
/// and its file is `names/feature/x.txt` — so a name is a path-shaped string
/// and its grammar is 0018's, read here rather than restated. What is added is
/// what a *name* has that a tracked path does not: it is typed at a terminal,
/// looked up before anything is parsed, and arrives over transport from a
/// store this one did not write.
///
/// The refusals that matter to that last one are `..` and a leading `/`, both
/// 0018's already: a bookmark file's path *is* its name, so a name that
/// escaped `names/` would be a manifest choosing where in the store to write.
/// [`Store::set_bookmark`] is the one door, and every ingress goes through it.
///
/// 0024's rule is deliberately not here. A name spelled as a full identifier
/// is a name this format can hold and a writer declines to write: refusing it
/// here would make a reader drop a file somebody put in `names/` by hand,
/// which is a store quietly holding one fewer bookmark than its own directory
/// shows. [`Store::set_bookmark`] states that one, where the refusal reaches
/// the person doing it.
pub fn check_name(name: &str) -> Result<(), UnusableName> {
    let refuse = |because: &'static str| Err(UnusableName(because));
    if name.is_empty() {
        return refuse("it is empty, and a bookmark with no name is not a bookmark");
    }
    // Not gated by the platform this runs on, for [`PLATFORM_NAMES`]' reason:
    // a name that is one directory on one machine and two on another is a
    // bookmark that changes shape when a store is copied.
    if name.contains('\\') {
        return refuse(
            "it holds a backslash, which is a separator on some machines and a \
             character on others; a bookmark that changed shape when its store \
             was copied would be worse than one refused everywhere",
        );
    }
    crate::format::check_path(name).map_err(|because| UnusableName(because.because()))
}

/// Why a string cannot be a bookmark's name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct UnusableName(&'static str);

impl fmt::Display for UnusableName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)
    }
}

impl std::error::Error for UnusableName {}

/// What one revision's history says one file holds, under decision 0032's
/// recursive rule.
#[derive(Debug, Clone)]
enum Stated {
    /// The rule does not reach here: a merge whose parents disagree about the
    /// file and which states no resolution. The walk is what answers.
    Unstated,
    /// Nothing in this revision's past mentions the file at all — which is
    /// not the same as holding it empty, because a side that never saw a file
    /// disagrees with nobody about it.
    Absent,
    /// The file, stated.
    ///
    /// Shared, because most revisions say nothing about a given file and so
    /// hold what their parent holds: one state stands for the whole run of
    /// them rather than being copied into each.
    Known(Rc<State>),
}

/// The name the merge of several heads is walked under before anybody has
/// recorded it. A digest of nothing a store can hold: no document hashes to
/// all zeros.
const UNRECORDED: RevisionId = RevisionId::from_bytes([0; crate::core::REVISION_ID_LEN]);

/// Which revisions of a walk to merge.
#[derive(Clone, Copy)]
pub(crate) enum Within<'r> {
    /// Every revision the walk was given.
    Everything,
    /// The ones strictly in this revision's past: what its author saw.
    Before(&'r RevisionId),
    /// This revision and its past: the file as it left it.
    Through(&'r RevisionId),
}

/// The events the walk merges for one file, from the revisions `within` says.
///
/// A revision states what `held` says it did, or the resolution `agreed`
/// reads it as stating ([`agreed_resolutions`]), or nothing.
pub(crate) fn walked<'a>(
    parents: &BTreeMap<RevisionId, Vec<RevisionId>>,
    held: &'a BTreeMap<RevisionId, Held>,
    agreed: &'a BTreeMap<RevisionId, Held>,
    within: Within<'_>,
) -> Vec<merge::Event<'a>> {
    let past = |from: Vec<RevisionId>| {
        let mut seen = BTreeSet::new();
        let mut stack = from;
        while let Some(id) = stack.pop() {
            if seen.insert(id) {
                stack.extend(parents[&id].iter().copied());
            }
        }
        seen
    };
    let within: Option<BTreeSet<RevisionId>> = match within {
        Within::Everything => None,
        Within::Before(merge) => Some(past(parents[merge].clone())),
        Within::Through(revision) => Some(past(vec![*revision])),
    };
    parents
        .iter()
        .filter(|(revision, _)| {
            within
                .as_ref()
                .is_none_or(|within| within.contains(revision))
        })
        .map(
            |(revision, sides)| match held.get(revision).or_else(|| agreed.get(revision)) {
                Some(stated) => stated.event(*revision, sides.clone()),
                None => merge::Event::nothing(*revision, sides.clone()),
            },
        )
        .collect()
}

/// Which items of the walk's view a merge whose parents agree keeps, by
/// position, or `None` where they do not agree or keeping cannot reach what
/// they hold.
///
/// `sides` is the walk through each parent that states the file, in the
/// merge's own order of them. The parents agree where they hold as many
/// items, and each position holds one item under one name, or one text under
/// two that neither side has forgotten. A forgotten item has no text to
/// compare, so it agrees only with itself, by name: a merge that states
/// nothing need not be one whose parents agreed — an abandoned merge is a
/// merge that states nothing — and a forgetting must not make it read as one
/// on the replicas that hold it.
///
/// For each position the walk keeps one copy: the first side's where one
/// still stands in the view, and otherwise the next side's. A `keep` takes
/// the first item still standing under its name (0032), so a copy is chosen
/// the same way, and only where it lies after the one chosen before it:
/// keeping moves nothing, and the items kept have to read in the order the
/// parents hold them.
fn kept_copies(proposed: &Merged, sides: &[Merged]) -> Option<Vec<usize>> {
    let (first, rest) = sides.split_first()?;
    let held = first.state.items();
    if rest.iter().any(|side| side.state.len() != held.len()) {
        return None;
    }
    let mut standing: BTreeMap<(RevisionId, usize), VecDeque<usize>> = BTreeMap::new();
    for (position, name) in proposed.references.iter().enumerate() {
        standing.entry(*name).or_default().push_back(position);
    }
    let mut kept = Vec::with_capacity(held.len());
    for (at, item) in held.iter().enumerate() {
        let name = first.references[at];
        for side in rest {
            let other = &side.state.items()[at];
            let agree = side.references[at] == name
                || (!item.forgotten && !other.forgotten && item == other);
            if !agree {
                return None;
            }
        }
        let last = kept.last().copied();
        let position = sides.iter().find_map(|side| {
            let copies = standing.get_mut(&side.references[at])?;
            let position = *copies.front()?;
            if last.is_some_and(|last| position <= last) {
                return None;
            }
            copies.pop_front();
            Some(position)
        })?;
        kept.push(position);
    }
    Some(kept)
}

/// What the walk is owed at each merge whose parents agree about a file
/// without the walk reading it so, and the graph it is owed it in.
///
/// Decision 0032 lets a merge whose parents' states are identical state
/// nothing, or a delta against that agreed state, and every reader by the
/// rule takes that state. The walk does not see states; it sees events, and
/// two branches that each made the same insert — the same edit applied on two
/// devices, or a cherry-pick — are to it two concurrent inserts, both kept.
/// Every later revision counted its positions in the agreed state, so the walk
/// would read them one copy out of place and refuse, or worse, read them into
/// the wrong lines.
///
/// So where a merge states no resolution for a file both its sides stated,
/// its parents agree ([`kept_copies`]), and the walk's view there is not
/// what they hold, the merge is read as settling it by the resolution that
/// keeps one copy of each line, which only keeps:
///
/// - **A merge that states nothing** is read as stating it.
/// - **A merge that states a delta** keeps the delta, and stands on a
///   revision of its own, [`Agreed::parents`] names it, that states the
///   resolution, so the delta is read against the agreed state its positions
///   were counted in and its items keep their names.
/// - **The merge nobody has recorded**, [`UNRECORDED`], is read as stating
///   it, which is what lets `merge` propose the agreed state, and `record`
///   ask whether the walk reads it before stating nothing.
///
/// Nothing else is settled. A resolution that inserted would name items by
/// a revision no forgetting can reach (0014), so where no copy of a line
/// stands — each side deleted the copy the other holds — the walk reads the
/// merge as it stands. `record` states nothing only where the parents hold
/// the same items, name for name, which is always settled and which no
/// forgetting changes; one text under two names is settled for the merges
/// written before it did, and by hand.
///
/// Merges whose parents do not both carry statements of their own about the
/// file are skipped without a walk, because one side's history then holds the
/// other's and the walk cannot meet anything twice.
///
/// `held` is what each revision states about the file.
///
/// `decided` holds what was settled at a merge before, by the merge. What is
/// settled there is a function of that merge's past, which no revision added
/// later changes, so a reader asking at every merge of a long history walks
/// each earlier one once rather than once per asking. [`UNRECORDED`] is never
/// kept, since its parents are whichever heads were asked about.
pub(crate) fn agreed_resolutions(
    parents: &BTreeMap<RevisionId, Vec<RevisionId>>,
    held: &BTreeMap<RevisionId, Held>,
    decided: &mut BTreeMap<RevisionId, Settled>,
) -> Result<Agreed, merge::MergeError> {
    let mut settled = Agreed {
        held: BTreeMap::new(),
        parents: parents.clone(),
    };
    // Which statements about the file lie in each revision's past, itself
    // included, in an order that reaches every parent first.
    let order = causal_order(parents);
    let mut stating: BTreeMap<RevisionId, Rc<BTreeSet<RevisionId>>> = BTreeMap::new();
    let empty = Rc::new(BTreeSet::new());
    for revision in &order {
        let sides: Vec<&Rc<BTreeSet<RevisionId>>> = parents[revision]
            .iter()
            .map(|parent| &stating[parent])
            .collect();
        let mut past = match sides.as_slice() {
            [] => empty.clone(),
            [one] => Rc::clone(one),
            many => Rc::new(many.iter().flat_map(|side| side.iter().copied()).collect()),
        };
        // Two sides that each hold a statement the other does not: the only
        // shape in which the walk can meet one edit twice.
        let met = sides.iter().enumerate().any(|(i, one)| {
            sides[i + 1..]
                .iter()
                .any(|other| !one.is_subset(other) && !other.is_subset(one))
        });
        let stated = held.get(revision);
        // A resolution states the file whole, and the walk reads it whole.
        let owed = met && !matches!(stated, Some(Held::Resolution(..)));
        if owed {
            let settling_here = match decided.get(revision) {
                Some(settled) => settled.clone(),
                None => {
                    // A side whose history never mentions the file disagrees
                    // with nobody about it.
                    let stating: Vec<RevisionId> = parents[revision]
                        .iter()
                        .zip(&sides)
                        .filter(|(_, side)| !side.is_empty())
                        .map(|(parent, _)| *parent)
                        .collect();
                    let settled = settle(revision, stated.is_some(), &stating, &settled, held)?;
                    if *revision != UNRECORDED {
                        decided.insert(*revision, settled.clone());
                    }
                    settled
                }
            };
            match settling_here {
                Settled::Nothing => {}
                Settled::Stating(resolution) => {
                    settled.held.insert(*revision, resolution);
                    Rc::make_mut(&mut past).insert(*revision);
                }
                Settled::Before(resolution) => {
                    let before = settling(revision);
                    settled.held.insert(before, resolution);
                    settled.parents.insert(before, parents[revision].clone());
                    settled.parents.insert(*revision, vec![before]);
                    Rc::make_mut(&mut past).insert(before);
                }
            }
        }
        if stated.is_some() {
            Rc::make_mut(&mut past).insert(*revision);
        }
        stating.insert(*revision, past);
    }
    Ok(settled)
}

/// What [`agreed_resolutions`] settled at one merge.
#[derive(Debug, Clone)]
pub(crate) enum Settled {
    /// Nothing: the walk reads the merge as it stands.
    Nothing,
    /// The merge states nothing, and is read as stating this resolution.
    Stating(Held),
    /// The merge states a delta, and stands on [`settling`]'s revision,
    /// read as stating this resolution.
    Before(Held),
}

/// What one merge whose sides met is read as settling, given what the
/// merges before it settled. `sides` are its parents that state the file.
fn settle(
    revision: &RevisionId,
    states: bool,
    sides: &[RevisionId],
    settled: &Agreed,
    held: &BTreeMap<RevisionId, Held>,
) -> Result<Settled, merge::MergeError> {
    let walk =
        |within: Within<'_>| merge::merge(walked(&settled.parents, held, &settled.held, within));
    let proposed = walk(Within::Before(revision))?;
    // Settling drops a copy, and a copy is an item standing beside another
    // of its name or of its text. A view holding no two such has nothing to
    // drop, whatever the sides hold, and they need not be walked to say so.
    let mut names = BTreeSet::new();
    let mut texts = BTreeSet::new();
    let copied = proposed
        .references
        .iter()
        .zip(proposed.state.items())
        .any(|(name, item)| {
            !names.insert(*name)
                || (!item.forgotten && !texts.insert((&item.text, item.terminated)))
        });
    if !copied {
        return Ok(Settled::Nothing);
    }
    let mut views = Vec::with_capacity(sides.len());
    for side in sides {
        views.push(walk(Within::Through(side))?);
    }
    let Some(kept) = kept_copies(&proposed, &views) else {
        return Ok(Settled::Nothing);
    };
    if kept.len() == proposed.state.len() {
        // The walk already reads what the parents hold.
        return Ok(Settled::Nothing);
    }
    // A resolution that only keeps. An item this wrote would be named by a
    // revision no forgetting can reach (0014).
    let items = proposed.state.items();
    let state = State::from_items(kept.iter().map(|at| items[*at].clone()));
    let references: Vec<(RevisionId, usize)> =
        kept.iter().map(|at| proposed.references[*at]).collect();
    let resolution = diff::resolve(&state, &references, &state);
    let named = digest(&resolution.write());
    let resolution = Held::Resolution(named, resolution);
    Ok(match states {
        false => Settled::Stating(resolution),
        true => Settled::Before(resolution),
    })
}

/// Whether two readings of one file differ in what can still be read: in how
/// many lines they hold, or in a line neither has forgotten.
///
/// A forgotten item has no text to compare (0014), and which items read as
/// forgotten is a fact about the stand-ins a replica holds, not about the
/// history. So no question about what a merge owes is asked of them.
pub(crate) fn differ(one: &State, other: &State) -> bool {
    one.len() != other.len()
        || one
            .items()
            .iter()
            .zip(other.items())
            .any(|(one, other)| !one.forgotten && !other.forgotten && one != other)
}

/// What [`agreed_resolutions`] found: what the walk reads each merge it
/// settled as stating, and the graph it reads it in.
pub(crate) struct Agreed {
    /// The resolutions the walk is owed, by the revision that states them.
    pub(crate) held: BTreeMap<RevisionId, Held>,
    /// The graph, with a revision of [`settling`]'s naming between each merge
    /// that states a delta and its parents, where one was owed.
    pub(crate) parents: BTreeMap<RevisionId, Vec<RevisionId>>,
}

/// The name the walk gives the settling of `merge`'s parents, before the delta
/// `merge` states. Derived from the merge, so two walks of one history name it
/// alike, and a digest of a document nothing writes, so nothing else has it.
fn settling(merge: &RevisionId) -> RevisionId {
    digest(format!("historica: the parents of {merge}, agreed\n").as_bytes())
}

/// The revisions of `parents` with every one after all of its parents, ties
/// in digest order.
fn causal_order(parents: &BTreeMap<RevisionId, Vec<RevisionId>>) -> Vec<RevisionId> {
    let mut waiting: BTreeMap<RevisionId, usize> = BTreeMap::new();
    let mut children: BTreeMap<RevisionId, Vec<RevisionId>> = BTreeMap::new();
    for (revision, sides) in parents {
        let sides: BTreeSet<&RevisionId> = sides.iter().collect();
        waiting.insert(*revision, sides.len());
        for side in sides {
            children.entry(*side).or_default().push(*revision);
        }
    }
    let mut ready: BTreeSet<RevisionId> = waiting
        .iter()
        .filter(|(_, count)| **count == 0)
        .map(|(revision, _)| *revision)
        .collect();
    let mut order = Vec::with_capacity(parents.len());
    while let Some(revision) = ready.pop_first() {
        order.push(revision);
        for child in children.get(&revision).into_iter().flatten() {
            let count = waiting
                .get_mut(child)
                .expect("every child is a revision here");
            *count -= 1;
            if *count == 0 {
                ready.insert(*child);
            }
        }
    }
    order
}

/// What several parents agree one file holds.
///
/// Decision 0032: "where the parents' states for a file are identical,
/// nothing is stated and the content is that state — the rule a reader can
/// check without any algorithm". A side that never saw the file is not a
/// side that disagrees, so it is dropped rather than counted as empty; if
/// what is left disagrees, the merge owed a resolution and this rule stops.
fn agreed<'a>(parents: impl IntoIterator<Item = &'a Stated>) -> Stated {
    let mut agreed: Option<&Rc<State>> = None;
    for parent in parents {
        match parent {
            Stated::Unstated => return Stated::Unstated,
            Stated::Absent => continue,
            Stated::Known(state) => match agreed {
                None => agreed = Some(state),
                Some(held) if Rc::ptr_eq(held, state) || held == state => {}
                Some(_) => return Stated::Unstated,
            },
        }
    }
    match agreed {
        Some(state) => Stated::Known(state.clone()),
        None => Stated::Absent,
    }
}

/// One file in `operations/` held to the grammar its own bytes claim.
///
/// Three grammars share the suffix: what a revision did to a file (decision
/// 0007), a merge's file stated whole (0032), and what stands in for a
/// payload somebody destroyed (0066). Each says which it is in its own bytes
/// — the body for the first two, the `length` header for the third — so the
/// dispatch is a look rather than a guess, and every reader in the store
/// makes it here rather than three times over.
fn parsed(bytes: &[u8], path: &Path) -> Result<Body, StoreError> {
    let unparsable = |error: ParseError| StoreError::Unparsable {
        file: path.to_path_buf(),
        error,
    };
    if format::is_forgotten_payload(bytes) {
        return Ok(Body::Forgotten(
            ForgottenPayload::parse(bytes).map_err(unparsable)?,
        ));
    }
    if format::is_resolution(bytes) {
        return Ok(Body::Resolution(
            ResolutionDocument::parse(bytes).map_err(unparsable)?,
        ));
    }
    Ok(Body::Operation(
        OperationDocument::parse(bytes).map_err(unparsable)?,
    ))
}

/// The items one operation document mints, in document order.
fn minted_by(document: &OperationDocument) -> Vec<Item> {
    document
        .operations
        .iter()
        .filter(|operation| operation.kind == crate::format::OperationKind::Insert)
        .flat_map(|operation| operation.items.iter().cloned())
        .collect()
}

/// How many revisions a walk must replay before its answer is worth keeping.
///
/// Replaying a revision is applying the operations it states for the file. A
/// revision that says nothing about the file is passed rather than replayed —
/// it holds its parent's state, shared rather than copied — so a file written
/// once at the root of a long history costs its walk nothing to keep.
///
/// A cache with no limit on it grows one entry per file per revision anybody
/// ever looked at, which on this store's own history is a cache many times
/// the size of the store — a poor trade for a walk that was about to be one
/// step long. Keeping only the answers that cost something turns the entries
/// into checkpoints: a walk stops at the first one it meets, so it replays at
/// most this many revisions, and the store holds at most one entry per file
/// per this many revisions of history.
///
/// The number is a guess, and deliberately a round one — there are no
/// real-world measurements to fit it to yet, and both of the things it trades
/// off are bounded by it, so being wrong is slow or roomy rather than
/// incorrect. `cargo xtask bench` is what would move it.
const CACHE_AFTER: usize = 16;

/// Whether materialising may take an answer the cache already holds.
///
/// Two callers, and they want opposite things: a person reading a file wants
/// the file, and `check` wants every step of the arithmetic that produces it
/// actually run. Decision 0003 makes the cache disposable, which is only true
/// if something still does the work when it is gone — this is the switch that
/// says which caller is which.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Caching {
    /// Take a cached state where one is held, and keep the answer.
    Take,
    /// Replay every revision, reading nothing from the cache and writing
    /// nothing to it.
    Replay,
}

/// How much of a walk is held to the digests its documents state.
///
/// Decision 0092: a reader hashes the state it asked for, once, and leaves
/// the steps on the way to `check`; a refusal walks again hashing every step,
/// so that it names the first step that is wrong.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Verify {
    /// Every step, as decision 0031 has it: `check`'s walk, and a reader's
    /// second walk after a refusal.
    EveryStep,
    /// The state asked for alone, against every digest stated about it.
    Asked,
}

/// How many steps of one walk will read each revision's state, counted
/// before the walk starts, so that the last of them can have it rather than
/// a copy.
///
/// Decision 0093. A step that applies a document consumes the state it
/// starts from, and [`State::applied`] moves every item it does not touch
/// into what it returns. But a walk that kept every state it computed, in
/// case another step asked for it, would always still hold the state a step
/// starts from, and taking it would copy the whole file: every line's bytes,
/// once per revision walked. Most states are read by exactly one step. Once
/// that step has read it, the walk lets go of it, and the step has the only
/// hold on it and moves it.
///
/// A count only ever lets go early when the walk reads a state it did not
/// plan to, and a state let go of is one the walk computes again if it is
/// asked for: slower, and the same answer. A revision the plan never reached
/// has no count and is never let go of. So a plan that is wrong costs time
/// and never changes what the walk says.
#[derive(Debug, Default)]
struct Readers {
    /// For each revision the plan reached, how many steps still read its
    /// state.
    left: BTreeMap<RevisionId, usize>,
    /// The kept states the plan found, by the digest they are kept under,
    /// so the walk takes them rather than reading the cache again.
    kept: BTreeMap<RevisionId, Rc<State>>,
    /// Where 0081 sends each revision that says nothing of the file, as the
    /// plan asked it, so the walk does not ask again.
    staters: BTreeMap<RevisionId, Stater>,
}

impl Readers {
    /// One step has read `revision`'s state. If it was the last the plan
    /// counted, the walk lets go of it.
    fn read(&mut self, revision: &RevisionId, known: &mut BTreeMap<RevisionId, Stated>) {
        if let Some(left) = self.left.get_mut(revision) {
            *left = left.saturating_sub(1);
            if *left == 0 {
                known.remove(revision);
            }
        }
    }
}

/// The states one `check` has replayed, by file and revision, so that it
/// replays each once.
///
/// `check` asks for the work rather than the answer (decision 0035), and
/// takes nothing a cache kept. This is not that: every state here was
/// replayed by this command, each step held to the digest stated of it, and
/// asking for it again is not doing less than was done. What it saves is the
/// merges: decision 0032's obligation is asked of every file at every merge,
/// of each parent, and each of those would walk the file's whole history
/// again.
///
/// Only what a walk that succeeded settled is held, so a history that
/// refuses somewhere refuses for every reader that reaches it.
#[derive(Debug, Default)]
pub(crate) struct Replayed {
    known: HashMap<(FileId, RevisionId), Stated>,
}

/// The digests stated about one revision's state that nothing has hashed it
/// against yet: which revision stated each, and what it stated. Shared, since
/// every revision that says nothing of the file holds its parent's.
type Pending = Rc<BTreeSet<(RevisionId, RevisionId)>>;

/// What one revision effectively stated about one file, and what named it.
///
/// Effective, in decision 0014's sense: redactions are folded in and a `text`
/// payload has already become the creation document 0017 makes it equivalent
/// to. The digest is the one the revision's own line carries, which is what a
/// `keep` quotes and what a person reads.
#[derive(Debug, Clone)]
pub(crate) enum Held {
    /// Decision 0007's operations, against the state at the parents.
    Operations(RevisionId, OperationDocument),
    /// Decision 0032's resolution: the file at this merge, stated whole.
    Resolution(RevisionId, ResolutionDocument),
}

impl Held {
    /// The event a merge walks, for a revision that stated this.
    pub(crate) fn event(&self, revision: RevisionId, parents: Vec<RevisionId>) -> merge::Event<'_> {
        match self {
            Held::Operations(named, document) => {
                merge::Event::operations(revision, parents, *named, document)
            }
            Held::Resolution(named, document) => {
                merge::Event::resolution(revision, parents, *named, document)
            }
        }
    }

    /// The operations, where that is what was stated.
    pub(crate) fn operations(&self) -> Option<&OperationDocument> {
        match self {
            Held::Operations(_, document) => Some(document),
            Held::Resolution(..) => None,
        }
    }
}

/// What a file holds, which depends on what kind of file it is.
///
/// Decision 0017: lines that merge, or one payload whole. Decision 0067 is
/// why the second of those is a name rather than a run of bytes — a revision
/// document says `bytes <file> <digest>` and how big it is (0083), and never
/// the bytes themselves, so this names the payload and the bytes are asked of
/// the store by whoever actually wants them. The size is the tree's to say:
/// [`crate::tree::Entry::size`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Content {
    /// A file of lines, as the operation chain leaves it.
    Lines(State),
    /// A file of bytes, named by the payload that holds them.
    Whole(RevisionId),
}

impl Content {
    /// What the file's bytes hash to, whichever kind of file it is.
    ///
    /// Comparing one file's content against another's — *has this changed*,
    /// *is this the file that moved*, *does the folder still hold what was
    /// recorded* — is a comparison of digests, and materialises neither file.
    /// A payload names its digest already, and [`State::digest`] takes a line
    /// file's without building the string, so both sides of the comparison
    /// are arithmetic.
    ///
    /// A method handing back bytes would not be honest under decision 0067:
    /// for a file of bytes it would have to reach into the store, read a
    /// file, and hash it before believing it — which is a store's work, done
    /// at a store's cost, behind a signature that promises neither. So it is
    /// spelled as what it is, on the store: [`Store::payload_in_pieces`] for
    /// a caller that wants the bytes, [`Store::copy_payload_to`] for one that
    /// wants them somewhere.
    pub fn digest(&self) -> RevisionId {
        match self {
            Content::Lines(state) => state.digest(),
            Content::Whole(payload) => *payload,
        }
    }

    /// The lines, where the file has any.
    pub fn lines(&self) -> Option<&State> {
        match self {
            Content::Lines(state) => Some(state),
            Content::Whole(_) => None,
        }
    }

    /// The payload this file's bytes are held under, where it has one.
    pub fn payload(&self) -> Option<RevisionId> {
        match self {
            Content::Lines(_) => None,
            Content::Whole(payload) => Some(*payload),
        }
    }
}

/// A loaded store.
///
/// Holds documents rather than [`crate::core::Revision`]s, because the
/// documents are the authority and the graph is the projection — the same
/// relationship decision 0003 gives the cache.
///
/// The filesystem is a type parameter rather than a bound on the struct, so
/// that `Store` derives exactly what `F` supports: a `Store<Disk>` is
/// `Debug`, `Clone` and `Send`, and a store over a filesystem that is none of
/// those is none of those, without the trait having had to demand them of
/// anybody. Decision 0025.
#[derive(Debug, Clone)]
pub struct Store<F = Disk, C = NoCache> {
    /// Where the folder is asked for. The store never reaches `std::fs`, it
    /// reaches whatever the caller handed it.
    files: F,
    root: PathBuf,
    documents: BTreeMap<RevisionId, Document>,
    /// Where everything in `operations/` is, by digest. Built on first need,
    /// never at open, and taken from the cache where decision 0036 allows.
    catalogue: OnceCell<Catalogue>,
    /// The documents read so far, so that one command asking for one digest
    /// twice reads the file once. Emptied with the catalogue.
    read: RefCell<Read>,
    /// Whether the directory has been read in full because the catalogue
    /// could not answer. Decision 0003 lets a cache be deleted without losing
    /// meaning, and a catalogue that is *wrong* has to cost no more than one
    /// that is missing — so a lookup it cannot satisfy falls back to the
    /// directory, once, rather than reporting an absence.
    scanned: Cell<bool>,
    /// The same, built by a pass over the directory rather than taken from
    /// the cache. Filled when something needs an answer the cheap one cannot
    /// give — an absence, or a removal — and
    /// preferred over the cheap one from then on.
    walked: OnceCell<Catalogue>,
    /// Which revisions state each file's content, over every revision this
    /// store holds: decision 0081's pass, made once per command rather than a
    /// walk per file. `None` inside where it could not be built — a store
    /// missing a parent — which leaves every reader on the walk. Let go of
    /// whenever the documents change.
    stating: OnceCell<Option<std::sync::Arc<tree::Stating>>>,
    /// Only the latest request is retained. A survey and its content
    /// preflight can share this without retaining every historical tree.
    resolved: RefCell<Option<Resolved>>,
    /// The file sets the host kept, by the revision each is at, and `None`
    /// for a revision it was asked about and kept nothing for (decision
    /// 0100). Asked of the host once a revision a command.
    kept: RefCell<BTreeMap<RevisionId, Option<std::sync::Arc<KeptAt>>>>,
    /// How many documents [`Store::bytes_of`] has read one at a time.
    singly: Cell<usize>,
    /// Whether this store opened from a kept graph and has not since read
    /// every document ([`Store::read_every_document`]).
    unread: Cell<bool>,
    /// The graph, as [`Store::graph`] built it for this command.
    graph: OnceCell<History>,
    /// The heads each rule asked about gave ([`crate::following`]), for the
    /// command that asks more than once: resolving `head`, then printing
    /// where the folder stands.
    pub(crate) heads: RefCell<Vec<(Option<BTreeSet<String>>, crate::following::Heads)>>,
    /// File states this command has already held, by the digest of their
    /// bytes: the cache's states, kept in memory rather than on disk, so that
    /// one command reading a file twice replays it once. Emptied with the
    /// cache, for decision 0014's reason.
    states: RefCell<States>,
    /// What [`agreed_resolutions`] settled at each merge, by file. Emptied
    /// with the cache, since forgetting changes what a walk reads.
    settled: RefCell<BTreeMap<FileId, BTreeMap<RevisionId, Settled>>>,
    /// The directory the host keeps this store's caches in, or `None`.
    ///
    /// Decision 0078: a cache is one device's, so it is kept where the host
    /// says rather than in the store, where a sync would carry it to devices
    /// it was never true for. `None` where the host named nothing, and for
    /// `check` whatever it named. Decision 0035 keeps that command away from
    /// every cached answer, because it is the one caller that wants the work
    /// rather than the result — and 0036 makes a catalogue's account of what
    /// forgets what the one thing a reader believes without re-reading it, so
    /// the command that holds a store to its own rules must not take it.
    cache: Option<C>,
    /// A host running without caches may still need to purge earlier
    /// materialisations when it destroys content.
    cleanup: Option<C>,
    /// Whether this store reads every file it is asked about, believing
    /// nothing about one from its name. [`Store::reading_everything`] sets
    /// it, for `check`.
    everything: bool,
    /// Whether a writer has filed something the catalogue a host keeps does
    /// not name yet. Decision 0077: set by the writers, cleared by
    /// [`Store::keep_catalogue`].
    unkept: Cell<bool>,
    /// The most this store holds of what it has read, where the host said
    /// ([`Store::holding`]). `None` for a command, which is over before it
    /// matters.
    most: Option<usize>,
    names: BTreeMap<String, Bookmark>,
    skipped: Skipped,
}

/// One revision document, as a store holds it.
///
/// Decision 0061: what opening a store reads out of a document is the
/// [`Revision`] it states, and the rest of it — the author, the moment, the
/// whole of the tree — waits for something to ask. The bytes are kept because
/// opening reads them into memory anyway (0058) and because they are where
/// the rest of the document still is, so the ask costs a parse and never a
/// read.
#[derive(Debug, Clone)]
pub(super) struct Document {
    revision: Revision,
    /// The document, or nothing yet where the store opened from a graph the
    /// host kept (decision 0101) and nobody has asked what else this says.
    /// [`Store::bytes_of`] is how they are reached.
    bytes: OnceCell<Vec<u8>>,
    /// The file these bytes came out of, so that a parse deferred until now
    /// can still name it.
    file: PathBuf,
    whole: OnceCell<RevisionDocument>,
}

#[derive(Debug, Clone)]
struct Resolved {
    heads: Vec<RevisionId>,
    merged: std::sync::Arc<MergedTree>,
}

/// The file set at one revision as a host kept it, and which revision states
/// each file's content there (decision 0100).
#[derive(Debug)]
struct KeptAt {
    merged: std::sync::Arc<MergedTree>,
    stated: BTreeMap<FileId, crate::cache::KeptStatement>,
    /// [`crate::cache::KeptTree::placed`], as kept or as this command found.
    placed: std::sync::atomic::AtomicU64,
}

/// How many documents a store that opened without them reads one file at a
/// time before it reads them all (decision 0101). One file is about ten
/// microseconds and all of them, from the host's copies, about as much as
/// three hundred: a command that wants the head's document and a file's last
/// few statements stays under this, and a command that reads the history
/// does not open six hundred files to do it.
const READ_SINGLY: usize = 8;

/// What a file set says where nothing placed everything: a catalogue that
/// came to this would only be asked again each time.
const NOT_PLACED: u64 = u64::MAX;

impl KeptAt {
    /// This, as a host keeps it.
    fn kept(&self) -> crate::cache::KeptTree {
        use std::sync::atomic::Ordering;
        let placed = self.placed.load(Ordering::Relaxed);
        crate::cache::KeptTree {
            files: self
                .merged
                .tree
                .entries()
                .map(|(file, entry)| crate::cache::KeptFile {
                    file: *file,
                    path: entry.path.clone(),
                    kind: entry.kind,
                    mode: entry.mode,
                    payload: entry.payload,
                    size: entry.size,
                    target: entry.target.clone(),
                    stated: self
                        .stated
                        .get(file)
                        .copied()
                        .unwrap_or(crate::cache::KeptStatement::Nothing),
                })
                .collect(),
            placed: (placed != NOT_PLACED).then_some(placed),
        }
    }

    /// Which revision states `file` here, as the index over every revision
    /// would answer, or `None` for a file this set does not hold.
    fn stater(&self, file: &FileId) -> Option<Stater> {
        use crate::cache::KeptStatement;
        Some(match self.stated.get(file)? {
            KeptStatement::Nothing => Stater::Nothing,
            KeptStatement::One(stater) => Stater::One(stater.at),
            KeptStatement::Several => Stater::Several,
        })
    }
}

impl Document {
    pub(super) fn new(revision: Revision, bytes: Vec<u8>, file: PathBuf) -> Self {
        Self {
            revision,
            bytes: OnceCell::from(bytes),
            file,
            whole: OnceCell::new(),
        }
    }

    /// A document known by what a kept graph says of it, its bytes unread.
    pub(super) fn unread(revision: Revision, file: PathBuf) -> Self {
        Self {
            revision,
            bytes: OnceCell::new(),
            file,
            whole: OnceCell::new(),
        }
    }

    /// The whole of it, parsed out of `bytes` the first time anything asks.
    ///
    /// The error a deferred parse raises is the one opening would have raised,
    /// naming the same file: 0002's strictness, arriving at the question
    /// rather than before it.
    fn parsed(&self, bytes: &[u8]) -> Result<&RevisionDocument, StoreError> {
        if let Some(document) = self.whole.get() {
            return Ok(document);
        }
        let document = RevisionDocument::parse(bytes).map_err(|error| StoreError::Unparsable {
            file: self.file.clone(),
            error,
        })?;
        Ok(self.whole.get_or_init(|| document))
    }

    /// Whether `catalogue` places everything this document's `edit` and
    /// `text` lines name.
    ///
    /// Asked of the document as it was parsed where something already parsed
    /// it, and of those lines alone where nothing has
    /// ([`format::content_named`]), so that the question does not cost a
    /// reading of every document for an answer that is nearly always yes.
    /// `false` where the lines cannot be read that way, which leaves it to
    /// whoever reads the document whole.
    fn content_placed(&self, bytes: &[u8], catalogue: &Catalogue) -> bool {
        match self.whole.get() {
            Some(document) => document
                .text
                .values()
                .chain(document.edited.values())
                .all(|id| catalogue.contains(id)),
            None => format::content_named(bytes)
                .is_some_and(|named| named.iter().all(|(_, id)| catalogue.contains(id))),
        }
    }
}

/// Documents this store has already read, by digest.
///
/// A walk asks for one document per revision per file, and several callers
/// ask about one digest in succession — `stated_result` and then
/// `effective_operation` is the ordinary pair. Holding what was read keeps
/// that at one read rather than one per question.
#[derive(Debug, Clone, Default)]
struct Read {
    /// How many bytes of files `operations` and `resolutions` were read out
    /// of, counted only where the host set a bound ([`Store::holding`]).
    width: usize,
    operations: BTreeMap<RevisionId, OperationDocument>,
    resolutions: BTreeMap<RevisionId, ResolutionDocument>,
    /// The stand-ins for payloads whose bytes were destroyed (decision 0066).
    forgotten: BTreeMap<RevisionId, ForgottenPayload>,
    /// Digests looked for and not found, so a miss is not re-read either.
    absent: BTreeSet<RevisionId>,
    /// Digests looked for as a document and found as a payload, its file
    /// hashed. Decision 0049: holding the bytes is this store saying nothing
    /// here forgot them, so no directory is walked to ask what stands in for
    /// one of these.
    whole: BTreeSet<RevisionId>,
    /// Which held documents forget which digest, as a full pass found them.
    ///
    /// A catalogue taken from the cache alone is believed about where a digest
    /// is and checked by hashing; what it cannot be checked on is a
    /// forgetting document nobody has read. So the pass that reads every
    /// document — the one a miss already pays for — answers that question
    /// itself from then on, and this is where it puts the answer.
    forgetting: BTreeMap<RevisionId, Vec<RevisionId>>,
    /// The payload stand-ins found by looking beside a payload as it was
    /// read, by the payload they forget (decision 0079).
    beside: BTreeMap<RevisionId, RevisionId>,
    /// What [`Store::holds_payload`] answered, having hashed the file, so
    /// that a command asking of one payload twice hashes it once.
    held: BTreeMap<RevisionId, bool>,
    /// What [`Store::placed_by_name`] found of the payloads a name placed,
    /// having hashed each file: whether it holds the digest.
    placed: BTreeMap<RevisionId, bool>,
    /// Whether every such payload has been hashed, and `placed` holds them
    /// all.
    placed_all: bool,
    /// The directories [`Store::forgotten_beside`] has looked in, so that a
    /// command asking beside every payload of one revision lists that
    /// revision's directory once.
    looked: HashMap<PathBuf, Looked>,
}

/// What is known of one directory a payload's stand-in was looked for in.
#[derive(Debug, Clone)]
enum Looked {
    /// How many names were asked of it, one lookup each.
    Asked(u8),
    /// The files it holds, by name, as one listing found them.
    Listed(HashSet<std::ffi::OsString>),
}

/// How many lookups one directory is given before it is listed whole.
///
/// A `cat` of one file asks beside one payload, and listing a directory of
/// thousands for it would cost more than the lookup. A `status` asks beside
/// every payload a revision brought, and there the listing is one read where
/// the lookups were one each.
const LISTED_AFTER: u8 = 4;

/// File states held in memory, by the digest of their bytes, up to
/// [`STATES_HELD`] bytes of them.
///
/// Shared by `Arc` rather than `Rc` because a [`Store`] is `Send`; a reader
/// takes its own copy, which is one pass over the file where the replay it
/// saves is one per revision.
#[derive(Debug, Clone, Default)]
struct States {
    by_digest: BTreeMap<RevisionId, std::sync::Arc<State>>,
    width: usize,
}

/// How many bytes of file states one command holds in memory before it lets
/// go of them all. A bound on memory and nothing else: a state let go of is
/// one the next reader replays, as it would have with nothing held.
const STATES_HELD: usize = 64 << 20;

impl States {
    fn get(&self, digest: &RevisionId) -> Option<Rc<State>> {
        self.by_digest
            .get(digest)
            .map(|state| Rc::new(State::clone(state)))
    }

    fn hold(&mut self, digest: RevisionId, state: std::sync::Arc<State>, most: Option<usize>) {
        let most = most.unwrap_or(STATES_HELD);
        let width = state.width();
        if width > most {
            return;
        }
        if self.width + width > most {
            self.clear();
        }
        if self.by_digest.insert(digest, state).is_none() {
            self.width += width;
        }
    }

    fn clear(&mut self) {
        self.by_digest.clear();
        self.width = 0;
    }
}

impl Read {
    /// Make room for a document read out of `width` bytes: where it would
    /// pass `most`, every document held goes first. Each is read again by
    /// whoever next asks, and nothing that was learned about a digest goes
    /// with them.
    fn make_room(&mut self, width: usize, most: Option<usize>) {
        let Some(most) = most else {
            return;
        };
        if self.width + width > most {
            self.let_go();
        }
        self.width += width;
    }

    /// Let go of the documents, and of nothing learned about them.
    fn let_go(&mut self) {
        self.operations.clear();
        self.resolutions.clear();
        self.width = 0;
    }

    /// Hold what a pass parsed on its way.
    fn take(&mut self, pass: &mut catalogue::Pass) {
        self.operations.append(&mut pass.parsed);
        self.resolutions.append(&mut pass.resolutions);
        self.width += pass.width;
    }

    /// Let go of everything, because the directory beneath it has moved.
    fn clear(&mut self) {
        self.width = 0;
        self.operations.clear();
        self.resolutions.clear();
        self.forgotten.clear();
        self.absent.clear();
        self.beside.clear();
        self.held.clear();
        self.placed.clear();
        self.placed_all = false;
        self.looked.clear();
    }
}

/// What one file in `operations/` turned out to be, once read.
///
/// Decision 0032 gave `operations/` two grammars and one suffix, so "what
/// does this `edit` line name?" has two answers and a caller that asks for
/// only one of them is asking the wrong question. [`Store::body`] is how a
/// caller asks it without choosing first, and this is what comes back.
#[derive(Debug, Clone)]
pub enum Body {
    /// Decision 0007: what a revision did to one file, line by line.
    Operation(OperationDocument),
    /// Decision 0032: a merge's file, stated whole by reference. Named by
    /// `edit` lines exactly as operation documents are, and told apart by
    /// their bodies.
    Resolution(ResolutionDocument),
    /// Decision 0066: what stands in for a payload of bytes that a person
    /// destroyed. Named by nothing, like every forgetting document, and told
    /// apart from the other two by the `length` header no other document
    /// carries.
    Forgotten(ForgottenPayload),
}

impl Body {
    /// What this document stands in for, whichever grammar it is written in.
    ///
    /// Decision 0014's `forgets` line, asked without choosing a grammar
    /// first. A forgetting document is named by nothing — a revision's `edit`
    /// line still names the digest whose bytes were destroyed — so every
    /// caller that has to keep one alive, carry it, or comply with it finds
    /// it by asking each document what it forgets, and each of them has to
    /// ask both grammars.
    pub fn forgets(&self) -> Option<RevisionId> {
        match self {
            Body::Operation(document) => document.forgets,
            Body::Resolution(document) => document.forgets,
            Body::Forgotten(document) => Some(document.forgets),
        }
    }

    /// The exact bytes of this document, in whichever grammar it is written.
    pub fn write(&self) -> Vec<u8> {
        match self {
            Body::Operation(document) => document.write(),
            Body::Resolution(document) => document.write(),
            Body::Forgotten(document) => document.write(),
        }
    }
}

/// The store's short constructors, which are the long ones on [`Disk`].
///
/// [`Disk`]: crate::fs::Disk
#[cfg(feature = "disk")]
impl Store<Disk> {
    /// Create an empty store at `root`, which must not already be one.
    pub fn init(root: impl AsRef<Path>) -> Result<Self, StoreError> {
        Self::init_on(Disk, root)
    }

    /// Open the store rooted at `root`, caching nothing.
    pub fn open(root: impl AsRef<Path>) -> Result<Self, StoreError> {
        Self::open_on(Disk, root)
    }

    /// Examine a store without loading it, reporting every fault at once.
    pub fn check(root: impl AsRef<Path>) -> Report {
        check::check(&Disk, root.as_ref())
    }

    /// Find the store containing `from`, walking up towards the filesystem root.
    ///
    /// A directory called `history` is not enough: it must hold a
    /// `historica.txt` file, so an unrelated folder of the same name is not
    /// mistaken for one.
    ///
    /// Only on disk, and not because of the reading: `from` is canonicalised
    /// first, and "resolve this path against the process's current directory
    /// and the links along it" is a question about the machine the program is
    /// running on rather than about the folder. A host that supplies its own
    /// filesystem already knows where its store is, and calls
    /// [`Store::open_on`].
    pub fn discover(from: impl AsRef<Path>) -> Result<Self, StoreError> {
        let from = from.as_ref();
        let start = from
            .canonicalize()
            .map_err(|error| StoreError::io(from, error))?;
        for directory in start.ancestors() {
            let candidate = directory.join(STORE_DIR);
            if candidate.join(HEADER_FILE).is_file() {
                return Self::open(candidate);
            }
        }
        Err(StoreError::NotAStore { path: start })
    }
}

#[cfg(feature = "disk")]
impl<C: Cache> Store<Disk, C> {
    /// Open the store rooted at `root`, keeping what it reads in `cache`
    /// where there is one.
    ///
    /// [`Store::open_caching_on`] says what a cache is owed.
    pub fn open_caching(root: impl AsRef<Path>, cache: Option<C>) -> Result<Self, StoreError> {
        Self::open_caching_on(Disk, root, cache)
    }
}

impl<F: Filesystem> Store<F> {
    /// Create an empty store at `root` on `files`, which must not already be one.
    pub fn init_on(files: F, root: impl AsRef<Path>) -> Result<Self, StoreError> {
        let root = root.as_ref().to_path_buf();
        let header = root.join(HEADER_FILE);
        if crate::fs::exists(&files, &header).map_err(|error| StoreError::io(&header, error))? {
            return Err(StoreError::AlreadyAStore { path: root });
        }
        for directory in [REVISIONS_DIR, OPERATIONS_DIR, NAMES_DIR, SKIPPED_DIR] {
            let path = root.join(directory);
            files
                .create_directory(&path)
                .map_err(|error| StoreError::io(&path, error))?;
        }
        files
            .write(
                &header,
                format!("{}\n\n{HEADER_NOTE}", format::PREAMBLE).as_bytes(),
            )
            .map_err(|error| StoreError::io(&header, error))?;
        // Decision 0027: explain the syntax but state no rules. A host or
        // project that knows what its files mean owns every default. Decision
        // 0045 needs no special case for it: a file of comments states
        // nothing, which is what stating no rules means here.
        let skipped = root
            .join(SKIPPED_DIR)
            .join(crate::working::SKIPPED_NOTE_FILE);
        files
            .write(&skipped, crate::working::SKIPPED_NOTE.as_bytes())
            .map_err(|error| StoreError::io(&skipped, error))?;
        // A store that says it needs no tool carries the description that
        // makes that true, rather than pointing at a repository.
        let format = root.join(FORMAT_FILE);
        files
            .write(&format, FORMAT_NOTE.as_bytes())
            .map_err(|error| StoreError::io(&format, error))?;
        Self::open_on(files, root)
    }

    /// Open the store rooted at `root` on `files`.
    ///
    /// A file that does not parse is an error naming the file, never a skip:
    /// strictness where the machine reads, exactly as in decision 0002. Use
    /// [`Store::check_on`] when the point is to enumerate every fault rather
    /// than to stop at the first.
    ///
    /// Opening reads `revisions/` and `names/`, and nothing in `operations/`.
    /// What the revisions did is read on first need, so the strictness above
    /// reaches an operation document at the moment something asks what it
    /// says — from [`Store::operation`], or from any materialising call — and
    /// not before. `check` is where a store is read through deliberately, and
    /// it reports an unparsable document there whether or not anything ever
    /// asks for it.
    ///
    /// A store opened this way caches nothing, which decision 0035 makes a
    /// question of time alone: every answer is the one a cached store gives.
    /// [`Store::open_caching_on`] is the same with somewhere to keep them.
    pub fn open_on(files: F, root: impl AsRef<Path>) -> Result<Self, StoreError> {
        Self::open_with(files, root, None)
    }

    /// The same, reading every document itself rather than taking the cache.
    ///
    /// Decision 0058, on 0035's rule: the command that holds a store to its
    /// own rules must not be handed an answer. `check` is the only caller,
    /// and this is the opening rather than [`Store::reading_everything`]
    /// because the documents of `revisions/` are read at the moment a store
    /// opens — declining the cache afterwards would be declining it too late.
    pub fn open_reading_everything_on(
        files: F,
        root: impl AsRef<Path>,
    ) -> Result<Self, StoreError> {
        let root = root.as_ref().to_path_buf();
        check_header(&files, &root)?;
        Ok(Self::opened(files, root, None)?.reading_everything())
    }

    /// Examine the store at `root` on `files`, reporting every fault at once.
    ///
    /// Errors mean the store cannot be trusted; notes are observations that
    /// never fail. See `docs/decisions/0006-store-questions.md`.
    pub fn check_on(files: &F, root: impl AsRef<Path>) -> Report {
        check::check(files, root.as_ref())
    }
}

impl<F: Filesystem, C: Cache> Store<F, C> {
    /// Open the store rooted at `root` on `files`, keeping what it reads in
    /// `cache` where there is one.
    ///
    /// Decision 0078, and [`crate::cache`] for the whole of it. The library
    /// keeps nothing; a host that wants the next command to read less hands
    /// over somewhere to keep it, and the store hands it what is worth
    /// keeping and checks what comes back before believing a byte of it. The
    /// module documentation says what a host owes, and the first of those is
    /// that the cache is this store's alone and kept outside it.
    ///
    /// `None` opens the store exactly as [`Store::open_on`] does, keeping
    /// nothing, for a host that decides at run time whether it has somewhere
    /// to keep anything: one type for both, and no work done for a cache
    /// that is not there.
    pub fn open_caching_on(
        files: F,
        root: impl AsRef<Path>,
        cache: Option<C>,
    ) -> Result<Self, StoreError> {
        Self::open_with(files, root, cache)
    }

    fn open_with(files: F, root: impl AsRef<Path>, cache: Option<C>) -> Result<Self, StoreError> {
        let root = root.as_ref().to_path_buf();
        check_header(&files, &root)?;
        // Decision 0078: a cache kept inside the store, as an older version
        // kept one, is deleted at open, not merely ignored. It is derived, so
        // nothing is lost, and it may hold the text of a file as it read
        // before something here was forgotten — which is 0014's promise
        // broken for as long as it stays. `check` opens by the path above and
        // leaves it, since `check` writes nothing.
        clear_legacy_cache(&files, &root);
        Self::opened(files, root, cache)
    }

    fn opened(files: F, root: PathBuf, cache: Option<C>) -> Result<Self, StoreError> {
        let documents = revisions::open(&files, &root, cache.as_ref())?;

        let mut names = BTreeMap::new();
        for (name, path) in name_files(&files, &root)? {
            let text =
                read_to_string(&files, &path).map_err(|error| StoreError::io(&path, error))?;
            let bookmark = Bookmark::parse(&text).map_err(|because| StoreError::MalformedName {
                file: path.clone(),
                because,
            })?;
            names.insert(name, bookmark);
        }

        let skipped = read_skipped(&files, &root)?;
        let unread = documents.values().any(|held| held.bytes.get().is_none());

        Ok(Self {
            files,
            root,
            documents,
            catalogue: OnceCell::new(),
            walked: OnceCell::new(),
            stating: OnceCell::new(),
            resolved: RefCell::new(None),
            kept: RefCell::new(BTreeMap::new()),
            singly: Cell::new(0),
            unread: Cell::new(unread),
            graph: OnceCell::new(),
            heads: RefCell::new(Vec::new()),
            read: RefCell::new(Read::default()),
            states: RefCell::new(States::default()),
            settled: RefCell::new(BTreeMap::new()),
            scanned: Cell::new(false),
            cache,
            cleanup: None,
            everything: false,
            unkept: Cell::new(false),
            names,
            most: None,
            skipped,
        })
    }

    /// The same store, holding at most `bytes` of the documents it has read
    /// out of `operations/`, and as many again of the file states it has
    /// replayed, letting go of all of either when it would pass that.
    ///
    /// For a host that keeps one store open and asks it one question after
    /// another. A command holds every document it reads because it is about
    /// to end; a store that stays open would come to hold its whole history,
    /// parsed. What is let go of is read, hashed and replayed again by the
    /// next question that wants it: this is a bound on memory, and never
    /// changes an answer.
    ///
    /// It is counted in the files' own bytes, and what they parse to is
    /// several times wider. The revision documents, the graph, and where each
    /// digest is are held whatever this says, and so is what one question
    /// needs at once. Decision 0105.
    pub fn holding(mut self, bytes: usize) -> Self {
        self.most = Some(bytes);
        self
    }

    /// The same store, reading `operations/` itself rather than the cache.
    ///
    /// Decision 0035 keeps `check` away from every cached answer, because it
    /// is the one caller that wants the work rather than the result. 0036
    /// puts the catalogue under the same rule: it is believed about what
    /// forgets what, and the command that holds a store to its own rules is
    /// the one that must not believe anything.
    pub fn reading_everything(mut self) -> Self {
        // A store that opened from a kept graph has been told what its
        // revisions are (decision 0101), and this one is to be told nothing.
        if self.unread.get()
            && let Ok(documents) = revisions::load(&self.files, &self.root, None::<&C>)
        {
            self.documents = documents;
            self.unread.set(false);
            self.stating = OnceCell::new();
            self.graph = OnceCell::new();
            self.heads.get_mut().clear();
            self.resolved.get_mut().take();
        }
        self.kept.get_mut().clear();
        self.cache = None;
        self.everything = true;
        self.forget_catalogue();
        self
    }

    /// The bytes of a document this store holds, read where the store
    /// opened without them.
    ///
    /// Decision 0101. A store that opened from the graph its host kept knows
    /// each revision's place in the graph and has read no document. The
    /// first few asked for are read one file each, and each is held to what
    /// the graph said: the bytes hash to the digest it was listed under, and
    /// say of the graph what the host said they did. A command that goes on
    /// asking is reading the history, and is given all of it from the host's
    /// copies ([`Store::read_every_document`]).
    fn bytes_of<'a>(&'a self, held: &'a Document) -> Result<&'a [u8], StoreError> {
        if let Some(bytes) = held.bytes.get() {
            return Ok(bytes);
        }
        if self.singly.get() < READ_SINGLY {
            self.singly.set(self.singly.get() + 1);
            if let Ok(bytes) = self.files.read(&held.file)
                && digest(&bytes) == held.revision.id
                && format::revision_graph(&bytes, held.revision.id)
                    .is_ok_and(|revision| revision == held.revision)
            {
                return Ok(held.bytes.get_or_init(|| bytes));
            }
            // Not what the graph said is there: read everything, which says
            // what is, and refuses in its own words where the answer is
            // that the graph was wrong.
        }
        self.read_every_document()?;
        held.bytes.get().map(Vec::as_slice).ok_or_else(|| {
            self.let_go_of_the_graph();
            StoreError::Moved {
                file: held.file.clone(),
            }
        })
    }

    /// Read every revision document this store opened without.
    ///
    /// Opening already held the kept graph to the stamp of every file it
    /// names (decision 0101), which is the condition a host's copy of a
    /// document is believed on (0058), so the copies are taken without
    /// asking the filesystem again: each is hashed to the digest it is
    /// listed under, and a document the host kept no copy of is read from
    /// its file and hashed. Every one is then held to what the graph said of
    /// it. A graph that said something else was wrong; it is let go, and the
    /// command stops rather than go on from answers it has already built on
    /// it.
    pub(super) fn read_every_document(&self) -> Result<(), StoreError> {
        if !self.unread.get() {
            return Ok(());
        }
        let moved = |file: &Path| {
            self.let_go_of_the_graph();
            StoreError::Moved {
                file: file.to_path_buf(),
            }
        };
        let says = |held: &Document, bytes: &[u8]| {
            format::revision_graph(bytes, held.revision.id)
                .is_ok_and(|revision| revision == held.revision)
        };
        // What the host holds a copy of, and what this had to open, so that
        // a host whose copies are gone or far behind is handed them again:
        // 0058's upkeep, which the opening that reads `revisions/` does and
        // this one would otherwise never get to.
        let mut stamped: BTreeMap<RevisionId, (PathBuf, fs::Stamp)> = BTreeMap::new();
        let mut copied = false;
        if let Some(kept) = self.cache.as_ref().and_then(Cache::revisions) {
            for copy in kept.entries {
                if let Some(held) = self.documents.get(&copy.digest)
                    && digest(&copy.bytes) == copy.digest
                {
                    copied = true;
                    stamped.insert(copy.digest, (copy.path, copy.stamp));
                    if held.bytes.get().is_some() {
                        continue;
                    }
                    if !says(held, &copy.bytes) {
                        return Err(moved(&held.file));
                    }
                    let _ = held.bytes.set(copy.bytes);
                }
            }
        }
        let mut opened = 0;
        for (id, held) in &self.documents {
            if held.bytes.get().is_some() {
                continue;
            }
            // Stamped before it is read, as a copy's stamp always is.
            let stamp = self.files.stamp(&held.file).ok().flatten();
            let bytes = self.files.read(&held.file).map_err(|_| moved(&held.file))?;
            if digest(&bytes) != *id || !says(held, &bytes) {
                return Err(moved(&held.file));
            }
            let _ = held.bytes.set(bytes);
            if let (Some(stamp), Ok(path)) = (stamp, held.file.strip_prefix(&self.root)) {
                stamped.insert(*id, (path.to_path_buf(), stamp));
                opened += 1;
            }
        }
        if let Some(cache) = self.cache.as_ref()
            && (opened >= revisions::KEPT_AFTER || (!copied && opened > 0))
        {
            let mut copies: Vec<crate::cache::RevisionCopy> = stamped
                .into_iter()
                .filter_map(|(id, (path, stamp))| {
                    Some(crate::cache::RevisionCopy {
                        path,
                        stamp,
                        digest: id,
                        bytes: self.documents.get(&id)?.bytes.get()?.clone(),
                    })
                })
                .collect();
            copies.sort_by(|one, other| one.path.cmp(&other.path));
            cache.keep_revisions(&copies.iter().collect::<Vec<_>>());
        }
        self.unread.set(false);
        Ok(())
    }

    /// Tell the host the graph it kept is not this store's.
    fn let_go_of_the_graph(&self) {
        if let Some(cache) = self.cache.as_ref() {
            cache.keep_graph(&[], &[]);
        }
    }

    /// One held document, whole.
    fn whole_of<'a>(&'a self, held: &'a Document) -> Result<&'a RevisionDocument, StoreError> {
        if let Some(document) = held.whole.get() {
            return Ok(document);
        }
        held.parsed(self.bytes_of(held)?)
    }

    /// Register an old cache for state deletion only. No cache reads
    /// or writes are enabled. Used by the CLI when caching is disabled
    /// and a command such as forget must still remove derived copies.
    pub fn with_state_cleanup(mut self, cache: C) -> Self {
        self.cleanup = Some(cache);
        self
    }

    /// The directory this store occupies.
    pub fn root(&self) -> &Path {
        &self.root
    }

    /// What this store keeps its caches in, or `None` where it keeps none.
    ///
    /// What [`Store::open_caching_on`] was given, for a caller that reads the
    /// folder beside the store and would keep that folder's catalogue in the
    /// same place: [`Working::read_caching_on`](crate::working::Working::read_caching_on).
    /// `None` for a store [`Store::reading_everything`] made, which believes
    /// no cache.
    pub fn cache(&self) -> Option<&C> {
        self.cache.as_ref()
    }

    /// The filesystem this store was opened on.
    ///
    /// Handed out so that a caller holding a store need not also hold what it
    /// was opened with — reading a payload's neighbours, or writing beside the
    /// folder, is done on the same filesystem or it is done somewhere else.
    pub fn filesystem(&self) -> &F {
        &self.files
    }

    /// How many distinct revisions the store holds.
    pub fn len(&self) -> usize {
        self.documents.len()
    }

    /// Whether the store holds no revisions.
    pub fn is_empty(&self) -> bool {
        self.documents.is_empty()
    }

    /// One document by digest, parsed whole the first time it is asked for.
    ///
    /// Decision 0061: opening the store read the revision out of these bytes
    /// and left the rest of the document alone, so this is where a caller
    /// wanting the author, the moment or the tree pays for them — once per
    /// document, and never with a read, since the bytes are already held. The
    /// error is the one opening would have raised about that file.
    pub fn get(&self, id: &RevisionId) -> Result<Option<&RevisionDocument>, StoreError> {
        match self.documents.get(id) {
            Some(document) => self.whole_of(document).map(Some),
            None => Ok(None),
        }
    }

    /// One revision by digest, which opening the store already read.
    ///
    /// What [`Store::get`] is for the document, this is for the graph, and it
    /// is the one that costs nothing: every field of a [`Revision`] was read
    /// at open.
    pub fn revision(&self, id: &RevisionId) -> Option<&Revision> {
        self.documents.get(id).map(|document| &document.revision)
    }

    /// Every document, in digest order, each parsed whole as it is reached.
    pub fn iter(
        &self,
    ) -> impl Iterator<Item = Result<(&RevisionId, &RevisionDocument), StoreError>> {
        self.documents
            .iter()
            .map(|(id, document)| Ok((id, self.whole_of(document)?)))
    }

    /// Whether this store holds a revision of this digest.
    ///
    /// The question every transport asks about a digest before deciding to
    /// want it, and decision 0061 makes it free: opening the store answered it.
    pub fn holds(&self, id: &RevisionId) -> bool {
        self.documents.contains_key(id)
    }

    /// Every document, in digest order, all of them parsed whole.
    ///
    /// What [`Store::iter`] is one at a time, for the caller that wants the
    /// set — and the caller that wants it twice, since this is a `Vec` and
    /// that is a borrow of documents the store keeps.
    pub fn documents(&self) -> Result<Vec<(&RevisionId, &RevisionDocument)>, StoreError> {
        self.iter().collect()
    }

    /// Every revision, in digest order.
    pub fn revisions(&self) -> impl Iterator<Item = (&RevisionId, &Revision)> {
        self.documents
            .iter()
            .map(|(id, document)| (id, &document.revision))
    }

    /// The causal graph these documents describe.
    ///
    /// Derived on demand: the documents are the authority, and this is the
    /// projection of them that answers graph questions. Decision 0061 is why
    /// it costs nothing beyond the copy — the revisions were read at open,
    /// and no document has to be parsed to build this.
    pub fn history(&self) -> History {
        self.graph().clone()
    }

    /// [`Store::history`], built once for as long as this store holds the
    /// revisions it holds, and lent.
    ///
    /// A command asks the graph several questions (which revisions are heads,
    /// which are superseded, which changes diverge), and [`Store::history`]
    /// copies every revision out each time it is asked.
    pub fn graph(&self) -> &History {
        self.graph.get_or_init(|| {
            let mut history = History::new();
            for document in self.documents.values() {
                // Keyed by digest, so no two documents can collide here.
                let _ = history.insert(document.revision.clone());
            }
            history
        })
    }

    /// Where everything in `operations/` is, catalogued on first need.
    ///
    /// The first call walks the directory — names, not contents — and reads
    /// only the files the cache cannot already account for. A command that
    /// asks graph questions alone — `log`, `files`, `names` — never reaches
    /// here, and so never pays for a directory it has no question about.
    /// Decision 0036 is the argument, and 0017 the same one for payloads.
    fn catalogue(&self) -> Result<&Catalogue, StoreError> {
        if let Some(catalogue) = self.walked.get() {
            return Ok(catalogue);
        }
        if let Some(catalogue) = self.catalogue.get() {
            return Ok(catalogue);
        }
        // Believed without the walk that would prove the path set it names
        // (decision 0036). A lookup does not need that proof: it names a
        // path, and the reader hashes what it finds there before believing a
        // byte of it, so a catalogue that is wrong about where a digest is
        // costs the fallback every reader already has. The walk is what
        // *absence* needs, and absence is what `scan` is for.
        if let Some(cache) = &self.cache
            && let Some(mut catalogue) = catalogue::cached(cache)
        {
            self.read_the_top(&mut catalogue, cache)?;
            return Ok(self.catalogue.get_or_init(|| catalogue));
        }
        // With nothing kept, a payload is placed where its writer filed it
        // and not read to be found. `check` reads every one, and so does a
        // store with somewhere to keep the catalogue, since what is kept is
        // believed by the next pass about every path it names.
        let mut pass = if self.cache.is_none() && !self.everything {
            catalogue::read_hinted(&self.files, &self.root, &self.payload_hints(), self.most)?
        } else {
            catalogue::read(&self.files, &self.root, self.cache.as_ref(), self.most)?
        };
        // Whatever cataloguing had to parse is already the answer to a
        // question this store is about to be asked, so it is kept rather than
        // dropped and read again.
        self.read.borrow_mut().take(&mut pass);
        // Empty, because nothing above could have filled it: `read` takes
        // `&self.files` and cannot re-enter.
        Ok(self.catalogue.get_or_init(|| pass.catalogue))
    }

    /// Where each payload's writer filed it, by path relative to the store.
    ///
    /// Decisions 0016 and 0041: a revision at `revisions/<month>/<stem>.rev.txt`
    /// files what it brings under `operations/<month>/<stem>/`, at the path
    /// each file had. A revision that adds a file states that path beside the
    /// payload's digest, so the path a `text` or `bytes` line's payload was
    /// written to is known from the revision alone, as [`naming::scrubbed`]
    /// spells it. A payload restated for a file an earlier revision added has
    /// no path here and no hint. Neither has one [`naming::filed`] gave
    /// another name, to part it from a file it would have met: the plain
    /// name is then a directory, a document, or nothing at all, and never a
    /// payload. Both are found by hashing.
    ///
    /// A hint is where to look and never what is there. Two revisions that
    /// would file different bytes at one path do not happen, since a stem is
    /// one revision's, and where a store was rearranged into such a state the
    /// later claim stands and the reader's hash refuses it.
    ///
    /// Keyed by the path as the walk spells it, which compares as bytes.
    fn payload_hints(&self) -> HashMap<std::ffi::OsString, RevisionId> {
        let revisions = self.root.join(REVISIONS_DIR);
        let mut hints = HashMap::new();
        for held in self.documents.values() {
            let Ok(document) = self.whole_of(held) else {
                continue;
            };
            if document.text.is_empty() && document.bytes.is_empty() {
                continue;
            }
            let Some(stem) = held
                .file
                .strip_prefix(&revisions)
                .ok()
                .and_then(Path::to_str)
                .and_then(|file| file.strip_suffix(REVISION_SUFFIX))
            else {
                continue;
            };
            let directory = Path::new(OPERATIONS_DIR).join(stem);
            for (file, payload) in document.text.iter().chain(&document.bytes) {
                if let Some(path) = document.added.get(file) {
                    hints.insert(
                        within(&directory, &naming::scrubbed(path)).into_os_string(),
                        *payload,
                    );
                }
            }
        }
        hints
    }

    /// Read what sits at the top of `operations/` under a digest the held
    /// catalogue does not place there.
    ///
    /// Decision 0079. A held catalogue is believed about what forgets what,
    /// and 0049 lets a reader believe the bytes it holds were redacted by
    /// nothing. A sync that copies files and deletes nothing is the one way
    /// both are wrong at once: it brings a forgetting document in beside the
    /// original it forgets, and no reader walks `operations/` to find it.
    /// `forget` files an operation document's stand-in and a resolution's at
    /// the top, under its digest — so does every writer that files a document
    /// by its digest — and a sync puts it where `forget` did. So that one
    /// directory is listed, names and no contents, and a digest-named document
    /// in it that the catalogue does not place at that path is read, hashed,
    /// parsed and catalogued, as the pass would.
    ///
    /// A name that is not a digest is not looked at, and nothing is inferred
    /// from one: the digest a name spells is only what the catalogue is asked
    /// about, and a file is believed for what its bytes hash to. A stand-in
    /// filed anywhere else — by a hand, or by `arrange` — is found by the
    /// pass and by `check`.
    fn read_the_top(&self, catalogue: &mut Catalogue, cache: &C) -> Result<(), StoreError> {
        let operations = self.root.join(OPERATIONS_DIR);
        let entries = match self.files.entries(&operations) {
            Ok(entries) => entries,
            Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(()),
            Err(error) => return Err(StoreError::io(&operations, error)),
        };
        let mut learned = false;
        let mut arrived = false;
        for entry in entries {
            if entry.kind != fs::Kind::File || platform_file(&entry.path) {
                continue;
            }
            let Some(named) = entry
                .path
                .file_name()
                .and_then(|name| name.to_str())
                .and_then(|name| name.strip_suffix(OPERATION_SUFFIX))
                .and_then(|stem| stem.parse::<RevisionId>().ok())
            else {
                continue;
            };
            let relative = entry
                .path
                .strip_prefix(&self.root)
                .unwrap_or(&entry.path)
                .to_path_buf();
            // Filed under its own digest, or — the stand-in `forget` leaves
            // for bytes it destroyed — under the digest of what it forgets.
            let catalogued =
                |id: &RevisionId| catalogue.at(id).is_some_and(|filed| filed.path == relative);
            if catalogued(&named) || catalogue.forgetting(&named).iter().any(catalogued) {
                continue;
            }
            let bytes = match self.files.read(&entry.path) {
                Ok(bytes) => bytes,
                // Listed and then gone: another command moved or destroyed it
                // meanwhile, and a file that is not there brings nothing.
                Err(error) if error.kind() == io::ErrorKind::NotFound => continue,
                Err(error) => return Err(StoreError::io(&entry.path, error)),
            };
            let id = digest(&bytes);
            // Unparsable is `check`'s finding, and a reader that never asks
            // for this digest has no reason to fail over it.
            let Ok(body) = parsed(&bytes, &entry.path) else {
                continue;
            };
            let forgets = body.forgets();
            catalogue.insert(id, self.located(&entry.path, forgets));
            learned = true;
            arrived |= forgets.is_some();
            let mut read = self.read.borrow_mut();
            read.make_room(bytes.len(), self.most);
            match body {
                Body::Operation(document) => {
                    read.operations.insert(id, document);
                }
                Body::Resolution(document) => {
                    read.resolutions.insert(id, document);
                }
                Body::Forgotten(document) => {
                    read.forgotten.insert(id, document);
                }
            }
        }
        // The pass's order: the states derived before the redaction go first,
        // and the catalogue that would stop the next reader seeing it arrive
        // is written after.
        if arrived {
            cache.forget_states();
        }
        if learned {
            cache.keep_catalogue(&catalogue.filings());
        }
        Ok(())
    }

    /// Catalogue the directory, where the cheap catalogue could not answer.
    ///
    /// This is the pass decision 0036 describes: names first, and only the
    /// files the cache cannot account for are read. It is what a `no` costs —
    /// a digest not placed, a writer asking whether these bytes are held —
    /// and it is cheaper than the scan behind it, which reads every document
    /// in the directory. Once per store, since what it builds is kept.
    fn upgrade(&self) -> Result<(), StoreError> {
        if self.walked.get().is_some() {
            return Ok(());
        }
        // Under a bound, what was held makes way for what this parses, which
        // is itself no more than the bound.
        if self.most.is_some() {
            self.read.borrow_mut().let_go();
        }
        let mut pass = catalogue::read(&self.files, &self.root, self.cache.as_ref(), self.most)?;
        self.read.borrow_mut().take(&mut pass);
        let _ = self.walked.set(pass.catalogue);
        Ok(())
    }

    /// The walked catalogue, to take a file out of.
    ///
    /// Walked because a removal has to be removed from the whole of what the
    /// directory holds: a catalogue taken from the cache holds its lines as
    /// text and would go on naming the file. `forget`, `prune` and the
    /// compliance in `receive` are the callers, and each then lets the
    /// catalogue go or empties the cache. A writer adding a file asks
    /// [`Store::catalogue_to_add`] instead, which does not walk (0077).
    fn catalogue_mut(&mut self) -> Result<&mut Catalogue, StoreError> {
        self.upgrade()?;
        Ok(self.walked.get_mut().expect("just catalogued"))
    }

    /// The catalogue this store already holds, for a writer to add to.
    ///
    /// Decision 0077: a writer asks the catalogue it has whether the bytes are
    /// held, and files them where it is not told they are. Whichever
    /// catalogue that is — the walked one where something in this command
    /// paid for a walk, the one taken from the cache otherwise, and a walk
    /// only where neither exists — what is filed is added to it, and kept
    /// when the revision naming it lands.
    fn catalogue_to_add(&mut self) -> Result<&mut Catalogue, StoreError> {
        self.catalogue()?;
        self.unkept.set(true);
        if self.walked.get().is_some() {
            return Ok(self.walked.get_mut().expect("walked"));
        }
        Ok(self.catalogue.get_mut().expect("just catalogued"))
    }

    /// Write the catalogue back to the cache, if a writer added to it.
    ///
    /// [`Store::insert_at`] calls this as each revision lands, which is the
    /// end of every command that files content; it is public for a caller
    /// that files documents with no revision after them and would rather the
    /// next reader did not walk for them. Not calling it costs exactly that:
    /// a reader that cannot place a digest walks `operations/` once, which
    /// reconciles the file. Every failure is ignored, as 0035 ignores every
    /// failure to keep a cache.
    pub fn keep_catalogue(&self) {
        if !self.unkept.replace(false) {
            return;
        }
        if let Some(cache) = &self.cache
            && let Some(catalogue) = self.walked.get().or_else(|| self.catalogue.get())
        {
            cache.keep_catalogue(&catalogue.filings());
        }
    }

    /// One file in `operations/`, read and hashed before it is believed.
    ///
    /// The catalogue says where a digest is; this is what makes that a hint
    /// rather than an authority. A path whose bytes do not hash to the digest
    /// asked for is not the file wanted, whoever renamed or edited it, and it
    /// is refused exactly where decision 0035 refuses a stale cached state.
    ///
    /// The file's length comes back with it, for [`Read::make_room`].
    fn filed_body(&self, id: &RevisionId) -> Result<Option<(Body, usize)>, StoreError> {
        let catalogue = self.catalogue()?;
        let Some(filed) = catalogue.at(id) else {
            return Ok(None);
        };
        if !filed.document {
            return Ok(None);
        }
        let path = self.root.join(&filed.path);
        let bytes = match self.files.read(&path) {
            Ok(bytes) => bytes,
            // A file the catalogue named and the directory has since lost is
            // a file this store does not hold. The walk finds that on the
            // next open; nothing here has to fail over it.
            Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(error) => return Err(StoreError::io(&path, error)),
        };
        if digest(&bytes) != *id {
            return Ok(None);
        }
        Ok(Some((parsed(&bytes, &path)?, bytes.len())))
    }

    /// Read one digest, holding what came back for the rest of this command.
    fn read_body(&self, id: &RevisionId) -> Result<(), StoreError> {
        {
            let read = self.read.borrow();
            if read.operations.contains_key(id)
                || read.resolutions.contains_key(id)
                || read.forgotten.contains_key(id)
                || read.absent.contains(id)
            {
                return Ok(());
            }
        }
        // Read with nothing borrowed: `filed_body` reads the filesystem, and
        // a borrow held across it would be a borrow held across a call that
        // can ask this store questions of its own.
        let mut body = self.filed_body(id)?;
        // A digest the catalogue files as a payload is not a document, and
        // that is the catalogue answering rather than failing to: decision
        // 0032 lets a `keep` count into a payload's lines, so every merge
        // that kept lines of a file as it arrived asks this of a payload.
        // Believed as any filing is, by hashing the file it names, and a hit
        // proves itself (0049): the directory is walked for a digest nothing
        // places, and this one is placed.
        if body.is_none() && self.files_as_a_payload(id)? {
            let mut read = self.read.borrow_mut();
            read.absent.insert(*id);
            read.whole.insert(*id);
            return Ok(());
        }
        // The catalogue could not produce it. That is an undelivered document
        // most of the time and a catalogue somebody edited the rest of it,
        // and the two are told apart by looking — which decision 0003
        // requires, since a cache that turns a held document into a missing
        // one has changed an answer.
        if body.is_none() {
            // The pass over the directory first: it reads only what the cache
            // could not place, where the scan behind it reads everything.
            self.upgrade()?;
            body = self.filed_body(id)?;
        }
        // The pass may place as a payload what the held catalogue placed
        // nowhere, or at a path that no longer hashes to it. One that still
        // does not hash goes on to the scan.
        if body.is_none() && self.files_as_a_payload(id)? {
            let mut read = self.read.borrow_mut();
            read.absent.insert(*id);
            read.whole.insert(*id);
            return Ok(());
        }
        if body.is_none() {
            self.scan(id)?;
            let read = self.read.borrow();
            if read.operations.contains_key(id)
                || read.resolutions.contains_key(id)
                || read.forgotten.contains_key(id)
            {
                return Ok(());
            }
            drop(read);
            body = self.filed_body(id)?;
        }
        let mut read = self.read.borrow_mut();
        if let Some((_, width)) = &body {
            read.make_room(*width, self.most);
        }
        match body.map(|(body, _)| body) {
            Some(Body::Operation(document)) => {
                read.operations.insert(*id, document);
            }
            Some(Body::Resolution(document)) => {
                read.resolutions.insert(*id, document);
            }
            Some(Body::Forgotten(document)) => {
                read.forgotten.insert(*id, document);
            }
            None => {
                read.absent.insert(*id);
            }
        }
        Ok(())
    }

    /// Whether the catalogue files this digest under a name that claims no
    /// grammar, at a path whose bytes are that digest.
    ///
    /// The same bytes may also sit under a name that does claim one, and the
    /// catalogue holds a digest once, at the first path in walk order. Where
    /// that first path is the payload, this says payload.
    fn files_as_a_payload(&self, id: &RevisionId) -> Result<bool, StoreError> {
        let Some(filed) = self.catalogue()?.at(id) else {
            return Ok(false);
        };
        if filed.document {
            return Ok(false);
        }
        let path = self.root.join(&filed.path);
        Ok(crate::fs::digest_of(&self.files, &path).ok() == Some(*id))
    }

    /// Read every document in `operations/`, once, because the catalogue
    /// could not answer something.
    ///
    /// Tolerant where [`Store::read_all`] refuses: a file that will not parse
    /// is a document this store does not hold, which is what a reader needs
    /// and what `check` reports by name. What this restores is decision
    /// 0003's promise — a catalogue that is missing, stale or wrong costs
    /// time, never an answer.
    ///
    /// `wanted` is the digest it is for. A store with a bound on what it holds
    /// ([`Store::holding`]) keeps that document alone, so it scans again for
    /// the next digest nothing places. Either way what forgets what is learned
    /// whole.
    fn scan(&self, wanted: &RevisionId) -> Result<(), StoreError> {
        if self.scanned.replace(true) && self.most.is_none() {
            return Ok(());
        }
        for path in files_claiming(&self.files, &self.root, OPERATIONS_DIR, &OPERATION_SUFFIXES)? {
            let Ok(bytes) = self.files.read(&path) else {
                continue;
            };
            let id = digest(&bytes);
            let keep = self.most.is_none() || id == *wanted;
            let mut read = self.read.borrow_mut();
            if format::is_forgotten_payload(&bytes) {
                if let Ok(document) = ForgottenPayload::parse(&bytes) {
                    let standing = read.forgetting.entry(document.forgets).or_default();
                    if !standing.contains(&id) {
                        standing.push(id);
                    }
                    read.forgotten.insert(id, document);
                    read.absent.remove(&id);
                }
            } else if format::is_resolution(&bytes) {
                if let Ok(document) = ResolutionDocument::parse(&bytes) {
                    if let Some(target) = document.forgets {
                        let standing = read.forgetting.entry(target).or_default();
                        if !standing.contains(&id) {
                            standing.push(id);
                        }
                    }
                    if keep {
                        read.make_room(bytes.len(), self.most);
                        read.resolutions.insert(id, document);
                    }
                    read.absent.remove(&id);
                }
            } else if let Ok(document) = OperationDocument::parse(&bytes) {
                if let Some(target) = document.forgets {
                    let standing = read.forgetting.entry(target).or_default();
                    if !standing.contains(&id) {
                        standing.push(id);
                    }
                }
                if keep {
                    read.make_room(bytes.len(), self.most);
                    read.operations.insert(id, document);
                }
                read.absent.remove(&id);
            }
        }
        Ok(())
    }

    /// Where a payload is, having read the directory because the catalogue
    /// could not say. [`Store::scan`]'s rule, for the files with no grammar.
    fn scan_for_payload(&self, id: &RevisionId) -> Result<Option<PathBuf>, StoreError> {
        for path in payload_files(&self.files, &self.root)? {
            // Decision 0043: this is a search, and every file but one of them
            // is being asked a question and then put down again. Nothing is
            // read into memory at all — decision 0067 — because the answer
            // wanted here is a path, and the hash that finds it is the same
            // hash that verifies it.
            let Ok(found) = crate::fs::digest_of(&self.files, &path) else {
                continue;
            };
            if found == *id {
                return Ok(Some(path));
            }
        }
        Ok(None)
    }

    /// One operation document by digest.
    pub fn operation(&self, id: &RevisionId) -> Result<Option<OperationDocument>, StoreError> {
        self.read_body(id)?;
        Ok(self.read.borrow().operations.get(id).cloned())
    }

    /// The forgetting documents standing in for bytes this store still holds.
    ///
    /// Decision 0014 destroys the original when a forgetting document is
    /// complied with, so holding those bytes — read, and hashed to the digest
    /// asked for — is this store saying it has complied with none. Asking the
    /// directory to confirm that would be a pass over it on every content
    /// read, and a store holding an original beside a document that forgets
    /// it is the state `check` reports as `Resurrected`. The one way into
    /// that state without a hand in it is a sync, and decision 0079's look at
    /// the top of `operations/` is what lets this answer see what one brought.
    fn stand_ins_beside(&self, named: &RevisionId) -> Result<Vec<OperationDocument>, StoreError> {
        let mut documents = Vec::new();
        for id in self.standing(named)? {
            if let Some(document) = self.operation(&id)?
                && document.forgets == Some(*named)
            {
                documents.push(document);
            }
        }
        Ok(documents)
    }

    /// Which digests forget `target`, as this store already knows it.
    ///
    /// A pass over the directory has answered this for every digest at once
    /// and is the better answer, because it was read rather than believed.
    /// Where no pass has happened the catalogue's account stands, which is
    /// decision 0036's one unread claim.
    ///
    /// In digest order, whatever order they were listed or arrived in. With
    /// the original destroyed, the first is the shape `format::stand_in`
    /// reads the rest into, so two stand-ins that disagree about it are read
    /// alike by every store holding both — and alike by `check`, which reads
    /// them in this order too.
    fn standing(&self, target: &RevisionId) -> Result<Vec<RevisionId>, StoreError> {
        let mut standing = if self.scanned.get() {
            self.read
                .borrow()
                .forgetting
                .get(target)
                .cloned()
                .unwrap_or_default()
        } else {
            self.catalogue()?.forgetting(target).to_vec()
        };
        if let Some(found) = self.read.borrow().beside.get(target)
            && !standing.contains(found)
        {
            standing.push(*found);
        }
        standing.sort_unstable();
        Ok(standing)
    }

    /// Whether *nothing stands in for this* still has to be read from the
    /// directory: no scan has answered it, and the store has not hashed the
    /// digest's own bytes as a payload it holds (decision 0049).
    fn absence_unread(&self, target: &RevisionId) -> bool {
        !self.scanned.get() && !self.read.borrow().whole.contains(target)
    }

    /// Every held forgetting document standing in for `target`.
    ///
    /// Decision 0014: a revision's `edit` line still names the destroyed
    /// digest, and a reader that cannot find it looks for a document that
    /// says it `forgets` it. Which documents those are is what the catalogue
    /// holds and 0036 says why it may be believed.
    pub fn forgetting(&self, target: &RevisionId) -> Result<Vec<OperationDocument>, StoreError> {
        let mut standing = self.standing(target)?;
        // *Nothing stands in for this* is the one answer a catalogue taken
        // from the cache alone must not give. Where a digest is is a claim the
        // reader checks by hashing what it finds; that a digest is forgotten
        // by nothing is a claim about every other file in the directory, and
        // only reading them says so. This is reached when a document or a
        // payload was not found, which has already paid for that pass — and
        // where it has not, an absence is worth one.
        if standing.is_empty() && self.absence_unread(target) {
            self.upgrade()?;
            standing = self.standing(target)?;
        }
        let mut documents = Vec::new();
        for id in standing {
            // Read, hashed, parsed — and then asked again what it forgets.
            // The catalogue said so, and this is the document itself saying
            // it: a catalogue that named the wrong file cannot make a reader
            // treat an ordinary document as a redaction.
            if let Some(document) = self.operation(&id)?
                && document.forgets == Some(*target)
            {
                documents.push(document);
            }
        }
        Ok(documents)
    }

    /// The document a reader consumes for one digest.
    ///
    /// The original where the store holds it, with decision 0014's union rule
    /// folded over every forgetting document that names it: an item is
    /// forgotten if any of them forgets it. `None` when the store holds
    /// neither the document nor anything standing in for it.
    pub fn effective_operation(
        &self,
        named: &RevisionId,
    ) -> Result<Option<OperationDocument>, StoreError> {
        let held = self.operation(named)?;
        // Decision 0014 destroys the original when a forgetting document is
        // complied with, so holding those bytes — read, and hashed to the
        // digest asked for — is this store saying it has complied with none.
        // Asking the directory to confirm that would be a full pass on every
        // content read, and `check` is where a store holding both at once is
        // reported.
        let standing = if held.is_some() {
            self.stand_ins_beside(named)?
        } else {
            self.forgetting(named)?
        };
        Ok(crate::format::stand_in(
            held.as_ref(),
            &standing.iter().collect::<Vec<_>>(),
        ))
    }

    /// The content document one digest names, in whichever grammar it is
    /// written.
    ///
    /// Decision 0032: an `edit` line names either grammar, so this is what a
    /// consumer of an `edit` digest asks. [`Store::operation`] and
    /// [`Store::resolution`] each answer half of it, and are for the caller
    /// that has already established which half it is holding — a caller that
    /// asks one of them about an arbitrary `edit` digest gets `None` for a
    /// document this store is holding perfectly well.
    pub fn body(&self, named: &RevisionId) -> Result<Option<Body>, StoreError> {
        self.read_body(named)?;
        let read = self.read.borrow();
        if let Some(document) = read.resolutions.get(named) {
            return Ok(Some(Body::Resolution(document.clone())));
        }
        if let Some(document) = read.forgotten.get(named) {
            return Ok(Some(Body::Forgotten(*document)));
        }
        Ok(read.operations.get(named).cloned().map(Body::Operation))
    }

    /// Why a payload this store cannot produce is not here.
    ///
    /// Decisions 0066 and 0067 meet at this method. [`Store::content_at`]
    /// names a payload rather than reading one (0067): what a revision *said*
    /// about a file of bytes is `bytes <file> <digest>`, and whether this
    /// replica happens to hold those bytes is a different question with a
    /// different answer. 0066 is that answer's two halves — an absence still
    /// arriving, and an absence somebody made — and a person told "not here
    /// yet" about bytes that will never be here again has been told the wrong
    /// thing.
    ///
    /// So whoever wanted the bytes asks this, once, rather than each caller
    /// assembling the distinction out of [`Store::forgotten_payload`] and
    /// getting it subtly different. Call it only where the payload is known to
    /// be absent: it reports why, and does not check that it is.
    pub fn absent_payload(
        &self,
        payload: &RevisionId,
        named_by: &RevisionId,
    ) -> Result<MaterialiseError, StoreError> {
        Ok(match self.forgotten_payload(payload)? {
            Some(document) => MaterialiseError::ForgottenPayload {
                payload: *payload,
                by: document.id(),
                length: document.length,
            },
            None => MaterialiseError::MissingPayload {
                payload: *payload,
                named_by: *named_by,
            },
        })
    }

    /// What stands in for a payload whose bytes were destroyed, if anything
    /// here does.
    ///
    /// Decision 0066, and [`Store::forgetting`]'s question asked of the third
    /// grammar: a revision's `bytes` line still names the payload's digest,
    /// and a reader that cannot find those bytes looks for a document that
    /// says it `forgets` them. Where several stand for one payload — two
    /// replicas that redacted the same photograph — they say the same thing
    /// and are the same file, so the first is the answer.
    pub fn forgotten_payload(
        &self,
        target: &RevisionId,
    ) -> Result<Option<ForgottenPayload>, StoreError> {
        let mut standing = self.standing(target)?;
        // *Nothing stands in for this* is the one answer a catalogue taken
        // from the cache alone must not give, for the reason
        // [`Store::forgetting`] states at length.
        if standing.is_empty() && self.absence_unread(target) {
            self.upgrade()?;
            standing = self.standing(target)?;
        }
        for id in standing {
            self.read_body(&id)?;
            let found = self.read.borrow().forgotten.get(&id).copied();
            // The catalogue said which document forgets this; the document
            // itself is what confirms it, so a catalogue naming the wrong
            // file cannot make a reader treat anything as a redaction.
            if let Some(document) = found
                && document.forgets == *target
            {
                return Ok(Some(document));
            }
        }
        Ok(None)
    }

    /// Every held forgetting resolution standing in for `target`.
    ///
    /// [`Store::forgetting`]'s question, asked of the second grammar. The two
    /// are kept apart rather than merged because a stand-in must have the
    /// shape of what it stands in for, and the grammars have no shape in
    /// common: an operation document that claimed to forget a resolution
    /// would be set aside by `stand_in` and reported by `check`.
    pub fn forgetting_resolution(
        &self,
        target: &RevisionId,
    ) -> Result<Vec<ResolutionDocument>, StoreError> {
        let mut standing = self.standing(target)?;
        // *Nothing stands in for this* is the answer no cheap catalogue may
        // give, for the reason [`Store::forgetting`] states.
        if standing.is_empty() && self.absence_unread(target) {
            self.upgrade()?;
            standing = self.standing(target)?;
        }
        let mut documents = Vec::new();
        for id in standing {
            if let Some(document) = self.resolution(&id)?
                && document.forgets == Some(*target)
            {
                documents.push(document);
            }
        }
        Ok(documents)
    }

    /// The content document a reader consumes for one digest, in whichever
    /// grammar answers.
    ///
    /// [`Store::body`] with decision 0014 folded in: the original where the
    /// store holds it, redactions applied, and where it does not, whatever
    /// stands in for it. This is what every reader of an `edit` digest wants,
    /// and asking it *here* rather than one grammar at a time is what keeps
    /// decision 0049's bargain — holding the bytes is this store saying it has
    /// complied with nothing about them, so a hit costs no walk, and a miss
    /// costs exactly one for both grammars rather than one apiece.
    pub fn effective_body(&self, named: &RevisionId) -> Result<Option<Body>, StoreError> {
        match self.body(named)? {
            Some(Body::Operation(held)) => {
                let standing = self.stand_ins_beside(named)?;
                return Ok(crate::format::stand_in(
                    Some(&held),
                    &standing.iter().collect::<Vec<_>>(),
                )
                .map(Body::Operation));
            }
            Some(Body::Resolution(held)) => {
                let standing = self.resolutions_beside(named)?;
                return Ok(crate::format::stand_in_resolution(
                    Some(&held),
                    &standing.iter().collect::<Vec<_>>(),
                )
                .map(Body::Resolution));
            }
            // Decision 0066's document is the redaction rather than something
            // a redaction stands in for, and there is nothing in it to
            // destroy: it holds a digest and a count.
            Some(Body::Forgotten(held)) => return Ok(Some(Body::Forgotten(held))),
            None => {}
        }
        // Nothing held, which is the absence that costs the pass. `forgetting`
        // pays for it, and the resolution question below finds the catalogue
        // already walked.
        let standing = self.forgetting(named)?;
        if !standing.is_empty() {
            return Ok(
                crate::format::stand_in(None, &standing.iter().collect::<Vec<_>>())
                    .map(Body::Operation),
            );
        }
        let standing = self.forgetting_resolution(named)?;
        Ok(
            crate::format::stand_in_resolution(None, &standing.iter().collect::<Vec<_>>())
                .map(Body::Resolution),
        )
    }

    /// The forgetting resolutions standing in for bytes this store still
    /// holds. [`Store::stand_ins_beside`]'s counterpart, for 0049's reason.
    fn resolutions_beside(
        &self,
        named: &RevisionId,
    ) -> Result<Vec<ResolutionDocument>, StoreError> {
        let mut beside = Vec::new();
        for id in self.standing(named)? {
            if let Some(document) = self.resolution(&id)?
                && document.forgets == Some(*named)
            {
                beside.push(document);
            }
        }
        Ok(beside)
    }

    /// The resolution a reader consumes for one digest, or `None` where the
    /// digest names the other grammar.
    ///
    /// [`Store::effective_operation`]'s counterpart, and a filter over
    /// [`Store::effective_body`] so a miss is paid for once.
    pub fn effective_resolution(
        &self,
        named: &RevisionId,
    ) -> Result<Option<ResolutionDocument>, StoreError> {
        Ok(match self.effective_body(named)? {
            Some(Body::Resolution(document)) => Some(document),
            _ => None,
        })
    }

    /// One resolution document, if the digest names one.
    ///
    /// Decision 0032: an `edit` line names either grammar, and this is how a
    /// caller asks which one it named.
    pub fn resolution(&self, named: &RevisionId) -> Result<Option<ResolutionDocument>, StoreError> {
        self.read_body(named)?;
        Ok(self.read.borrow().resolutions.get(named).cloned())
    }

    /// Every resolution document, in digest order.
    ///
    /// Reads the whole directory, because that is the question, and reads it
    /// *itself* rather than through the catalogue. A caller asking what the
    /// directory holds is asking about the directory: a document a person has
    /// edited in place is one this must refuse over rather than pass by, and
    /// only reading it can tell. A caller that wants one document asks for it
    /// by digest and pays for one file.
    pub fn resolutions(&self) -> Result<BTreeMap<RevisionId, ResolutionDocument>, StoreError> {
        let mut found = BTreeMap::new();
        for (id, body) in self.bodies()? {
            if let Body::Resolution(document) = body {
                found.insert(id, document);
            }
        }
        Ok(found)
    }

    /// Every operation document, in digest order.
    ///
    /// Reads the whole directory, for the reason [`Store::resolutions`] does.
    pub fn operations(&self) -> Result<BTreeMap<RevisionId, OperationDocument>, StoreError> {
        let mut found = BTreeMap::new();
        for (id, body) in self.bodies()? {
            if let Body::Operation(document) = body {
                found.insert(id, document);
            }
        }
        Ok(found)
    }

    /// Every content document in `operations/`, in digest order, in whichever
    /// grammar each is written.
    ///
    /// What [`Store::body`] is to one digest, this is to the directory: a
    /// caller whose question is "what does this store hold?" — copying it,
    /// counting it, checking it — is asking about both grammars, and the two
    /// filters above are for the caller that means one of them.
    pub fn bodies(&self) -> Result<BTreeMap<RevisionId, Body>, StoreError> {
        Ok(self.read_all()?.into_iter().collect())
    }

    /// Read and parse every document in `operations/`, in both grammars.
    ///
    /// The pass the catalogue exists to avoid, kept for the callers whose
    /// question is the directory rather than a digest — `check`, `prune`, and
    /// receiving — and refusing over a file that does not parse, wherever the
    /// catalogue would have quietly not found it.
    fn read_all(&self) -> Result<Vec<(RevisionId, Body)>, StoreError> {
        let mut found = Vec::new();
        for path in files_claiming(&self.files, &self.root, OPERATIONS_DIR, &OPERATION_SUFFIXES)? {
            let bytes = self
                .files
                .read(&path)
                .map_err(|error| StoreError::io(&path, error))?;
            // Decisions 0032 and 0066: three grammars share the suffix, and
            // the bytes say which one they are held to.
            found.push((digest(&bytes), parsed(&bytes, &path)?));
        }
        Ok(found)
    }

    /// Which file holds one payload, verified, or `None` if nothing has
    /// delivered it.
    ///
    /// Decision 0017: a payload carries no format of its own, so there is
    /// nothing to parse and nothing that can be malformed. The only claim it
    /// makes is its digest, and that claim is what finds it here — hashed
    /// before it is believed, exactly as every other lookup through the
    /// catalogue is, and by decision 0067 hashed *in pieces*, so that finding
    /// a video costs a buffer rather than the video.
    ///
    /// This is the primitive every streamed payload read is built on, and it
    /// is what lets such a read still verify before it hands anything over:
    /// the file is hashed here, and only then are its bytes given to anybody.
    /// [`Store::payload`], which wants the bytes whole anyway, hashes the
    /// bytes it read instead.
    ///
    /// `None`, too, for bytes something here forgets: decision 0079 makes a
    /// payload's stand-in beat the payload wherever both are held, as an
    /// operation document's does, so the bytes a sync brought back are not
    /// handed to anybody.
    pub fn payload_file(&self, id: &RevisionId) -> Result<Option<PathBuf>, StoreError> {
        let Some(path) = self.held_payload_file(id)? else {
            return Ok(None);
        };
        if self.forgotten_beside(id, &path)? {
            return Ok(None);
        }
        Ok(Some(path))
    }

    /// Whether something this store holds forgets the payload whose bytes
    /// are at `path`.
    ///
    /// Decision 0079. What the catalogue or a pass already knows is asked
    /// first, and then the one place `forget` files a payload's stand-in: the
    /// payload's own name with the document suffix after it. A file there is
    /// read, hashed and parsed before it is believed, and a miss there proves
    /// nothing — it is where the store's writer would have put one, not the
    /// only place one can be — so a miss is not an absence, and nothing walks
    /// the directory for one. Holding the bytes is still 0049's answer to
    /// every question this does not ask.
    fn forgotten_beside(&self, id: &RevisionId, path: &Path) -> Result<bool, StoreError> {
        for standing in self.standing(id)? {
            self.read_body(&standing)?;
            if self
                .read
                .borrow()
                .forgotten
                .get(&standing)
                .is_some_and(|document| document.forgets == *id)
            {
                return Ok(true);
            }
        }
        let mut beside = path.as_os_str().to_owned();
        beside.push(OPERATION_SUFFIX);
        let beside = PathBuf::from(beside);
        if !self.file_stands_at(&beside)? {
            return Ok(false);
        }
        let bytes = match self.files.read(&beside) {
            Ok(bytes) => bytes,
            Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(false),
            Err(error) => return Err(StoreError::io(&beside, error)),
        };
        if !format::is_forgotten_payload(&bytes) {
            return Ok(false);
        }
        let Ok(document) = ForgottenPayload::parse(&bytes) else {
            return Ok(false);
        };
        if document.forgets != *id {
            return Ok(false);
        }
        let found = digest(&bytes);
        let mut read = self.read.borrow_mut();
        read.forgotten.insert(found, document);
        read.beside.insert(*id, found);
        Ok(true)
    }

    /// Whether a file stands at `path`, for [`Store::forgotten_beside`].
    ///
    /// Asked of the directory one name at a time until [`LISTED_AFTER`] of
    /// them have been asked, and of one listing of it from then on. The
    /// listing is names and kinds, taken once and held until this store
    /// writes or destroys something there, so the answer is the directory's
    /// either way and only how many times it was asked differs.
    fn file_stands_at(&self, path: &Path) -> Result<bool, StoreError> {
        let look = || match self.files.look(path) {
            Ok(kind) => Ok(kind == Some(fs::Kind::File)),
            Err(error) => Err(StoreError::io(path, error)),
        };
        let (Some(directory), Some(name)) = (path.parent(), path.file_name()) else {
            return look();
        };
        {
            let mut read = self.read.borrow_mut();
            match read.looked.get_mut(directory) {
                Some(Looked::Listed(names)) => return Ok(names.contains(name)),
                Some(Looked::Asked(asked)) if *asked < LISTED_AFTER => {
                    *asked += 1;
                    drop(read);
                    return look();
                }
                Some(Looked::Asked(_)) => {}
                None => {
                    read.looked
                        .insert(directory.to_path_buf(), Looked::Asked(1));
                    drop(read);
                    return look();
                }
            }
        }
        let names: HashSet<_> = match self.files.entries(directory) {
            Ok(entries) => entries
                .into_iter()
                .filter(|entry| entry.kind == fs::Kind::File)
                .filter_map(|entry| entry.path.file_name().map(ToOwned::to_owned))
                .collect(),
            // A directory that will not list is asked one name at a time.
            Err(_) => return look(),
        };
        let stands = names.contains(name);
        self.read
            .borrow_mut()
            .looked
            .insert(directory.to_path_buf(), Looked::Listed(names));
        Ok(stands)
    }

    /// Which file holds one payload's bytes, verified, whatever forgets them.
    fn held_payload_file(&self, id: &RevisionId) -> Result<Option<PathBuf>, StoreError> {
        if let Some(filed) = self.catalogue()?.at(id)
            && !filed.document
        {
            let path = self.root.join(&filed.path);
            match crate::fs::digest_of(&self.files, &path) {
                Ok(found) if found == *id => return Ok(Some(path)),
                Ok(_) => {}
                Err(error) if error.kind() == io::ErrorKind::NotFound => {}
                Err(error) => return Err(StoreError::io(&path, error)),
            }
        }
        // The catalogue could not produce it, so the directory is asked —
        // decision 0003's promise, kept for the files that carry no grammar.
        self.scan_for_payload(id)
    }

    /// One payload's bytes, or `None` if nothing has delivered it.
    ///
    /// Every byte of it in memory at once, which is what a caller that means
    /// to parse or compare the whole thing needs and what a caller writing it
    /// somewhere should not pay: [`Store::payload_in_pieces`] and
    /// [`Store::copy_payload_to`] are the same content without the buffer.
    pub fn payload(&self, id: &RevisionId) -> Result<Option<Vec<u8>>, StoreError> {
        // Where the catalogue says it is, the file is read once and the bytes
        // read are the bytes hashed: finding it with [`Store::payload_file`]
        // and then reading it would open and hash every payload twice, and a
        // `status` asks for thousands.
        if let Some(filed) = self.catalogue()?.at(id)
            && !filed.document
        {
            let path = self.root.join(&filed.path);
            match self.files.read(&path) {
                Ok(bytes) if digest(&bytes) == *id => {
                    // Decision 0079, as [`Store::payload_file`] asks it.
                    if self.forgotten_beside(id, &path)? {
                        return Ok(None);
                    }
                    return Ok(Some(bytes));
                }
                Ok(_) => {}
                Err(error) if error.kind() == io::ErrorKind::NotFound => {}
                Err(error) => return Err(StoreError::io(&path, error)),
            }
        }
        let Some(path) = self.scan_for_payload(id)? else {
            return Ok(None);
        };
        if self.forgotten_beside(id, &path)? {
            return Ok(None);
        }
        let bytes = self
            .files
            .read(&path)
            .map_err(|error| StoreError::io(&path, error))?;
        // Hashed again, because the read above is a second look at a file the
        // scan only measured, and a payload's whole claim is its digest.
        Ok((digest(&bytes) == *id).then_some(bytes))
    }

    /// One payload's bytes, handed over in pieces, without holding them.
    ///
    /// Decision 0067. `each` is called with the payload's bytes in order, and
    /// concatenating them gives exactly [`Store::payload`]'s answer. `false`
    /// means nothing has delivered this payload, and nothing was fed.
    ///
    /// **Verified before a byte is handed over.** The file is found by hashing
    /// it ([`Store::payload_file`]) and only then read, so a caller streaming a
    /// photograph to a pipe is not shown content that failed the one claim a
    /// payload makes. What is paid for that is a second pass over the file,
    /// which is a read and never a buffer.
    pub fn payload_in_pieces(
        &self,
        id: &RevisionId,
        each: &mut dyn FnMut(&[u8]) -> io::Result<()>,
    ) -> Result<bool, StoreError> {
        let Some(path) = self.payload_file(id)? else {
            return Ok(false);
        };
        let mut refused = None;
        let streamed = self
            .files
            .read_in_pieces(&path, &mut |piece| {
                if refused.is_none()
                    && let Err(error) = each(piece)
                {
                    refused = Some(error);
                }
            })
            .map_err(|error| StoreError::io(&path, error))?;
        if let Some(error) = refused {
            return Err(StoreError::io(&path, error));
        }
        if streamed.is_none() {
            let bytes = self
                .files
                .read(&path)
                .map_err(|error| StoreError::io(&path, error))?;
            each(&bytes).map_err(|error| StoreError::io(&path, error))?;
        }
        Ok(true)
    }

    /// Copy one payload straight to a destination path, without holding it.
    ///
    /// Decision 0067's read half, for the caller that wants the bytes in a
    /// file rather than in its hands — `update` writing a photograph into a
    /// folder, an export laying one out. `false` means nothing has delivered
    /// this payload, and nothing was written.
    ///
    /// Verified before it lands, twice over: the source is found by hashing it,
    /// and the copy hashes again as it passes, so a destination that appears
    /// holds the digest that was asked for.
    pub fn copy_payload_to<G: Filesystem + ?Sized>(
        &self,
        id: &RevisionId,
        files: &G,
        to: &Path,
    ) -> Result<bool, StoreError> {
        let Some(from) = self.payload_file(id)? else {
            return Ok(false);
        };
        let mut found = None;
        crate::fs::write_from_pieces(files, to, &mut |into| {
            let copied = crate::fs::hand_over(&self.files, &from, into)?;
            found = Some(copied);
            if copied != *id {
                // Refused at the last piece, which decision 0067 makes
                // [`crate::fs::write_from_pieces`] answer by leaving the
                // destination exactly as it stood.
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("{} holds {copied} rather than {id}", from.display()),
                ));
            }
            Ok(())
        })
        .map_err(|error| StoreError::io(to, error))?;
        Ok(true)
    }

    /// Whether this store holds a payload it could hand over: bytes that
    /// hash to the digest, which nothing here forgets.
    ///
    /// [`Store::payload_file`] answers the same for one digest, and a miss
    /// there is a search that hashes every payload the store holds. That is
    /// the right price for one file and the wrong one for a question asked of
    /// every file of bytes in a tree. This pays the walk [`Store::payloads`]
    /// pays, once per command, and takes a digest the walk did not place as
    /// one the store does not hold.
    ///
    /// A digest it did place is hashed where it was placed. Decision 0036
    /// believes a catalogue about which paths there are and never about what
    /// a path holds, and a `true` here is what `update` destroys a folder's
    /// copy on: a payload damaged in place, or a path a sync filled with
    /// other bytes, is not held.
    pub fn holds_payload(&self, id: &RevisionId) -> Result<bool, StoreError> {
        if let Some(held) = self.read.borrow().held.get(id) {
            return Ok(*held);
        }
        self.upgrade()?;
        let held = match self.catalogue()?.at(id).filter(|filed| !filed.document) {
            None => false,
            Some(filed) => {
                let path = self.root.join(&filed.path);
                match crate::fs::digest_of(&self.files, &path) {
                    Ok(found) => found == *id && !self.forgotten_beside(id, &path)?,
                    Err(error) if error.kind() == io::ErrorKind::NotFound => false,
                    Err(error) => return Err(StoreError::io(&path, error)),
                }
            }
        };
        self.read.borrow_mut().held.insert(*id, held);
        Ok(held)
    }

    /// How many bytes a payload holds, counted from the bytes, or `None` where
    /// this store does not hold them.
    ///
    /// Decision 0107. A `bytes` line written before sizes were states none,
    /// and a revision stating that payload again has to state one: this is
    /// where it comes from. The bytes counted are the bytes hashed, so the
    /// number describes the payload the digest names. Nothing is guessed for
    /// a payload held elsewhere or forgotten.
    pub fn payload_size(&self, id: &RevisionId) -> Result<Option<u64>, StoreError> {
        let mut size = 0u64;
        let held = self.payload_in_pieces(id, &mut |piece| {
            size += piece.len() as u64;
            Ok(())
        })?;
        Ok(held.then_some(size))
    }

    /// The size of the payload a tree entry settles on: the one its `bytes`
    /// line states, or the one counted from the bytes where the line states
    /// none and this store holds them (decision 0107).
    pub fn entry_size(&self, entry: &crate::tree::Entry) -> Result<Option<u64>, StoreError> {
        match (entry.size, entry.payload) {
            (Some(size), _) => Ok(Some(size)),
            (None, Some(payload)) => self.payload_size(&payload),
            (None, None) => Ok(None),
        }
    }

    /// Whether bytes a revision names are held elsewhere: this store does not
    /// hold them, and nothing here forgets them.
    ///
    /// The proposal *Bytes held elsewhere*. Such bytes were never delivered
    /// here or were let go of, and a folder without them is not a person
    /// deleting them — so `record` does not drop the file, `update` leaves
    /// the path without one, and `status` says so. Bytes somebody forgot are
    /// not elsewhere (decision 0066): nothing holds them.
    pub fn held_elsewhere(&self, id: &RevisionId) -> Result<bool, StoreError> {
        if self.holds_payload(id)? {
            return Ok(false);
        }
        Ok(self.forgotten_payload(id)?.is_none() && self.forgetting(id)?.is_empty())
    }

    /// Where every payload sits, by digest.
    ///
    /// Catalogues the directory the first time it is asked and remembers the
    /// answer, so a command that never reads content never reads a payload.
    pub fn payloads(&self) -> Result<BTreeMap<RevisionId, PathBuf>, StoreError> {
        // Every payload here, which is a question about the directory rather
        // than about one digest: a catalogue taken from the cache is believed
        // about where a digest is and never about what the whole of it holds,
        // so this is one of the callers that pays for the pass.
        self.upgrade()?;
        Ok(self
            .catalogue()?
            .iter()
            .filter(|(_, filed)| !filed.document)
            .map(|(id, filed)| (*id, self.root.join(&filed.path)))
            .collect())
    }

    /// Let go of the catalogue and everything read through it.
    ///
    /// Called where the store destroys or renames files: the paths may just
    /// have gone, and a catalogue that outlived what it points at would
    /// answer for them.
    ///
    /// A walked catalogue is written back first. Every such writer has taken
    /// what it destroyed or moved out of the walked one, and the cache still
    /// names it: a path the cache went on naming would be believed, by the
    /// next pass, to hold what it held before, whatever a later writer filed
    /// there — `arrange` moving a payload onto the name of one `prune` took.
    fn forget_catalogue(&mut self) {
        if let Some(cache) = &self.cache
            && let Some(walked) = self.walked.get()
        {
            cache.keep_catalogue(&walked.filings());
        }
        self.catalogue.take();
        self.walked.take();
        self.read.borrow_mut().clear();
        // What was read is gone, and with it everything a full pass found:
        // which stand-ins there are is asked of the directory again, not of
        // a map that has just been emptied.
        self.scanned.set(false);
    }

    /// Where a file just written sits, as the catalogue records it.
    ///
    /// Relative to the root, because that is what a catalogue holds and what
    /// makes one portable between a store and a copy of it.
    fn located(&self, path: &Path, forgets: Option<RevisionId>) -> catalogue::Located {
        catalogue::Located {
            path: path.strip_prefix(&self.root).unwrap_or(path).to_path_buf(),
            forgets,
            document: true,
        }
    }

    /// Every revision `head` descends from, itself included, each beside its
    /// digest.
    ///
    /// A DAG rather than a chain: merging is what decides the rest, and it
    /// needs the whole ancestry to know what is concurrent with what.
    ///
    /// The digest comes back with the document because the store already has
    /// it — a document is filed under the digest of the bytes it was read
    /// from, so returning the document alone would make every caller recompute
    /// what the map key already says, and
    /// [`RevisionDocument::id`](crate::format::RevisionDocument::id) costs a
    /// re-serialisation of the whole document.
    pub fn reachable(
        &self,
        head: &RevisionId,
    ) -> Result<Vec<(RevisionId, &RevisionDocument)>, MaterialiseError> {
        self.reachable_from(&[*head])
    }

    /// The revisions whose statement of `file`'s content still stands at
    /// `at`.
    ///
    /// Decision 0097. A statement is a `text`, `edit` or `bytes` line for the
    /// file, at `at` or in its ancestry, and it stands where no other such
    /// statement there descends from it. In a history where one line of work
    /// last changed the file that is one revision, and its `when` says when
    /// the file was last changed as `at` sees it — which is what a caller
    /// choosing between a merge's parents by recency asks of each parent.
    /// Several is `at`'s own ancestry still disagreeing about the file; none
    /// is a file nothing at or before `at` stated.
    ///
    /// A walk of `at`'s ancestry, every time: it is asked at a merge, about
    /// the few files the parents contest, and nothing is kept.
    pub fn stated_by(
        &self,
        at: &RevisionId,
        file: &FileId,
    ) -> Result<Vec<RevisionId>, MaterialiseError> {
        let stating: BTreeSet<RevisionId> = self
            .reachable_from(&[*at])?
            .into_iter()
            .filter(|(_, document)| {
                document.text.contains_key(file)
                    || document.edited.contains_key(file)
                    || document.bytes.contains_key(file)
            })
            .map(|(id, _)| id)
            .collect();
        // Everything a statement descends from, which a later statement has
        // replaced wherever it stated the file too.
        let mut behind: BTreeSet<RevisionId> = BTreeSet::new();
        let mut queue: Vec<RevisionId> = stating
            .iter()
            .filter_map(|id| self.revision(id))
            .flat_map(|revision| revision.parents.iter().copied())
            .collect();
        while let Some(id) = queue.pop() {
            if behind.insert(id)
                && let Some(revision) = self.revision(&id)
            {
                queue.extend(revision.parents.iter().copied());
            }
        }
        Ok(stating.difference(&behind).copied().collect())
    }

    /// Every revision several heads descend from, itself included, each beside
    /// its digest.
    ///
    /// What merging two lines of work walks, before any revision joins them:
    /// decision 0012's `merge` asks this of a store to render a conflict that
    /// nothing has recorded yet.
    pub fn reachable_from(
        &self,
        heads: &[RevisionId],
    ) -> Result<Vec<(RevisionId, &RevisionDocument)>, MaterialiseError> {
        let mut seen = BTreeMap::new();
        let mut queue: Vec<RevisionId> = heads.to_vec();
        while let Some(id) = queue.pop() {
            if seen.contains_key(&id) {
                continue;
            }
            let document = self
                .documents
                .get(&id)
                .ok_or(MaterialiseError::Unknown { revision: id })
                .and_then(|held| self.whole_of(held).map_err(MaterialiseError::unreadable))?;
            seen.insert(id, document);
            for parent in &document.parents {
                if !self.documents.contains_key(parent) {
                    return Err(MaterialiseError::MissingParent {
                        parent: *parent,
                        named_by: id,
                    });
                }
                queue.push(*parent);
            }
        }
        Ok(seen.into_iter().collect())
    }

    /// The file set at `head`, and what was decided by rule deciding it.
    ///
    /// Decision 0008's concurrency rules, applied by [`crate::tree::merge`].
    pub fn merged_tree(&self, head: &RevisionId) -> Result<MergedTree, MaterialiseError> {
        self.merged_tree_of(&[*head])
    }

    /// The file set several heads leave between them.
    pub fn merged_tree_of(&self, heads: &[RevisionId]) -> Result<MergedTree, MaterialiseError> {
        if let [head] = heads
            && let Some(kept) = self.kept_at(head)
        {
            return Ok(MergedTree::clone(&kept.merged));
        }
        let reachable = self.reachable_from(heads)?;
        let head = heads.first().copied().unwrap_or_else(|| {
            // A merge of nothing is the empty tree, and nothing names it.
            RevisionId::from_bytes([0; crate::core::REVISION_ID_LEN])
        });
        tree::merge(
            reachable
                .into_iter()
                .map(|(revision, document)| tree::Event { revision, document }),
        )
        .map_err(|error| MaterialiseError::Tree {
            revision: head,
            error,
        })
    }

    /// Share the file set between readers of the same heads. Only tree
    /// facts are shared. Content still goes through the forgetting checks.
    pub fn resolved_tree(
        &self,
        heads: &[RevisionId],
    ) -> Result<std::sync::Arc<MergedTree>, MaterialiseError> {
        if let Some(held) = self.resolved.borrow().as_ref()
            && held.heads == heads
        {
            return Ok(held.merged.clone());
        }
        let kept = match heads {
            [head] => self.kept_at(head),
            _ => None,
        };
        let merged = match kept {
            Some(kept) => kept.merged.clone(),
            None => {
                let tree = match heads {
                    [head] => self.linear_tree(*head),
                    _ => None,
                };
                let merged = std::sync::Arc::new(match tree {
                    Some(tree) => tree,
                    None => self.merged_tree_of(heads)?,
                });
                if let [head] = heads {
                    self.keep_tree_at(head, &merged);
                }
                merged
            }
        };
        *self.resolved.borrow_mut() = Some(Resolved {
            heads: heads.to_vec(),
            merged: merged.clone(),
        });
        Ok(merged)
    }

    /// The file set the host kept for `head`, where it kept one this store
    /// can take.
    ///
    /// Decision 0100. Believed, not checked: nothing states a digest for a
    /// file set, so there is nothing to hold one to short of deriving it.
    /// What is asked of it is only that it could be a file set of this store
    /// — a revision it holds with everything below it, files named once,
    /// statements by revisions it holds — and `check`, which opens a store to do the work and not to be
    /// told the answer, is given none.
    fn kept_at(&self, head: &RevisionId) -> Option<std::sync::Arc<KeptAt>> {
        if self.everything {
            return None;
        }
        let cache = self.cache.as_ref()?;
        if let Some(asked) = self.kept.borrow().get(head) {
            return asked.clone();
        }
        let kept = match self.holds_all_below(head) {
            true => cache
                .tree(head)
                .and_then(|kept| self.taken(kept))
                .or_else(|| self.stepped(head, cache))
                .map(std::sync::Arc::new),
            false => None,
        };
        self.kept.borrow_mut().insert(*head, kept.clone());
        kept
    }

    /// The file set at `head` from the one the host kept for its parent,
    /// where `head` has one parent and does nothing to the set but add text
    /// files to it and state content.
    ///
    /// What the command after a record finds: a head no file set is kept
    /// for, one revision past one that has. Everything below a revision
    /// with one parent is below that parent, so the set is the parent's and
    /// what this document adds, and the revision stating a file is this one
    /// where it states it and the parent's answer where it does not. Only
    /// the narrow case [`tree::text_tree`] also takes: a move, a removal, a
    /// mode, bytes, a link or a second file at a path is the general rules'
    /// to decide, and `None` here sends it to them. The set is handed to the
    /// host, as one derived is.
    fn stepped(&self, head: &RevisionId, cache: &C) -> Option<KeptAt> {
        use crate::cache::{KeptStatement, KeptStater};
        use std::sync::atomic::Ordering;
        let held = self.documents.get(head)?;
        let mut parents = held.revision.parents.iter();
        let (Some(parent), None) = (parents.next(), parents.next()) else {
            return None;
        };
        let below = match self.kept.borrow().get(parent) {
            Some(asked) => asked.clone()?,
            None => std::sync::Arc::new(self.taken(cache.tree(parent)?)?),
        };
        let document = self.whole_of(held).ok()?;
        if !(document.moved.is_empty()
            && document.dropped.is_empty()
            && document.modes.is_empty()
            && document.bytes.is_empty()
            && document.links.is_empty())
        {
            return None;
        }
        let tree = &below.merged.tree;
        if !document.added.is_empty() {
            let mut paths: std::collections::HashSet<&str> = tree
                .entries()
                .map(|(_, entry)| entry.path.as_str())
                .collect();
            let fresh = document
                .added
                .iter()
                .all(|(file, path)| tree.entry(file).is_none() && paths.insert(path.as_str()));
            if !fresh {
                return None;
            }
        }
        let stands =
            |file: &FileId| tree.entry(file).is_some() || document.added.contains_key(file);
        if !document
            .edited
            .keys()
            .chain(document.text.keys())
            .all(stands)
        {
            return None;
        }
        let entries = tree
            .entries()
            .map(|(file, entry)| (*file, entry.clone()))
            .chain(document.added.iter().map(|(file, path)| {
                (
                    *file,
                    tree::Entry {
                        path: path.clone(),
                        kind: tree::Kind::Lines,
                        payload: None,
                        size: None,
                        target: None,
                        mode: crate::format::Mode::default(),
                    },
                )
            }));
        let merged = std::sync::Arc::new(MergedTree {
            tree: Tree::kept(entries)?,
            contested: Vec::new(),
        });
        let catalogue = self.catalogue().ok()?;
        let results = !catalogue.forgets_anything();
        let mut stated = below.stated.clone();
        for file in document.added.keys() {
            stated.insert(*file, KeptStatement::Nothing);
        }
        for (file, names) in &document.text {
            stated.insert(
                *file,
                KeptStatement::One(KeptStater {
                    at: *head,
                    names: *names,
                    text: true,
                    result: None,
                }),
            );
        }
        for (file, names) in &document.edited {
            stated.insert(
                *file,
                KeptStatement::One(KeptStater {
                    at: *head,
                    names: *names,
                    text: false,
                    result: match results {
                        true => self.stated_result(names).ok().flatten(),
                        false => None,
                    },
                }),
            );
        }
        // Everything below the parent was placed by a catalogue that came
        // to what the parent's set says. If this one comes to that and the
        // digests this document names, it is that catalogue and those, and
        // places everything below here.
        let named: BTreeSet<RevisionId> = document
            .text
            .values()
            .chain(document.edited.values())
            .copied()
            .collect();
        let before = below.placed.load(Ordering::Relaxed);
        let after = named.iter().fold(before, |folded, id| {
            folded.wrapping_add(Catalogue::folded(id))
        });
        let fold = catalogue.fold();
        let placed = match before != NOT_PLACED
            && after == fold
            && fold != NOT_PLACED
            && named.iter().all(|id| catalogue.contains(id))
        {
            true => fold,
            false => NOT_PLACED,
        };
        let kept = KeptAt {
            merged,
            stated,
            placed: placed.into(),
        };
        cache.keep_tree(head, &kept.kept());
        Some(kept)
    }

    /// Whether this store holds `head` and every revision below it.
    ///
    /// What a kept file set is conditional on: it was derived from all of
    /// them, and a store that has since lost one cannot derive it, says so
    /// ([`MaterialiseError::MissingParent`]), and is not to be answered for
    /// by a cache. The graph alone is walked, which every document's first
    /// lines already gave (0098).
    fn holds_all_below(&self, head: &RevisionId) -> bool {
        let mut seen = BTreeSet::new();
        let mut walking = vec![*head];
        while let Some(id) = walking.pop() {
            if !seen.insert(id) {
                continue;
            }
            let Some(held) = self.documents.get(&id) else {
                return false;
            };
            walking.extend(held.revision.parents.iter().copied());
        }
        true
    }

    /// What the host kept, as this command holds it, or `None` where it names a
    /// revision this store does not hold or is not a file set at all.
    fn taken(&self, kept: crate::cache::KeptTree) -> Option<KeptAt> {
        use crate::cache::KeptStatement;
        let mut stated = BTreeMap::new();
        let mut entries = Vec::with_capacity(kept.files.len());
        let placed = kept.placed.unwrap_or(NOT_PLACED);
        for file in kept.files {
            if let KeptStatement::One(stater) = file.stated
                && (!self.documents.contains_key(&stater.at)
                    || (stater.text && stater.result.is_some()))
            {
                return None;
            }
            stated.insert(file.file, file.stated);
            entries.push((
                file.file,
                tree::Entry {
                    path: file.path,
                    kind: file.kind,
                    payload: file.payload,
                    size: file.size,
                    target: file.target,
                    mode: file.mode,
                },
            ));
        }
        Some(KeptAt {
            merged: std::sync::Arc::new(MergedTree {
                tree: Tree::kept(entries)?,
                contested: Vec::new(),
            }),
            stated,
            placed: placed.into(),
        })
    }

    /// Hand the host the file set at `head`, which this store just derived.
    ///
    /// Only one nothing was decided by rule in: a contest is something a
    /// reader is told about each time, and what was contested is not a fact
    /// a host is asked to carry. And only where the store can say which
    /// revision states each file, since a reader takes both together.
    fn keep_tree_at(&self, head: &RevisionId, merged: &std::sync::Arc<MergedTree>) {
        use crate::cache::{KeptStatement, KeptStater};
        if self.everything || !merged.contested.is_empty() {
            return;
        }
        let Some(cache) = self.cache.as_ref() else {
            return;
        };
        if self.kept.borrow().get(head).is_some_and(Option::is_some) {
            return;
        }
        let Some(stating) = self.stating() else {
            return;
        };
        // A result is the digest of a file's content, and a store that
        // forgets anything keeps none of those anywhere it need not.
        let results = self
            .catalogue()
            .is_ok_and(|catalogue| !catalogue.forgets_anything());
        let mut stated = BTreeMap::new();
        for (file, _) in merged.tree.entries() {
            let statement = match stating.stater(file, head) {
                Stater::Nothing => KeptStatement::Nothing,
                Stater::Several => KeptStatement::Several,
                Stater::One(at) => {
                    // The line doing the stating, which is in a document
                    // this just read whole to derive the set. One that will
                    // not read leaves nothing to keep.
                    let Some(Ok(document)) =
                        self.documents.get(&at).map(|held| self.whole_of(held))
                    else {
                        return;
                    };
                    let stater = match (document.edited.get(file), document.text.get(file)) {
                        (Some(names), _) => KeptStater {
                            at,
                            names: *names,
                            text: false,
                            result: match results {
                                true => self.stated_result(names).ok().flatten(),
                                false => None,
                            },
                        },
                        (None, Some(names)) => KeptStater {
                            at,
                            names: *names,
                            text: true,
                            result: None,
                        },
                        (None, None) => return,
                    };
                    KeptStatement::One(stater)
                }
            };
            stated.insert(*file, statement);
        }
        let kept = KeptAt {
            merged: merged.clone(),
            stated,
            placed: NOT_PLACED.into(),
        };
        cache.keep_tree(head, &kept.kept());
        self.kept
            .borrow_mut()
            .insert(*head, Some(std::sync::Arc::new(kept)));
    }

    /// Whether the catalogue places everything every revision here names,
    /// which is a store holding no text elsewhere (decision 0089).
    ///
    /// Asked before a folder is compared with `head`, and answered by asking
    /// every revision document unless the file set kept for `head` says the
    /// catalogue came to what it comes to now ([`Catalogue::fold`]): then
    /// the answer is the one given the last time it was worked out. Worked
    /// out and true, it is handed to the host with the file set.
    pub(super) fn everything_placed(&self, head: &RevisionId) -> bool {
        use std::sync::atomic::Ordering;
        let Ok(catalogue) = self.catalogue() else {
            return false;
        };
        let fold = catalogue.fold();
        let kept = self.kept_at(head);
        if let Some(kept) = &kept
            && fold != NOT_PLACED
            && kept.placed.load(Ordering::Relaxed) == fold
        {
            return true;
        }
        // Every document is asked, so every one is read, and together.
        let placed = self.read_every_document().is_ok()
            && self.documents.values().all(|held| {
                held.bytes
                    .get()
                    .is_some_and(|bytes| held.content_placed(bytes, catalogue))
            });
        if placed
            && fold != NOT_PLACED
            && let Some(kept) = kept
            && let Some(cache) = self.cache.as_ref()
        {
            kept.placed.store(fold, Ordering::Relaxed);
            cache.keep_tree(head, &kept.kept());
        }
        placed
    }

    /// Which revision states `file`'s content at `head`, from the file set
    /// the host kept for `head` where it kept one and from the index over
    /// every revision otherwise. `None` where neither can say.
    fn stater_at(&self, file: &FileId, head: &RevisionId) -> Option<Stater> {
        if let Some(kept) = self.kept_at(head)
            && let Some(stater) = kept.stater(file)
        {
            return Some(stater);
        }
        Some(self.stating()?.stater(file, head))
    }

    /// `file` at `head` where the host kept both the file set there and the
    /// state the one revision stating it produces: the walk's first answer,
    /// reached without the index the walk is given.
    ///
    /// A revision that says nothing about a file holds what the one
    /// statement it sees says (0081), and a kept state under the digest that
    /// statement's document states is that file (0035), hashed as every kept
    /// state is. `None` anywhere else, which is the walk's.
    fn kept_statement(&self, head: &RevisionId, file: &FileId) -> Option<Rc<State>> {
        let kept = self.kept_at(head)?;
        let crate::cache::KeptStatement::One(stater) = kept.stated.get(file).copied()? else {
            return None;
        };
        if stater.text {
            return None;
        }
        // The document is read here whatever the file set says its result
        // is: reading it is what finds it forgotten.
        let result = self.stated_result(&stater.names).ok()??;
        self.kept_state(&result)
    }

    /// Follow the one parent edge directly. Anything needing the general
    /// rules or a diagnostic falls back to the ordinary merge. Only a
    /// chain covering the entire store can populate the store-wide index.
    fn chain(&self, mut id: RevisionId) -> Option<Vec<tree::Event<'_>>> {
        let mut events = Vec::new();
        loop {
            if events.len() >= self.documents.len() {
                return None;
            }
            let document = self.whole_of(self.documents.get(&id)?).ok()?;
            events.push(tree::Event {
                revision: id,
                document,
            });
            match document.parents.len() {
                0 => break,
                1 => id = *document.parents.first()?,
                _ => return None,
            }
        }
        events.reverse();
        Some(events)
    }

    fn linear_tree(&self, id: RevisionId) -> Option<MergedTree> {
        let events = self.chain(id)?;
        let merged = tree::text_tree(&events)?;
        if events.len() == self.documents.len() && self.stating.get().is_none() {
            self.stating
                .get_or_init(|| Some(std::sync::Arc::new(tree::chain_statements(&events, None))));
        }
        Some(merged)
    }

    /// Read a single text path in a linear history of edits to an
    /// initial import, without building a tree or indexing other files.
    /// None requests ordinary resolution, including fetches, diagnostics
    /// and path contests. The normal replay still verifies the content.
    pub fn local_text_at_path(&self, head: &RevisionId, path: &str) -> Option<State> {
        // Where the host kept the file set here, ordinary resolution is the
        // shorter way: this reads every document down the chain to learn
        // what that already says.
        if self.kept_at(head).is_some() {
            return None;
        }
        let events = self.chain(*head)?;
        let root = events.first()?.document;
        if events.iter().enumerate().any(|(i, event)| {
            let doc = event.document;
            (i != 0 && !doc.added.is_empty())
                || !doc.dropped.is_empty()
                || !doc.moved.is_empty()
                || !doc.links.is_empty()
                || !doc.bytes.is_empty()
                || !doc.modes.is_empty()
                || doc.edited.keys().any(|file| !root.added.contains_key(file))
        }) {
            return None;
        }
        let mut matches = root.added.iter().filter(|(_, name)| name.as_str() == path);
        let (&file, _) = matches.next()?;
        if matches.next().is_some() {
            return None;
        }
        let catalogue = self.catalogue().ok()?;
        for event in &events {
            let doc = event.document;
            for digest in doc.text.get(&file).into_iter().chain(doc.edited.get(&file)) {
                if !catalogue.contains(digest) {
                    return None;
                }
            }
        }
        let index = tree::chain_statements(&events, Some(file));
        match self
            .walked_content(
                head,
                &file,
                Caching::Take,
                Verify::Asked,
                Some(&index),
                None,
            )
            .ok()?
        {
            Stated::Known(state) => Some(Rc::unwrap_or_clone(state)),
            Stated::Absent => Some(State::empty()),
            Stated::Unstated => None,
        }
    }

    /// Which revisions state each file's content, over every revision held.
    ///
    /// Decision 0081: built on first need and kept until the documents
    /// change. `None` where the store cannot order its revisions — a parent
    /// not delivered — which leaves every reader on the walk, which reports
    /// that.
    fn stating(&self) -> Option<std::sync::Arc<tree::Stating>> {
        self.stating
            .get_or_init(|| {
                // What a revision states is its `edit` and `text` lines, so
                // a document nothing has parsed is asked for those and no
                // more: the index is built on every command that reads
                // content, and holds nothing else of any of them.
                self.read_every_document().ok()?;
                let mut statements = Vec::with_capacity(self.documents.len());
                for (revision, document) in &self.documents {
                    let named = match document.whole.get() {
                        Some(_) => None,
                        None => format::content_named(document.bytes.get()?),
                    };
                    let files = match named {
                        Some(named) => named.into_iter().map(|(file, _)| file).collect(),
                        None => {
                            let whole = self.whole_of(document).ok()?;
                            whole
                                .text
                                .keys()
                                .chain(whole.edited.keys())
                                .copied()
                                .collect()
                        }
                    };
                    statements.push(tree::Statement {
                        revision: *revision,
                        parents: &document.revision.parents,
                        files,
                    });
                }
                tree::stating_of(statements).ok().map(std::sync::Arc::new)
            })
            .clone()
    }

    /// The digest of one file's content at `head`, as the documents state it,
    /// or `None` where that is not one lookup.
    ///
    /// Decision 0081, for the question a survey asks of every file: has the
    /// folder's copy changed? The one revision stating the file's content
    /// already names the digest of what it produces — a `text` line names the
    /// payload, and an `edit` names a document stating its result (0031) — so
    /// the answer is a comparison, and nothing is materialised to make it.
    ///
    /// `None` wherever materialising could say something else: concurrent
    /// statements, a document that states no result, a payload the catalogue
    /// does not place or a stand-in sits beside, and any store holding a
    /// forgetting document, since a redaction makes the file what no
    /// document's digest describes.
    pub fn stated_digest(
        &self,
        head: &RevisionId,
        file: &FileId,
    ) -> Result<Option<RevisionId>, MaterialiseError> {
        let catalogue = self.catalogue().map_err(MaterialiseError::unreadable)?;
        if catalogue.forgets_anything() {
            return Ok(None);
        }
        // Where the host kept the file set here, it kept the line that
        // states this file with it, and the stating document is not parsed
        // to find it again (decision 0100).
        let kept = self
            .kept_at(head)
            .and_then(|kept| kept.stated.get(file).copied());
        let payload = match kept {
            Some(crate::cache::KeptStatement::One(stater)) => {
                if !stater.text {
                    return self
                        .edited_result(catalogue, &stater)
                        .map_err(MaterialiseError::unreadable);
                }
                stater.names
            }
            Some(_) => return Ok(None),
            None => {
                let Some(Stater::One(at)) = self.stater_at(file, head) else {
                    return Ok(None);
                };
                let document = self
                    .documents
                    .get(&at)
                    .ok_or(MaterialiseError::Unknown { revision: at })
                    .and_then(|held| self.whole_of(held).map_err(MaterialiseError::unreadable))?;
                if let Some(named) = document.edited.get(file) {
                    return self
                        .stated_result(named)
                        .map_err(MaterialiseError::unreadable);
                }
                let Some(payload) = document.text.get(file).copied() else {
                    return Ok(None);
                };
                payload
            }
        };
        // Decision 0079: a sync can bring a payload's stand-in beside bytes
        // this store still holds, where the catalogue does not look, and
        // materialising reads the stand-in. So the digest stands only for
        // bytes the catalogue places with nothing filed beside them.
        let Some(filed) = catalogue.at(&payload).filter(|filed| !filed.document) else {
            return Ok(None);
        };
        // Placed by its name, with nothing kept: the comparison stands on
        // the bytes being here, so they are hashed before it is made.
        if catalogue.is_unread(&payload) && !self.placed_by_name(catalogue, &payload, &filed.path) {
            return Ok(None);
        }
        if self
            .forgotten_beside(&payload, &self.root.join(&filed.path))
            .map_err(MaterialiseError::unreadable)?
        {
            return Ok(None);
        }
        Ok(Some(payload))
    }

    /// The result the document an `edit` names states, from the file set the
    /// host kept where the document it was read from still stands.
    ///
    /// The result is a fact about the document, which its digest names, so
    /// one kept beside that digest cannot be out of date. What can change is
    /// this copy: the document forgotten on another device and the file
    /// removed by a sync. So the catalogue is asked where the document is,
    /// and the filesystem whether a file is still there, which is one
    /// question of a directory where reading the result would be the file
    /// opened, hashed and parsed. That the file there is still that document
    /// is what the catalogue already believes of every path it names (0036).
    /// Anything else is read.
    fn edited_result(
        &self,
        catalogue: &Catalogue,
        stater: &crate::cache::KeptStater,
    ) -> Result<Option<RevisionId>, StoreError> {
        if let Some(result) = stater.result
            && self.standing(&stater.names)?.is_empty()
            && let Some(filed) = catalogue.at(&stater.names)
            && filed.forgets.is_none()
            // Asked of the file and not of its directory's listing
            // ([`Store::file_stands_at`]): these documents are one to a
            // directory, more or less, and a listing kept for each is more
            // work than the question.
            && self
                .files
                .look(&self.root.join(&filed.path))
                .is_ok_and(|kind| kind == Some(fs::Kind::File))
        {
            return Ok(Some(result));
        }
        self.stated_result(&stater.names)
    }

    /// Whether one revision states `file`'s content for both `left` and
    /// `right`, so the file at one is the file at the other.
    ///
    /// Decision 0081, for a comparison of two revisions: where the nearest
    /// statement behind each is the same statement, both read the same
    /// documents through the same redactions, and nothing is materialised to
    /// learn that they agree. `false` wherever that is not one lookup a side
    /// — concurrent statements, or a store that cannot order its revisions —
    /// which leaves the comparison to whoever reads both.
    pub fn stated_alike(&self, left: &RevisionId, right: &RevisionId, file: &FileId) -> bool {
        match (self.stater_at(file, left), self.stater_at(file, right)) {
            (Some(Stater::One(one)), Some(Stater::One(other))) => one == other,
            _ => false,
        }
    }

    /// Whether a payload the catalogue placed by its name alone is at that
    /// name, having hashed the file.
    ///
    /// One file at a time for the first [`LISTED_AFTER`] asked about, which
    /// is a `record` naming the paths it changed. After that every payload a
    /// name placed is hashed, together where the filesystem offers it, and
    /// the answers are held for the rest of the command: a `status` asks this
    /// of every file an import brought. A file that will not read is not the
    /// payload.
    fn placed_by_name(&self, catalogue: &Catalogue, id: &RevisionId, path: &Path) -> bool {
        let known = {
            let read = self.read.borrow();
            match read.placed.get(id) {
                Some(placed) => return *placed,
                None => (read.placed.len(), read.placed_all),
            }
        };
        match known {
            (_, true) => false,
            (asked, false) if asked < usize::from(LISTED_AFTER) => {
                let placed =
                    crate::fs::digest_of(&self.files, &self.root.join(path)).ok() == Some(*id);
                self.read.borrow_mut().placed.insert(*id, placed);
                placed
            }
            _ => {
                let (ids, paths): (Vec<RevisionId>, Vec<PathBuf>) = catalogue
                    .unread()
                    .filter(|(id, _)| !self.read.borrow().placed.contains_key(id))
                    .map(|(id, path)| (*id, self.root.join(path)))
                    .unzip();
                let borrowed: Vec<&Path> = paths.iter().map(PathBuf::as_path).collect();
                let found = self.files.digest_batch(&borrowed).unwrap_or_else(|| {
                    borrowed
                        .iter()
                        .map(|path| crate::fs::digest_of(&self.files, path))
                        .collect()
                });
                let mut read = self.read.borrow_mut();
                for (id, found) in ids.into_iter().zip(found) {
                    read.placed.insert(id, found.ok() == Some(id));
                }
                read.placed_all = true;
                read.placed.get(id).copied().unwrap_or(false)
            }
        }
    }

    /// The file set at `head`.
    pub fn tree(&self, head: &RevisionId) -> Result<Tree, MaterialiseError> {
        Ok(self.merged_tree(head)?.tree)
    }

    /// One file at `head`, with the spans where concurrent work met.
    ///
    /// Decision 0007's merge, given the events this store holds. A history
    /// with no concurrency in it walks the same path and reports nothing.
    pub fn merged_content(
        &self,
        head: &RevisionId,
        file: &FileId,
    ) -> Result<Merged, MaterialiseError> {
        self.merged_content_of(&[*head], file)
    }

    /// One file as several heads leave it, with the spans where they met.
    pub fn merged_content_of(
        &self,
        heads: &[RevisionId],
        file: &FileId,
    ) -> Result<Merged, MaterialiseError> {
        let reachable = self.reachable_from(heads)?;
        let head = heads
            .first()
            .copied()
            .unwrap_or_else(|| RevisionId::from_bytes([0; crate::core::REVISION_ID_LEN]));

        let held = self.effective_for(&reachable, file)?;
        let mut parents: BTreeMap<RevisionId, Vec<RevisionId>> = reachable
            .iter()
            .map(|(revision, document)| (*revision, document.parents.iter().copied().collect()))
            .collect();
        // Several heads are the merge `historica merge` is about to propose,
        // and `record --merge` reads it by the rule: where the heads agree,
        // the file is that agreed state and owes no resolution. So it is
        // walked as one more merge, under a name no revision can have, and
        // read as every recorded merge whose parents agree is.
        let distinct: BTreeSet<RevisionId> = heads.iter().copied().collect();
        if distinct.len() > 1 {
            parents.insert(UNRECORDED, distinct.iter().copied().collect());
        }
        let agreed = self.agreed_resolutions(&parents, &held, file, head)?;
        // The unrecorded merge only ever keeps (see `agreed_resolutions`),
        // so it names no item of its own.
        merge::merge(walked(
            &agreed.parents,
            &held,
            &agreed.held,
            Within::Everything,
        ))
        .map_err(|error| MaterialiseError::Merge {
            revision: head,
            file: *file,
            error: Box::new(error),
        })
    }

    /// One file as the walk reads it over exactly `documents`: a history
    /// that need not be written yet, which is what `carry` asks before it
    /// writes a merge onto new parents. Nothing settled for another reader
    /// is taken, since these are not the revisions the store holds.
    pub(crate) fn walked_over(
        &self,
        documents: &[(RevisionId, &RevisionDocument)],
        file: &FileId,
    ) -> Result<Merged, MaterialiseError> {
        let held = self.effective_for(documents, file)?;
        let parents: BTreeMap<RevisionId, Vec<RevisionId>> = documents
            .iter()
            .map(|(revision, document)| (*revision, document.parents.iter().copied().collect()))
            .collect();
        let head = documents
            .first()
            .map(|(revision, _)| *revision)
            .unwrap_or(UNRECORDED);
        let failed = |error| MaterialiseError::Merge {
            revision: head,
            file: *file,
            error: Box::new(error),
        };
        let agreed = agreed_resolutions(&parents, &held, &mut BTreeMap::new()).map_err(failed)?;
        merge::merge(walked(
            &agreed.parents,
            &held,
            &agreed.held,
            Within::Everything,
        ))
        .map_err(failed)
    }

    /// One file as `historica merge` proposes joining several heads: the walk
    /// of [`Store::merged_content_of`], with only the contests a merge of these
    /// heads still has to settle.
    ///
    /// The walk reports every place concurrent work ever met, and a merge that
    /// settled one is not a merge that stops the walk seeing it. Decision 0012
    /// asks a person to resolve what the merge being made has to say, so two
    /// kinds of contest are taken out, each by the question `record --merge`
    /// asks of the same file:
    ///
    /// - **Where the heads agree, none.** `record` reads such a file as the
    ///   state they agree on (0032), so a marker drawn here would be recorded
    ///   as content rather than refused. What is proposed is that state.
    /// - **Otherwise, any a head has already seen both sides of.** A revision
    ///   whose past holds the run and every revision it met was made by a
    ///   merge that joined them, and that merge settled it.
    pub fn proposed_content_of(
        &self,
        heads: &[RevisionId],
        file: &FileId,
    ) -> Result<Merged, MaterialiseError> {
        let mut merged = self.merged_content_of(heads, file)?;
        let mut holding: Option<(RevisionId, State)> = None;
        let mut agree = true;
        for head in heads {
            // A side whose history never mentions the file disagrees with
            // nobody about it, as `record` reads it.
            let Some(state) = self.content_of(head, file)? else {
                continue;
            };
            match &holding {
                Some((_, held)) if differ(held, &state) => agree = false,
                Some(_) => {}
                None => holding = Some((*head, state)),
            }
        }
        if agree {
            // Agreed, and the walk reads it as the agreed state: nothing is
            // left to settle.
            let Some((head, agreed)) = holding else {
                merged.contested.clear();
                return Ok(merged);
            };
            if !differ(&agreed, &merged.state) {
                merged.contested.clear();
                return Ok(merged);
            }
            // The same lines, and the walk cannot read them as one: each
            // head deleted a copy of a line the other kept, and the walk
            // holds neither. What is proposed is what both heads hold, as
            // one of them holds it, and `record --merge` states it as a
            // resolution.
            let mut held = self.merged_content_of(&[head], file)?;
            held.contested.clear();
            return Ok(held);
        }
        if merged.contested.is_empty() {
            return Ok(merged);
        }
        let mut seen: Vec<BTreeSet<RevisionId>> = Vec::with_capacity(heads.len());
        for head in heads {
            seen.push(
                self.reachable_from(&[*head])?
                    .into_iter()
                    .map(|(revision, _)| revision)
                    .collect(),
            );
        }
        let origins = merged.origins.clone();
        merged.contested.retain(|contest| {
            if contest.revisions.is_empty() {
                return true;
            }
            let wrote = origins[contest.at..contest.at + contest.len].iter();
            let settled = seen.iter().any(|past| {
                wrote.clone().all(|revision| past.contains(revision))
                    && contest
                        .revisions
                        .iter()
                        .all(|revision| past.contains(revision))
            });
            !settled
        });
        Ok(merged)
    }

    /// [`agreed_resolutions`], keeping what it settles at each merge for the
    /// next reader of this file.
    fn agreed_resolutions(
        &self,
        parents: &BTreeMap<RevisionId, Vec<RevisionId>>,
        held: &BTreeMap<RevisionId, Held>,
        file: &FileId,
        head: RevisionId,
    ) -> Result<Agreed, MaterialiseError> {
        let mut settled = self.settled.borrow_mut();
        agreed_resolutions(parents, held, settled.entry(*file).or_default()).map_err(|error| {
            MaterialiseError::Merge {
                revision: head,
                file: *file,
                error: Box::new(error),
            }
        })
    }

    /// Whether one of `heads` has seen everything the others say about
    /// `file`: no two of them each hold a statement of it the other lacks.
    ///
    /// The walk meets nothing twice in a merge of such heads, so it reads
    /// the file as the head that has seen everything holds it, and where the
    /// heads hold the same lines there is nothing a merge could state. `false`
    /// wherever one lookup does not say so, which leaves it to the walk.
    pub(crate) fn unmet(&self, heads: &[RevisionId], file: &FileId) -> bool {
        let Some(stating) = self.stating() else {
            return false;
        };
        let mut statements = Vec::with_capacity(heads.len());
        for head in heads {
            match stating.stater(file, head) {
                Stater::One(at) => statements.push(at),
                Stater::Nothing => {}
                Stater::Several => return false,
            }
        }
        heads.iter().any(|head| {
            statements
                .iter()
                .all(|statement| stating.sees(head, statement))
        })
    }

    /// What several heads agree one file holds, for the merge that would
    /// join them, or `None` where that merge owes a resolution.
    ///
    /// Decision 0032, asked the one way `record --merge` and `check` both
    /// ask it. The heads agree where one has seen everything the others say
    /// of the file and they hold the same lines, or where each that mentions
    /// the file holds the same items in the same order, by the name 0032
    /// gives an item, and the walk reads their merge as those items. By
    /// name and not by text,
    /// because a name is what no forgetting changes (0014) and what the walk
    /// orders by: two heads holding one text under two names — the same edit
    /// made in two documents — are joined by a resolution saying which copy
    /// stands, and so are two that each deleted the copy of a line the other
    /// kept, where the walk holds neither.
    ///
    /// `named` leaves the first of those out, and asks only whether the
    /// heads hold the same items. It is what `check` asks before it refuses
    /// a resolution: whether the lines read alike is a fact about the
    /// stand-ins a replica holds, and a resolution written where a forgotten
    /// line made two sides read apart is not a fault where the line is whole.
    pub(crate) fn agreed_content_of(
        &self,
        heads: &[RevisionId],
        file: &FileId,
        named: bool,
    ) -> Result<Result<State, Box<Merged>>, MaterialiseError> {
        let mut holding: Vec<(RevisionId, State)> = Vec::new();
        for head in heads {
            // A side whose history never mentions the file disagrees with
            // nobody about it: the tree decides whether the file exists.
            if let Some(state) = self.content_of(head, file)? {
                holding.push((*head, state));
            }
        }
        let Some((_, agreed)) = holding.first() else {
            return Ok(Ok(State::empty()));
        };
        // Sides that differ in what can be read hold different items, and
        // need no walk to say so.
        let mut same = !holding.iter().any(|(_, state)| differ(state, agreed));
        // One side has seen all the other said, and they hold the same
        // lines: the walk reads what that side holds, under whatever names.
        // Only where every line can be read. A forgotten line reads like
        // any other forgotten line, so two sides a merge had to resolve
        // would read alike here once each had lost its own, and names are
        // what says they are not.
        let read = |state: &State| !state.items().iter().any(|item| item.forgotten);
        if !named
            && read(agreed)
            && holding.iter().all(|(_, state)| state == agreed)
            && self.unmet(heads, file)
        {
            return Ok(Ok(agreed.clone()));
        }
        let merged = self.merged_content_of(heads, file)?;
        for (head, _) in &holding {
            same = same && self.merged_content_of(&[*head], file)?.references == merged.references;
        }
        Ok(match same {
            true => Ok(agreed.clone()),
            false => Err(Box::new(merged)),
        })
    }

    /// The content of one file at `head`.
    ///
    /// A file the tree no longer holds still has content here, because
    /// dropping a file removes it from the file set and history is not a place
    /// things are removed from. Ask [`Store::tree`] whether it exists.
    ///
    /// Decision 0032 makes this one recursive rule with no algorithm in it:
    ///
    /// - a file created here is its payload;
    /// - a file edited on one line of history is the parent's state with the
    ///   document's operations applied — 0007's arithmetic;
    /// - a file at a merge whose parents agree is that agreed state;
    /// - a file at a merge whose parents differ is its resolution.
    ///
    /// Every step is one a person can do by hand and check by hand. The walk
    /// is what answers where the rule does not reach: a merge that states no
    /// resolution, which this tool never writes and a hand may omit.
    pub fn content(&self, head: &RevisionId, file: &FileId) -> Result<State, MaterialiseError> {
        Ok(self.content_of(head, file)?.unwrap_or_else(State::empty))
    }

    /// The content of one file at `head`, or `None` where that history
    /// mentions the file nowhere at all.
    ///
    /// The distinction decision 0032's merge rule turns on: a side that never
    /// saw a file is not a side that disagrees about it, so a merge owes no
    /// resolution for a file only one of its parents has ever heard of.
    pub fn content_of(
        &self,
        head: &RevisionId,
        file: &FileId,
    ) -> Result<Option<State>, MaterialiseError> {
        self.content_of_with(head, file, Caching::Take)
    }

    /// The same, replaying every step rather than taking a cached answer.
    ///
    /// What `check` asks, and the only caller that should. Taking a cached
    /// state means not applying the operations that produce it, and so not
    /// running decision 0031's check that they produce what the document says
    /// they do — which is exactly the check `check` exists to run. Every
    /// other command wants the answer; this one wants the work.
    ///
    /// What the walk settled is held in `replayed`, and it stops at what an
    /// earlier walk of the same command put there. The state is shared with
    /// what is held, so two revisions one statement reaches hand back one
    /// allocation, and a caller comparing them need not read either.
    pub(crate) fn replayed_content_of(
        &self,
        replayed: &mut Replayed,
        head: &RevisionId,
        file: &FileId,
    ) -> Result<Option<Rc<State>>, MaterialiseError> {
        let stated = self.walked_content(
            head,
            file,
            Caching::Replay,
            Verify::EveryStep,
            None,
            Some(replayed),
        )?;
        match stated {
            Stated::Known(state) => Ok(Some(state)),
            Stated::Absent => Ok(None),
            // A merge that states no resolution — a hand that omitted it —
            // reads by the algorithm instead.
            Stated::Unstated => Ok(Some(Rc::new(self.merged_content(head, file)?.state))),
        }
    }

    fn content_of_with(
        &self,
        head: &RevisionId,
        file: &FileId,
        caching: Caching,
    ) -> Result<Option<State>, MaterialiseError> {
        match self.stated_content(head, file, caching)? {
            Stated::Known(state) => Ok(Some(Rc::unwrap_or_clone(state))),
            Stated::Absent => Ok(None),
            // A merge that states no resolution lands here — a hand that
            // omitted it — and reads by the algorithm instead.
            Stated::Unstated => Ok(Some(self.merged_content(head, file)?.state)),
        }
    }

    /// The items one document mints, in document order.
    ///
    /// The run a `keep` counts into (decision 0032), whichever of the three
    /// things a digest can name here: a resolution's `insert` pieces, an
    /// operation document's inserts, or the lines of the payload a file
    /// arrived whole as. Redactions are folded in, because a `keep` of a
    /// forgotten item is a `keep` of the marker standing where it was.
    pub fn minted(&self, named: &RevisionId) -> Result<Option<Vec<Item>>, MaterialiseError> {
        if let Some(resolution) = self
            .effective_resolution(named)
            .map_err(MaterialiseError::unreadable)?
        {
            return Ok(Some(
                resolution
                    .pieces
                    .iter()
                    .filter_map(|piece| match piece {
                        crate::format::Piece::Insert { items } => Some(items.iter().cloned()),
                        crate::format::Piece::Keep { .. } => None,
                    })
                    .flatten()
                    .collect(),
            ));
        }
        if let Some(document) = self
            .effective_operation(named)
            .map_err(MaterialiseError::unreadable)?
        {
            return Ok(Some(minted_by(&document)));
        }
        // A digest naming neither is a payload's, or nothing at all.
        match self.creation_for(named, *named) {
            Ok(Some(creation)) => Ok(Some(minted_by(&creation))),
            Ok(None) => Ok(None),
            Err(MaterialiseError::MissingPayload { .. }) => Ok(None),
            Err(error) => Err(error),
        }
    }

    /// One file at `head` by decision 0032's rule, or `None` where the rule
    /// does not reach.
    ///
    /// It does not reach a merge whose parents disagree about the file and
    /// which states no resolution — which nothing this tool writes, and a
    /// hand-written store may hold.
    fn stated_content(
        &self,
        head: &RevisionId,
        file: &FileId,
        caching: Caching,
    ) -> Result<Stated, MaterialiseError> {
        match caching {
            Caching::Replay => {
                self.walked_content(head, file, caching, Verify::EveryStep, None, None)
            }
            // Decision 0092: a refusal names the first document that is
            // wrong. A walk that hashed only the state asked for may have
            // passed a wrong digest on the way and then failed later, on the
            // hash or on anything else: a quote, a position, a document
            // missing. So whatever stops it, the walk runs again with every
            // step hashed, and its refusal is the one returned. Failing costs
            // a second walk; succeeding costs none.
            Caching::Take => {
                if let Some(state) = self.kept_statement(head, file) {
                    return Ok(Stated::Known(state));
                }
                self.walked_content(head, file, caching, Verify::Asked, None, None)
                    .map_err(|error| {
                        match self.walked_content(
                            head,
                            file,
                            caching,
                            Verify::EveryStep,
                            None,
                            None,
                        ) {
                            Err(first) => first,
                            // Every step hashed is every check the first walk
                            // made and more, so this does not happen; if it
                            // did, the first walk's refusal still stands.
                            Ok(_) => error,
                        }
                    })
            }
        }
    }

    /// Who will read each state in the walk from `head`: decision 0093's
    /// plan for [`Store::walked_content`].
    ///
    /// The same walk with nothing applied. Each revision it reaches is
    /// settled as the walk settles it: by a kept state, by a resolution, by
    /// the one statement 0081 sends it to, by a creation, or by its parents.
    /// A statement it is sent to is read once by it, and each parent once
    /// by a revision built from its parents. A creation waits for its parents
    /// and reads none of them. Where the walk would fail, the plan stops and
    /// counts nothing, and the walk itself fails.
    fn readers(
        &self,
        head: &RevisionId,
        file: &FileId,
        caching: Caching,
        stating: Option<&tree::Stating>,
        replayed: Option<&Replayed>,
    ) -> Readers {
        let mut readers = Readers::default();
        let mut reached: BTreeSet<RevisionId> = BTreeSet::new();
        let mut stack = vec![*head];
        while let Some(id) = stack.pop() {
            if !reached.insert(id) {
                continue;
            }
            // Settled by an earlier walk of this command, which the walk
            // takes and reads nothing behind.
            if replayed.is_some_and(|replayed| replayed.known.contains_key(&(*file, id))) {
                continue;
            }
            let Some(document) = self
                .documents
                .get(&id)
                .and_then(|document| self.whole_of(document).ok())
            else {
                return Readers::default();
            };
            let named = document.edited.get(file);
            if caching == Caching::Take
                && let Some(named) = named
                && let Ok(Some(result)) = self.stated_result(named)
                && let Some(state) = self.kept_state(&result)
            {
                readers.kept.insert(result, state);
                continue;
            }
            if let Some(named) = named {
                match self.effective_resolution(named) {
                    Ok(Some(_)) => continue,
                    Ok(None) => {}
                    Err(_) => return Readers::default(),
                }
            }
            if let Some(stating) = stating
                && named.is_none()
                && !document.text.contains_key(file)
            {
                let stater = stating.stater(file, &id);
                readers.staters.insert(id, stater);
                match stater {
                    Stater::Nothing => continue,
                    Stater::One(from) => {
                        *readers.left.entry(from).or_default() += 1;
                        stack.push(from);
                        continue;
                    }
                    Stater::Several => {}
                }
            }
            let created = document.text.contains_key(file);
            for parent in &document.parents {
                if !created {
                    *readers.left.entry(*parent).or_default() += 1;
                }
                stack.push(*parent);
            }
        }
        readers
    }

    /// The walk under [`Store::stated_content`], hashing what `verify` says.
    fn walked_content(
        &self,
        head: &RevisionId,
        file: &FileId,
        caching: Caching,
        verify: Verify,
        targeted: Option<&tree::Stating>,
        settled: Option<&mut Replayed>,
    ) -> Result<Stated, MaterialiseError> {
        let mut known: BTreeMap<RevisionId, Stated> = BTreeMap::new();
        let mut stack = vec![*head];
        // Decision 0081, for the reader that wants the answer rather than the
        // work: a revision that says nothing about the file holds what the one
        // statement it sees says, so the walk goes there rather than through
        // every revision between. `check` walks every step.
        let all = if targeted.is_none() && caching == Caching::Take {
            self.stating()
        } else {
            None
        };
        let stating = targeted.or(all.as_deref());
        // Decision 0093: who reads each state, so the last reader moves it
        // rather than copying it.
        let mut readers = self.readers(head, file, caching, stating, settled.as_deref());
        // What this walk cost, in operation documents it had to apply rather
        // than read an answer for. It is what decides whether the answer is
        // kept. A revision that says nothing about the file costs nothing to
        // pass — it shares its parent's state — so it does not count.
        let mut replayed = 0usize;
        // Decision 0092: the reader that wants the answer holds the state it
        // was asked for to the digests stated about it, once, rather than
        // every state on the way to it. Here is, for each revision whose
        // state was replayed and not yet hashed, which revisions stated what
        // about it: one, where the last thing said of the file is one edit,
        // and as many as there are where a merge joins parents that agree.
        // `check` replays every step held to its digest.
        let mut unverified: BTreeMap<RevisionId, Pending> = BTreeMap::new();
        let step = |state: State, document: &OperationDocument| match verify {
            Verify::Asked => state.applied_unverified(document),
            Verify::EveryStep => state.applied(document),
        };
        while let Some(id) = stack.last().copied() {
            if known.contains_key(&id) {
                stack.pop();
                continue;
            }
            if let Some(stated) = settled
                .as_deref()
                .and_then(|replayed| replayed.known.get(&(*file, id)))
            {
                known.insert(id, stated.clone());
                stack.pop();
                continue;
            }
            let document = self
                .documents
                .get(&id)
                .ok_or(MaterialiseError::Unknown { revision: id })
                .and_then(|held| self.whole_of(held).map_err(MaterialiseError::unreadable))?;

            // The file as this revision left it, if a previous reader kept
            // it. Nothing above this revision is read and nothing below it is
            // replayed: the document already states the digest of the file it
            // produces, so a cache entry under that name is the answer and
            // the walk stops here.
            if caching == Caching::Take
                && let Some(named) = document.edited.get(file)
                && let Some(result) = self
                    .stated_result(named)
                    .map_err(MaterialiseError::unreadable)?
                && let Some(state) = readers
                    .kept
                    .remove(&result)
                    .or_else(|| self.kept_state(&result))
            {
                known.insert(id, Stated::Known(state));
                stack.pop();
                continue;
            }

            // A resolution is the file, stated: nothing before it is read,
            // which is the floor 0032 puts under materialising a long history.
            if let Some(named) = document.edited.get(file)
                && let Some(resolution) = self
                    .effective_resolution(named)
                    .map_err(MaterialiseError::unreadable)?
            {
                let assembled = self.assemble(&resolution, id, *file)?;
                known.insert(id, Stated::Known(Rc::new(assembled)));
                stack.pop();
                continue;
            }

            if let Some(stating) = &stating
                && !document.edited.contains_key(file)
                && !document.text.contains_key(file)
            {
                match readers
                    .staters
                    .get(&id)
                    .copied()
                    .unwrap_or_else(|| stating.stater(file, &id))
                {
                    Stater::Nothing => {
                        known.insert(id, Stated::Absent);
                        stack.pop();
                        continue;
                    }
                    Stater::One(from) => {
                        match known.get(&from) {
                            Some(stated) => {
                                let stated = stated.clone();
                                known.insert(id, stated);
                                readers.read(&from, &mut known);
                                if let Some(pending) = unverified.get(&from).cloned() {
                                    unverified.insert(id, pending);
                                }
                                stack.pop();
                            }
                            None => stack.push(from),
                        }
                        continue;
                    }
                    // Concurrent statements, which the parents' agreement
                    // below is what joins.
                    Stater::Several => {}
                }
            }

            let unknown: Vec<RevisionId> = document
                .parents
                .iter()
                .copied()
                .filter(|parent| !known.contains_key(parent))
                .collect();
            if !unknown.is_empty() {
                for parent in unknown {
                    if !self.documents.contains_key(&parent) {
                        return Err(MaterialiseError::MissingParent {
                            parent,
                            named_by: id,
                        });
                    }
                    stack.push(parent);
                }
                continue;
            }
            stack.pop();

            // A file created here is its payload, whatever the parents hold:
            // a creation is the first thing said about that identifier.
            if let Some(payload) = document.text.get(file) {
                let created = match self.creation_for(payload, id)? {
                    Some(creation) => {
                        let created = step(State::empty(), &creation).map_err(|error| {
                            MaterialiseError::Content {
                                revision: id,
                                file: *file,
                                error,
                            }
                        })?;
                        if verify == Verify::Asked
                            && let Some(result) = creation.result
                        {
                            unverified.insert(id, Rc::new(BTreeSet::from([(id, result)])));
                        }
                        created
                    }
                    None => State::empty(),
                };
                known.insert(id, Stated::Known(Rc::new(created)));
                continue;
            }

            let base = agreed(document.parents.iter().map(|parent| &known[parent]));
            for parent in &document.parents {
                readers.read(parent, &mut known);
            }
            // A revision that says nothing about the file holds what its
            // parents hold, and is owed every check theirs are. Parents that
            // agree hold one state, but two edits that reach it may state
            // different digests of it, so the merge is owed all of them:
            // were it owed one parent's, which one would be the order of
            // their identifiers, and a wrong digest would pass or refuse by
            // which side sorts first.
            if !document.edited.contains_key(file) {
                let mut owed = document
                    .parents
                    .iter()
                    .filter_map(|parent| unverified.get(parent));
                if let Some(first) = owed.next() {
                    let mut joined: Option<BTreeSet<(RevisionId, RevisionId)>> = None;
                    for more in owed {
                        if !Rc::ptr_eq(first, more) {
                            joined
                                .get_or_insert_with(|| (**first).clone())
                                .extend(more.iter().copied());
                        }
                    }
                    let pending = joined.map_or_else(|| first.clone(), Rc::new);
                    unverified.insert(id, pending);
                }
            }
            let stated = match document.edited.get(file) {
                Some(named) => match base {
                    Stated::Unstated => Stated::Unstated,
                    // A file nothing said anything about before is one whose
                    // operations are counted into an empty state.
                    base => {
                        replayed += 1;
                        let operations = self
                            .effective_operation(named)
                            .map_err(MaterialiseError::unreadable)?
                            .ok_or(MaterialiseError::MissingOperations {
                                document: *named,
                                named_by: id,
                            })?;
                        let before = match base {
                            Stated::Known(state) => Rc::unwrap_or_clone(state),
                            _ => State::empty(),
                        };
                        let after = step(before, &operations).map_err(|error| {
                            MaterialiseError::Content {
                                revision: id,
                                file: *file,
                                error,
                            }
                        })?;
                        if verify == Verify::Asked
                            && let Some(result) = operations.result
                        {
                            unverified.insert(id, Rc::new(BTreeSet::from([(id, result)])));
                        }
                        Stated::Known(Rc::new(after))
                    }
                },
                // A revision that says nothing about the file says what its
                // parents say, and a merge whose parents disagree says nothing
                // this rule can read.
                None => base,
            };
            known.insert(id, stated);
        }

        // What this walk settled and still holds, for the next walk of the
        // same command to stop at. A state its last reader took is not here,
        // and a walk that wants it replays it.
        if let Some(settled) = settled {
            for (id, stated) in &known {
                settled.known.insert((*file, *id), stated.clone());
            }
        }
        let stated = known.remove(head).unwrap_or(Stated::Unstated);
        // The states the rest of the walk shared go with it, so the one asked
        // for is usually held once and is handed over rather than copied.
        drop(known);
        // The hash 0092 keeps: the state asked for, against each digest
        // stated about it, each distinct digest once. A state that is not
        // what a document says refuses here, and `stated_content` walks again
        // with every step hashed, so the refusal names the first document
        // that is wrong.
        if let Stated::Known(state) = &stated
            && let Some(pending) = unverified.get(head)
        {
            let mut checked: Vec<RevisionId> = Vec::with_capacity(1);
            for &(revision, result) in pending.iter() {
                if checked.contains(&result) {
                    continue;
                }
                state
                    .check_result(Some(result))
                    .map_err(|error| MaterialiseError::Content {
                        revision,
                        file: *file,
                        error,
                    })?;
                checked.push(result);
            }
        }
        // Keep what the walk cost, so the next reader does not pay it again —
        // and only when it cost something. One entry, for the state that was
        // asked for: writing every step would be the whole file once per
        // revision of history, and the next reader needs one checkpoint to
        // stop at, not a copy of every stop along the way.
        // Held in memory whatever it cost, since that costs only memory: a
        // command asking twice, or a record asking of the state the last one
        // wrote, takes it rather than replaying it again.
        if caching == Caching::Take
            && replayed > 0
            && let Stated::Known(state) = &stated
        {
            if replayed >= CACHE_AFTER {
                self.keep_state(state);
            } else {
                self.hold_state(state);
            }
        }
        Ok(stated)
    }

    /// One file's content, if the cache already holds bytes with this digest.
    ///
    /// Decision 0003 gives the cache its one promise — *deleting every cache
    /// must lose neither information nor meaning* — and this is the whole of
    /// what keeps it. An entry is a file named by the SHA-256 of its own
    /// bytes, exactly as everything else in the store is, holding the content
    /// of some file at some revision. Nothing points at it, nothing depends
    /// on it, and it is found by asking for a digest a document already
    /// states.
    ///
    /// The bytes are hashed before they are believed. That is what makes the
    /// entry impossible to be *stale* rather than merely unlikely to be:
    /// content named by its own digest either is what it claims or is
    /// discarded, so an entry left behind by an older version of this program,
    /// half-written by an interrupted one, or edited by a person, is refused
    /// here rather than returned as a file's history.
    ///
    /// A state this command already holds in memory is taken first. It went
    /// in under the digest of its own bytes, as an entry on disk does.
    fn kept_state(&self, digest: &RevisionId) -> Option<Rc<State>> {
        if let Some(state) = self.states.borrow().get(digest) {
            return Some(state);
        }
        let bytes = self.cache.as_ref()?.state(digest)?;
        if format::digest(&bytes) != *digest {
            return None;
        }
        let state = State::from_text(std::str::from_utf8(&bytes).ok()?);
        self.states
            .borrow_mut()
            .hold(*digest, std::sync::Arc::new(state.clone()), self.most);
        Some(Rc::new(state))
    }

    /// Hold this state in memory for the rest of the command, named by the
    /// digest of its own bytes, as [`Store::keep_state`] names it on disk.
    fn hold_state(&self, state: &Rc<State>) {
        self.states.borrow_mut().hold(
            state.digest(),
            std::sync::Arc::new(State::clone(state)),
            self.most,
        );
    }

    /// Hold a file's state that a writer already has, with the digest of its
    /// bytes, so that the next reader of the revision it writes takes it
    /// rather than replaying to it.
    ///
    /// The digest is the caller's to have measured, and is what a document
    /// stating this state names (decision 0031). A wrong one is filed where
    /// no document names it, or names other bytes: so a caller passes the
    /// digest of the very text it made the state from.
    pub(crate) fn remember_state(&self, digest: RevisionId, state: State) {
        self.states
            .borrow_mut()
            .hold(digest, std::sync::Arc::new(state), self.most);
    }

    /// Keep this state, so the next reader does not replay the history to it.
    ///
    /// Named by the digest of its own bytes, which is what
    /// [`Store::kept_state`] looks it up by and what the document that
    /// produced it already states (decision 0031). Writing under the *found*
    /// digest rather than the *stated* one is what makes a wrong entry
    /// unreachable instead of dangerous: a state carrying forgetting's
    /// markers hashes to something no document names, so it is filed where
    /// nothing will ask for it rather than filed under the digest of the
    /// bytes that were destroyed.
    ///
    /// Every failure here is ignored on purpose. A store on a read-only
    /// filesystem, a full disk, and a cache somebody deleted mid-command
    /// are all conditions under which reading a file must still succeed —
    /// there is nothing to report, because nothing was lost.
    fn keep_state(&self, state: &Rc<State>) {
        let text = state.text();
        let found = format::digest(text.as_bytes());
        self.states
            .borrow_mut()
            .hold(found, std::sync::Arc::new(State::clone(state)), self.most);
        if let Some(cache) = &self.cache {
            cache.keep_state(&found, text.as_bytes());
        }
    }

    /// Empty the cache, and say nothing about it.
    ///
    /// Called where the store destroys content: forgetting and pruning.
    /// Decision 0014 is a promise that bytes are *gone*, and a cache holding
    /// the file as it read before the redaction would make that promise
    /// false — so the derived copies go with the originals. Pruning has less
    /// to prove but the same shape, and clearing is cheap next to what
    /// pruning already walks.
    ///
    /// Everything here is replayable by definition, so this cannot fail in a
    /// way worth reporting: a file that will not delete is a file the next
    /// reader hashes, finds intact, and correctly uses — and one that is
    /// half-deleted is one the next reader hashes and discards.
    fn clear_cache(&self) {
        self.states.borrow_mut().clear();
        self.settled.borrow_mut().clear();
        self.kept.borrow_mut().clear();
        for cache in self.cache.iter().chain(&self.cleanup) {
            cache.forget_states();
        }
    }

    /// The digest one content document states its result to be.
    ///
    /// Decision 0031, asked of either grammar: a resolution always states
    /// one, and an operation document states one unless a hand omitted it.
    /// `None` is such a document, which is why the cache can only ever make
    /// a store faster and never make one unreadable.
    fn stated_result(&self, named: &RevisionId) -> Result<Option<RevisionId>, StoreError> {
        self.read_body(named)?;
        let read = self.read.borrow();
        if let Some(resolution) = read.resolutions.get(named) {
            return Ok(resolution.result);
        }
        Ok(read.operations.get(named).and_then(|held| held.result))
    }

    /// Assemble one resolution, fetching the documents its `keep` lines name.
    fn assemble(
        &self,
        resolution: &crate::format::ResolutionDocument,
        revision: RevisionId,
        file: FileId,
    ) -> Result<State, MaterialiseError> {
        // Gathered first, because the items are owned: a redacted document is
        // not the bytes the store holds, and a payload is not held as items
        // at all.
        let mut held: BTreeMap<RevisionId, Vec<Item>> = BTreeMap::new();
        for piece in &resolution.pieces {
            if let crate::format::Piece::Keep { document, .. } = piece
                && !held.contains_key(document)
                && let Some(items) = self.minted(document)?
            {
                held.insert(*document, items);
            }
        }
        replay::assemble(resolution, |document| held.get(document).map(Vec::as_slice)).map_err(
            |error| MaterialiseError::Content {
                revision,
                file,
                error,
            },
        )
    }

    /// What each of these revisions effectively stated about one file.
    ///
    /// Owned, because the merge may consume documents the store never held
    /// as bytes: a forgetting document changes what a stored document says
    /// (decision 0014), and a `text` payload is exactly the document that
    /// inserts every line at 0 (decision 0017) — and the merge never learns
    /// which spelling it was handed.
    ///
    /// The digest each one was named by travels with it, because decision
    /// 0032 lets a later revision quote an item as `(document, i)` and a
    /// redacted document's bytes are no longer the bytes its `edit` line
    /// named.
    pub(crate) fn effective_for(
        &self,
        documents: &[(RevisionId, &RevisionDocument)],
        file: &FileId,
    ) -> Result<BTreeMap<RevisionId, Held>, MaterialiseError> {
        let mut held: BTreeMap<RevisionId, Held> = BTreeMap::new();
        for &(revision, document) in documents {
            if let Some(named) = document.edited.get(file) {
                // Decision 0032: an `edit` line names either grammar, and
                // which one it named is a fact about the bytes in the store.
                match self
                    .effective_body(named)
                    .map_err(MaterialiseError::unreadable)?
                {
                    Some(Body::Resolution(resolution)) => {
                        held.insert(revision, Held::Resolution(*named, resolution));
                    }
                    Some(Body::Operation(effective)) => {
                        held.insert(revision, Held::Operations(*named, effective));
                    }
                    // An `edit` naming decision 0066's document, which
                    // nothing this tool writes can produce: a stand-in for a
                    // payload is named by nothing, and a file of bytes has no
                    // `edit` line to name it with. A hand-written store may
                    // still say it, and what it has said is that this digest
                    // is not an operation document.
                    Some(Body::Forgotten(_)) | None => {
                        return Err(MaterialiseError::MissingOperations {
                            document: *named,
                            named_by: revision,
                        });
                    }
                }
            } else if let Some(payload) = document.text.get(file)
                && let Some(creation) = self.creation_for(payload, revision)?
            {
                held.insert(revision, Held::Operations(*payload, creation));
            }
        }
        Ok(held)
    }

    /// The creation document a `text` payload is equivalent to, redactions
    /// folded in.
    ///
    /// Decision 0014 meets 0017 here: a created file's lines are items too,
    /// so forgetting one destroys the payload and leaves a forgetting
    /// document naming its digest — the shape of the creation, minus the
    /// destroyed lines. A payload that is missing with nothing standing in
    /// for it is still [`MaterialiseError::MissingPayload`], because
    /// transport having more to deliver is ordinary and destruction is
    /// recorded.
    fn creation_for(
        &self,
        payload: &RevisionId,
        named_by: RevisionId,
    ) -> Result<Option<OperationDocument>, MaterialiseError> {
        let bytes = self
            .payload(payload)
            .map_err(|error| MaterialiseError::Unreadable {
                payload: *payload,
                because: error.to_string(),
            })?;
        let base = match bytes {
            Some(bytes) => {
                let text =
                    String::from_utf8(bytes).map_err(|_| MaterialiseError::PayloadNotText {
                        payload: *payload,
                        named_by,
                    })?;
                replay::creation(&text)
            }
            None => None,
        };
        // Its own bytes are here, so nothing here has redacted them: the
        // directory is not asked to confirm an absence a hash already did.
        let forgetting = if base.is_some() {
            self.stand_ins_beside(payload)
        } else {
            self.forgetting(payload)
        }
        .map_err(MaterialiseError::unreadable)?;
        if base.is_none() && forgetting.is_empty() {
            // An empty payload is never named (decision 0017), so a named
            // payload with no bytes and no stand-in is one nothing delivered.
            return Err(MaterialiseError::MissingPayload {
                payload: *payload,
                named_by,
            });
        }
        Ok(crate::format::stand_in(
            base.as_ref(),
            &forgetting.iter().collect::<Vec<_>>(),
        ))
    }

    /// What one file holds at `head`, whichever kind of file it is.
    ///
    /// Decision 0017: `cat` and `status` ask this, because the answer for a
    /// photograph is bytes and the answer for prose is lines, and which one it
    /// is was decided when the file was added.
    pub fn content_at(
        &self,
        head: &RevisionId,
        file: &FileId,
    ) -> Result<Content, MaterialiseError> {
        self.content_at_heads(&[*head], file)
    }

    /// What one file holds at several heads, whichever kind of file it is.
    pub fn content_at_heads(
        &self,
        heads: &[RevisionId],
        file: &FileId,
    ) -> Result<Content, MaterialiseError> {
        self.content_in(&self.merged_tree_of(heads)?.tree, heads, file)
    }

    /// What one file holds at several heads, given the tree they leave.
    ///
    /// [`Store::content_at_heads`] without the merge that finds the file's
    /// kind: `tree` is [`Store::merged_tree_of`] those heads, which a caller
    /// asking after every file in it — a comparison, a survey of the folder —
    /// already holds, and would otherwise have to merge again for each file.
    /// Handed a tree from other heads, this answers from that tree's file
    /// set.
    pub fn content_in(
        &self,
        tree: &Tree,
        heads: &[RevisionId],
        file: &FileId,
    ) -> Result<Content, MaterialiseError> {
        let entry = tree
            .entry(file)
            .ok_or(MaterialiseError::NoSuchFile { file: *file })?;
        match entry.kind {
            // One head is decision 0032's rule, which is what `update` reads a
            // file by and what `content` documents — the merge below is the
            // same answer arrived at the long way, and is what several heads
            // between them still need.
            Kind::Lines => Ok(Content::Lines(match heads {
                [head] => self.content(head, file)?,
                heads => self.merged_content_of(heads, file)?.state,
            })),
            // Decision 0067: what the tree holds for a file of bytes is the
            // digest the revision states, and that is the answer — the store
            // is not asked for the file, and a store that has not received the
            // bytes yet still says what the file is. Whether they have arrived
            // is a different question with its own answer
            // ([`Store::payload_file`]), asked by whoever wants them.
            Kind::Whole => {
                Ok(Content::Whole(entry.payload.ok_or(
                    MaterialiseError::ContestedContent { file: *file },
                )?))
            }
            // Decision 0040: there are no bytes, and inventing some would be a
            // rendering. What a link holds is where it points, which is a
            // question with its own answer and its own spelling.
            Kind::Link => Err(MaterialiseError::IsALink {
                file: *file,
                target: entry
                    .target
                    .as_ref()
                    .map(ToString::to_string)
                    .unwrap_or_default(),
            }),
        }
    }

    /// What this repository's history does not take.
    ///
    /// Decision 0011: `history/skipped/` is a fact about the repository
    /// rather than about the person, so it lives here and travels with the
    /// store.
    pub fn skipped(&self) -> &Skipped {
        &self.skipped
    }

    /// Every bookmark, by name.
    pub fn names(&self) -> &BTreeMap<String, Bookmark> {
        &self.names
    }

    /// What one bookmark points at, if it exists.
    ///
    /// The target alone, because *what does this point at* is what nearly
    /// every caller asks. [`Store::bookmark`] answers both halves.
    pub fn name(&self, name: &str) -> Option<Name> {
        self.names.get(name).map(|bookmark| bookmark.target)
    }

    /// One bookmark whole: what it points at, and whether its name travels.
    pub fn bookmark(&self, name: &str) -> Option<Bookmark> {
        self.names.get(name).copied()
    }

    /// Write a revision into the store, named by its digest.
    ///
    /// Append-only: an existing file is never renamed or overwritten. Writing
    /// a revision the store already holds is therefore not an error but a
    /// no-op, which is what makes two replicas that deterministically produce
    /// one revision produce one file.
    pub fn insert(&mut self, document: &RevisionDocument) -> Result<RevisionId, StoreError> {
        let id = digest(&document.write());
        self.insert_at(document, &format!("{id}{REVISION_SUFFIX}"))
    }

    /// Write a revision into the store under `name`, within `revisions/`.
    ///
    /// Decision 0019: a writer names the file it is creating rather than
    /// renaming it afterwards, so the name comes from the caller — which is
    /// the one place that knows what the store already holds. `name` may
    /// carry `/`, and the directories it names are made.
    pub fn insert_at(
        &mut self,
        document: &RevisionDocument,
        name: &str,
    ) -> Result<RevisionId, StoreError> {
        // A store that opened from a kept graph has been told what each
        // revision says (decision 0101). Before it adds to them it reads
        // them, each hashed and held to that: a revision is not written on
        // the word of a cache.
        self.read_every_document()?;
        let bytes = document.write();
        // Read back before it is written: a store holding a revision nothing
        // can read does not open, and there is no command that takes one out.
        RevisionDocument::parse(&bytes).map_err(|error| StoreError::Unwritable { error })?;
        let id = digest(&bytes);
        let path = within(&self.root.join(REVISIONS_DIR), name);

        // Where the set ends. Every writer — `record`, `carry`, `receive`,
        // `fetch`, `export` — lands content first and the revision that
        // names it last, and this is the one door a revision goes through;
        // so the barrier that keeps 0011 and 0017's rule, that a revision
        // never survives a crash its content did not, is issued here, once,
        // for everything handed over since the last. Decision 0075.
        self.files
            .barrier(&self.root)
            .map_err(|error| StoreError::io(&self.root, error))?;
        write_once(&self.files, &path, &bytes)?;
        // Both halves of what a store holds a document as, and neither has to
        // be read back: the revision is this document's own projection and the
        // bytes are the ones just written.
        let held = Document::new(document.to_revision(), bytes, path);
        let _ = held.whole.set(document.clone());
        self.documents.insert(id, held);
        self.stating = OnceCell::new();
        self.graph = OnceCell::new();
        self.heads.get_mut().clear();
        self.resolved.get_mut().take();
        self.kept.get_mut().clear();
        // And where the catalogue is kept, for the same reason: whatever a
        // writer filed since the last revision is now named by one, and a
        // reader in the next command should find it without walking
        // `operations/` for it. Decision 0077.
        self.keep_catalogue();
        Ok(id)
    }

    /// Hold a revision as though it were written, without writing it.
    ///
    /// Decision 0059's all-or-nothing. The inline rewrites — an amendment or
    /// an abandonment that forces carries — owe one plan covering every
    /// revision they touch, and a carry is planned against a store that
    /// already holds the rewrite it is carrying onto. So the rewrite is held
    /// here first, the carry is worked out over it, and only a plan with no
    /// refusal in it reaches the disk.
    ///
    /// `None` where the store already holds these bytes, which is the one
    /// case [`Store::withdraw`] must not undo. Crate-private, because a
    /// document that is held and not written is a lie to every other reader
    /// and its lifetime is exactly one planner's.
    pub(crate) fn provisionally(&mut self, document: &RevisionDocument) -> Option<RevisionId> {
        let bytes = document.write();
        let id = digest(&bytes);
        if self.documents.contains_key(&id) {
            return None;
        }
        // The path a reader would be sent to if it ever read this back, which
        // it cannot: the whole document is set below, so nothing parses the
        // bytes and nothing opens the file.
        let held = Document::new(
            document.to_revision(),
            bytes,
            self.root
                .join(REVISIONS_DIR)
                .join(format!("{id}{REVISION_SUFFIX}")),
        );
        let _ = held.whole.set(document.clone());
        self.documents.insert(id, held);
        self.stating = OnceCell::new();
        self.graph = OnceCell::new();
        self.heads.get_mut().clear();
        self.resolved.get_mut().take();
        self.kept.get_mut().clear();
        Some(id)
    }

    /// Take back a provisionally held revision.
    ///
    /// Paired with every [`Store::provisionally`] that answered `Some`, on
    /// the refusing path and the writing one alike — what is written is
    /// written by the ordinary insert, so that the file and the memory of it
    /// are made by the one call that makes them everywhere else.
    pub(crate) fn withdraw(&mut self, id: &RevisionId) {
        self.documents.remove(id);
        self.stating = OnceCell::new();
        self.graph = OnceCell::new();
        self.heads.get_mut().clear();
        self.resolved.get_mut().take();
        self.kept.get_mut().clear();
    }

    /// Whether this store already holds the bytes `id` names, for a writer
    /// deciding whether to file them.
    ///
    /// The catalogue this store holds, walked or not. Decision 0077: a `no`
    /// from one taken from the cache can cost a second copy of bytes that
    /// arrived without passing through here, which every reader resolves and
    /// `check` notes, and believing it is what keeps a record from walking
    /// every revision the store has ever held.
    ///
    /// A `yes` is checked, by hashing the file it names. Decision 0078 keeps
    /// the cache where the host says, which a store does not outlive: a
    /// folder deleted and made again at the same path finds the catalogue its
    /// predecessor kept, naming bytes this store never held. Believed, that
    /// `yes` would leave the bytes unwritten and the revision naming them
    /// unreadable. It is paid only where the answer is `yes` — bytes filed a
    /// second time, which is rare — and a `yes` that does not hash is a `no`.
    fn already_holds(&self, id: &RevisionId) -> Result<bool, StoreError> {
        let Some(filed) = self.catalogue()?.at(id) else {
            return Ok(false);
        };
        let path = self.root.join(&filed.path);
        match crate::fs::digest_of(&self.files, &path) {
            Ok(found) => Ok(found == *id),
            Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(false),
            Err(error) => Err(StoreError::io(&path, error)),
        }
    }

    /// Write an operation document into the store, named by its digest.
    ///
    /// Append-only on the same terms as [`Store::insert`], and for the extra
    /// reason 0007 gives: two revisions that made byte-identical edits share
    /// one document, so writing one twice is ordinary rather than suspicious.
    pub fn insert_operation(
        &mut self,
        document: &OperationDocument,
    ) -> Result<RevisionId, StoreError> {
        let id = digest(&document.write());
        self.insert_operation_at(document, &format!("{id}{OPERATION_SUFFIX}"))
    }

    /// Write an operation document under `name`, within `operations/`.
    ///
    /// A document the store already holds is not written again, wherever it
    /// sits: 0016's rule that a document two revisions name lives under one of
    /// them, arrived at from the writing side.
    pub fn insert_operation_at(
        &mut self,
        document: &OperationDocument,
        name: &str,
    ) -> Result<RevisionId, StoreError> {
        let bytes = document.write();
        let id = digest(&bytes);
        if self.already_holds(&id)? {
            return Ok(id);
        }
        let path = within(&self.root.join(OPERATIONS_DIR), name);
        write_once(&self.files, &path, &bytes)?;
        // Catalogued from what was just written rather than by reading it
        // back: a writer knows the path, the digest and what the document
        // forgets, so recording does not pay for a pass over the directory
        // to learn what it has itself done.
        let filed = self.located(&path, document.forgets);
        self.catalogue_to_add()?.insert(id, filed);
        self.read
            .borrow_mut()
            .operations
            .insert(id, document.clone());
        Ok(id)
    }

    /// Write a resolution into the store under `name`, within `operations/`.
    ///
    /// Decision 0032 files a resolution exactly where an operation document
    /// goes and under the same suffix, because an `edit` line names either
    /// and a person reading the store should find the file beside the
    /// revision that wrote it either way.
    pub fn insert_resolution_at(
        &mut self,
        document: &ResolutionDocument,
        name: &str,
    ) -> Result<RevisionId, StoreError> {
        let bytes = document.write();
        let id = digest(&bytes);
        if self.already_holds(&id)? {
            return Ok(id);
        }
        let path = within(&self.root.join(OPERATIONS_DIR), name);
        write_once(&self.files, &path, &bytes)?;
        // A resolution can forget too: what it holds of its own is the items
        // its `insert` pieces mint, and 0014 destroys those exactly as it
        // destroys an operation document's.
        let filed = self.located(&path, document.forgets);
        self.catalogue_to_add()?.insert(id, filed);
        self.read
            .borrow_mut()
            .resolutions
            .insert(id, document.clone());
        Ok(id)
    }

    /// Write the stand-in for a forgotten payload under `name`, within
    /// `operations/`.
    ///
    /// Decision 0066 files it exactly where a payload sat and under the
    /// document suffix, because that is what it now is: a person opening the
    /// revision's folder finds a document where the photograph was, saying
    /// what became of it.
    pub fn insert_forgotten_payload_at(
        &mut self,
        document: &ForgottenPayload,
        name: &str,
    ) -> Result<RevisionId, StoreError> {
        let bytes = document.write();
        let id = digest(&bytes);
        if self.already_holds(&id)? {
            return Ok(id);
        }
        let path = within(&self.root.join(OPERATIONS_DIR), name);
        write_once(&self.files, &path, &bytes)?;
        let filed = self.located(&path, Some(document.forgets));
        self.catalogue_to_add()?.insert(id, filed);
        let mut read = self.read.borrow_mut();
        read.forgotten.insert(id, *document);
        // A stand-in is what a listing is asked about, and this one is new.
        read.looked.clear();
        drop(read);
        Ok(id)
    }

    /// Write a payload into the store, named by its digest.
    ///
    /// Append-only on [`Store::insert`]'s terms, and with more reason to be:
    /// two revisions that add byte-identical files share one payload, and a
    /// file added, dropped, and added again is the same bytes twice.
    ///
    /// No extension, because a payload's name is the one place the file's own
    /// name belongs and `arrange` is what puts it there.
    pub fn insert_payload(&mut self, bytes: &[u8]) -> Result<RevisionId, StoreError> {
        let id = digest(bytes);
        self.insert_payload_at(bytes, &id.to_string())
    }

    /// Write a payload under `name`, within `operations/`.
    ///
    /// A payload the store already holds is not written again, wherever it
    /// sits — which matters more here than for a document, since the same
    /// photograph added twice is the same megabytes twice.
    pub fn insert_payload_at(
        &mut self,
        bytes: &[u8],
        name: &str,
    ) -> Result<RevisionId, StoreError> {
        let id = digest(bytes);
        self.insert_payload_in_pieces(&id, name, &mut |into| into.write_all(bytes))
    }

    /// Write a payload under `name`, fed in pieces, without holding it.
    ///
    /// Decision 0067's write half. `id` is what the pieces are promised to
    /// hash to, and it has to be known first because it is what decides
    /// whether this store already holds them — the dedup
    /// [`Store::insert_payload_at`] performs, which matters more for a payload
    /// than for a document since the same photograph added twice is the same
    /// megabytes twice.
    ///
    /// **Nothing lands unverified.** The pieces are hashed as they are
    /// written, and a total that is not `id` refuses at the last one, which
    /// leaves the destination exactly as it stood and reports
    /// [`StoreError::PayloadMismatch`]. A caller feeding a file therefore
    /// learns that the file changed underneath it rather than filing bytes
    /// under a name that lies about them.
    pub fn insert_payload_in_pieces(
        &mut self,
        id: &RevisionId,
        name: &str,
        feed: &mut dyn FnMut(&mut dyn io::Write) -> io::Result<()>,
    ) -> Result<RevisionId, StoreError> {
        if self.already_holds(id)? {
            return Ok(*id);
        }
        let path = within(&self.root.join(OPERATIONS_DIR), name);
        let mut found = None;
        write_once_from_pieces(&self.files, &path, id, &mut found, feed)?;
        if let Some(found) = found.filter(|found| found != id) {
            return Err(StoreError::PayloadMismatch {
                file: path,
                wanted: *id,
                found,
            });
        }
        // Catalogued from what was written: a payload carries no grammar, so
        // there is nothing here for a reader to have learned by parsing it.
        let mut filed = self.located(&path, None);
        filed.document = false;
        self.catalogue_to_add()?.insert(*id, filed);
        Ok(*id)
    }

    /// Take a payload from a file, copying it into `operations/` in one pass.
    ///
    /// Decision 0067's answer to `record`: the folder's own copy of a
    /// photograph is the only one that has to exist, so it is read once,
    /// hashed on the way past, and written where the revision will name it.
    /// `id` is what the file was already found to hash to — by
    /// what a host kept of the folder or by a read of its own — and a file that no longer
    /// hashes to it is reported rather than filed.
    ///
    /// `files` is where `from` is, which need not be where this store is.
    pub fn insert_payload_from<G: Filesystem + ?Sized>(
        &mut self,
        files: &G,
        from: &Path,
        id: &RevisionId,
        name: &str,
    ) -> Result<RevisionId, StoreError> {
        self.insert_payload_in_pieces(id, name, &mut |into| {
            crate::fs::hand_over(files, from, into).map(|_| ())
        })
    }

    /// Point a bookmark at something, creating or moving it.
    ///
    /// Bookmarks are the only mutable files in a store, and therefore its
    /// entire conflict surface.
    ///
    /// **The travel axis is kept, not restated.** Decision 0062: moving a
    /// bookmark is what `record` does on every commit, and a bookmark that
    /// un-privatised itself because somebody recorded onto it would be the
    /// leak the axis exists to prevent, arriving from the one command nobody
    /// thinks of as a disclosure. A bookmark that does not exist yet is
    /// shared, which is every bookmark written before 0062.
    /// [`Store::set_bookmark`] is what states both facts at once.
    pub fn set_name(&mut self, name: &str, target: Name) -> Result<(), StoreError> {
        let private = self.names.get(name).is_some_and(|had| had.private);
        self.set_bookmark(name, Bookmark { target, private })
    }

    /// Point a bookmark at something and say whether its name travels.
    pub fn set_bookmark(&mut self, name: &str, bookmark: Bookmark) -> Result<(), StoreError> {
        // Decision 0071: the one door into `names/`, so the grammar is asked
        // here and every ingress — a person, an export onto a copy, a bookmark
        // arriving in a fetch — is asking it. `check_name` refuses `..` and a
        // leading `/` among the rest, which is what keeps a name from choosing
        // where in the store its own file goes.
        if name.parse::<FileId>().is_ok() {
            return Err(StoreError::NameIsAnIdentifier {
                name: name.to_owned(),
            });
        }
        check_name(name).map_err(|because| StoreError::UnusableName {
            name: name.to_owned(),
            because: because.to_string(),
        })?;
        let path = self.name_path(name);
        // A name with structure in it is a file in a directory that may not be
        // there yet. Made before the write for the reason `rename`'s contract
        // gives: the caller makes the parent, since a filesystem is not asked
        // to guess at one.
        if let Some(parent) = path.parent() {
            self.files
                .create_directory(parent)
                .map_err(|error| StoreError::io(parent, error))?;
        }
        self.files
            .write(&path, bookmark.write().as_bytes())
            .map_err(|error| StoreError::io(&path, error))?;
        self.names.insert(name.to_owned(), bookmark);
        Ok(())
    }

    /// The file one bookmark's name puts it at.
    ///
    /// Decision 0071: the name is the path under `names/`, with `.txt` on the
    /// end. `Path::join` reads the `/` in a name as the separator it is, which
    /// is the whole of what nesting costs here.
    fn name_path(&self, name: &str) -> PathBuf {
        self.root
            .join(NAMES_DIR)
            .join(format!("{name}{NAME_SUFFIX}"))
    }

    /// Delete a bookmark, and the file stating it.
    ///
    /// The other direction of [`Store::set_bookmark`], and decision 0073 makes
    /// it a door a caller may use rather than only 0052's export onto a copy it
    /// already made: a published copy states the names the origin shares, so a
    /// bookmark the origin deleted, made `private`, or moved off the copy's own
    /// history leaves the copy on the next export.
    ///
    /// One removal for both of 0062's axes, because a bookmark that is going
    /// takes its axis with it — there is no half of it left to state.
    ///
    /// **A deletion is local, and not a withdrawal.** `receive` fills in every
    /// name the receiver lacks, so a name deleted here comes straight back from
    /// a replica that still holds it. Nothing recorded goes with it either: the
    /// revisions the bookmark pointed at are where they were, and `prune` takes
    /// only superseded work, so a name is a label rather than the thing that
    /// keeps history alive.
    ///
    /// Returns whether a file was there to remove. A file already gone is not
    /// an error, for the reason `remove_skipped` beside it answers the same
    /// way: the plan naming it was worked out from a listing rather than held
    /// under a lock.
    pub fn remove_name(&mut self, name: &str) -> Result<bool, StoreError> {
        let path = self.name_path(name);
        let removed = match self.files.remove_file(&path) {
            Ok(()) => true,
            Err(error) if error.kind() == io::ErrorKind::NotFound => false,
            Err(error) => return Err(StoreError::io(&path, error)),
        };
        self.names.remove(name);
        // Decision 0071: a name with structure in it leaves a directory
        // behind, and a `names/feature/` holding nothing says a `feature/`
        // bookmark is here when none is. Tidied the way `arrange` tidies —
        // upwards until `remove_directory` refuses, which it does for any
        // directory still holding something — and `names/` itself is the
        // boundary, however empty a removal leaves it.
        if removed && let Some(parent) = path.parent() {
            let boundary = self.root.join(NAMES_DIR);
            let mut empty = parent;
            while empty != boundary && self.files.remove_directory(empty).is_ok() {
                match empty.parent() {
                    Some(above) => empty = above,
                    None => break,
                }
            }
        }
        Ok(removed)
    }

    /// Add rules to `history/skipped/`, one file to a rule.
    ///
    /// Creation rather than replacement, which gives this decision 0026's
    /// property: two `skip` commands running at once do not write over one
    /// another, because neither writes a file the other is writing. A rule
    /// already stated is left where it is, under whatever label states it.
    ///
    /// Returns the file each new rule was written to, since that is what a
    /// person needs to delete it again.
    ///
    /// Decision 0011 puts these in `names/`'s company — synced, and a fact
    /// about the repository rather than about the person.
    pub fn add_skipped(&mut self, rules: &[Rule]) -> Result<Vec<String>, StoreError> {
        let directory = self.root.join(SKIPPED_DIR);
        let mut written = Vec::new();
        let mut added: Vec<(Rule, Option<String>)> = Vec::new();
        for rule in rules {
            if self.skipped.rules().any(|had| had == rule)
                || added.iter().any(|(had, _)| had == rule)
            {
                continue;
            }
            let line = format!("{rule}\n");
            let mut label = rule.label();
            // A label another rule already holds yields to the one derived
            // from the rule itself, which is 0018's collision suffix reached
            // by 0018's reasoning: a name that depends on what a directory
            // holds depends on which replica is looking.
            if !self.write_rule(&within(&directory, &label), &line)? {
                label = rule.digest_label();
                self.write_rule(&within(&directory, &label), &line)?;
            }
            added.push((rule.clone(), Some(label.clone())));
            written.push(label);
        }
        self.skipped = Skipped::stated(
            self.skipped
                .stating()
                .map(|(rule, file)| (rule.clone(), file.map(str::to_owned)))
                .chain(added),
        );
        Ok(written)
    }

    /// Drop these rules, deleting the file of `skipped/` each is stated in.
    ///
    /// The other direction of [`Store::add_skipped`], and the only caller is
    /// decision 0052's export onto a copy it already made: a published copy
    /// states the rules the origin shares, so a rule the origin deleted or
    /// made `private` leaves the copy on the next export. Deletion rather than
    /// rewriting, because decision 0045 made a rule a file — and a rule stated
    /// in no file is simply forgotten, since there is nothing to remove.
    ///
    /// A file already gone is not an error: the plan naming it was worked out
    /// from a listing rather than held under a lock, and a rule somebody
    /// deleted in between is a rule where this wanted it.
    pub(super) fn remove_skipped(&mut self, rules: &[Rule]) -> Result<usize, StoreError> {
        let directory = self.root.join(SKIPPED_DIR);
        let mut removed = 0;
        let mut kept: Vec<(Rule, Option<String>)> = Vec::new();
        for (rule, file) in self.skipped.stating() {
            if !rules.iter().any(|dropped| dropped == rule) {
                kept.push((rule.clone(), file.map(str::to_owned)));
                continue;
            }
            let Some(file) = file else { continue };
            let path = within(&directory, file);
            match self.files.remove_file(&path) {
                Ok(()) => removed += 1,
                Err(error) if error.kind() == io::ErrorKind::NotFound => {}
                Err(error) => return Err(StoreError::io(&path, error)),
            }
        }
        self.skipped = Skipped::stated(kept);
        prune::remove_empty_directories(&self.files, &directory)?;
        Ok(removed)
    }

    /// Write one rule file, saying whether the name was this rule's to take.
    ///
    /// A file already there stating the same rule is this rule's file: two
    /// replicas that spelled one rule spelled one name, which is what makes
    /// receiving a copy rather than a merge.
    fn write_rule(&self, path: &Path, line: &str) -> Result<bool, StoreError> {
        if let Some(parent) = path.parent() {
            self.files
                .create_directory(parent)
                .map_err(|error| StoreError::io(parent, error))?;
        }
        match self.files.create_new(path, line.as_bytes()) {
            Ok(()) => Ok(true),
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {
                let text = read_to_string(&self.files, path)
                    .map_err(|error| StoreError::io(path, error))?;
                let held =
                    Skipped::rule_in(&text).map_err(|error| StoreError::MalformedSkipped {
                        file: path.to_path_buf(),
                        error,
                    })?;
                Ok(held.is_some_and(|held| format!("{held}\n") == line))
            }
            Err(error) => Err(StoreError::io(path, error)),
        }
    }

    /// Every file under a reserved directory that travels, said relative to
    /// the store root with `/` for a separator.
    ///
    /// Decision 0053. Found by the walk everything else here is found by, so
    /// a tool may file its own directory however it likes, and never opened:
    /// the class is the whole of what transport has to know, and reading one
    /// of these files would be the grammar decision 0046 refused.
    fn travelling_files(&self) -> Result<Vec<String>, StoreError> {
        let mut found = Vec::new();
        for (directory, travel) in RESERVED_DIRS {
            if travel != Travel::TravelsAndUnions {
                continue;
            }
            for path in walk(&self.files, &self.root, directory)?.files {
                // Decision 0022: a file the platform wrote into our folder is
                // somebody else's, here as everywhere else in this store.
                if platform_file(&path) {
                    continue;
                }
                if let Some(label) = label_of(&self.root, &path) {
                    found.push(label);
                }
            }
        }
        found.sort();
        Ok(found)
    }

    /// The bytes of one file [`Store::travelling_files`] named.
    fn travelling_file(&self, label: &str) -> Result<Vec<u8>, StoreError> {
        let path = within(&self.root, label);
        self.files
            .read(&path)
            .map_err(|error| StoreError::io(&path, error))
    }

    /// Put one travelling file here, saying whether the name was free.
    ///
    /// `create_new`, and nothing after it. This is where the class parts from
    /// [`write_once`]: that helper reads back what it found and insists on the
    /// same bytes, because the name is a digest *this* code computed under a
    /// rule it owns. Here the name was computed by somebody else under a rule
    /// nothing here has read, so the only promise that can be kept is add-only
    /// — a name already taken is left exactly as it is, unread.
    fn carry_travelling(&self, label: &str, bytes: &[u8]) -> Result<bool, StoreError> {
        let path = within(&self.root, label);
        if let Some(parent) = path.parent() {
            self.files
                .create_directory(parent)
                .map_err(|error| StoreError::io(parent, error))?;
        }
        match self.files.create_new(&path, bytes) {
            Ok(()) => Ok(true),
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => Ok(false),
            Err(error) => Err(StoreError::io(&path, error)),
        }
    }
}

/// Delete the `cache/` a store written before decision 0078 kept inside
/// itself, and say nothing about it.
///
/// Everything in it is derived, `README.txt` included, and it is the one
/// directory a store reserves for itself that nothing reads. What will not
/// delete — a read-only filesystem, a file somebody else put there — stays,
/// and costs nothing: nothing reads it.
fn clear_legacy_cache<F: Filesystem + ?Sized>(files: &F, root: &Path) {
    let directory = root.join(CACHE_DIR);
    let Ok(entries) = files.entries(&directory) else {
        return;
    };
    for entry in entries {
        if entry.kind == fs::Kind::File {
            let _ = files.remove_file(&entry.path);
        }
    }
    let _ = files.remove_directory(&directory);
}

/// One of the store's directories, joined with a name that may carry `/`.
fn within(directory: &Path, name: &str) -> PathBuf {
    let mut path = directory.to_path_buf();
    for component in name.split('/') {
        path.push(component);
    }
    path
}

/// Write a digest-named file, never renaming or overwriting one.
///
/// A file that is already there is the same file, because its name is its
/// digest — confirmed rather than assumed.
fn write_once<F: Filesystem + ?Sized>(
    files: &F,
    path: &Path,
    bytes: &[u8],
) -> Result<(), StoreError> {
    // Decision 0018 files a path as a path, so a writer makes the directories
    // the name asks for. `create_directory` is content-free: it makes what the
    // name says and nothing else.
    if let Some(parent) = path.parent() {
        files
            .create_directory(parent)
            .map_err(|error| StoreError::io(parent, error))?;
    }
    // One operation rather than a test and a write, which is the whole reason
    // the trait has it: the window between the two is where a second writer
    // producing the same revision leaves half a document under a name that
    // promises its digest.
    match files.create_new(path, bytes) {
        Ok(()) => {}
        Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {
            let existing = files
                .read(path)
                .map_err(|error| StoreError::io(path, error))?;
            if existing != bytes {
                return Err(StoreError::ContentMismatch {
                    file: path.to_path_buf(),
                });
            }
        }
        Err(error) => return Err(StoreError::io(path, error)),
    }
    Ok(())
}

/// [`write_once`] for a file nobody is holding: hashed as it is written, and
/// landed only if it hashed to the name it is going under.
///
/// Decision 0067. The exclusive create [`write_once`] uses cannot be had here
/// — the bytes arrive over time, and a create that must not already exist
/// would have to hold the destination open across the whole of them — so the
/// look and the write are two steps, and what makes that safe is what makes
/// it safe everywhere else in this store: **the name is the digest**. Two
/// writers racing to file one payload write the same bytes, and a writer that
/// finds the name taken checks it by hashing rather than by trusting, so a
/// file that is *not* those bytes is reported exactly as [`write_once`]
/// reports it.
///
/// `found` is what the pieces actually hashed to, which the caller compares
/// against what it promised; a mismatch has already refused the landing by the
/// time this returns.
fn write_once_from_pieces<F: Filesystem + ?Sized>(
    files: &F,
    path: &Path,
    id: &RevisionId,
    found: &mut Option<RevisionId>,
    feed: &mut dyn FnMut(&mut dyn io::Write) -> io::Result<()>,
) -> Result<(), StoreError> {
    if files
        .look(path)
        .map_err(|error| StoreError::io(path, error))?
        .is_some()
    {
        let holds =
            crate::fs::digest_of(files, path).map_err(|error| StoreError::io(path, error))?;
        if holds != *id {
            return Err(StoreError::ContentMismatch {
                file: path.to_path_buf(),
            });
        }
        *found = Some(*id);
        return Ok(());
    }
    // Decision 0018 files a path as a path, so a writer makes the directories
    // the name asks for.
    if let Some(parent) = path.parent() {
        files
            .create_directory(parent)
            .map_err(|error| StoreError::io(parent, error))?;
    }
    let mut hashed = None;
    let landing = crate::fs::write_from_pieces(files, path, &mut |into| {
        let mut hashing = Hashing {
            into,
            hasher: crate::format::Hasher::new(),
        };
        feed(&mut hashing)?;
        let taken = hashing.hasher.finish();
        hashed = Some(taken);
        if taken != *id {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("what was fed hashes to {taken} rather than {id}"),
            ));
        }
        Ok(())
    });
    *found = hashed;
    match landing {
        Ok(()) => Ok(()),
        // A mismatch is the caller's to report, in its own words, and the
        // destination has already been left alone.
        Err(_) if hashed.is_some_and(|taken| taken != *id) => Ok(()),
        Err(error) => Err(StoreError::io(path, error)),
    }
}

/// A sink that hashes everything on its way through to another one.
struct Hashing<'a> {
    into: &'a mut dyn io::Write,
    hasher: crate::format::Hasher,
}

impl io::Write for Hashing<'_> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        let written = self.into.write(bytes)?;
        self.hasher.update(&bytes[..written]);
        Ok(written)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.into.flush()
    }
}

/// Read `history/skipped/`, which a store need not have.
///
/// Decision 0045: every file states one rule, the label states nothing, and a
/// rule stated twice is stated once. Read at the top of a walk that already
/// recurses, so a person may group their rules into directories exactly as
/// 0016 lets them group everything else.
fn read_skipped<F: Filesystem + ?Sized>(files: &F, root: &Path) -> Result<Skipped, StoreError> {
    let directory = root.join(SKIPPED_DIR);
    let mut rules = Vec::new();
    for path in walk(files, root, SKIPPED_DIR)?.files {
        // Decision 0022: Finder writes into every directory it is shown, and
        // this is a directory built to be opened.
        if platform_file(&path) {
            continue;
        }
        let text = read_to_string(files, &path).map_err(|error| StoreError::io(&path, error))?;
        let rule = Skipped::rule_in(&text).map_err(|error| StoreError::MalformedSkipped {
            file: path.clone(),
            error,
        })?;
        if let Some(rule) = rule {
            rules.push((rule, label_of(&directory, &path)));
        }
    }
    Ok(Skipped::stated(rules))
}

/// What a rule file is called, under `skipped/`, with `/` for a separator.
fn label_of(directory: &Path, path: &Path) -> Option<String> {
    let rest = path.strip_prefix(directory).ok()?;
    let mut label = String::new();
    for component in rest.components() {
        if !label.is_empty() {
            label.push('/');
        }
        label.push_str(&component.as_os_str().to_string_lossy());
    }
    Some(label)
}

/// What a store's header file said that this reader could not accept.
pub(super) enum HeaderFault {
    /// The first line names a format this reader does not have.
    Format(String),
    /// A line in the block below it states something this reader does not know.
    Layout(String),
}

/// Read a store's header text: the format line, the block under it, the note.
///
/// The file has a document's shape and none of its weight — preamble, headers
/// to the first blank line, then a body, exactly decision 0002's layout — and
/// nothing hashes it and no document references it. That is why the gate is
/// here (decision 0069) and not in a document (0047): changing a document's
/// preamble changes its digest, and changing this changes nothing's.
///
/// **The block is closed and empty.** No header this release writes or reads
/// belongs there, so a line found in it was written by a newer Historica, and
/// saying so is the whole of what this release can do for the person holding
/// it. What it must not do is take the first line and call the rest prose,
/// which is a reader promising it can never be warned about a layout it does
/// not know.
pub(super) fn read_header(text: &str) -> Result<(), HeaderFault> {
    let mut lines = text.lines();
    let preamble = lines.next().unwrap_or_default();
    if preamble != format::PREAMBLE {
        return Err(HeaderFault::Format(preamble.to_owned()));
    }
    // The block being empty means the blank line arrives immediately, so one
    // line is the whole of the reading. A file that ends here has an empty
    // block too, and decision 0021's note is optional.
    match lines.next() {
        None | Some("") => Ok(()),
        Some(line) => Err(HeaderFault::Layout(line.to_owned())),
    }
}

/// Read and validate the store's header.
///
/// The header is the reader's gate (decision 0017): a reader that does not
/// know the format the first line names refuses the store at the file that
/// says so, rather than reading four fifths of it and calling the result a
/// history. The gate takes in the block under that line (decision 0069),
/// which is empty and stays that way until something needs it.
fn check_header<F: Filesystem + ?Sized>(files: &F, root: &Path) -> Result<(), StoreError> {
    let header = root.join(HEADER_FILE);
    let text = match read_to_string(files, &header) {
        Ok(text) => text,
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            return Err(StoreError::NotAStore {
                path: root.to_path_buf(),
            });
        }
        Err(error) => return Err(StoreError::io(&header, error)),
    };
    match read_header(&text) {
        Ok(()) => Ok(()),
        Err(HeaderFault::Format(found)) => Err(StoreError::UnknownVersion { found }),
        Err(HeaderFault::Layout(found)) => Err(StoreError::UnknownLayout { found }),
    }
}

#[cfg(all(test, unix))]
mod path_order_tests {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt as _;
    use std::path::{Path, PathBuf};

    use super::{plain, plain_order, sort_by_path};

    /// Bytes drawn from the few that matter to a path's order: a separator, a
    /// dot, and letters either side of both.
    fn spelled(input: &[u8]) -> Vec<u8> {
        input
            .iter()
            .map(|byte| b"/.!a~b/-"[usize::from(*byte) % 8])
            .collect()
    }

    /// The order worked out from bytes is the order `Path` gives, for every
    /// pair of paths spelled plainly, and nothing else is called plain.
    #[test]
    fn two_plain_paths_order_as_path_orders_them() {
        bolero::check!().for_each(|input: &[u8]| {
            let (left, right) = input.split_at(input.len() / 2);
            let (left, right) = (spelled(left), spelled(right));
            if !plain(&left) || !plain(&right) {
                return;
            }
            let (one, other) = (
                Path::new(OsStr::from_bytes(&left)),
                Path::new(OsStr::from_bytes(&right)),
            );
            assert_eq!(
                plain_order(&left, &right),
                one.cmp(other),
                "{one:?} against {other:?}"
            );
        });
    }

    /// What `Path` reads as something other than its bytes is not plain.
    #[test]
    fn a_path_path_would_rewrite_is_not_plain() {
        for path in [
            "a//b", "a/", "./a", "a/./b", "a/..", "../a", ".", "..", "//",
        ] {
            assert!(!plain(path.as_bytes()), "{path}");
        }
        for path in ["", "/", "a", "/a", "a/b", ".a", "a..", "a/.b/c..d", "..."] {
            assert!(plain(path.as_bytes()), "{path}");
        }
    }

    /// A slice holding one path that is not plain is sorted as `Path` sorts.
    #[test]
    fn a_slice_is_sorted_as_path_sorts_it_either_way() {
        for paths in [
            vec!["a.b", "a/x", "a", "ab", "a/b/c", "a-b"],
            vec!["a.b", "a/x", "a//b", "..", "a", "!"],
        ] {
            let mut ours: Vec<PathBuf> = paths.iter().map(PathBuf::from).collect();
            let mut theirs = ours.clone();
            sort_by_path(&mut ours, |path| path.as_path());
            theirs.sort();
            assert_eq!(ours, theirs);
        }
    }
}

#[cfg(test)]
mod header_tests {
    use super::{HeaderFault, read_header};

    /// Decision 0069's gate, on any text at all: it answers, it opens only a
    /// file whose first line is the preamble and whose block is empty, and
    /// what it refuses it quotes, so the person holding it is told which line.
    #[test]
    fn the_header_opens_only_what_this_release_writes() {
        bolero::check!().for_each(|input: &[u8]| {
            let text = match input.split_first() {
                Some((mode, rest)) if mode % 2 == 0 => {
                    format!("historica\n{}", String::from_utf8_lossy(rest))
                }
                _ => String::from_utf8_lossy(input).into_owned(),
            };
            let mut lines = text.lines();
            let (first, second) = (lines.next(), lines.next());
            match read_header(&text) {
                Ok(()) => {
                    assert_eq!(first, Some(crate::format::PREAMBLE));
                    assert!(matches!(second, None | Some("")), "{text:?}");
                }
                Err(HeaderFault::Format(found)) => assert_eq!(found, first.unwrap_or_default()),
                Err(HeaderFault::Layout(found)) => assert_eq!(Some(found.as_str()), second),
            }
        });
    }
}

/// What one of the store's directories holds, at any depth.
///
/// Decision 0016: the walk recurses, so a person may arrange `operations/`
/// into whatever directories narrate their history — and a reader that only
/// looked at the top level would read such a store as healthy and incomplete,
/// which is the one failure this format is least willing to produce.
///
/// Held apart rather than filtered on the spot because `check` reports what
/// the loader ignores, and the two describing different directories is how a
/// store passes a check it should not.
#[derive(Debug, Default)]
pub struct Walk {
    /// Every regular file found, sorted, at any depth.
    pub files: Vec<PathBuf>,
    /// Every symbolic link found, sorted, followed by nothing.
    pub links: Vec<PathBuf>,
}

/// Walk one of the store's directories on `files`, at any depth.
///
/// **Symbolic links are found and never followed**, which is what makes an
/// unbounded walk safe: a tree of real directories cannot contain itself, so
/// there is no loop to guard against and no depth to cap. Decision 0011
/// refused a symlink in the working copy on the neighbouring argument — that
/// following one reads somebody else's file under this name — and a store is
/// not the place to change that answer.
pub fn walk<F: Filesystem + ?Sized>(
    files: &F,
    root: &Path,
    directory: &str,
) -> Result<Walk, StoreError> {
    let directory = root.join(directory);
    let mut found = Walk::default();
    let mut pending = vec![directory.clone()];
    while let Some(next) = pending.pop() {
        let entries = match files.entries(&next) {
            Ok(entries) => entries,
            // Absent is empty at the top and impossible below it, since the
            // walk only descends into what it has just seen.
            Err(error) if error.kind() == io::ErrorKind::NotFound => continue,
            Err(error) => return Err(StoreError::io(&next, error)),
        };
        // The trait reports what an entry is without following it, which is
        // where the refusal to follow a link lives: a reader that resolved
        // one would call the thing at the other end a file of this store.
        for Entry { path, kind } in entries {
            match kind {
                fs::Kind::Symlink => found.links.push(path),
                fs::Kind::Directory => pending.push(path),
                fs::Kind::File => found.files.push(path),
                fs::Kind::Other => {}
            }
        }
    }
    // Sorted at the end rather than per directory: `pending` is a stack, so
    // the order files are found in is not the order they are named in, and
    // two replicas loading one store must agree about both.
    sort_by_path(&mut found.files, |path| path.as_path());
    sort_by_path(&mut found.links, |path| path.as_path());
    Ok(found)
}

/// Sort by path, in the order `Path` gives, worked out from bytes where it
/// can be.
///
/// `Path::cmp` parses both paths into components on every comparison, and a
/// walk of `operations/` sorts every path under it on every command that
/// reads content. For paths spelled plainly, which is every path a walk
/// builds, the same order is the bytes compared with the separator below
/// every other byte, and that is one pass over a shared prefix. Whether every
/// path is spelled that way is asked once, before the sort; a slice holding
/// one that is not is sorted by `Path`.
pub(crate) fn sort_by_path<T>(items: &mut [T], path: impl Fn(&T) -> &Path) {
    #[cfg(unix)]
    if items
        .iter()
        .all(|item| plain(path(item).as_os_str().as_encoded_bytes()))
    {
        items.sort_by(|one, other| {
            plain_order(
                path(one).as_os_str().as_encoded_bytes(),
                path(other).as_os_str().as_encoded_bytes(),
            )
        });
        return;
    }
    items.sort_by(|one, other| path(one).cmp(path(other)));
}

/// The order `Path` gives two plainly spelled paths, from their bytes.
#[cfg(unix)]
fn plain_order(left: &[u8], right: &[u8]) -> std::cmp::Ordering {
    use std::cmp::Ordering;
    match left.iter().zip(right).position(|(one, other)| one != other) {
        // One is a prefix of the other, and the shorter is the earlier:
        // `a` before `a/b`, as a path before what lies beneath it.
        None => left.len().cmp(&right.len()),
        // A separator here ends a component the other side goes on with.
        Some(at) => match (left[at], right[at]) {
            (b'/', _) => Ordering::Less,
            (_, b'/') => Ordering::Greater,
            (one, other) => one.cmp(&other),
        },
    }
}

/// Whether a path's bytes are its components with one separator between
/// each: no `//`, no trailing separator, and no `.` or `..` component, each
/// of which `Path` reads as something other than the bytes it is.
#[cfg(unix)]
fn plain(bytes: &[u8]) -> bool {
    if bytes.len() > 1 && bytes.ends_with(b"/") {
        return false;
    }
    let relative = bytes.strip_prefix(b"/").unwrap_or(bytes);
    relative.is_empty()
        || relative
            .split(|byte| *byte == b'/')
            .all(|component| !matches!(component, b"" | b"." | b".."))
}

/// Every payload in `operations/`, at any depth.
///
/// Decision 0017: only `*.ops.txt` is an operation document there, and every
/// other file is a payload. The rule is `revisions/`'s — the extension is a
/// file's claim to be a document — read from the other side.
fn payload_files<F: Filesystem + ?Sized>(
    files: &F,
    root: &Path,
) -> Result<Vec<PathBuf>, StoreError> {
    let mut paths = walk(files, root, OPERATIONS_DIR)?.files;
    // Decision 0022: a file the platform wrote into our folder is not content
    // and not a fault. It is somebody else's file, and nothing here reads it.
    paths.retain(|path| !claims(path, &OPERATION_SUFFIXES) && !platform_file(path));
    Ok(paths)
}

/// Every file making one of these claims, at any depth.
///
/// The suffix is the one part of a filename that means anything: it is the
/// file's claim to be a revision or an operation document, and everything else
/// about the name is ignored. Matched as a suffix rather than with
/// `Path::extension`, which sees only the last of a two-part one.
fn files_claiming<F: Filesystem + ?Sized>(
    files: &F,
    root: &Path,
    directory: &str,
    suffixes: &[&str],
) -> Result<Vec<PathBuf>, StoreError> {
    let mut paths = walk(files, root, directory)?.files;
    paths.retain(|path| claims(path, suffixes));
    Ok(paths)
}

/// Every bookmark file under `names/`, at any depth, by bookmark name.
///
/// A walk rather than a listing (decision 0071), as `revisions/` and
/// `operations/` are (0016), with one difference: there a filename is
/// presentation and a nested one holds the same document, here **the path is
/// the name**, so `names/feature/x.txt` is not `x` filed tidily — it is the
/// bookmark `feature/x`.
fn name_files<F: Filesystem + ?Sized>(
    files: &F,
    root: &Path,
) -> Result<Vec<(String, PathBuf)>, StoreError> {
    let directory = root.join(NAMES_DIR);
    let mut found = Vec::new();
    for path in walk(files, root, NAMES_DIR)?.files {
        // Decision 0021: a bookmark is `<name>.txt`, and anything else here is
        // a file nothing reads, which `check` says out loud.
        if let Some(name) = name_of(&directory, &path) {
            found.push((name, path));
        }
    }
    // The trait promises no order, and two replicas loading one store must
    // agree about this one.
    found.sort();
    Ok(found)
}

/// The bookmark a file under `names/` is, if it is one.
///
/// Decision 0071: the name is the path below `names/` with `.txt` taken off,
/// spelled with `/` whatever the machine spells a path with — a store carries
/// one spelling of a name, and a copy made on another platform is the same
/// store. A file the grammar refuses names no bookmark: `check_name` is what
/// `set_bookmark` asked before writing, so anything here that fails it was put
/// here by something other than this format's writer.
fn name_of(directory: &Path, path: &Path) -> Option<String> {
    let relative = path.strip_prefix(directory).ok()?;
    let mut name = String::new();
    for component in relative.components() {
        let Component::Normal(part) = component else {
            return None;
        };
        if !name.is_empty() {
            name.push('/');
        }
        name.push_str(part.to_str()?);
    }
    let name = name.strip_suffix(NAME_SUFFIX)?;
    check_name(name).ok()?;
    Some(name.to_owned())
}

/// Why a store could not produce the tree or the file that was asked for.
///
/// Few of these mean the store is broken. The missing ones mean transport has
/// more to deliver, and [`MaterialiseError::Tree`] and
/// [`MaterialiseError::Content`] mean the store contradicts itself in the way
/// [`crate::tree`] and [`crate::replay`] describe.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum MaterialiseError {
    /// A payload nothing has delivered.
    MissingPayload {
        /// The payload nothing here holds.
        payload: RevisionId,
        /// The revision that names it.
        named_by: RevisionId,
    },
    /// A payload somebody destroyed, with the document that says so.
    ///
    /// Decision 0066, and the difference [`MaterialiseError::MissingPayload`]
    /// could not state: an absence that is still arriving and an absence
    /// somebody made are not the same answer, and a person told "not here
    /// yet" about bytes that will never be here again has been told the
    /// wrong thing.
    ForgottenPayload {
        /// The payload whose bytes were destroyed.
        payload: RevisionId,
        /// The document that stands in for it.
        by: RevisionId,
        /// How many bytes it held.
        length: usize,
    },
    /// `operations/` could not be read, so what the revisions did is not
    /// there to answer with.
    ///
    /// Opening a store does not read that directory — decision 0017's rule
    /// for payloads, applied to the documents beside them — so a file that
    /// will not parse is found here, the first time something asks what it
    /// says, rather than at [`Store::open`].
    UnreadableOperations {
        /// What the store said: a filesystem error, or a parse error naming
        /// the file it came from.
        because: String,
    },
    /// A payload the filesystem would not hand over.
    Unreadable {
        /// The payload.
        payload: RevisionId,
        /// What the filesystem said.
        because: String,
    },
    /// A `text` payload holding bytes no operation document could quote.
    PayloadNotText {
        /// The payload.
        payload: RevisionId,
        /// The revision that names it.
        named_by: RevisionId,
    },
    /// A file the tree does not hold at these heads.
    NoSuchFile {
        /// The file asked for.
        file: FileId,
    },
    /// Concurrent revisions each stated a file's whole content.
    ContestedContent {
        /// The file they disagree about.
        file: FileId,
    },
    /// A link, asked for as though it held content.
    ///
    /// Decision 0040: a link has a target instead of bytes, and materialising
    /// one into the string it points at would be a rendering standing where a
    /// file's content goes.
    IsALink {
        /// The link.
        file: FileId,
        /// Where it points, as the revision spells it.
        target: String,
    },
    /// A revision this store does not hold.
    Unknown {
        /// The revision asked for.
        revision: RevisionId,
    },
    /// A parent this store does not hold.
    MissingParent {
        /// The parent nothing here holds.
        parent: RevisionId,
        /// The revision that names it.
        named_by: RevisionId,
    },
    /// Operations that could not be merged, which means they disagree about
    /// the file they claim to edit rather than about anything concurrent.
    Merge {
        /// The head being materialised.
        revision: RevisionId,
        /// The file.
        file: FileId,
        /// What went wrong. Boxed: it is the largest thing here by far.
        error: Box<crate::merge::MergeError>,
    },
    /// An `edit` naming an operation document this store does not hold.
    MissingOperations {
        /// The document nothing here holds.
        document: RevisionId,
        /// The revision that names it.
        named_by: RevisionId,
    },
    /// A revision that could not be applied to its parent's file set.
    Tree {
        /// The revision that would not apply.
        revision: RevisionId,
        /// What went wrong.
        error: TreeError,
    },
    /// An operation document that disagrees with the file it claims to edit.
    Content {
        /// The revision that names the document.
        revision: RevisionId,
        /// The file it claims to edit.
        file: FileId,
        /// What went wrong.
        error: ReplayError,
    },
}

impl MaterialiseError {
    /// Decision 0002's strictness, reported where the reading happens.
    ///
    /// Every other filesystem failure in this module names the thing it was
    /// after; this one is for the directory as a whole, which is read once
    /// and answers for every document in it.
    fn unreadable(error: StoreError) -> Self {
        MaterialiseError::UnreadableOperations {
            because: error.to_string(),
        }
    }
}

impl fmt::Display for MaterialiseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MaterialiseError::Unknown { revision } => {
                write!(f, "this store does not hold the revision {revision}")
            }
            MaterialiseError::MissingParent { parent, named_by } => write!(
                f,
                "{named_by} names the parent {parent}, which this store does not hold yet"
            ),
            MaterialiseError::Merge {
                revision,
                file,
                error,
            } => write!(f, "{revision}, file {file}: {error}"),
            MaterialiseError::MissingOperations { document, named_by } => write!(
                f,
                "{named_by} names the operation document {document}, \
                 which this store does not hold yet"
            ),
            MaterialiseError::MissingPayload { payload, named_by } => write!(
                f,
                "{named_by} names the content {payload}, \
                 which this store does not hold yet"
            ),
            MaterialiseError::ForgottenPayload {
                payload,
                by,
                length,
            } => write!(
                f,
                "the content {} was forgotten: {length} bytes destroyed, and \
                 {} is the document standing where they were",
                payload.abbreviate(12),
                by.abbreviate(12)
            ),
            MaterialiseError::Unreadable { payload, because } => {
                write!(f, "the content {payload} could not be read: {because}")
            }
            MaterialiseError::UnreadableOperations { because } => {
                write!(f, "what the revisions did could not be read: {because}")
            }
            MaterialiseError::PayloadNotText { payload, named_by } => write!(
                f,
                "{named_by} names {payload} as text and it is not UTF-8, \
                 so no operation document could ever quote a line of it; \
                 a file of bytes is named by `bytes`"
            ),
            MaterialiseError::NoSuchFile { file } => {
                write!(f, "no file {file} exists here")
            }
            MaterialiseError::ContestedContent { file } => write!(
                f,
                "concurrent revisions each state the whole content of the file {file}, \
                 and bytes do not merge; \
                 record the version you mean, which is the only thing that can decide it"
            ),
            MaterialiseError::IsALink { file, target } => write!(
                f,
                "the file {file} is a link to `{target}`, so it has no content to produce; \
                 what it holds is where it points"
            ),
            MaterialiseError::Tree { revision, error } => write!(f, "{revision}: {error}"),
            MaterialiseError::Content {
                revision,
                file,
                error,
            } => write!(f, "{revision}, file {file}: {error}"),
        }
    }
}

impl std::error::Error for MaterialiseError {}

/// Why a store could not be opened or written to.
#[derive(Debug)]
#[non_exhaustive]
pub enum StoreError {
    /// No `historica.txt` file, so this directory is not a store.
    NotAStore {
        /// Where one was looked for.
        path: PathBuf,
    },
    /// `init` was asked to create a store where one already exists.
    AlreadyAStore {
        /// The existing store.
        path: PathBuf,
    },
    /// The store's header states a format this reader does not have.
    UnknownVersion {
        /// The header line as found.
        found: String,
    },
    /// The store's header block states something this reader does not know.
    ///
    /// Decision 0069 reserves that block and leaves it empty, so a line in it
    /// is a newer Historica saying what this store uses — which is exactly
    /// the thing this reader cannot be told any other way.
    UnknownLayout {
        /// The line as found, below the format line.
        found: String,
    },
    /// The graph a host kept says a revision is in a file that does not hold
    /// it, or missed one (decision 0101). The graph has been let go.
    Moved {
        /// The file the kept graph and the store disagree about.
        file: PathBuf,
    },
    /// A revision document did not parse.
    Unparsable {
        /// The file it was read from.
        file: PathBuf,
        /// Why it was refused.
        error: ParseError,
    },
    /// A bookmark was not one valid line, or one and `private`.
    MalformedName {
        /// The bookmark file.
        file: PathBuf,
        /// Which half of the grammar it failed, which is what tells a person
        /// whether the file is wrong or this reader is old (decision 0062).
        because: MalformedName,
    },
    /// A file of `skipped/` was not one rule.
    MalformedSkipped {
        /// The file.
        file: PathBuf,
        /// Which line, and what was wanted there.
        error: MalformedSkip,
    },
    /// A digest-named file whose bytes are not what its name claims.
    ContentMismatch {
        /// The offending file.
        file: PathBuf,
    },
    /// A payload fed in pieces did not hash to what it was promised to.
    ///
    /// Decision 0067: a streamed write learns this only at the last piece, so
    /// nothing was written — the file named here is the one that would have
    /// been. Ordinarily it means the source changed while it was being copied.
    PayloadMismatch {
        /// Where it would have gone.
        file: PathBuf,
        /// What it was promised to hash to.
        wanted: RevisionId,
        /// What the pieces actually hashed to.
        found: RevisionId,
    },
    /// A digest handed to [`Store::comply_with_stand_ins`] that is not a
    /// forgetting document this store holds.
    ///
    /// Decision 0014 destroys what a held stand-in forgets and nothing else,
    /// so a digest that is not one names nothing to destroy — and naming the
    /// content itself, rather than what forgets it, is the mistake this
    /// refuses before anything is gone.
    NotAStandIn {
        /// The digest as given.
        document: RevisionId,
    },
    /// A revision whose document this format could not read back, refused
    /// before it was written.
    Unwritable {
        /// What a reader would have said, by the line it would have named.
        error: ParseError,
    },
    /// A bookmark name that cannot be a filename.
    UnusableName {
        /// The name as given.
        name: String,
        /// Why it cannot be one, as a sentence a person can act on.
        because: String,
    },
    /// A bookmark name spelled as a full change ID or file identifier.
    NameIsAnIdentifier {
        /// The name as given.
        name: String,
    },
    /// The filesystem refused.
    Io {
        /// What was being read or written.
        path: PathBuf,
        /// The underlying failure.
        error: io::Error,
    },
}

impl StoreError {
    fn io(path: impl AsRef<Path>, error: io::Error) -> Self {
        Self::Io {
            path: path.as_ref().to_path_buf(),
            error,
        }
    }
}

impl fmt::Display for StoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            StoreError::NotAStore { path } => write!(
                f,
                "{} is not a store: no `{HEADER_FILE}` file; `init` makes one",
                path.display()
            ),
            StoreError::AlreadyAStore { path } => {
                write!(f, "{} is already a store", path.display())
            }
            StoreError::Moved { file } => write!(
                f,
                "{}: the revisions here are not the ones this store's cache \
                 remembered, so what this command had worked out may be wrong \
                 and it stopped; the cache has let that go, and the command \
                 will read the store itself if it is run again",
                file.display()
            ),
            StoreError::UnknownVersion { found } => match found
                .strip_prefix("historica-v")
                .map(|rest| matches!(rest, "0" | "1" | "2" | "3" | "4" | "5"))
            {
                Some(true) => write!(
                    f,
                    "this store says `{found}`, a pre-1.0 format this release no \
                     longer reads; a 0.x Historica still reads it"
                ),
                _ => write!(
                    f,
                    "this store says `{found}` and this reader reads `{}`; \
                     upgrade Historica",
                    format::PREAMBLE
                ),
            },
            StoreError::UnknownLayout { found } => write!(
                f,
                "this store states `{found}` under its format line, where only \
                 a newer Historica writes; upgrade Historica — or, if that \
                 line is a note you wrote, put a blank line above it"
            ),
            StoreError::Unparsable { file, error } => {
                write!(f, "{}: {error}", file.display())
            }
            StoreError::MalformedName { file, because } => {
                write!(f, "{}: {because}", file.display())
            }
            StoreError::MalformedSkipped { file, error } => {
                write!(f, "{}: {error}", file.display())
            }
            StoreError::ContentMismatch { file } => write!(
                f,
                "{} is named for a digest its bytes do not have",
                file.display()
            ),
            StoreError::PayloadMismatch {
                file,
                wanted,
                found,
            } => write!(
                f,
                "the content for {} hashes to {found} rather than {wanted}, \
                 so nothing was written; it changed while it was being copied",
                file.display()
            ),
            StoreError::NotAStandIn { document } => write!(
                f,
                "{document} is not a forgetting document this store holds, so it \
                 names nothing to destroy; comply with a stand-in once it is filed"
            ),
            StoreError::Unwritable { error } => write!(
                f,
                "nothing was written, because the revision could not be read back: {error}"
            ),
            StoreError::UnusableName { name, because } => {
                write!(f, "`{name}` cannot be a bookmark: {because}")
            }
            StoreError::NameIsAnIdentifier { name } => write!(
                f,
                "`{name}` is spelled as an identifier, and a bookmark that is \
                 one would stop that identifier naming its own file; \
                 give it a name a person would say"
            ),
            StoreError::Io { path, error } => write!(f, "{}: {error}", path.display()),
        }
    }
}

impl std::error::Error for StoreError {}
