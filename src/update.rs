//! Making the folder hold the tree at a head.
//!
//! Decision 0030: the store can move ahead of the folder — a receive brings
//! work in, a merge is recorded, a run is abandoned — and the folder catches
//! up. [`plan`] works out what that takes and [`apply`] does it, a pair on
//! decision 0025's promise: the plan is what gets done, so a dry run and the
//! real thing cannot name different files.
//!
//! Two rules carry the whole module. The target is a current head, which is
//! what lets the tool keep needing no stored position: nothing other than a
//! head is ever put in the folder, so the folder as it stands and the store as
//! it stands remain the only two things there are. And an update replaces only
//! bytes some revision records — anywhere in the store, superseded and
//! abandoned revisions included — so it never destroys the only copy of
//! anything. A file holding unrecorded bytes at a path the target holds
//! refuses the whole update; at a path the target does not hold, it is left
//! exactly where it is.
//!
//! A file of bytes the store does not hold is the one path the target holds
//! and the folder may lack. The proposal *Bytes held elsewhere* argues it: the
//! store cannot write bytes it does not have, and `record` does not read that
//! absence as a deletion, so the folder is left without the file rather than
//! the update refused. "Recorded" means *held*, for the same reason: bytes some
//! revision names and this store does not hold are the only copy on this
//! machine, and nothing here removes them.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::io;
use std::path::{Path, PathBuf};

use crate::cache::Cache;
use crate::core::{FileId, RevisionId};
use crate::following::Following;
use crate::format::{LinkTarget, Mode};
use crate::fs::{Filesystem, Guarded, Kind as OnDisk};
use crate::store::{Content, MaterialiseError, STORE_DIR, Store, StoreError};
use crate::tree::{Kind, Tree};
use crate::working::{Working, WorkingError};

/// One file the update writes: what the target records for a path, and what
/// the plan saw on disk there, so that applying can look again.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct Write {
    /// Where the file sits, relative to the repository root.
    pub path: String,
    /// What the target records — exactly what `cat` prints.
    pub content: Written,
    /// The mode the target records.
    ///
    /// Stated by the plan and applied by [`apply`], which is where a
    /// filesystem with no such bit turns setting it into nothing. Asking here
    /// would mean asking about a path that does not exist yet.
    pub mode: Mode,
}

/// What the target records for a path, and what stood there when the plan
/// looked.
///
/// Decision 0067 splits this the way decision 0017 splits a file. A file of
/// lines was replayed to produce it and is in memory already, so it is carried
/// and the guard is the bytes it replaces. A file of bytes is a payload the
/// store holds, and carrying it would mean a plan for a folder of photographs
/// holding every photograph before it wrote the first — so it is named, the
/// guard is a digest, and [`apply`] streams it out of the store into the
/// folder without either copy passing through memory.
///
/// The two guards are not the same promise, and the difference is decision
/// 0025's window rather than its rule. A file of lines is checked and written
/// in one operation where the filesystem offers one ([`Filesystem::write_if`]).
/// A payload is looked at, hashed, and then streamed, which is the wider window
/// the trait's own default has always had — a conditional write is not
/// something a filesystem can offer for bytes nobody is holding.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Written {
    /// The lines the target records, and the recorded bytes they replace.
    Lines {
        /// What the file will hold.
        bytes: Vec<u8>,
        /// What the plan found at the path, or nothing where it found nothing.
        replaces: Option<Vec<u8>>,
    },
    /// The payload the target records, and the digest of what it replaces.
    Whole {
        /// The payload, which the store streams out.
        payload: RevisionId,
        /// What the plan found the path to hash to, or nothing where it found
        /// nothing there at all.
        replaces: Option<RevisionId>,
    },
}

impl Written {
    /// What the file will hash to once this is written.
    pub fn digest(&self) -> RevisionId {
        match self {
            Written::Lines { bytes, .. } => crate::format::digest(bytes),
            Written::Whole { payload, .. } => *payload,
        }
    }
}

/// What the target records for a path, before it is known whether the folder
/// holds it already.
///
/// [`Written`] without its guard, which is the order the plan works in: what
/// the target records is settled first, compared against the folder by digest,
/// and only a path that turns out to need writing pays for the guard.
enum Wanted {
    Lines(Vec<u8>),
    Whole(RevisionId),
}

impl Wanted {
    /// What the target says the file hashes to.
    fn digest(&self) -> RevisionId {
        match self {
            Wanted::Lines(bytes) => crate::format::digest(bytes),
            Wanted::Whole(payload) => *payload,
        }
    }

    /// The same, with the guard for a path that is about to be written over.
    ///
    /// `held` is what the folder was found to hash to, or `None` where nothing
    /// stands there. A file of lines is guarded by bytes, because
    /// [`Filesystem::write_if`](crate::fs::Filesystem::write_if) can check and
    /// write in one operation and that is worth the read; a file of bytes is
    /// guarded by the digest already in hand.
    fn replacing<F: Filesystem>(
        self,
        working: &Working<F>,
        path: &str,
        held: Option<RevisionId>,
    ) -> Result<Written, UpdateError> {
        Ok(match self {
            Wanted::Lines(bytes) => Written::Lines {
                bytes,
                replaces: match held {
                    Some(_) => Some(working.bytes(path)?),
                    None => None,
                },
            },
            Wanted::Whole(payload) => Written::Whole {
                payload,
                replaces: held,
            },
        })
    }
}

/// One file whose bytes are already what the target records and whose mode is
/// not.
///
/// Decision 0034 puts this inside 0030's promise rather than beside it: the
/// mode of a recorded file is recorded, so a folder holding the right bytes
/// with the wrong bit does not yet hold the head.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct Chmod {
    /// Where the file sits, relative to the repository root.
    pub path: String,
    /// What the target records.
    pub mode: Mode,
}

/// One link the update makes: the target the tree records, spelled for a
/// folder, and what the plan found at the path.
///
/// Decision 0040: a `file:` target becomes the relative path from the link's
/// own directory to the target's *current* path, in the host's separators — so
/// the link follows its target through every rename, which is the point — and
/// a verbatim target becomes exactly its bytes.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct Linking {
    /// Where the link sits, relative to the repository root.
    pub path: String,
    /// What it will point at.
    pub target: String,
    /// What the plan found at the path, so that applying can look again.
    pub replaces: Stood,
}

/// What was at a path when the plan looked.
///
/// A link is not read as bytes and bytes are not read as a link, so what
/// applying compares against has to say which of the two it saw — decision
/// 0025's promise, held for a kind of entry that has no content.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Stood {
    /// Nothing at all.
    Nothing,
    /// A link, pointing exactly here.
    Link(String),
    /// A regular file hashing to this — which some revision records, or the
    /// plan would have refused rather than planned to replace it.
    ///
    /// Decision 0067: the digest rather than the bytes, because what a plan
    /// needs to carry from the look to the write is the answer to *is this
    /// still the file I saw*, and that is a number.
    File(RevisionId),
}

/// One file the update removes: a path the target does not hold, or a file of
/// bytes whose new version the store does not hold, where this store holds
/// the bytes being removed.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct Remove {
    /// Where the file sits, relative to the repository root.
    pub path: String,
    /// What the plan found the path to hash to, so that applying can look
    /// again, or nothing where what it found was a link.
    pub held: Option<RevisionId>,
    /// The link the plan saw there instead, where the path holds one.
    ///
    /// Decision 0040: what a link holds is a target, so this is what applying
    /// looks at again — reading the path itself would read through it.
    pub link: Option<String>,
}

/// One file the update moves: bytes the folder holds at a path the target
/// does not, which the target names at a path the folder lacks, where this
/// store does not hold them.
///
/// The proposal *Bytes held elsewhere*. The folder's copy is the only one
/// here, so it cannot be removed and written again; left where it is, the
/// next `record` would add it at the old path and then drop the new one,
/// undoing a rename somebody else recorded. So it is moved, which is what the
/// rename said.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct Move {
    /// Where the file sits, relative to the repository root.
    pub from: String,
    /// Where the target holds those bytes.
    pub to: String,
    /// What the plan found `from` to hash to, so that applying can look again.
    pub held: RevisionId,
}

/// What one update would do, computed before anything is done.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct Update {
    /// The files to write, in path order.
    pub writes: Vec<Write>,
    /// The files to remove, in path order.
    pub removes: Vec<Remove>,
    /// Paths already holding exactly what the target records.
    pub kept: Vec<String>,
    /// Files whose bytes are right and whose mode is not, in path order.
    pub modes: Vec<Chmod>,
    /// The files to move, whose bytes only the folder holds, in path order.
    pub moves: Vec<Move>,
    /// The links to make, in path order.
    pub links: Vec<Linking>,
    /// Paths left alone, with the reason: a tracked file the target does not
    /// hold, whose bytes no revision records or this store does not hold. Not
    /// a refusal — the file simply stays, and the next survey reports it.
    pub leaves: Vec<(String, String)>,
    /// Files of bytes the target holds and this store does not, in path
    /// order: left without a file rather than written.
    ///
    /// The store cannot write bytes it does not have. The next `record` does
    /// not read these paths' absence as a deletion, and `status` lists them,
    /// so the folder is not half holding the head. Fetching the bytes and
    /// updating again writes them.
    pub elsewhere: Vec<String>,
}

impl Update {
    /// Whether there is nothing to do: the folder already holds the target.
    pub fn is_settled(&self) -> bool {
        self.writes.is_empty()
            && self.removes.is_empty()
            && self.modes.is_empty()
            && self.moves.is_empty()
            && self.links.is_empty()
    }
}

/// What applying a plan did, which may be less than the plan intended: each
/// destination is looked at once more immediately before it is touched, and a
/// file that changed in between is left alone and reported rather than
/// overwritten.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct Applied {
    /// The paths written.
    pub wrote: Vec<String>,
    /// The paths removed.
    pub removed: Vec<String>,
    /// The files moved, as (from, to).
    pub moved: Vec<(String, String)>,
    /// Paths left alone at apply time, with the reason.
    pub left: Vec<(String, String)>,
    /// Paths whose read-back did not hold the bytes just written: the folder
    /// folded two of the tree's paths onto one file, per decision 0027, and
    /// cannot represent this tree.
    pub folded: Vec<String>,
    /// Paths whose mode was set, with what it was set to.
    ///
    /// A deletion a person asked for in one word is printed, and so is this:
    /// making a file runnable is a change to a file in their folder.
    pub set: Vec<(String, Mode)>,
    /// The links made, with what each was pointed at.
    pub linked: Vec<(String, String)>,
}

/// Why an update could not be planned or performed.
#[derive(Debug)]
#[non_exhaustive]
pub enum UpdateError {
    /// The store holds no revisions, so there is nothing to hold the folder to.
    NothingRecorded,
    /// The directory a revision was to be laid out in already holds something.
    ///
    /// [`plan_into`]'s whole safety rule. An empty directory cannot afterwards
    /// be asked which of its files the target put there, and one that is not
    /// empty can be asked and cannot answer.
    NotEmpty {
        /// The directory.
        directory: PathBuf,
        /// What it holds.
        holds: Vec<PathBuf>,
    },
    /// The target is not a current head, and the folder only ever holds one.
    NotAHead {
        /// The revision that was named.
        target: RevisionId,
        /// The heads the folder could hold instead.
        heads: Vec<RevisionId>,
    },
    /// The folder cannot take the tree whole, so nothing was written.
    ///
    /// Decision 0030 makes an update all or nothing: a folder that half-holds
    /// a head lies to the next `record`, which would observe every missing
    /// file as a fact. Each path is named with what stands in the way.
    Refused {
        /// Every path in the way, with the reason, in path order.
        paths: Vec<(String, String)>,
    },
    /// The target's tree or content could not be materialised.
    Materialise(Box<MaterialiseError>),
    /// The store could not be read.
    Store(StoreError),
    /// The folder could not be read.
    Working(WorkingError),
    /// A file could not be read or written, which is not knowing rather than
    /// a fact about the folder.
    Io {
        /// The path the operation was addressed to.
        path: PathBuf,
        /// What the filesystem said.
        error: io::Error,
    },
}

impl fmt::Display for UpdateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            UpdateError::NothingRecorded => {
                write!(
                    f,
                    "nothing is recorded here yet, so there is nothing for the folder to hold"
                )
            }
            UpdateError::NotEmpty { directory, holds } => {
                write!(
                    f,
                    "{} already holds {}; laying a revision out wants a \
                     directory holding nothing, because nothing afterwards \
                     could say which files it put there",
                    directory.display(),
                    holds
                        .iter()
                        .take(3)
                        .map(|path| path
                            .file_name()
                            .unwrap_or(path.as_os_str())
                            .to_string_lossy()
                            .into_owned())
                        .collect::<Vec<_>>()
                        .join(", ")
                )?;
                if holds.len() > 3 {
                    write!(f, " and {} more", holds.len() - 3)?;
                }
                Ok(())
            }
            UpdateError::NotAHead { target, heads } => {
                write!(
                    f,
                    "{} is not a head, and the folder only ever holds one; \
                     reading the past is `show` and `cat`, and going back is `abandon`",
                    target.abbreviate(12)
                )?;
                for head in heads {
                    write!(f, "\n  {}", head.abbreviate(12))?;
                }
                Ok(())
            }
            UpdateError::Refused { paths } => {
                write!(
                    f,
                    "the folder cannot take this tree whole, so nothing was written:"
                )?;
                for (path, because) in paths {
                    write!(f, "\n  {path}: {because}")?;
                }
                Ok(())
            }
            UpdateError::Materialise(error) => error.fmt(f),
            UpdateError::Store(error) => error.fmt(f),
            UpdateError::Working(error) => error.fmt(f),
            UpdateError::Io { path, error } => write!(f, "{}: {error}", path.display()),
        }
    }
}

impl std::error::Error for UpdateError {}

impl From<StoreError> for UpdateError {
    fn from(error: StoreError) -> Self {
        UpdateError::Store(error)
    }
}

impl From<WorkingError> for UpdateError {
    fn from(error: WorkingError) -> Self {
        UpdateError::Working(error)
    }
}

impl From<MaterialiseError> for UpdateError {
    fn from(error: MaterialiseError) -> Self {
        UpdateError::Materialise(Box::new(error))
    }
}

/// The reason a path in the way refuses, spelled once: `merge` says the same
/// words when it declines to overwrite.
const UNRECORDED: &str = "it holds work nothing has recorded";

/// The reason bytes a revision records are still not written over: this store
/// does not hold them, so the folder's copy is the only one on this machine.
const ONLY_COPY: &str = "its bytes are recorded but this store does not hold them, so this is \
     the only copy here; fetch them first";

/// What a folder with no links is told, and why it is told rather than
/// quietly given something else.
///
/// Decision 0040: writing a plain file holding the target invents content no
/// revision stated, which is what git's `core.symlinks=false` does and then
/// explains forever; skipping it silently leaves a folder half-holding a head,
/// which decision 0030 refuses.
const NO_LINKS: &str = "this folder cannot hold a symbolic link, and a plain file holding the target \
     would be content no revision stated";

/// How a folder spells one link's target, or `None` where the tree does not
/// hold the file a reference names.
///
/// Decision 0040's materialisation, in one place because three callers need
/// exactly it: the update that writes the link, the merge that lays the folder
/// out for `record --merge` to survey, and the check that asks whether a link
/// already on disk is one some revision recorded.
///
/// `at` is where the link sits, since a reference is spelled relative to the
/// link's own directory. The round trip is what this is for: recording what
/// this produced resolves to the same identity, and states nothing.
pub fn materialise(tree: &Tree, at: &str, target: &LinkTarget) -> Option<String> {
    match target {
        // Exactly its bytes: a person who spelled this said something about a
        // machine, and tidying it would change what the folder said.
        LinkTarget::Verbatim(spelling) => Some(spelling.clone()),
        LinkTarget::Reference(named) => Some(spell_reference(at, tree.path(named)?)),
    }
}

/// How a link at `at` spells a reference to the file at `to`, both store
/// paths: what [`materialise`] writes, for a caller placing files at paths no
/// tree holds yet.
pub(crate) fn spell_reference(at: &str, to: &str) -> String {
    host_separators(&relative(directory_of(at), to))
}

/// The directory part of a store path, empty at the root.
fn directory_of(path: &str) -> &str {
    path.rsplit_once('/').map_or("", |(directory, _)| directory)
}

/// The path from one directory to one file, both spelled as the store spells
/// them.
///
/// Decision 0040: this is what a `file:` target materialises as, so that the
/// link follows its target through every rename — the rename being a fact the
/// store recorded rather than a resemblance anything had to recover.
fn relative(from: &str, to: &str) -> String {
    let from: Vec<&str> = if from.is_empty() {
        Vec::new()
    } else {
        from.split('/').collect()
    };
    let to: Vec<&str> = to.split('/').collect();
    let shared = from
        .iter()
        .zip(&to)
        .take_while(|(here, there)| here == there)
        .count();
    let mut parts: Vec<&str> = vec![".."; from.len() - shared];
    parts.extend(&to[shared..]);
    if parts.is_empty() {
        return ".".to_owned();
    }
    parts.join("/")
}

/// A store path, in the separators the host writes.
///
/// Only a `file:` target passes through here: it is a store path being spelled
/// for a folder. A verbatim target is a string a person chose, and is written
/// as itself.
fn host_separators(spelling: &str) -> String {
    if std::path::MAIN_SEPARATOR == '/' {
        return spelling.to_owned();
    }
    spelling.replace('/', std::path::MAIN_SEPARATOR_STR)
}

/// The bytes of a regular file at a path, where this store holds what some
/// revision records there, or why they may not be written over.
fn recorded_at<F: Filesystem, G: Filesystem, C: Cache>(
    working: &Working<G>,
    recorded: &RecordedBytes<'_, F, C>,
    path: &str,
) -> Result<Result<RevisionId, &'static str>, UpdateError> {
    if !working.holds(path) || working.is_link(path) {
        return Ok(Err(UNRECORDED));
    }
    let held = working.reread_digest(path)?;
    Ok(match recorded.standing(path, held) {
        Standing::Held => Ok(held),
        Standing::Elsewhere => Err(ONLY_COPY),
        Standing::Unrecorded => Err(UNRECORDED),
    })
}

/// Whether some revision recorded a link at this path pointing exactly here.
///
/// Decision 0030's overwrite rule asked of the one string a link holds instead
/// of bytes. A `file:` target is materialised at the revision that stated it,
/// because that is where the target's path was what it was — the same
/// arithmetic `update` does now, done then.
fn recorded_link<F: Filesystem, C: Cache>(
    store: &Store<F, C>,
    recorded: &RecordedBytes<'_, F, C>,
    path: &str,
    held: &str,
) -> Result<bool, UpdateError> {
    if recorded.wholesale() {
        return Ok(true);
    }
    for file in recorded.files_at(path) {
        for entry in store.iter() {
            let (id, document) = entry?;
            let Some(target) = document.links.get(&file) else {
                continue;
            };
            let tree = store.tree(id)?;
            let Some(at) = tree.path(&file) else { continue };
            let Some(spelled) = materialise(&tree, at, target) else {
                continue;
            };
            if spelled == held {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// What one update would do, or why it cannot happen whole.
///
/// `repository` is the directory holding the store — the folder itself. The
/// target must be a current head: decision 0030's position answer is that the
/// folder is only ever given one, which is what keeps `record` and `status`
/// able to derive their positions instead of storing them.
///
/// The store and the folder are two filesystems rather than one, because
/// decision 0042's export is exactly this pair pointed at a folder somewhere
/// else. `update` passes the same one twice and cannot tell.
///
/// Which revisions are heads is the copy's rule, `following` (decision 0086):
/// held work is never given to the folder.
pub fn plan<F: Filesystem, G: Filesystem, C: Cache>(
    store: &Store<F, C>,
    working: &Working<G>,
    repository: &Path,
    target: &RevisionId,
    following: &Following,
) -> Result<Update, UpdateError> {
    if store.is_empty() {
        return Err(UpdateError::NothingRecorded);
    }
    let current = following.heads(store).heads;
    if !current.contains(target) {
        return Err(UpdateError::NotAHead {
            target: *target,
            heads: current.into_iter().collect(),
        });
    }

    plan_at(store, working, repository, target, Overwrite::Recorded)
}

/// Whether this folder holds exactly what its own store last put there.
///
/// Decision 0052's question, asked of a copy an export is about to update: a
/// folder still holding the tree at the store's own head is one nobody has
/// touched since it was written, and an export that wrote every byte of it may
/// write over it again. A folder that differs anywhere — an edit, a stray file
/// at a tracked path, a mode changed by hand — is somebody's, and 0030's
/// overwrite rule is what answers for it.
///
/// A store with no revisions, or with more than one tip, answers `false`:
/// neither is a folder an export left, and the recoverable way to be wrong
/// about somebody's folder is to refuse to touch it.
pub(crate) fn undisturbed<F: Filesystem, G: Filesystem, C: Cache>(
    store: &Store<F, C>,
    working: &Working<G>,
    repository: &Path,
) -> Result<bool, UpdateError> {
    if store.is_empty() {
        return Ok(false);
    }
    let heads = store.history().tips();
    let mut heads = heads.into_iter();
    let (Some(head), None) = (heads.next(), heads.next()) else {
        return Ok(false);
    };
    match plan_at(store, working, repository, &head, Overwrite::Recorded) {
        Ok(update) => Ok(update.is_settled()),
        // A folder that refuses is a folder that differs, which is the answer.
        Err(UpdateError::Refused { .. }) => Ok(false),
        Err(error) => Err(error),
    }
}

/// Lay the tree at any revision out in a directory that holds nothing.
///
/// Decision 0030 deferred this in as many words — "materialising a revision
/// into a directory elsewhere ... needs no position and no safety rule beyond
/// an empty destination, and it is export rather than checkout" — and left it
/// waiting for something to need it. What needs it is a caller building a
/// working tree of its own: `Working::read` takes any root and
/// [`crate::record::record`] takes the working copy as an argument, so a tool
/// can lay a past revision out somewhere, let a person work in it, and record
/// the result against that revision without the folder beside the store ever
/// moving.
///
/// This is not checkout and does not become it. 0030's refusal is about the
/// folder `record` and `status` derive their position from, which still only
/// ever holds a head; nothing here writes a position anywhere, and a caller
/// that keeps one keeps it about a directory it made itself. What makes the
/// difference safe is the emptiness rule: a directory holding nothing cannot
/// afterwards be asked which of its files came from the target and which were
/// already there, because there were none.
///
/// The plan it returns is [`plan`]'s, performed by the same [`apply`], so a
/// payload, a link and a mode are laid down the way `update` lays them down
/// rather than the way each caller would have guessed. Every refusal `plan`
/// states about the tree is stated here too, the `skip` rules included: a
/// caller reading that directory back through the origin's rules would not be
/// offered a file one covers, and would record its absence as a deletion.
pub fn plan_into<F: Filesystem, G: Filesystem, C: Cache>(
    store: &Store<F, C>,
    into: &Working<G>,
    directory: &Path,
    target: &RevisionId,
) -> Result<Update, UpdateError> {
    let holds = into
        .filesystem()
        .entries(directory)
        .map_err(|error| UpdateError::Io {
            path: directory.to_path_buf(),
            error,
        })?;
    if !holds.is_empty() {
        let mut names: Vec<PathBuf> = holds.into_iter().map(|entry| entry.path).collect();
        names.sort();
        return Err(UpdateError::NotEmpty {
            directory: directory.to_path_buf(),
            holds: names,
        });
    }

    plan_at(store, into, directory, target, Overwrite::Recorded)
}

/// The folder's half of letting go of payloads.
///
/// The proposal *Bytes held elsewhere*. Every path a tip names one
/// of `payloads` at becomes held elsewhere once the store lets go of it, and
/// the folder's file there is removed where it holds exactly those bytes —
/// freeing the space is the point. A file holding anything else is left: it is
/// an edit `record` has not seen, and letting go of the store's copy changes
/// nothing about it.
///
/// Applied with [`apply`] *before* [`Store::evict`], so that an interruption
/// leaves the store holding what the folder no longer does, which is a folder
/// `update` fills again, rather than the other way round.
pub fn plan_eviction<F: Filesystem, G: Filesystem, C: Cache>(
    store: &Store<F, C>,
    working: &Working<G>,
    payloads: &BTreeSet<RevisionId>,
) -> Result<Update, UpdateError> {
    let mut update = Update::default();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    for head in &store.history().tips() {
        for (_, entry) in store.tree(head)?.entries() {
            let Some(payload) = entry
                .payload
                .filter(|payload| entry.kind == Kind::Whole && payloads.contains(payload))
            else {
                continue;
            };
            if !seen.insert(entry.path.clone()) {
                continue;
            }
            if working.holds(&entry.path)
                && !working.is_link(&entry.path)
                && working.reread_digest(&entry.path)? == payload
            {
                update.removes.push(Remove {
                    path: entry.path.clone(),
                    held: Some(payload),
                    link: None,
                });
            }
            update.elsewhere.push(entry.path.clone());
        }
    }
    update
        .removes
        .sort_by(|one, other| one.path.cmp(&other.path));
    update.elsewhere.sort();
    Ok(update)
}

/// What a plan may write over at a path the folder already holds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Overwrite {
    /// Decision 0030's rule: only bytes some revision records. Everything
    /// else is work nothing has recorded, and the update refuses it.
    Recorded,
    /// Everything, because the folder is the caller's own output.
    ///
    /// Decision 0052's export onto a copy it already made, and nothing else.
    /// The caller has established that the folder still holds exactly what the
    /// copy's own history last put there ([`undisturbed`]), so there is no
    /// unrecorded work to protect — and the record of what it *does* hold is
    /// about to be withdrawn or destroyed by the same run, which would make
    /// 0030's rule call the exporter's own last output somebody's work.
    Wholesale,
}

/// The plan itself, with no opinion about where the target sits in the history.
///
/// Both entry points above have already had theirs: [`plan`] that the target
/// is a current head, [`plan_into`] that the destination holds nothing.
///
/// Reachable inside the crate for one caller, which is decision 0052's export
/// onto a copy it already made. That caller has a third guard, and it is
/// neither of these: the destination is a store this run is assembling, whose
/// only head *will be* the target, because the revisions outranking it are
/// withdrawn later in the same run. The head check is not waived; it is paid
/// at the end of the run rather than the beginning — and it has to be, because
/// the folder's current bytes are explained by exactly the revisions being
/// withdrawn, and decision 0030's overwrite rule reads them while they are
/// still there. Nothing writes a position anywhere, here or there.
pub(crate) fn plan_at<F: Filesystem, G: Filesystem, C: Cache>(
    store: &Store<F, C>,
    working: &Working<G>,
    repository: &Path,
    target: &RevisionId,
    overwrite: Overwrite,
) -> Result<Update, UpdateError> {
    if store.is_empty() {
        return Err(UpdateError::NothingRecorded);
    }

    let tree = store.tree(target)?;

    // The tree by path, with every file that claims each one: a merge can
    // legitimately record two, and a folder's truth can hold at most one.
    let mut placed: BTreeMap<&str, Vec<&FileId>> = BTreeMap::new();
    for (file, entry) in tree.entries() {
        placed.entry(entry.path.as_str()).or_default().push(file);
    }

    let store_prefix = format!("{STORE_DIR}/");
    let mut refused: Vec<(String, String)> = Vec::new();
    let mut refuse = |path: &str, because: String| {
        refused.push((path.to_owned(), because));
    };

    // Refusals the tree itself states, before the folder is consulted.
    let mut directories: BTreeSet<&str> = BTreeSet::new();
    for path in placed.keys() {
        let mut rest = *path;
        while let Some(index) = rest.rfind('/') {
            rest = &rest[..index];
            directories.insert(rest);
        }
    }
    for (path, files) in &placed {
        if files.len() > 1 {
            refuse(
                path,
                "two files hold this path; record the move that settles it first".to_owned(),
            );
        }
        if directories.contains(path) {
            refuse(
                path,
                "it is also a directory of another file here, and a folder cannot hold both"
                    .to_owned(),
            );
        }
        if *path == STORE_DIR || path.starts_with(&store_prefix) {
            refuse(
                path,
                "it would write a working file into the store".to_owned(),
            );
        }
        if let Some(nested) = working.store_holding(path) {
            refuse(
                path,
                format!("it would write a working file into the store at {nested}"),
            );
        }
        if store.skipped().skips(path) {
            refuse(
                path,
                "a `skip` rule in history/skipped.txt covers it, so the walk could never offer it back"
                    .to_owned(),
            );
        }
    }

    // A path the walk itself refused — a symlink, a name that is not UTF-8 —
    // is something standing where the tree needs to write, or a directory the
    // tree needs to write beneath.
    for (path, because) in working.refused() {
        let beneath = format!("{path}/");
        for held in placed.keys() {
            if *held == path.as_str() || held.starts_with(&beneath) {
                refuse(
                    held,
                    format!("the folder cannot offer what stands at {path}: {because}"),
                );
            }
        }
    }

    let recorded = RecordedBytes::over(store, overwrite);
    let mut update = Update::default();
    // Every placed path is compared by digest below, so a folder with many
    // files nothing has hashed is hashed together where that is offered.
    working.prepare_digests(|path| placed.contains_key(path));
    // The paths left without a file for want of bytes, by those bytes, which
    // a file the folder holds somewhere else may be moved to.
    let mut absent: BTreeMap<RevisionId, Vec<String>> = BTreeMap::new();

    for (path, files) in &placed {
        let [file] = files.as_slice() else {
            continue; // Already refused above: two files hold the path.
        };
        let entry = tree.entry(file).expect("the tree placed this file");

        // Decision 0040: a link is written as a link, and the two spellings
        // are materialised as themselves. This happens before the content
        // branch below because a link has no content to reach for.
        if entry.kind == Kind::Link {
            let Some(target) = entry.target.as_ref() else {
                refuse(path, "it is a link that names nowhere".to_owned());
                continue;
            };
            let Some(wanted) = materialise(&tree, path, target) else {
                // `tree::apply` and the merge both refuse a reference the tree
                // does not hold, so this is a store contradicting itself
                // rather than a state an update should invent a target for.
                refuse(path, "it names a file this tree does not hold".to_owned());
                continue;
            };
            let on_disk = working
                .get(path)
                .cloned()
                .unwrap_or_else(|| repository.join(path));
            // One question settles whether this folder has links at all, per
            // the contract in `Filesystem::link_target`: only the default
            // answers `Ok(None)`, and it answers it for every path.
            let held = match working.filesystem().link_target(&on_disk) {
                Ok(None) => {
                    refuse(path, NO_LINKS.to_owned());
                    continue;
                }
                Ok(some) => some,
                // Anything else is this filesystem saying the path holds no
                // link, which the look below is what decides what to do about.
                Err(_) => None,
            };
            match (held, look(working.filesystem(), &on_disk)?) {
                (Some(held), _) if held == wanted => update.kept.push((*path).to_owned()),
                (Some(held), _) => update.links.push(Linking {
                    path: (*path).to_owned(),
                    target: wanted,
                    replaces: Stood::Link(held),
                }),
                (None, None) => update.links.push(Linking {
                    path: (*path).to_owned(),
                    target: wanted,
                    replaces: Stood::Nothing,
                }),
                (None, Some(OnDisk::Directory)) => {
                    refuse(path, "a directory stands there".to_owned());
                }
                // A regular file where a link goes: replaced only where its
                // bytes are recorded, which is decision 0030's rule unchanged.
                (None, Some(_)) => match recorded_at(working, &recorded, path)? {
                    Ok(bytes) => update.links.push(Linking {
                        path: (*path).to_owned(),
                        target: wanted,
                        replaces: Stood::File(bytes),
                    }),
                    Err(because) => refuse(path, because.to_owned()),
                },
            }
            continue;
        }

        // A link where the tree wants a file: nothing recorded the string it
        // holds, and reading it would read through it.
        if working.is_link(path) {
            refuse(path, "a symbolic link stands there".to_owned());
            continue;
        }

        // Decision 0081: a file of lines the folder already holds as the one
        // revision stating it says is kept, and settling that is comparing
        // the digest that revision names with the folder's — nothing is
        // replayed to learn what was already written down.
        if entry.kind == Kind::Lines
            && working.holds(path)
            && let Some(stated) = store.stated_digest(target, file)?
            && working.digest(path)? == stated
        {
            match working.executable(path)?.map(Mode::of) {
                Some(mode) if mode != entry.mode => update.modes.push(Chmod {
                    path: (*path).to_owned(),
                    mode: entry.mode,
                }),
                _ => update.kept.push((*path).to_owned()),
            }
            continue;
        }

        // Decision 0067: a file of lines is replayed here and carried; a file
        // of bytes is *named* here, and the naming is checked — a payload the
        // store cannot produce is the refusal below, worked out by hashing the
        // file rather than by reading it into the plan.
        let mut elsewhere = false;
        let wanted = match entry.kind {
            Kind::Whole => match &entry.payload {
                None => {
                    refuse(
                        path,
                        "concurrent revisions each state its whole content, and neither is a winner"
                            .to_owned(),
                    );
                    continue;
                }
                Some(digest) => {
                    // Asked of the whole directory once, so that a store
                    // lacking a thousand payloads does not hash every payload
                    // it holds a thousand times to say so. Neither question
                    // reads a payload into memory: 0067 asks the directory
                    // where the bytes are and hashes them there.
                    if !store.holds_payload(digest)? {
                        if !store.held_elsewhere(digest)? {
                            // Decision 0066: bytes somebody destroyed, told
                            // apart from bytes held elsewhere, because what a
                            // person does next differs — there is nothing to
                            // fetch here.
                            refuse(
                                path,
                                format!(
                                    "its content {digest} was forgotten; record the `drop` that makes that true"
                                ),
                            );
                            continue;
                        }
                        elsewhere = true;
                    }
                    Wanted::Whole(*digest)
                }
            },
            Kind::Lines => match store.content(target, file) {
                Ok(state) => Wanted::Lines(state.text().into_bytes()),
                Err(error) => {
                    refuse(path, error.to_string());
                    continue;
                }
            },
            Kind::Link => unreachable!("a link was materialised above"),
        };

        if working.holds(path) {
            // The folder's copy is compared by digest, whichever kind it is:
            // decision 0043's question, and the one thing both sides of it
            // already have.
            // A file kept is a file nothing is done to, so what the folder is
            // believed to hold answers for it, as it does for `status`. One
            // that differs is about to be written over, removed or refused,
            // and is read again before any of those is planned on it.
            let mut held = working.digest(path)?;
            if held != wanted.digest() {
                held = working.reread_digest(path)?;
            }
            let held_mode = working.executable(path)?.map(Mode::of);
            if held == wanted.digest() {
                // The folder holds the bytes the target names, whether or not
                // the store does, and that is the head.
                match held_mode {
                    Some(mode) if mode != entry.mode => update.modes.push(Chmod {
                        path: (*path).to_owned(),
                        mode: entry.mode,
                    }),
                    _ => update.kept.push((*path).to_owned()),
                }
            } else {
                match recorded.standing(path, held) {
                    // The version the folder holds is removed rather than left,
                    // since the next `record` would read it as the file going
                    // back to it, and the path is left without a file.
                    Standing::Held if elsewhere => {
                        update.removes.push(Remove {
                            path: (*path).to_owned(),
                            held: Some(held),
                            link: None,
                        });
                        update.elsewhere.push((*path).to_owned());
                    }
                    Standing::Held => update.writes.push(Write {
                        path: (*path).to_owned(),
                        // A file of lines is guarded by the bytes it replaces,
                        // and those bytes are read once, here, for the one
                        // path that is about to be written over.
                        content: wanted.replacing(working, path, Some(held))?,
                        mode: entry.mode,
                    }),
                    Standing::Elsewhere => refuse(path, ONLY_COPY.to_owned()),
                    Standing::Unrecorded => refuse(path, UNRECORDED.to_owned()),
                }
            }
        } else if elsewhere {
            update.elsewhere.push((*path).to_owned());
            absent
                .entry(wanted.digest())
                .or_default()
                .push((*path).to_owned());
        } else {
            let on_disk = repository.join(path);
            match look(working.filesystem(), &on_disk)? {
                None => update.writes.push(Write {
                    path: (*path).to_owned(),
                    content: wanted.replacing(working, path, None)?,
                    mode: entry.mode,
                }),
                Some(OnDisk::Directory) => {
                    refuse(path, "a directory stands there".to_owned());
                }
                Some(OnDisk::Symlink) => {
                    refuse(path, "a symbolic link stands there".to_owned());
                }
                Some(_) => {
                    refuse(
                        path,
                        "something stands there the walk did not offer".to_owned(),
                    );
                }
            }
        }
    }

    // What the target does not hold: remove it where its bytes are recorded,
    // leave it where they are not. A tracked file left behind is said out
    // loud; a stray nobody has recorded coexists in silence, exactly as it
    // did before the update.
    let mut tracked: BTreeSet<String> = BTreeSet::new();
    if working.iter().next().is_some() {
        for head in &store.history().tips() {
            for (_, entry) in store.tree(head)?.entries() {
                tracked.insert(entry.path.clone());
            }
        }
    }
    for (path, _) in working.iter() {
        if placed.contains_key(path.as_str()) {
            continue;
        }
        // Decision 0040: a link the target does not hold goes only where some
        // revision recorded a link at that path pointing exactly there —
        // 0030's rule, asked of the one string a link holds instead of bytes.
        if let Some(held) = working.link_target(path) {
            if recorded_link(store, &recorded, path, held)? {
                update.removes.push(Remove {
                    path: path.clone(),
                    held: None,
                    link: Some(held.to_owned()),
                });
            } else if tracked.contains(path) {
                update.leaves.push((path.clone(), UNRECORDED.to_owned()));
            }
            continue;
        }
        // A link this filesystem reports and cannot read is one whose string
        // nothing here can be sure of, so it stays where it is.
        if working.is_link(path) {
            update.leaves.push((path.clone(), UNRECORDED.to_owned()));
            continue;
        }
        let held = working.reread_digest(path)?;
        match recorded.standing(path, held) {
            Standing::Held => update.removes.push(Remove {
                path: path.clone(),
                held: Some(held),
                link: None,
            }),
            // The only copy here, of bytes the target names at a path the
            // folder lacks: moved there rather than left to be recorded as
            // a file the target does not have. Otherwise recorded, so said
            // out loud whether or not a head tracks it: a person who expected
            // it gone is owed the reason it is not.
            Standing::Elsewhere => match absent.get_mut(&held).and_then(Vec::pop) {
                Some(to) => {
                    update.elsewhere.retain(|path| *path != to);
                    update.moves.push(Move {
                        from: path.clone(),
                        to,
                        held,
                    });
                }
                None => update.leaves.push((path.clone(), ONLY_COPY.to_owned())),
            },
            Standing::Unrecorded if tracked.contains(path) => {
                update.leaves.push((path.clone(), UNRECORDED.to_owned()));
            }
            Standing::Unrecorded => {}
        }
    }

    if refused.is_empty() {
        Ok(update)
    } else {
        refused.sort();
        refused.dedup();
        Err(UpdateError::Refused { paths: refused })
    }
}

/// Set one file's mode, and say so only where the filesystem has one to set.
///
/// Decision 0034 asks after rather than before: a filesystem with no
/// executable bit turns the set into nothing, and reading the answer back is
/// how this tells that apart from having set it. Nothing is reported on a
/// filesystem that does not model modes, because nothing happened.
fn set_mode<F: Filesystem + ?Sized>(
    filesystem: &F,
    on_disk: &Path,
    mode: Mode,
    path: &str,
    applied: &mut Applied,
) -> Result<(), UpdateError> {
    let before = filesystem
        .executable(on_disk)
        .map_err(|error| UpdateError::Io {
            path: on_disk.to_path_buf(),
            error,
        })?;
    let Some(before) = before else {
        return Ok(());
    };
    if Mode::of(before) == mode {
        return Ok(());
    }
    filesystem
        .set_executable(on_disk, mode.is_executable())
        .map_err(|error| UpdateError::Io {
            path: on_disk.to_path_buf(),
            error,
        })?;
    applied.set.push((path.to_owned(), mode));
    Ok(())
}

/// Perform a plan, looking at each destination once more immediately before
/// touching it. What comes back is what happened: a file that changed between
/// planning and acting is left alone and reported, per decision 0025, and a
/// written path is read back so that a folder folding two paths onto one file
/// — decision 0027's case — is discovered and named rather than silent.
pub fn apply<F: Filesystem, G: Filesystem, C: Cache>(
    store: &Store<G, C>,
    working: &Working<F>,
    repository: &Path,
    update: &Update,
) -> Result<Applied, UpdateError> {
    let filesystem = working.filesystem();
    let mut applied = Applied::default();
    // Decision 0033: the tree spells a path in normal form C, and a folder may
    // spell the same name decomposed. Where the walk already found the file,
    // it is opened under the spelling the folder actually uses, so an update
    // rewrites that file rather than laying a second one beside it.
    let on_disk = |path: &String| {
        working
            .get(path)
            .cloned()
            .unwrap_or_else(|| repository.join(path))
    };

    for remove in &update.removes {
        let on_disk = on_disk(&remove.path);
        // Decision 0040: a link is looked at again as a link. `read` would
        // open what it points at, and compare the wrong thing about the wrong
        // file.
        if let Some(spelled) = &remove.link {
            match filesystem.link_target(&on_disk) {
                Ok(Some(held)) if &held == spelled => {
                    filesystem
                        .remove_file(&on_disk)
                        .map_err(|error| UpdateError::Io {
                            path: on_disk.clone(),
                            error,
                        })?;
                    applied.removed.push(remove.path.clone());
                }
                Ok(_) => applied.left.push((
                    remove.path.clone(),
                    "it changed underneath the update".to_owned(),
                )),
                // Gone, or no longer a link, which is where a removal was
                // headed or a change to look at again.
                Err(error) if error.kind() == io::ErrorKind::NotFound => {}
                Err(_) => applied.left.push((
                    remove.path.clone(),
                    "it changed underneath the update".to_owned(),
                )),
            }
            continue;
        }
        // Decision 0067: what is compared is the digest, so a photograph being
        // removed is looked at again in pieces rather than read into memory to
        // be thrown away.
        match hashed(filesystem, &on_disk)? {
            Some(held) if Some(held) == remove.held => {
                filesystem
                    .remove_file(&on_disk)
                    .map_err(|error| UpdateError::Io {
                        path: on_disk.clone(),
                        error,
                    })?;
                applied.removed.push(remove.path.clone());
            }
            Some(_) => {
                applied.left.push((
                    remove.path.clone(),
                    "it changed underneath the update".to_owned(),
                ));
            }
            None => {} // Already gone, which is where a removal was headed.
        }
    }

    // A move is looked at again at both ends: the bytes the plan saw at the
    // one, and nothing yet at the other.
    for moving in &update.moves {
        let from = on_disk(&moving.from);
        let to = repository.join(&moving.to);
        if hashed(filesystem, &from)? != Some(moving.held) || look(filesystem, &to)?.is_some() {
            applied.left.push((
                moving.from.clone(),
                "it changed underneath the update".to_owned(),
            ));
            continue;
        }
        if let Some(directory) = to.parent().filter(|held| !held.as_os_str().is_empty()) {
            filesystem
                .create_directory(directory)
                .map_err(|error| UpdateError::Io {
                    path: directory.to_path_buf(),
                    error,
                })?;
        }
        filesystem
            .rename(&from, &to)
            .map_err(|error| UpdateError::Io { path: from, error })?;
        applied.moved.push((moving.from.clone(), moving.to.clone()));
    }

    // The look at the destination and the write are one question to the
    // filesystem — `write_if`, handed exactly what the plan saw — so a
    // backend with a conditional write of its own checks and writes in one
    // operation, and every other performs the look this loop used to.
    for write in &update.writes {
        let on_disk = on_disk(&write.path);
        let guarded = match &write.content {
            Written::Lines { bytes, replaces } => filesystem
                .write_if(&on_disk, replaces.as_deref(), bytes)
                .map_err(|error| UpdateError::Io {
                    path: on_disk.clone(),
                    error,
                })?,
            // Decision 0067: the look and the write are two steps again for a
            // file nobody is holding — the destination is hashed, and then the
            // payload is streamed out of the store into it. The window between
            // them is exactly the trait default's, which decision 0025 already
            // treats as the answer a filesystem gives when it has no
            // conditional write; what a conditional write cannot be given here
            // is bytes to compare, since the whole point is that nobody has
            // them.
            Written::Whole { payload, replaces } => {
                if hashed(filesystem, &on_disk)? != *replaces {
                    Guarded::Drifted
                } else {
                    if let Some(directory) =
                        on_disk.parent().filter(|held| !held.as_os_str().is_empty())
                    {
                        filesystem.create_directory(directory).map_err(|error| {
                            UpdateError::Io {
                                path: directory.to_path_buf(),
                                error,
                            }
                        })?;
                    }
                    store
                        .copy_payload_to(payload, filesystem, &on_disk)
                        .map_err(UpdateError::Store)?;
                    Guarded::Written
                }
            }
        };
        if guarded == Guarded::Drifted {
            applied.left.push((
                write.path.clone(),
                "it changed underneath the update".to_owned(),
            ));
            continue;
        }
        set_mode(filesystem, &on_disk, write.mode, &write.path, &mut applied)?;
        applied.wrote.push(write.path.clone());
    }

    // Decision 0040: a link is made, never written through. Whatever stands
    // in the way is removed and the link put in its place, which is what
    // `set_link` promises and what keeps 0026's atomic-replace path — a path
    // that opens the destination — away from an entry whose destination is
    // somebody else's file.
    for link in &update.links {
        let on_disk = on_disk(&link.path);
        let now = match filesystem.link_target(&on_disk) {
            Ok(Some(held)) => Stood::Link(held),
            // Nothing, or something that is not a link: read it as what it is.
            _ => match hashed(filesystem, &on_disk)? {
                Some(found) => Stood::File(found),
                None => Stood::Nothing,
            },
        };
        if now != link.replaces {
            applied.left.push((
                link.path.clone(),
                "it changed underneath the update".to_owned(),
            ));
            continue;
        }
        if let Some(directory) = on_disk.parent() {
            filesystem
                .create_directory(directory)
                .map_err(|error| UpdateError::Io {
                    path: directory.to_path_buf(),
                    error,
                })?;
        }
        filesystem
            .set_link(&on_disk, &link.target)
            .map_err(|error| UpdateError::Io {
                path: on_disk.clone(),
                error,
            })?;
        applied
            .linked
            .push((link.path.clone(), link.target.clone()));
    }

    // Decision 0034: the bytes were already right and the bit was not, so
    // this is the whole of what the folder was missing.
    for chmod in &update.modes {
        let on_disk = on_disk(&chmod.path);
        // A file that changed underneath the update is left alone here for the
        // reason it is left alone above: what comes back is what happened.
        if hashed(filesystem, &on_disk)?.is_none() {
            applied.left.push((
                chmod.path.clone(),
                "it went away underneath the update".to_owned(),
            ));
            continue;
        }
        set_mode(filesystem, &on_disk, chmod.mode, &chmod.path, &mut applied)?;
    }

    // Hash each written file back. A digest that is not what was just written
    // means the folder folded two of the tree's paths together — case, or
    // normalisation — and cannot represent this tree. Nothing unrecorded was
    // at risk in the discovery: every byte the fold clobbered is one this
    // update had just written from the store.
    for write in &update.writes {
        if !applied.wrote.contains(&write.path) {
            continue;
        }
        let on_disk = on_disk(&write.path);
        if hashed(filesystem, &on_disk)? != Some(write.content.digest()) {
            applied.folded.push(write.path.clone());
        }
    }

    // Tidy the directories the removals emptied, upwards until one refuses:
    // `remove_directory` failing on a directory that holds something is the
    // guard, not an error.
    for path in &applied.removed {
        let mut directory = repository.join(path);
        while directory.pop() && directory.as_path() != repository {
            if filesystem.remove_directory(&directory).is_err() {
                break;
            }
        }
    }

    Ok(applied)
}

/// Every byte sequence some revision records, asked path by path.
///
/// Decision 0030's overwrite rule, which is `merge`'s asked of the whole
/// store: what distinguishes "the folder is where I left it" from "the folder
/// holds something nobody has recorded". The candidates for a path are the
/// files any revision ever added or moved there, and a candidate's recorded
/// contents are materialised at each revision that touched it — including
/// merges, whose result is a state no single edit stated. Superseded and
/// abandoned revisions count, because whether bytes are recoverable is a fact
/// about the store's files, not about which tips of the graph are current;
/// after a `prune` deletes the documents, the bytes stop counting, and a
/// folder still holding them holds the last copy.
struct RecordedBytes<'a, F, C> {
    store: &'a Store<F, C>,
    ever_at: BTreeMap<&'a str, BTreeSet<FileId>>,
    overwrite: Overwrite,
}

/// What the store says about bytes the folder holds at a path.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Standing {
    /// Some revision records them there, and this store can write them back.
    Held,
    /// Some revision records them there, and this store does not hold them:
    /// the folder's copy is the only one on this machine.
    Elsewhere,
    /// No revision records them there.
    Unrecorded,
}

impl<'a, F: Filesystem, C: Cache> RecordedBytes<'a, F, C> {
    fn over(store: &'a Store<F, C>, overwrite: Overwrite) -> Self {
        let mut ever_at: BTreeMap<&str, BTreeSet<FileId>> = BTreeMap::new();
        // A document that will not parse states no path anything is known to
        // have held, which leaves every path it named looking unrecorded —
        // the direction this whole structure errs in, since an unrecorded path
        // is one `update` refuses to overwrite.
        for (_, document) in store.iter().filter_map(Result::ok) {
            for (file, path) in document.added.iter().chain(document.moved.iter()) {
                ever_at.entry(path.as_str()).or_default().insert(*file);
            }
        }
        Self {
            store,
            ever_at,
            overwrite,
        }
    }

    /// Whether anything at a path may be written over without being asked
    /// about, which is [`Overwrite::Wholesale`] and nothing else.
    fn wholesale(&self) -> bool {
        self.overwrite == Overwrite::Wholesale
    }

    /// Every file some revision ever put at this path.
    fn files_at(&self, path: &str) -> Vec<FileId> {
        self.ever_at
            .get(path)
            .map(|files| files.iter().copied().collect())
            .unwrap_or_default()
    }

    /// Whether some revision records content hashing to this for a file that
    /// has held this path, and whether this store holds it.
    ///
    /// Decision 0067: the comparison was two byte sequences and is now two
    /// digests, which is the same question — decision 0002's, that identity
    /// comes from content — asked without materialising either side. A file
    /// of lines this store can replay is held by that fact. A file of bytes is
    /// named by its digest whether or not the payload arrived, so for one of
    /// those, holding it is asked separately.
    fn standing(&self, path: &str, held: RevisionId) -> Standing {
        if self.wholesale() {
            return Standing::Held;
        }
        let Some(files) = self.ever_at.get(path) else {
            return Standing::Unrecorded;
        };
        let mut elsewhere = false;
        for file in files {
            for (id, document) in self.store.iter().filter_map(Result::ok) {
                let touches = document.added.contains_key(file)
                    || document.edited.contains_key(file)
                    || document.text.contains_key(file)
                    || document.bytes.contains_key(file)
                    || document.parents.len() > 1;
                if !touches {
                    continue;
                }
                match self.store.content_at_heads(&[*id], file) {
                    // A directory that cannot be read answers that nothing is
                    // held, which is the direction this structure errs in: a
                    // file whose bytes are not held is not written over.
                    Ok(Content::Whole(payload)) if payload == held => {
                        if self.store.holds_payload(&payload).unwrap_or(false) {
                            return Standing::Held;
                        }
                        elsewhere = true;
                    }
                    Ok(content) if content.digest() == held => return Standing::Held,
                    _ => {}
                }
            }
        }
        if elsewhere {
            Standing::Elsewhere
        } else {
            Standing::Unrecorded
        }
    }
}

/// What is at a path, with absence as an answer rather than an error.
fn look<F: Filesystem>(filesystem: &F, path: &Path) -> Result<Option<OnDisk>, UpdateError> {
    filesystem.look(path).map_err(|error| UpdateError::Io {
        path: path.to_path_buf(),
        error,
    })
}

/// What a file hashes to, or `None` where there is no file.
///
/// Decision 0067: every look this module takes at a destination is asking
/// whether it still holds what the plan saw, and decision 0002 makes that a
/// question about a digest. Taken in pieces, so looking at a video costs a read
/// and never the video.
fn hashed<F: Filesystem + ?Sized>(
    filesystem: &F,
    path: &Path,
) -> Result<Option<RevisionId>, UpdateError> {
    match crate::fs::digest_of(filesystem, path) {
        Ok(found) => Ok(Some(found)),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(UpdateError::Io {
            path: path.to_path_buf(),
            error,
        }),
    }
}
