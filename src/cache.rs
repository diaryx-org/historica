//! What a host may keep between commands, so the next one has less to read.
//!
//! The library keeps nothing. A [`Store`](crate::store::Store) opened without
//! a cache reads what each question needs, every time, and gives the same
//! answers it would give with one. That is the speed this crate is built and
//! measured for. A cache is something a host adds on top, the way the
//! `historica` command line does: it decides whether to keep anything, where,
//! in what format, and for how long, and this trait is the whole of what the
//! library asks of it.
//!
//! The decisions behind each kind of record are 0035 (states), 0036, 0049,
//! 0077 and 0079 (the catalogue of `operations/`), 0043 (the folder), 0058
//! (revision documents), 0078 (where a cache is kept), 0080 (what a fetch
//! remembers) and 0100 (the file set at a revision).
//!
//! # What the library still decides
//!
//! Whatever a host hands back is checked before anything is concluded from
//! it, and the checks stay here because they are what make a cache unable to
//! change an answer:
//!
//! - **Bytes are hashed.** A state or a revision document is believed only if
//!   it hashes to the digest it is asked for or claims. A file a catalogue
//!   names is hashed when it is read.
//! - **Stamps are compared.** A revision copy or a folder entry is believed
//!   only while the filesystem still reports the size and modification time
//!   the entry records, and only if that time is strictly older than the
//!   [`Kept::written`] time the host reports. That second rule is the
//!   racy-mtime rule of 0043: a file written twice within one tick of the
//!   filesystem's clock reports a stamp that did not move.
//! - **Heads are held.** What a fetch remembered is believed only while the
//!   store still holds the heads it was remembered against.
//! - **When to keep.** The library decides what is worth handing over and
//!   when: a state only where a walk paid for it, a catalogue only where it
//!   changed.
//!
//! # The one record that is believed
//!
//! A [`KeptTree`] is the exception to all of the above, and decision 0100 is
//! the argument for making one. It says which files a revision leaves and
//! which revision states each one's content, and no document states a digest
//! for that, so there is nothing to hash it against: checking it is deriving
//! it, which is every revision document read whole. The library believes it.
//!
//! What it may believe is narrow. A tree is asked for by a revision's digest,
//! and that digest covers the revision's whole ancestry, so a tree kept for
//! it describes one history for ever: it can be garbled, and it cannot go
//! stale. It holds no content, only identifiers, paths and the digests the
//! revision documents already state, so every file read through it is still
//! hashed against the result its own document states (0031). And `check`
//! takes none of it. A host that would rather have every answer derived
//! keeps no trees, and loses a few milliseconds a command.
//!
//! # What a host owes
//!
//! - **One cache per store.** Nothing in a record says which store it came
//!   from. A host that shares one cache between two stores gets entries one
//!   of them never wrote, and every check above is a check against *this*
//!   store's files.
//! - **Nothing inside the store, or inside the folder.** A sync carries what
//!   is inside a store to every device, where a folder catalogue is false and
//!   a kept state can bring back a line 0014 destroyed (0078).
//! - **[`forget_states`](Cache::forget_states) means gone.** It is called
//!   wherever the store destroys content: forgetting, pruning, a receive or
//!   fetch that complies with a forgetting document, and a forgetting document
//!   arriving by sync. A state is the file as it read, so one kept past this
//!   call can hold bytes 0014 promised were gone.
//! - **`written` is the filesystem's clock, not the host's.** The time the
//!   host reports in [`Kept::written`] is compared with modification times the
//!   store's filesystem reports. A host keeping its records on that
//!   filesystem reads the time back from there.
//!
//! Every method has a default that keeps nothing, so a host keeps only what it
//! wants to. Every failure to keep is the host's to swallow: a cache that
//! could not be written is a slower next command, never a wrong one, so no
//! method returns an error.

use std::path::PathBuf;
use std::rc::Rc;
use std::sync::Arc;
use std::time::SystemTime;

use crate::core::{FileId, RevisionId};
use crate::format::{LinkTarget, Mode};
use crate::fs::Stamp;
use crate::store::Offered;

/// What a host keeps for a store between commands.
///
/// See the [module documentation](self) for what the library checks and what
/// a host owes.
pub trait Cache {
    /// The revision documents kept by [`keep_revisions`](Cache::keep_revisions).
    ///
    /// Decision 0058. Opening a store reads every revision document, and
    /// these save the reads: a copy is used in place of the file only where
    /// the filesystem still reports the stamp it was kept with and its bytes
    /// hash to the digest it states.
    fn revisions(&self) -> Option<Kept<RevisionCopy>> {
        None
    }

    /// Keep these revision documents, replacing whatever was kept before.
    ///
    /// Called by an open whose reading disagreed with what was kept: a
    /// document it had to read, or one kept that the store no longer holds.
    fn keep_revisions(&self, copies: &[&RevisionCopy]) {
        let _ = copies;
    }

    /// The catalogue of `operations/` kept by
    /// [`keep_catalogue`](Cache::keep_catalogue).
    ///
    /// Decisions 0036, 0049 and 0079. Believed about where a digest is, which
    /// a reader checks by hashing the file it is sent to, and about which
    /// documents forget which, which nothing can check without reading every
    /// document. That second belief is why
    /// [`forget_states`](Cache::forget_states) matters: a forgetting document
    /// that arrives by sync is found when the store next reads the top of
    /// `operations/`, and the states derived before it go then.
    fn catalogue(&self) -> Option<Vec<Filing>> {
        None
    }

    /// Keep this catalogue, replacing whatever was kept before.
    fn keep_catalogue(&self, filings: &[Filing]) {
        let _ = filings;
    }

    /// A file's state kept under the digest of its bytes.
    ///
    /// Decision 0035. The bytes are hashed before they are believed, so a
    /// wrong entry costs a replay and never an answer.
    fn state(&self, digest: &RevisionId) -> Option<Vec<u8>> {
        let _ = digest;
        None
    }

    /// Keep a file's state, which hashes to `digest`.
    ///
    /// Handed over only where reading it paid for a walk, so what is kept
    /// works as a checkpoint: a later walk stops at it.
    fn keep_state(&self, digest: &RevisionId, bytes: &[u8]) {
        let _ = (digest, bytes);
    }

    /// Let go of every kept state.
    ///
    /// Decision 0014. Called wherever the store destroys content, and the
    /// one call a host may not ignore if it keeps states at all: see the
    /// [module documentation](self).
    fn forget_states(&self) {}

    /// The catalogue of the folder kept by
    /// [`keep_folder`](Cache::keep_folder).
    ///
    /// Decision 0043. An entry saves hashing a file, and is believed while
    /// the filesystem still reports its stamp.
    fn folder(&self) -> Option<Kept<FolderEntry>> {
        None
    }

    /// Keep this catalogue of the folder, replacing whatever was kept before.
    fn keep_folder(&self, entries: &[FolderEntry]) {
        let _ = entries;
    }

    /// What a fetch from `base` remembered, kept by
    /// [`keep_fetched`](Cache::keep_fetched).
    ///
    /// Decision 0080. Believed only while the store holds every head it
    /// names.
    fn fetched(&self, base: &RevisionId) -> Option<FetchMemory> {
        let _ = base;
        None
    }

    /// Keep what a fetch from `base` applied, or let go of it where
    /// `fetched` is `None`.
    fn keep_fetched(&self, base: &RevisionId, fetched: Option<&FetchMemory>) {
        let _ = (base, fetched);
    }

    /// The file set at `head`, kept by [`keep_tree`](Cache::keep_tree).
    ///
    /// Decision 0100, and the one record the library believes: see the
    /// [module documentation](self). A host returns only what it was given
    /// for this digest.
    fn tree(&self, head: &RevisionId) -> Option<KeptTree> {
        let _ = head;
        None
    }

    /// Keep the file set at `head`.
    ///
    /// Handed over where a reader asked for one revision's file set and the
    /// store had to derive it, and only where nothing in it was decided by
    /// rule between concurrent revisions. How many a host keeps is its own
    /// business: a tree for a revision nobody is standing on any more is
    /// never asked for again.
    fn keep_tree(&self, head: &RevisionId, tree: &KeptTree) {
        let _ = (head, tree);
    }
}

/// Records a host kept, and when it kept them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Kept<T> {
    /// What was kept.
    pub entries: Vec<T>,
    /// When the host wrote them, by the clock of the store's filesystem.
    ///
    /// `None` where the host cannot say, and then no entry is believed: the
    /// racy-mtime rule has nothing to compare against.
    pub written: Option<SystemTime>,
}

/// One revision document, as an open read it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RevisionCopy {
    /// Where it was, relative to the store's root.
    pub path: PathBuf,
    /// What the filesystem reported about it when it was read.
    pub stamp: Stamp,
    /// The digest of `bytes`, which is the revision's identity.
    pub digest: RevisionId,
    /// The document, verbatim.
    pub bytes: Vec<u8>,
}

/// One file under `operations/`, as a catalogue holds it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Filing {
    /// The digest of its bytes.
    pub digest: RevisionId,
    /// Where it is, relative to the store's root.
    pub path: PathBuf,
    /// The digest it forgets, for a forgetting document (decision 0014).
    pub forgets: Option<RevisionId>,
}

/// One tracked file of the folder, as a walk hashed it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FolderEntry {
    /// The file's path in the folder, `/`-separated.
    pub path: String,
    /// What the filesystem reported about it when it was hashed.
    pub stamp: Stamp,
    /// The digest of its bytes.
    pub digest: RevisionId,
}

/// What a fetch from one base applied.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct FetchMemory {
    /// The manifest's heads the store held once it had applied them.
    pub heads: Vec<RevisionId>,
    /// The pages after the base it applied.
    pub pages: Vec<RevisionId>,
    /// What it left behind, with where the listing said each was.
    pub left: Vec<Offered>,
}

/// The file set at one revision, as a host keeps it (decision 0100).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct KeptTree {
    /// Every file the revision leaves, in the order of their identifiers.
    pub files: Vec<KeptFile>,
}

/// One file of a [`KeptTree`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KeptFile {
    /// Which file.
    pub file: FileId,
    /// Where it sits.
    pub path: String,
    /// Lines, bytes or a link.
    pub kind: crate::tree::Kind,
    /// Whether it can be run.
    pub mode: Mode,
    /// The payload a file of bytes holds.
    pub payload: Option<RevisionId>,
    /// How many bytes that payload holds, where the revision said.
    pub size: Option<u64>,
    /// What a link points at.
    pub target: Option<LinkTarget>,
    /// Which revision states its content there.
    pub stated: KeptStatement,
}

/// Which revision states a file's content at the revision a [`KeptTree`] is
/// for (decision 0081).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KeptStatement {
    /// None at or before it.
    Nothing,
    /// This one, and every other that does is in its past.
    One(RevisionId),
    /// Concurrent revisions, which the walk joins.
    Several,
}

/// A host that keeps nothing.
///
/// What a store opened without a cache holds, and the default for
/// [`Store`](crate::store::Store)'s second type parameter.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct NoCache;

impl Cache for NoCache {}

/// Forward every method to whatever is behind the pointer, as
/// [`Filesystem`](crate::fs::Filesystem) does: a capability that disappears
/// behind an `Arc` is worse than one that was never there.
macro_rules! forwarding {
    ($holder:ty) => {
        impl<T: Cache + ?Sized> Cache for $holder {
            fn revisions(&self) -> Option<Kept<RevisionCopy>> {
                (**self).revisions()
            }
            fn keep_revisions(&self, copies: &[&RevisionCopy]) {
                (**self).keep_revisions(copies)
            }
            fn catalogue(&self) -> Option<Vec<Filing>> {
                (**self).catalogue()
            }
            fn keep_catalogue(&self, filings: &[Filing]) {
                (**self).keep_catalogue(filings)
            }
            fn state(&self, digest: &RevisionId) -> Option<Vec<u8>> {
                (**self).state(digest)
            }
            fn keep_state(&self, digest: &RevisionId, bytes: &[u8]) {
                (**self).keep_state(digest, bytes)
            }
            fn forget_states(&self) {
                (**self).forget_states()
            }
            fn folder(&self) -> Option<Kept<FolderEntry>> {
                (**self).folder()
            }
            fn keep_folder(&self, entries: &[FolderEntry]) {
                (**self).keep_folder(entries)
            }
            fn fetched(&self, base: &RevisionId) -> Option<FetchMemory> {
                (**self).fetched(base)
            }
            fn keep_fetched(&self, base: &RevisionId, fetched: Option<&FetchMemory>) {
                (**self).keep_fetched(base, fetched)
            }
            fn tree(&self, head: &RevisionId) -> Option<KeptTree> {
                (**self).tree(head)
            }
            fn keep_tree(&self, head: &RevisionId, tree: &KeptTree) {
                (**self).keep_tree(head, tree)
            }
        }
    };
}

forwarding!(&T);
forwarding!(Box<T>);
forwarding!(Rc<T>);
forwarding!(Arc<T>);
