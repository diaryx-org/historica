//! The filesystem historica asks for, and the one it ships.
//!
//! Everything this crate persists is files in a folder, and decision 0003 is
//! emphatic that this is the point: a store is readable without the tool
//! because it is a directory a person can open. None of that says the
//! directory has to be `std::fs`. An application that holds its documents
//! through a document provider — iCloud, a security-scoped bookmark, an
//! Android content URI — has a folder in every sense the format cares about
//! and no `std::fs` path that reaches it.
//!
//! So the library asks for [`Filesystem`] and the binary supplies [`Disk`].
//!
//! ```
//! use historica::fs::Disk;
//! use historica::store::Store;
//! use std::sync::Arc;
//!
//! # fn main() -> Result<(), Box<dyn std::error::Error>> {
//! # let root = std::env::temp_dir().join("historica-doc-example");
//! # let _ = std::fs::remove_dir_all(&root);
//! let store = Store::init_on(Arc::new(Disk), &root)?;
//! assert!(store.is_empty());
//! # let _ = std::fs::remove_dir_all(&root);
//! # Ok(())
//! # }
//! ```
//!
//! # Where the type parameter is, and why
//!
//! [`Store`](crate::store::Store) and [`Working`](crate::working::Working) each
//! carry the filesystem as a type parameter, defaulting to [`Disk`]. That is
//! not primarily about dispatch — it is about **not asking implementations for
//! capabilities they may not have**. A trait behind an `Arc` has to require
//! `Debug + Send + Sync`, because that is what makes a store holding one
//! `Debug` and `Send`; a type parameter makes those derived implementations
//! conditional instead, so a host whose filesystem is a Swift object or a
//! `JsValue` gets a `Store` with exactly the capabilities its own filesystem
//! has, and never has to write `unsafe impl Send` to be allowed in.
//!
//! Dynamic dispatch is still available, and is a choice rather than the
//! architecture: `Arc<T>`, `Box<T>`, `Rc<T>` and `&T` are all filesystems when
//! `T` is, so `Store<Arc<dyn Filesystem>>` is a store that decided its
//! filesystem at run time.
//!
//! # What is abstracted, and what is not
//!
//! **Operations are.** Reading bytes, atomically replacing a mutable file,
//! creating a file that must not already exist, listing a directory without
//! following what it links to, moving one to the name a person would rather
//! read.
//!
//! **Naming is not.** A path is still [`std::path::Path`], which decision 0018
//! already argued for from the other side: a path is filed as a path, with
//! real directories for real components, because the filesystem already has a
//! separator. An implementation backed by something that is not a filesystem
//! is free to treat the path as an opaque key — it is a sequence of components
//! and this crate never asks it for anything else. `std::path` is not
//! `std::fs`, and a target that lacks the second still has the first.
//!
//! **Errors are not.** [`std::io::Error`] is the currency, because the two
//! kinds this crate reasons about — [`NotFound`] and [`AlreadyExists`] — are
//! the whole of the vocabulary it needs, and inventing a parallel error type
//! would make every implementation translate into it and every caller
//! translate back out.
//!
//! [`NotFound`]: std::io::ErrorKind::NotFound
//! [`AlreadyExists`]: std::io::ErrorKind::AlreadyExists

use std::io;
use std::path::{Path, PathBuf};
use std::time::SystemTime;

/// What something in a directory turned out to be.
///
/// Looked at **without following symbolic links**, which is the distinction
/// the whole enum exists for: decision 0011 refuses a link in the working
/// copy and the store walk refuses one too, and a `Kind` that had already
/// followed it would report the thing at the other end as a file of this
/// store.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[non_exhaustive]
pub enum Kind {
    /// A regular file.
    File,
    /// A directory.
    Directory,
    /// A symbolic link, whatever it points at.
    Symlink,
    /// Something else a platform has and this format has no use for.
    Other,
}

impl Kind {
    /// Whether this is a regular file.
    pub fn is_file(self) -> bool {
        self == Kind::File
    }

    /// Whether this is a directory.
    pub fn is_directory(self) -> bool {
        self == Kind::Directory
    }

    /// Whether this is a symbolic link.
    pub fn is_symlink(self) -> bool {
        self == Kind::Symlink
    }
}

/// What a directory already says about a file, without it being opened.
///
/// Decision 0043, and the whole of what a catalogue of the working folder
/// needs: two numbers that change when a file's bytes change, so that a digest
/// worked out once can be believed a second time. Nothing here is ever an
/// answer — it only ever says *whether the answer already known still stands* —
/// which is why a filesystem that cannot report it loses nothing but time.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Stamp {
    /// How many bytes the file holds.
    pub size: u64,
    /// When it was last written, as the platform reports it.
    pub modified: SystemTime,
}

/// A modification time as a whole number of nanoseconds either side of the
/// Unix epoch.
///
/// A readable integer, because everything in this repository that a person may
/// have to look at is readable — and one that compares as an instant does,
/// because the racy rule decisions 0043 and 0058 share is a comparison. `None`
/// for a time so far from the epoch that it does not fit, which is not a time
/// any file has.
pub(crate) fn nanoseconds(time: SystemTime) -> Option<i128> {
    match time.duration_since(SystemTime::UNIX_EPOCH) {
        Ok(since) => i128::try_from(since.as_nanos()).ok(),
        Err(before) => i128::try_from(before.duration().as_nanos())
            .ok()
            .map(|nanos| -nanos),
    }
}

/// What a guarded write ([`Filesystem::write_if`]) found when it looked.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Guarded {
    /// The path held exactly what the caller said it would, and the new bytes
    /// replaced it.
    Written,
    /// The path held something else, and nothing was written.
    Drifted,
}

/// One thing found in a directory.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Entry {
    /// Where it is, as the directory's path with the entry's name pushed onto
    /// it — so an entry can be read without rebuilding the path it came from.
    pub path: PathBuf,
    /// What it is, having followed nothing.
    pub kind: Kind,
}

/// The folder a store lives in, whoever is holding it.
///
/// Nine methods, and the fewest that the store, the working copy, `check` and
/// `arrange` between them actually perform. Every one takes `&self`, because a store
/// reads through its filesystem while handing out references to its own
/// documents — so an implementation that needs mutable state of its own keeps
/// it behind a cell or a lock.
///
/// **No supertraits.** Not `Send`, not `Sync`, not `Debug`. Whatever this is,
/// a [`Store`](crate::store::Store) holding it is exactly as capable: a
/// filesystem that is `Send` makes a store that is, and one that is not makes
/// one that is not. Nothing here needs a host to promise something about a
/// handle it did not choose the shape of.
///
/// # What an implementation must get right
///
/// **The two error kinds.** This crate branches on
/// [`NotFound`](io::ErrorKind::NotFound) and
/// [`AlreadyExists`](io::ErrorKind::AlreadyExists) and on nothing else. An
/// absent file must report the first, from every method that can meet one, and
/// [`create_new`](Filesystem::create_new) must report the second. An
/// implementation that returns [`Other`](io::ErrorKind::Other) for a missing
/// file turns "this store has no `skipped.txt`", which is ordinary, into an
/// error that stops a store opening.
///
/// **`create_new` is one operation.** It is the whole of this format's
/// concurrency story. Decision 0003 makes a store append-only and names every
/// file by the digest of its bytes, so two writers that produce one revision
/// produce one file and neither has to win — but only if the create and the
/// test-for-existence cannot be split. An implementation that checks and then
/// writes has a window in it, and the thing that fits in the window is a
/// half-written document under a name that promises its digest.
///
/// **`write` replaces atomically.** Mutable files are the store's conflict
/// surface, but a conflict must be between two complete values. The old bytes
/// remain readable until all the new bytes can replace them in one operation;
/// a truncate followed by writes does not satisfy this contract.
///
/// **Nothing follows a link.** [`entries`](Filesystem::entries) and
/// [`look`](Filesystem::look) report [`Kind::Symlink`] and stop, and
/// [`link_target`](Filesystem::link_target) reads the link rather than what it
/// points at. This is what makes an unbounded walk safe: a tree of real
/// directories cannot contain itself, so there is no loop to guard against and
/// no depth to cap — and decision 0040, which writes links down, does not
/// relax it. Reading a link is what makes recording one safe; following one
/// would make a link pointing at `/` enumerate the machine.
///
/// **A mode is answered or declined, never guessed.**
/// [`executable`](Filesystem::executable) returns `None` where the filesystem
/// has no such bit, and an implementation that cannot see one must say so
/// rather than answer `false` — decision 0034 turns on the difference.
/// [`link_target`](Filesystem::link_target) is the same promise for decision
/// 0040, spelled the other way round: `Ok(None)` is reserved for a filesystem
/// that models no links at all, so an implementation that models them answers
/// with a target or with an error and never with `None`.
///
/// **A capability declined costs time and never an answer.**
/// [`stamp`](Filesystem::stamp) and
/// [`read_in_pieces`](Filesystem::read_in_pieces) are decision 0043's, and
/// they are the two methods here that nothing is allowed to *mean* anything
/// by. Both default to `None`; a filesystem that takes the default makes every
/// command read what it would have read before either existed, and gets the
/// same answers in the same words. That is what lets the trait offer a size
/// and a modification time at all, which decision 0025 kept out of it for the
/// good reason that identity comes from content — nothing here decides
/// anything by a clock, it only declines to re-read a file the directory says
/// nobody has written to.
///
/// **One capability declined costs a crash state.**
/// [`barrier`](Filesystem::barrier) is the exception to the rule above, and
/// the only one: it is how the store says that everything it has written so
/// far must reach the device before the revision it is about to write, and
/// a filesystem whose writes can reach the device out of order must answer
/// it with a barrier of its own. The default does nothing, and is right
/// for every filesystem that has no such reordering — decision 0075 says
/// which those are.
///
/// **Order is not promised.** [`entries`](Filesystem::entries) may return a
/// directory in any order; this crate sorts what it needs sorted, because two
/// replicas loading one store must agree and a `readdir` order is not
/// something either of them chose.
pub trait Filesystem {
    /// Every byte of one file.
    fn read(&self, path: &Path) -> io::Result<Vec<u8>>;

    /// Write a file, atomically replacing whatever was there.
    ///
    /// Used for the store's mutable files — the version header, a bookmark,
    /// `skipped.txt` — which decision 0003 counts on one hand and calls the
    /// store's entire conflict surface, and for the working files an `update`
    /// replaces, which decision 0030 holds to the same contract: a reader
    /// mid-update meets a complete old file or a complete new one. Every
    /// store document is written with [`create_new`](Filesystem::create_new)
    /// instead. Until replacement commits, a reader must see the complete old
    /// file; afterwards it must see the complete new one, never a missing or
    /// partially written destination.
    fn write(&self, path: &Path, bytes: &[u8]) -> io::Result<()>;
    /// Atomically replace a disposable cache file. Its directory entry need not survive a crash.
    fn write_cache(&self, path: &Path, bytes: &[u8]) -> io::Result<()> {
        self.write(path, bytes)
    }

    /// Write a file that must not already exist, indivisibly.
    ///
    /// Fails with [`AlreadyExists`](io::ErrorKind::AlreadyExists) if it does,
    /// and the caller then reads what is there and confirms it is the same
    /// bytes — which it must be, since the name is the digest.
    fn create_new(&self, path: &Path, bytes: &[u8]) -> io::Result<()>;

    /// Make a directory and every directory above it, succeeding if it is
    /// already there.
    fn create_directory(&self, path: &Path) -> io::Result<()>;

    /// What one directory holds, in no promised order, following nothing.
    ///
    /// The paths are `path` with each name pushed onto it.
    fn entries(&self, path: &Path) -> io::Result<Vec<Entry>>;

    /// What is at a path, or `None` if nothing is.
    ///
    /// Absence is `Ok(None)` rather than an error, because every caller here
    /// is asking whether something is there and none of them treat "no" as a
    /// fault. An error means the question could not be answered.
    fn look(&self, path: &Path) -> io::Result<Option<Kind>>;

    /// Move a file to another name, replacing nothing.
    ///
    /// Only `arrange` renames. Decision 0019 is why nothing else does: *a
    /// writer names the file it is creating rather than renaming it
    /// afterwards*, so a rename here is always presentation being tidied, and
    /// never a document being written.
    ///
    /// `to`'s parent is made first by the caller, so an implementation is not
    /// required to create directories. Whether an occupied `to` is replaced is
    /// not relied on: `arrange` looks before it moves and leaves a name that
    /// is taken.
    fn rename(&self, from: &Path, to: &Path) -> io::Result<()>;

    /// Remove one file.
    fn remove_file(&self, path: &Path) -> io::Result<()>;

    /// Remove one directory, **failing if it is not empty**.
    ///
    /// The refusal is the feature. `arrange` and `prune` tidy the directories
    /// they empty by walking upwards until one refuses, which is a correct
    /// stop only because a directory holding anything says so. An
    /// implementation that removed a directory recursively here would delete a
    /// person's history one level at a time.
    fn remove_directory(&self, path: &Path) -> io::Result<()>;

    /// Write a file only where the path still holds what the caller last saw,
    /// atomically replacing it.
    ///
    /// Decision 0025's per-file rule, offered to the filesystem to perform:
    /// `update` looks at each destination once more immediately before
    /// touching it, and a file that changed in between is left alone and
    /// reported rather than written over. `replaces` is that look, stated
    /// instead of performed — `Some(bytes)` for a path that must still hold
    /// exactly those bytes, `None` for a path that must still hold nothing at
    /// all, where a directory or a link counts as something. A path answering
    /// otherwise is [`Guarded::Drifted`], and nothing is written; only when
    /// the guard holds is the destination's directory made and the write
    /// performed, so a drifted path is left exactly as it stands, missing
    /// parents included. Bytes are compared as [`read`](Filesystem::read)
    /// reads them, absence as [`look`](Filesystem::look) sees it.
    ///
    /// The default is the look performed by hand — read, compare, and then
    /// [`write`](Filesystem::write) — which leaves a window between the
    /// comparison and the write exactly as wide as when the caller did both,
    /// so a filesystem that takes the default answers precisely as before. A
    /// backend that can check and write in one operation — a conditional
    /// write, a compare-and-swap — overrides this to narrow the window, and
    /// [`Disk`] does. On 0043's terms: a capability declined here costs a
    /// wider race window, and never an answer.
    fn write_if(&self, path: &Path, replaces: Option<&[u8]>, bytes: &[u8]) -> io::Result<Guarded> {
        write_by_reading(self, path, replaces, bytes)
    }

    /// Whether a regular file can be run, or `None` where that is not a thing
    /// this filesystem has.
    ///
    /// Decision 0034, and `None` is the load-bearing answer. A filesystem that
    /// cannot observe the bit — Windows, an in-memory map, a document provider
    /// handing over opaque blobs — must not report `false`, because a recorder
    /// would then state `mode <file> plain` for every executable file in the
    /// history and a person's two machines would take turns flipping the bit
    /// off and on forever. Saying "I do not model this" is what stops that,
    /// and it is the default, so an implementation that has no opinion is
    /// already correct.
    fn executable(&self, path: &Path) -> io::Result<Option<bool>> {
        let _ = path;
        Ok(None)
    }

    /// Make a regular file runnable, or not.
    ///
    /// A filesystem whose [`executable`](Filesystem::executable) is `None` has
    /// nothing to set, and the default does nothing. Nothing else about the
    /// file changes: this is one bit, not a mode.
    fn set_executable(&self, path: &Path, executable: bool) -> io::Result<()> {
        let (_, _) = (path, executable);
        Ok(())
    }

    /// What the symbolic link at a path points at, **read rather than
    /// followed**.
    ///
    /// Decision 0040, and `Ok(None)` is the load-bearing answer, on 0034's
    /// terms doing the same work: it means *this filesystem does not model
    /// links at all*, and a recorder that gets it states nothing and leaves
    /// the recorded target standing — because two machines, one blind to the
    /// fact, must not take turns rewriting it.
    ///
    /// That makes `Ok(None)` the default's answer and **never an
    /// implementation's**. A filesystem that does model links answers with the
    /// target, or with an error where the path holds no link — which is what
    /// `readlink` already does, and what lets one question settle whether a
    /// folder can hold a link at all.
    ///
    /// A target that is not UTF-8 is [`InvalidData`](io::ErrorKind::InvalidData):
    /// this store is UTF-8 text, and the honest answer is that the string
    /// cannot be written down rather than a lossy rendering of it.
    fn link_target(&self, path: &Path) -> io::Result<Option<String>> {
        let _ = path;
        Ok(None)
    }

    /// Make a symbolic link at a path, pointing at a target.
    ///
    /// Whatever is at the path is replaced by the link — decision 0026's
    /// atomic-rename path included, because a link is removed and remade
    /// rather than written through. Nothing here opens the target: a received
    /// store may say `link kx.. ../../etc/passwd` and the only consequence is
    /// an honest symlink, pointing where symlinks are allowed to point.
    ///
    /// The default refuses, because a filesystem with no links has nowhere to
    /// put one and writing a plain file holding the target would invent
    /// content no revision stated. `update` asks
    /// [`link_target`](Filesystem::link_target) first and refuses by name, so
    /// this is the answer to a caller that went round it.
    fn set_link(&self, path: &Path, target: &str) -> io::Result<()> {
        let (_, _) = (path, target);
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "this filesystem does not model symbolic links",
        ))
    }

    /// What this directory already says about a file, or `None` where it says
    /// nothing.
    ///
    /// Decision 0043, on 0034's terms doing 0034's work. Decision 0025 keeps
    /// this trait free of metadata for a reason that still holds — *identity
    /// comes from content*, and a store that decided anything by a clock would
    /// be deciding it by something two replicas disagree about. So nothing here
    /// is ever consulted for an answer. It is consulted for whether an answer
    /// already worked out may be taken again instead of worked out afresh, and
    /// `None` means only that a command reads what it would have read anyway.
    ///
    /// Answered about the link itself where a path holds one, like everything
    /// else this trait reports.
    fn stamp(&self, path: &Path) -> io::Result<Option<Stamp>> {
        let _ = path;
        Ok(None)
    }

    /// Return the stamp and, when available from the same lookup, the
    /// executable bit. With no bit here the caller asks executable on demand.
    fn stamp_with_mode(&self, path: &Path) -> io::Result<(Option<Stamp>, Option<bool>)> {
        self.stamp(path).map(|stamp| (stamp, None))
    }

    /// Optionally hash regular files in input order. Each result must
    /// match digest_of. Return None to use ordinary sequential reads.
    fn digest_batch(&self, paths: &[&Path]) -> Option<Vec<io::Result<crate::core::RevisionId>>> {
        let _ = paths;
        None
    }

    /// Hand one file's bytes over in pieces, or `None` to be asked for it
    /// whole.
    ///
    /// Decision 0043's other half. A caller that only wants a file's digest
    /// has no use for the file, and a photograph read whole to be hashed is a
    /// buffer the size of the photograph held for the length of a SHA-256.
    /// This is the same bytes in the same order, arriving in whatever runs the
    /// implementation finds convenient — the reader concatenating them gets
    /// exactly [`read`](Filesystem::read)'s answer.
    ///
    /// `Ok(None)` is reserved for *this filesystem hands a file over whole*,
    /// and an implementation answering it **must have called `each` no times**:
    /// the caller falls back to [`read`](Filesystem::read), and a partial feed
    /// followed by a whole one would hash a file with a prefix of itself in
    /// front. A filesystem that does read in pieces answers `Ok(Some(()))`, or
    /// an error — an absent file is [`NotFound`](io::ErrorKind::NotFound) here
    /// as everywhere.
    fn read_in_pieces(&self, path: &Path, each: &mut dyn FnMut(&[u8])) -> io::Result<Option<()>> {
        let (_, _) = (path, each);
        Ok(None)
    }

    /// Take one file's bytes in pieces, or `None` to be handed them whole.
    ///
    /// [`read_in_pieces`](Filesystem::read_in_pieces) turned around, and
    /// decision 0067's half of it. `feed` is called once and writes the file's
    /// bytes, in whatever runs it finds convenient, into the sink it is
    /// handed; the file that results is exactly the file
    /// [`write`](Filesystem::write) would have made from those runs
    /// concatenated. What this saves is the concatenation: a payload copied
    /// from a folder into a store passes through a buffer of a size the
    /// implementation chose rather than one the file chose.
    ///
    /// **Landing is all or nothing**, exactly as [`write`](Filesystem::write)
    /// promises it: until the write commits a reader sees the complete old
    /// file or nothing, and afterwards the complete new one — never a
    /// destination with half a photograph in it. That is also what makes this
    /// the write a verified copy is built on, since the only way to refuse
    /// bytes that turned out to hash wrongly is to refuse them *after* the
    /// last of them arrived: **an error out of `feed` leaves the destination
    /// exactly as it stood**, and is returned to the caller unchanged.
    ///
    /// `path`'s parent is made first by the caller, as it is for
    /// [`rename`](Filesystem::rename).
    ///
    /// `Ok(None)` is reserved for *this filesystem takes a file whole*, and an
    /// implementation answering it **must not have called `feed`**: the caller
    /// falls back to buffering the pieces and calling
    /// [`write`](Filesystem::write), and a partial write followed by a whole
    /// one would leave a file with a prefix of itself in front. A filesystem
    /// that does take a file in pieces answers `Ok(Some(()))`, or an error.
    fn write_in_pieces(
        &self,
        path: &Path,
        feed: &mut dyn FnMut(&mut dyn io::Write) -> io::Result<()>,
    ) -> io::Result<Option<()>> {
        let (_, _) = (path, feed);
        Ok(None)
    }

    /// Say where a set of writes ends: everything written before this call
    /// lands before anything written after it.
    ///
    /// Decision 0075's deferred half, and the one thing the store knows that
    /// a filesystem cannot: which write is the last of a set. Every writer
    /// here lands content first and the revision that names it last, and a
    /// revision must never survive a crash its content did not — so the
    /// store calls this once, before the revision, and every payload and
    /// document written since the last call is ordered ahead of it. That is
    /// what lets [`create_new`](Filesystem::create_new) and
    /// [`write_in_pieces`](Filesystem::write_in_pieces) hand each file over
    /// to the device and order it against nothing, which on the platforms
    /// where the two differ is most of the cost of landing a large capture.
    ///
    /// `path` is the store's root, because a barrier on some platforms is
    /// issued on an open handle and needs a path to open; the promise is
    /// about every write to this filesystem, not about the path named.
    ///
    /// The default does nothing, on 0043's terms: a capability declined
    /// costs a weaker crash state and never an answer. It is the right
    /// answer for a filesystem whose every write is on the device when it
    /// returns — an in-memory map, a document provider that hands bytes on
    /// synchronously — and for one that promises nothing about a crash
    /// anyway. It is the wrong answer for exactly one shape: a filesystem
    /// whose writes may reach the device out of order and which answers
    /// this with nothing, because that is a filesystem in which a revision
    /// can outlive its content. An implementation over such a filesystem
    /// overrides this, and [`Disk`] does.
    fn barrier(&self, path: &Path) -> io::Result<()> {
        let _ = path;
        Ok(())
    }
}

/// The guarded write of a filesystem that cannot check and write in one
/// operation: read, compare, and write, with exactly the window between the
/// comparison and the write that [`Filesystem::write_if`]'s documentation
/// names. The trait's default, and [`Disk`]'s own answer for the one path
/// shape that cannot root a change set — a bare relative name.
fn write_by_reading<F: Filesystem + ?Sized>(
    files: &F,
    path: &Path,
    replaces: Option<&[u8]>,
    bytes: &[u8],
) -> io::Result<Guarded> {
    match replaces {
        Some(expected) => match files.read(path) {
            Ok(held) if held == expected => {}
            Ok(_) => return Ok(Guarded::Drifted),
            Err(error) if error.kind() == io::ErrorKind::NotFound => {
                return Ok(Guarded::Drifted);
            }
            Err(error) => return Err(error),
        },
        None => {
            if files.look(path)?.is_some() {
                return Ok(Guarded::Drifted);
            }
        }
    }
    if let Some(directory) = path.parent().filter(|held| !held.as_os_str().is_empty()) {
        files.create_directory(directory)?;
    }
    files.write(path, bytes)?;
    Ok(Guarded::Written)
}

/// A reference to a filesystem is a filesystem.
impl<T: Filesystem + ?Sized> Filesystem for &T {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        (**self).read(path)
    }
    fn write(&self, path: &Path, bytes: &[u8]) -> io::Result<()> {
        (**self).write(path, bytes)
    }
    fn write_cache(&self, path: &Path, bytes: &[u8]) -> io::Result<()> {
        (**self).write_cache(path, bytes)
    }
    fn create_new(&self, path: &Path, bytes: &[u8]) -> io::Result<()> {
        (**self).create_new(path, bytes)
    }
    fn create_directory(&self, path: &Path) -> io::Result<()> {
        (**self).create_directory(path)
    }
    fn entries(&self, path: &Path) -> io::Result<Vec<Entry>> {
        (**self).entries(path)
    }
    fn look(&self, path: &Path) -> io::Result<Option<Kind>> {
        (**self).look(path)
    }
    fn rename(&self, from: &Path, to: &Path) -> io::Result<()> {
        (**self).rename(from, to)
    }
    fn remove_file(&self, path: &Path) -> io::Result<()> {
        (**self).remove_file(path)
    }
    fn remove_directory(&self, path: &Path) -> io::Result<()> {
        (**self).remove_directory(path)
    }
    fn write_if(&self, path: &Path, replaces: Option<&[u8]>, bytes: &[u8]) -> io::Result<Guarded> {
        (**self).write_if(path, replaces, bytes)
    }
    fn executable(&self, path: &Path) -> io::Result<Option<bool>> {
        (**self).executable(path)
    }
    fn set_executable(&self, path: &Path, executable: bool) -> io::Result<()> {
        (**self).set_executable(path, executable)
    }
    fn link_target(&self, path: &Path) -> io::Result<Option<String>> {
        (**self).link_target(path)
    }
    fn set_link(&self, path: &Path, target: &str) -> io::Result<()> {
        (**self).set_link(path, target)
    }
    fn stamp(&self, path: &Path) -> io::Result<Option<Stamp>> {
        (**self).stamp(path)
    }
    fn stamp_with_mode(&self, path: &Path) -> io::Result<(Option<Stamp>, Option<bool>)> {
        (**self).stamp_with_mode(path)
    }
    fn digest_batch(&self, paths: &[&Path]) -> Option<Vec<io::Result<crate::core::RevisionId>>> {
        (**self).digest_batch(paths)
    }
    fn read_in_pieces(&self, path: &Path, each: &mut dyn FnMut(&[u8])) -> io::Result<Option<()>> {
        (**self).read_in_pieces(path, each)
    }
    fn write_in_pieces(
        &self,
        path: &Path,
        feed: &mut dyn FnMut(&mut dyn io::Write) -> io::Result<()>,
    ) -> io::Result<Option<()>> {
        (**self).write_in_pieces(path, feed)
    }
    fn barrier(&self, path: &Path) -> io::Result<()> {
        (**self).barrier(path)
    }
}

/// Forward every method to whatever is inside the pointer.
///
/// This is what keeps dynamic dispatch a choice: `Arc<dyn Filesystem>` is
/// itself a `Filesystem`, so `Store<Arc<dyn Filesystem>>` is the store that
/// decided at run time, and it is spelled in the type rather than imposed on
/// everybody.
macro_rules! forwarding {
    ($holder:ty) => {
        impl<T: Filesystem + ?Sized> Filesystem for $holder {
            fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
                (**self).read(path)
            }
            fn write(&self, path: &Path, bytes: &[u8]) -> io::Result<()> {
                (**self).write(path, bytes)
            }
            fn write_cache(&self, path: &Path, bytes: &[u8]) -> io::Result<()> {
                (**self).write_cache(path, bytes)
            }
            fn create_new(&self, path: &Path, bytes: &[u8]) -> io::Result<()> {
                (**self).create_new(path, bytes)
            }
            fn create_directory(&self, path: &Path) -> io::Result<()> {
                (**self).create_directory(path)
            }
            fn entries(&self, path: &Path) -> io::Result<Vec<Entry>> {
                (**self).entries(path)
            }
            fn look(&self, path: &Path) -> io::Result<Option<Kind>> {
                (**self).look(path)
            }
            fn rename(&self, from: &Path, to: &Path) -> io::Result<()> {
                (**self).rename(from, to)
            }
            fn remove_file(&self, path: &Path) -> io::Result<()> {
                (**self).remove_file(path)
            }
            fn remove_directory(&self, path: &Path) -> io::Result<()> {
                (**self).remove_directory(path)
            }
            fn write_if(
                &self,
                path: &Path,
                replaces: Option<&[u8]>,
                bytes: &[u8],
            ) -> io::Result<Guarded> {
                (**self).write_if(path, replaces, bytes)
            }
            // Forwarded like everything else, because a capability that
            // disappears behind an `Arc` is worse than one that was never
            // there: the default answers "this filesystem models no modes and
            // no links", and a wrapper answering that of a `Disk` would drop
            // every bit and every target the folder actually holds.
            fn executable(&self, path: &Path) -> io::Result<Option<bool>> {
                (**self).executable(path)
            }
            fn set_executable(&self, path: &Path, executable: bool) -> io::Result<()> {
                (**self).set_executable(path, executable)
            }
            fn link_target(&self, path: &Path) -> io::Result<Option<String>> {
                (**self).link_target(path)
            }
            fn set_link(&self, path: &Path, target: &str) -> io::Result<()> {
                (**self).set_link(path, target)
            }
            fn stamp(&self, path: &Path) -> io::Result<Option<Stamp>> {
                (**self).stamp(path)
            }
            fn stamp_with_mode(&self, path: &Path) -> io::Result<(Option<Stamp>, Option<bool>)> {
                (**self).stamp_with_mode(path)
            }
            fn digest_batch(
                &self,
                paths: &[&Path],
            ) -> Option<Vec<io::Result<crate::core::RevisionId>>> {
                (**self).digest_batch(paths)
            }
            fn read_in_pieces(
                &self,
                path: &Path,
                each: &mut dyn FnMut(&[u8]),
            ) -> io::Result<Option<()>> {
                (**self).read_in_pieces(path, each)
            }
            fn write_in_pieces(
                &self,
                path: &Path,
                feed: &mut dyn FnMut(&mut dyn io::Write) -> io::Result<()>,
            ) -> io::Result<Option<()>> {
                (**self).write_in_pieces(path, feed)
            }
            // And this above all: a wrapper that took the default here would
            // turn a `Disk` that orders its writes into one that promises it
            // does not, and a revision could outlive its content behind an
            // `Arc` where it never could in front of one.
            fn barrier(&self, path: &Path) -> io::Result<()> {
                (**self).barrier(path)
            }
        }
    };
}

forwarding!(std::sync::Arc<T>);
forwarding!(std::rc::Rc<T>);
forwarding!(Box<T>);

/// Read a file as text, refusing bytes that are not UTF-8.
///
/// `std::fs::read_to_string` decides this inside the read and reports
/// [`InvalidData`](io::ErrorKind::InvalidData); the trait has no such method,
/// because a decoding rule is not a filesystem's business and an
/// implementation should not have to know that this one exists. So the rule
/// lives here, once, and every caller gets the same error kind it used to.
pub fn read_to_string<F: Filesystem + ?Sized>(files: &F, path: &Path) -> io::Result<String> {
    let bytes = files.read(path)?;
    String::from_utf8(bytes).map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))
}

/// The digest of a file's bytes, without holding them.
///
/// Decision 0043. Identity comes from content, so a great deal of this crate
/// asks a file only what it hashes to — which path holds a payload, whether a
/// document is one this store may delete, whether the folder still holds what
/// was recorded. None of those wants the file, and every one of them used to
/// read it whole to find out. This is the same SHA-256, taken over the pieces
/// [`Filesystem::read_in_pieces`] hands over, falling back to reading the file
/// whole where that is all a filesystem offers — so the answer never depends
/// on which of the two happened.
pub fn digest_of<F: Filesystem + ?Sized>(
    files: &F,
    path: &Path,
) -> io::Result<crate::core::RevisionId> {
    measure_of(files, path).map(|(found, _)| found)
}

/// The digest of a file's bytes and how many there were, from one read.
///
/// [`digest_of`], counting as it hashes. Decision 0083 states a payload's size
/// beside its digest, and a size taken from this pass describes exactly the
/// bytes the digest does — where a stat taken beside the read could describe
/// a file that changed between the two.
pub fn measure_of<F: Filesystem + ?Sized>(
    files: &F,
    path: &Path,
) -> io::Result<(crate::core::RevisionId, u64)> {
    let mut hasher = crate::format::Hasher::new();
    let mut size = 0u64;
    let streamed = files.read_in_pieces(path, &mut |piece| {
        hasher.update(piece);
        size += piece.len() as u64;
    })?;
    if streamed.is_none() {
        let held = files.read(path)?;
        hasher.update(&held);
        size = held.len() as u64;
    }
    Ok((hasher.finish(), size))
}

/// Write a file from pieces, buffering only where a filesystem takes files
/// whole.
///
/// Decision 0067's counterpart to [`digest_of`], and the one place the
/// fallback is spelled: `feed` writes the file's bytes into the sink it is
/// handed, and which of [`Filesystem::write_in_pieces`] and
/// [`Filesystem::write`] lands them changes how much memory this cost and
/// nothing else. A filesystem that takes the default gets exactly the write it
/// would have got before either existed.
///
/// An error out of `feed` leaves the destination as it stood, on both paths —
/// which is what lets a caller hash while it writes and refuse the whole file
/// at the last piece.
pub fn write_from_pieces<F: Filesystem + ?Sized>(
    files: &F,
    path: &Path,
    feed: &mut dyn FnMut(&mut dyn io::Write) -> io::Result<()>,
) -> io::Result<()> {
    if files.write_in_pieces(path, feed)?.is_some() {
        return Ok(());
    }
    // The concatenation the trait method exists to avoid, performed here for
    // the filesystems that need it — and performed *before* the write, so a
    // `feed` that refuses at its last piece refuses this write too.
    let mut held = Vec::new();
    feed(&mut held)?;
    files.write(path, &held)
}

/// Copy one file to another path without holding it, and say what it hashed
/// to.
///
/// The digest is taken over the bytes as they pass, so a caller that knows
/// what the file should hash to learns whether it did without a third read —
/// and, because [`write_from_pieces`] leaves a destination untouched when the
/// feed refuses, a caller that wants the copy to happen only if the digest
/// matches has somewhere to refuse from.
pub fn copy_in_pieces<F: Filesystem + ?Sized, G: Filesystem + ?Sized>(
    from_files: &F,
    from: &Path,
    to_files: &G,
    to: &Path,
) -> io::Result<crate::core::RevisionId> {
    let mut found = None;
    write_from_pieces(to_files, to, &mut |into| {
        found = Some(hand_over(from_files, from, into)?);
        Ok(())
    })?;
    Ok(found.expect("a write that returned wrote every piece"))
}

/// Feed one file's bytes into a sink, hashing them on the way through.
///
/// [`Filesystem::read_in_pieces`] hands pieces to a closure that cannot fail,
/// so a sink that refuses one is remembered here and reported when the read
/// finishes — the read is not cut short, because the trait offers no way to
/// cut it short, and an error on a write is rare enough that reading the rest
/// of a file costs nothing anybody will observe.
pub fn hand_over<F: Filesystem + ?Sized>(
    files: &F,
    from: &Path,
    into: &mut dyn io::Write,
) -> io::Result<crate::core::RevisionId> {
    let mut hasher = crate::format::Hasher::new();
    let mut refused: Option<io::Error> = None;
    let streamed = files.read_in_pieces(from, &mut |piece| {
        if refused.is_some() {
            return;
        }
        hasher.update(piece);
        if let Err(error) = into.write_all(piece) {
            refused = Some(error);
        }
    })?;
    if let Some(error) = refused {
        return Err(error);
    }
    if streamed.is_none() {
        let held = files.read(from)?;
        hasher.update(&held);
        into.write_all(&held)?;
    }
    Ok(hasher.finish())
}

/// Whether anything is at this path.
pub fn exists<F: Filesystem + ?Sized>(files: &F, path: &Path) -> io::Result<bool> {
    Ok(files.look(path)?.is_some())
}

/// Whether a regular file is at this path, following nothing.
pub fn is_file<F: Filesystem + ?Sized>(files: &F, path: &Path) -> io::Result<bool> {
    Ok(files.look(path)?.is_some_and(Kind::is_file))
}

/// The filesystem the operating system is offering.
///
/// A unit struct, because `std::fs` is ambient: there is nothing to configure
/// and nothing to hold. Construct it as `Disk` and hand it to whichever `_on`
/// constructor wants it — or use the shorter constructors, which are this and
/// nothing more.
///
/// **Only a `Filesystem` with the `disk` feature**, which is on by default.
/// The type is named unconditionally so that it can be the default type
/// parameter of [`Store`](crate::store::Store) — a build without `disk` that
/// says `Store` rather than `Store<MyFilesystem>` is told, exactly, that
/// `Disk: Filesystem` is not satisfied.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Disk;

#[cfg(feature = "disk")]
impl Filesystem for Disk {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        std::fs::read(path)
    }

    fn write(&self, path: &Path, bytes: &[u8]) -> io::Result<()> {
        use fs_transaction::fs::Storage as _;

        // Decision 0026's atomic replacement, with the flushes it always
        // implied: the bytes are staged in a temporary sibling, barriered so
        // the rename cannot be seen before what it publishes, renamed over the
        // destination, and the directory entry is flushed durable. `write` is
        // what lands the store's mutable files — a bookmark, the marker — and
        // those are the writes that *name* documents, so this durable landing
        // is also the drain that caps every barrier `create_new` and
        // `write_in_pieces` left behind: once a record's own write returns,
        // nothing it names can be lost to a power cut it survived. Decision
        // 0075 is the whole of that bargain, write by write.
        //
        // On Linux there was nothing to cap: decision 0095 creates there
        // without flushing, so what a name stands for is settled first, and
        // this write's own flushes then order the name after it.
        owed::settle()?;
        fs_transaction::exec::block_on(fs_transaction::StdFs.write_atomic(path, bytes))
    }

    fn write_cache(&self, path: &Path, bytes: &[u8]) -> io::Result<()> {
        use fs_transaction::fs::Storage as _;
        // Keep the staging, ordering and atomic rename. The final directory
        // flush is unnecessary for a disposable cache, and so is settling
        // what the store owes (decision 0095): that is paid before a write
        // that names documents, so the name cannot outlive them, and a cache
        // names nothing. What it says of a path is checked against the path
        // by whoever reads it, and a path a crash took is one it is wrong
        // about. Settling here made every cached `record` flush the whole
        // filesystem a second time, for the revision it had just written.
        fs_transaction::exec::block_on(fs_transaction::StdFs.replace(path, bytes))
    }

    fn create_new(&self, path: &Path, bytes: &[u8]) -> io::Result<()> {
        use fs_transaction::fs::{Durability, Storage as _};
        use fs_transaction::{OrderedBatch, StdFs, exec::block_on};

        // The store is append-only and content-addressed, so a half-written
        // batch is a legal state — what it cannot tolerate is a *name* that
        // survives a crash the bytes it stands for did not. So every document
        // lands as one tier of an ordered batch with `Pushed` finality: the
        // exclusive create (the whole concurrency story, unchanged), then the
        // file and every directory that gained an entry, freshly minted
        // parents included, handed over to the device and ordered against
        // nothing. Nothing here barriers, and nothing drains: the order a
        // document owes — its bytes ahead of the revision that names them —
        // is bought once for every document since the last, by the barrier
        // the store issues through [`barrier`](Filesystem::barrier) before
        // it writes a revision, and a barrier speaks only for what has been
        // handed over, which is why every file has to be. What turns that
        // durable is the next mutable write — the bookmark or marker that
        // *names* the revision lands through [`write`](Filesystem::write)'s
        // durable flush, which carries everything ordered before it. Decision
        // 0075 is the whole of that bargain, write by write.
        let directory = path.parent().filter(|held| !held.as_os_str().is_empty());
        if owed::CREATES_UNFLUSHED {
            // Decision 0095: Linux has no barrier to hand a push to, so a
            // push is the whole drain. The file and every directory made for
            // it are left to the one `syncfs` that settles the set, and the
            // filesystem they are on is marked as owing it — the mark taken
            // before the bytes, so the flush that pays it reports anything
            // that went wrong writing them.
            let directory = directory.unwrap_or(Path::new("."));
            std::fs::create_dir_all(directory)?;
            let device = owed::device(directory)?;
            let created = block_on(StdFs.create_new(path, bytes));
            device.owe();
            return created;
        }
        let (Some(directory), Some(name)) = (directory, path.file_name()) else {
            // A bare relative name has no directory to root a batch in; the
            // port's own create and push are the same first tier.
            return block_on(async {
                StdFs.create_new(path, bytes).await?;
                StdFs.sync(path, Durability::Pushed).await
            });
        };
        let mut batch = OrderedBatch::new();
        batch.create_new(name, bytes);
        block_on(batch.apply(&StdFs, directory, Durability::Pushed)).map_err(io_error)
    }

    fn create_directory(&self, path: &Path) -> io::Result<()> {
        std::fs::create_dir_all(path)
    }

    fn write_if(&self, path: &Path, replaces: Option<&[u8]>, bytes: &[u8]) -> io::Result<Guarded> {
        use fs_transaction::exec::block_on;
        use fs_transaction::{ChangeSet, StdFs};

        // The look and the write, staged as one fs-transaction apply: the
        // expectation is checked inside the same call that lands the bytes,
        // so nothing of this crate sits between the comparison and the rename
        // any more. The window narrows rather than closes — nothing here
        // takes a lock — but what remains is fs-transaction's own, not a seam
        // in `update`.
        //
        // A set of one op takes fs-transaction's journal-free fast path: the
        // expectation is still checked, and no journal file ever appears
        // beside a person's own files. What does happen is a look for a
        // *stale* one — a `.fstx-journal` left beside the destination by an
        // interrupted apply refuses the write rather than racing whatever
        // recovery still owes it.
        let directory = path.parent().filter(|held| !held.as_os_str().is_empty());
        let (Some(directory), Some(name)) = (directory, path.file_name()) else {
            // A bare relative name has no directory to root a set in; the
            // look is performed by hand, exactly as the default performs it.
            return write_by_reading(self, path, replaces, bytes);
        };
        // A guarded write names things as `write` does, so it settles what
        // decision 0095 left owing before it lands.
        owed::settle()?;
        let mut changes = ChangeSet::new();
        match replaces {
            Some(held) => changes.expect(name, held),
            None => changes.expect_absent(name),
        };
        changes.write(name, bytes);
        match block_on(changes.apply(&StdFs, directory)) {
            Ok(()) => Ok(Guarded::Written),
            Err(fs_transaction::Error::Drifted(_)) => Ok(Guarded::Drifted),
            Err(error) => Err(io_error(error)),
        }
    }

    fn entries(&self, path: &Path) -> io::Result<Vec<Entry>> {
        let mut found = Vec::new();
        for entry in std::fs::read_dir(path)? {
            let entry = entry?;
            // `file_type` from a directory entry describes the link itself,
            // which is what this trait promises; `metadata` would follow it.
            found.push(Entry {
                path: entry.path(),
                kind: kind_of(entry.file_type()?),
            });
        }
        Ok(found)
    }

    fn look(&self, path: &Path) -> io::Result<Option<Kind>> {
        match std::fs::symlink_metadata(path) {
            Ok(metadata) => Ok(Some(kind_of(metadata.file_type()))),
            Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(error) => Err(error),
        }
    }

    fn rename(&self, from: &Path, to: &Path) -> io::Result<()> {
        std::fs::rename(from, to)
    }

    fn remove_file(&self, path: &Path) -> io::Result<()> {
        std::fs::remove_file(path)
    }

    fn remove_directory(&self, path: &Path) -> io::Result<()> {
        std::fs::remove_dir(path)
    }

    #[cfg(unix)]
    fn executable(&self, path: &Path) -> io::Result<Option<bool>> {
        use std::os::unix::fs::PermissionsExt as _;

        // The link itself, like everything else this trait answers. A symlink
        // is refused by the working copy before its mode is anybody's
        // question, and following one here would report the target's.
        let metadata = std::fs::symlink_metadata(path)?;
        Ok(Some(metadata.permissions().mode() & 0o111 != 0))
    }

    /// Windows has no such bit, which is a true fact about Windows rather than
    /// a limitation to work around: `None` is the accurate answer, and it is
    /// what keeps a store carried between the two from losing the bit.
    #[cfg(not(unix))]
    fn executable(&self, path: &Path) -> io::Result<Option<bool>> {
        let _ = path;
        Ok(None)
    }

    #[cfg(unix)]
    fn set_executable(&self, path: &Path, executable: bool) -> io::Result<()> {
        use std::os::unix::fs::PermissionsExt as _;

        let mut permissions = std::fs::metadata(path)?.permissions();
        let held = permissions.mode();
        // Every bit the person's own umask chose is theirs. Decision 0034
        // carries one bit, and this sets one bit: the execute bits follow the
        // read bits, so a file readable by its group becomes runnable by its
        // group and a private file stays private.
        let mode = if executable {
            held | ((held & 0o444) >> 2)
        } else {
            held & !0o111
        };
        if mode == held {
            return Ok(());
        }
        permissions.set_mode(mode);
        std::fs::set_permissions(path, permissions)
    }

    #[cfg(not(unix))]
    fn set_executable(&self, path: &Path, executable: bool) -> io::Result<()> {
        let (_, _) = (path, executable);
        Ok(())
    }

    #[cfg(unix)]
    fn link_target(&self, path: &Path) -> io::Result<Option<String>> {
        // `read_link` reads the link and does not follow it, which is the
        // whole of what decision 0040 asks of this: a link pointing at `/`
        // hands back a string, and never makes anything enumerate a machine.
        // It errors where the path holds no link, which is what keeps
        // `Ok(None)` meaning "this filesystem has no such thing".
        let target = std::fs::read_link(path)?;
        match target.to_str() {
            Some(target) => Ok(Some(target.to_owned())),
            None => Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!(
                    "{} points at a name that is not UTF-8, and this store is UTF-8 text",
                    path.display()
                ),
            )),
        }
    }

    /// Windows has symbolic links and does not hand them out: creating one
    /// wants a privilege an ordinary account does not have, so the honest
    /// answer is that this filesystem does not model them, and a store carried
    /// between the two keeps every target it arrived with.
    #[cfg(not(unix))]
    fn link_target(&self, path: &Path) -> io::Result<Option<String>> {
        let _ = path;
        Ok(None)
    }

    #[cfg(unix)]
    fn set_link(&self, path: &Path, target: &str) -> io::Result<()> {
        use fs_transaction::fs::Storage as _;

        // Made at a temporary sibling and renamed over the destination, so
        // there is no instant at which the path names nothing — remove-then-
        // symlink had one, and a crash inside it lost the file that was there
        // without leaving the link that was promised. Decision 0040's standing
        // rule holds unchanged: every write here addresses the entry itself,
        // never the entry's referent, which is why 0026's open-the-destination
        // replace path is still not what this reaches for.
        fs_transaction::exec::block_on(fs_transaction::StdFs.set_link(path, Path::new(target)))
    }

    #[cfg(not(unix))]
    fn set_link(&self, path: &Path, target: &str) -> io::Result<()> {
        let (_, _) = (path, target);
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "this host does not hand out symbolic links",
        ))
    }

    fn stamp(&self, path: &Path) -> io::Result<Option<Stamp>> {
        self.stamp_with_mode(path).map(|(stamp, _)| stamp)
    }
    fn stamp_with_mode(&self, path: &Path) -> io::Result<(Option<Stamp>, Option<bool>)> {
        // The link itself, as every other question this trait answers is: a
        // stamp read through a link would describe the file at the other end,
        // and the walk that asks for one has already refused to follow it.
        let metadata = std::fs::symlink_metadata(path)?;
        let stamp = metadata.modified().ok().map(|modified| Stamp {
            size: metadata.len(),
            modified,
        });
        #[cfg(unix)]
        let mode = {
            use std::os::unix::fs::PermissionsExt as _;
            Some(metadata.permissions().mode() & 0o111 != 0)
        };
        #[cfg(not(unix))]
        let mode = None;
        Ok((stamp, mode))
    }

    fn digest_batch(&self, paths: &[&Path]) -> Option<Vec<io::Result<crate::core::RevisionId>>> {
        if paths.len() < 64 {
            return None;
        }
        // Bound simultaneous opens and scratch buffers. A failed spawn
        // leaves its share of the work to the caller.
        let workers = std::thread::available_parallelism()
            .map_or(1, usize::from)
            .min(4)
            .min(paths.len().div_ceil(64));
        let hash = |chunk: &[&Path]| {
            let mut buffer = vec![0; PIECE];
            chunk
                .iter()
                .map(|path| {
                    let mut hasher = crate::format::Hasher::new();
                    stream_file(path, &mut buffer, &mut |piece| hasher.update(piece))?;
                    Ok(hasher.finish())
                })
                .collect::<Vec<_>>()
        };
        Some(std::thread::scope(|scope| {
            let mut chunks = paths.chunks(paths.len().div_ceil(workers));
            let first = chunks.next().expect("nonempty batch");
            let pending: Vec<_> = chunks
                .map(|chunk| {
                    (
                        chunk,
                        std::thread::Builder::new().spawn_scoped(scope, move || hash(chunk)),
                    )
                })
                .collect();
            let mut out = hash(first);
            for (chunk, task) in pending {
                out.extend(match task {
                    Ok(task) => task.join().unwrap_or_else(|e| std::panic::resume_unwind(e)),
                    Err(_) => hash(chunk),
                });
            }
            out
        }))
    }
    fn read_in_pieces(&self, path: &Path, each: &mut dyn FnMut(&[u8])) -> io::Result<Option<()>> {
        stream_file(path, &mut vec![0; PIECE], each).map(Some)
    }
    fn write_in_pieces(
        &self,
        path: &Path,
        feed: &mut dyn FnMut(&mut dyn io::Write) -> io::Result<()>,
    ) -> io::Result<Option<()>> {
        use fs_transaction::fs::{Durability, Storage as _};
        use fs_transaction::{StdFs, exec::block_on};
        use io::Write as _;

        // Decision 0026's atomic replacement, done by hand because the bytes
        // are not all here at once: staged in a temporary sibling, handed
        // over, renamed over the destination, and the directory entry handed
        // over after it. What `fs_transaction` does for a slice, in the one
        // shape a stream can take it — the rename is still the only thing a
        // *reader* can see, so a destination a process meets holds the whole
        // of the old file or the whole of the new one and never a prefix of a
        // photograph.
        //
        // Pushed and not barriered, on exactly `create_new`'s terms: this
        // lands a payload, which is content-addressed and append-only, and
        // what it owes the drive is order — the name must not survive a crash
        // the bytes did not — and order is what the store buys once, through
        // [`barrier`](Filesystem::barrier), for every payload since the last
        // revision. The pushes are what that barrier needs: it speaks only
        // for what has reached the device. What a crash between the two can
        // leave is a payload under its final name without all of its bytes,
        // which `check` reports as a file whose name claims a digest its
        // bytes do not have. This used to ask for two drains per payload
        // (`sync_all` is `F_FULLFSYNC` on Apple platforms) and then for two
        // barriers; decision 0075 has the argument and the numbers.
        let Some(directory) = path.parent().filter(|held| !held.as_os_str().is_empty()) else {
            // A bare relative name has no sibling directory to stage in, and
            // inventing one would put the temporary somewhere the caller did
            // not name. Whole bytes it is.
            return Ok(None);
        };
        let staged = directory.join(staging_name(path));
        let landed = (|| -> io::Result<()> {
            // Decision 0095's mark, taken before the first byte is written,
            // for `create_new`'s reason.
            let device = if owed::CREATES_UNFLUSHED {
                Some(owed::device(directory)?)
            } else {
                None
            };
            let mut file = std::fs::File::create(&staged)?;
            // A refusal here is the caller's — a digest that did not match
            // what was promised — and it must leave the destination alone,
            // which it does, because nothing has been renamed yet.
            feed(&mut file)?;
            file.flush()?;
            drop(file);
            if let Some(device) = device {
                // Neither the bytes nor the entry is pushed: the one `syncfs`
                // that settles the set carries both, and nothing a reader can
                // see depends on the order the two reach the drive, since the
                // rename is what publishes the name. A crash before the
                // settling can leave the name with fewer bytes than it
                // claims, which is the state the pushes below can leave too.
                std::fs::rename(&staged, path)?;
                device.owe();
                return Ok(());
            }
            // The bytes, handed to the device before the rename publishes
            // them.
            block_on(StdFs.sync(&staged, Durability::Pushed))?;
            std::fs::rename(&staged, path)?;
            // The directory entry, handed over too, so the barrier that
            // follows can speak for the name as well as the bytes.
            // `create_new`'s comment says why this crate cares.
            block_on(StdFs.sync(directory, Durability::Pushed))?;
            Ok(())
        })();
        if landed.is_err() {
            // Nothing here may leave scratch behind for a store's own walk to
            // find: `operations/` reads every file that is not a document as a
            // payload, and a half-written one would be a payload nothing
            // names. A crash mid-write can still leave one, which is the same
            // note an interrupted `record` already earns.
            let _ = std::fs::remove_file(&staged);
        }
        landed.map(Some)
    }

    fn barrier(&self, path: &Path) -> io::Result<()> {
        use fs_transaction::fs::{Durability, Storage as _};

        // One barrier for everything `create_new` and `write_in_pieces`
        // handed over since the last: `F_BARRIERFSYNC` on Apple platforms,
        // which is device-wide and orders every pushed write ahead of
        // whatever comes next; `fsync` elsewhere, where a push was already
        // the whole flush and this is stronger than asked. Issued on the
        // store's root because a barrier needs a handle to be issued on, and
        // the root is the one path every store has.
        //
        // On Linux nothing was pushed, so there is nothing for a barrier to
        // order: decision 0095 settles the set instead, with one `syncfs` per
        // filesystem written to since the last, and none where nothing was.
        if owed::CREATES_UNFLUSHED {
            return owed::settle();
        }
        fs_transaction::exec::block_on(fs_transaction::StdFs.sync(path, Durability::Ordered))
    }
}

/// What [`Disk`] has written on Linux and not yet flushed: decision 0095.
///
/// Elsewhere a file is pushed as it lands and [`Filesystem::barrier`] orders
/// the pushes. Linux has no barrier between the two, so a push there is the
/// whole drain — `fsync(2)` waits for the drive — and a capture of five
/// thousand files paid ten thousand of them. What Linux does have is
/// `syncfs(2)`: every dirty page and every pending entry of one filesystem,
/// written and flushed in one call. So on Linux a document is created and
/// left in the page cache, its filesystem is marked as owing a flush, and
/// the next barrier or naming write pays every debt at once.
///
/// The marks are per process, not per `Disk`, because the debt is: the page
/// cache a file waits in belongs to the machine, and `Disk` is a unit any
/// caller makes as often as it likes. Settling a debt another `Disk` in the
/// same process ran up is a flush that caller would have paid anyway.
#[cfg(all(feature = "disk", any(target_os = "linux", target_os = "android")))]
mod owed {
    use std::fs::File;
    use std::io;
    use std::os::unix::fs::MetadataExt as _;
    use std::path::Path;
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::{Arc, Mutex, PoisonError};

    /// Whether `Disk` creates without flushing, leaving the flush to
    /// [`settle`].
    pub(super) const CREATES_UNFLUSHED: bool = true;

    /// One filesystem this process has written to, and whether it owes a
    /// flush.
    pub(super) struct Device {
        id: u64,
        /// Opened the first time anything is written to this filesystem and
        /// held for the life of the process. `syncfs` reports a write that
        /// failed on the way to the drive only to a handle opened before the
        /// failure, so the handle has to predate every write it settles.
        handle: File,
        owes: AtomicBool,
    }

    impl Device {
        /// Mark the filesystem as holding a write nothing has flushed.
        ///
        /// Called after the write, so a settling that clears the mark first
        /// and flushes second can never clear a write it did not flush.
        pub(super) fn owe(&self) {
            self.owes.store(true, Ordering::Release);
        }
    }

    /// Every filesystem written to, and which of them owe a flush.
    ///
    /// A type with one instance rather than a bare static, so that a test
    /// can hold one of its own and not race every other test's writes.
    pub(super) struct Debts {
        devices: Mutex<Vec<Arc<Device>>>,
    }

    impl Debts {
        pub(super) const fn new() -> Self {
            Debts {
                devices: Mutex::new(Vec::new()),
            }
        }

        /// The filesystem `directory` is on, its handle opened now if this
        /// is the first write to it.
        pub(super) fn device(&self, directory: &Path) -> io::Result<Arc<Device>> {
            let id = std::fs::metadata(directory)?.dev();
            let mut devices = self.devices.lock().unwrap_or_else(PoisonError::into_inner);
            if let Some(device) = devices.iter().find(|device| device.id == id) {
                return Ok(Arc::clone(device));
            }
            let device = Arc::new(Device {
                id,
                handle: File::open(directory)?,
                owes: AtomicBool::new(false),
            });
            devices.push(Arc::clone(&device));
            Ok(device)
        }

        /// Flush every filesystem that owes it, once each, and say how many
        /// that was.
        ///
        /// A mark is cleared before its flush, so a write that lands while
        /// the flush runs marks the filesystem again and the next settling
        /// pays it. A flush that fails puts the mark back: the writes it was
        /// settling are owed still, and the caller is told.
        pub(super) fn settle(&self) -> io::Result<usize> {
            let devices = self
                .devices
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .clone();
            let mut flushed = 0;
            for device in devices {
                if device.owes.swap(false, Ordering::AcqRel) {
                    if let Err(error) = rustix::fs::syncfs(&device.handle) {
                        device.owe();
                        return Err(error.into());
                    }
                    flushed += 1;
                }
            }
            Ok(flushed)
        }
    }

    static DEBTS: Debts = Debts::new();

    /// [`Debts::device`], for the process.
    pub(super) fn device(directory: &Path) -> io::Result<Arc<Device>> {
        DEBTS.device(directory)
    }

    /// [`Debts::settle`], for the process.
    pub(super) fn settle() -> io::Result<()> {
        DEBTS.settle().map(|_| ())
    }

    #[cfg(test)]
    mod tests {
        use super::Debts;

        fn scratch(name: &str) -> std::path::PathBuf {
            let directory =
                std::env::temp_dir().join(format!("historica-owed-{name}-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&directory);
            std::fs::create_dir_all(&directory).unwrap();
            directory
        }

        #[test]
        fn a_write_marked_is_flushed_once_and_then_owed_no_longer() {
            let directory = scratch("once");
            let debts = Debts::new();
            assert_eq!(debts.settle().unwrap(), 0, "nothing written, nothing owed");

            let device = debts.device(&directory).unwrap();
            std::fs::write(directory.join("a"), b"a").unwrap();
            device.owe();
            std::fs::write(directory.join("b"), b"b").unwrap();
            device.owe();
            assert_eq!(
                debts.settle().unwrap(),
                1,
                "two writes, one filesystem, one flush"
            );
            assert_eq!(debts.settle().unwrap(), 0, "paid, so not paid again");

            let _ = std::fs::remove_dir_all(&directory);
        }

        #[test]
        fn one_filesystem_is_one_device_however_many_directories_it_holds() {
            let directory = scratch("same");
            let below = directory.join("below");
            std::fs::create_dir_all(&below).unwrap();
            let debts = Debts::new();

            let first = debts.device(&directory).unwrap();
            let second = debts.device(&below).unwrap();
            assert!(std::sync::Arc::ptr_eq(&first, &second));
            first.owe();
            second.owe();
            assert_eq!(debts.settle().unwrap(), 1);

            let _ = std::fs::remove_dir_all(&directory);
        }

        #[test]
        fn a_disk_create_makes_the_directories_the_batch_used_to() {
            use crate::fs::{Disk, Filesystem as _};

            // The unflushed create replaces an ordered batch that minted
            // missing parents, so it has to mint them too. Whether the debt
            // is paid is the tests above's question: the process's own
            // debts are shared with every other test, which may pay or mark
            // them at any moment.
            let directory = scratch("disk");
            Disk.create_new(&directory.join("made/below/payload"), b"bytes")
                .unwrap();
            Disk.barrier(&directory).unwrap();
            assert_eq!(
                std::fs::read(directory.join("made/below/payload")).unwrap(),
                b"bytes"
            );

            let _ = std::fs::remove_dir_all(&directory);
        }
    }
}

/// Everywhere else a file is pushed as it lands, and there is nothing to owe.
#[cfg(all(feature = "disk", not(any(target_os = "linux", target_os = "android"))))]
mod owed {
    use std::io;
    use std::path::Path;

    pub(super) const CREATES_UNFLUSHED: bool = false;

    pub(super) struct Device;

    impl Device {
        pub(super) fn owe(&self) {}
    }

    pub(super) fn device(_: &Path) -> io::Result<Device> {
        Ok(Device)
    }

    pub(super) fn settle() -> io::Result<()> {
        Ok(())
    }
}

/// A name for the temporary a streamed write stages in.
///
/// Beside the destination, because the rename that publishes it has to stay
/// within one filesystem, and distinctive enough that two writers racing to
/// produce the same payload do not stage into one file. Dot-prefixed so that a
/// person who meets one after a crash can see it is not theirs.
#[cfg(feature = "disk")]
fn staging_name(path: &Path) -> String {
    use std::sync::atomic::{AtomicU64, Ordering};

    static NEXT: AtomicU64 = AtomicU64::new(0);
    let name = path
        .file_name()
        .and_then(|name| name.to_str())
        .unwrap_or("");
    format!(
        ".{name}.{}.{}.partial",
        process_tag(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    )
}

/// What tells this process's staged files from another's, where the platform
/// has such a thing.
///
/// WASI has no process ids — `std::process::id` panics there rather than
/// answering — and a module under a WASI host is the only writer its folder
/// will ever see, so the tag is a constant. The counter beside it still keeps
/// two writers within one process apart.
#[cfg(feature = "disk")]
fn process_tag() -> u32 {
    #[cfg(target_os = "wasi")]
    {
        0
    }
    #[cfg(not(target_os = "wasi"))]
    {
        std::process::id()
    }
}

/// What a one-op batch failed with, said in this trait's currency.
///
/// [`std::io::Error`] is the vocabulary here, and a batch of one write can
/// only fail as its one write — so the wrapper comes off, and the kinds the
/// crate branches on ([`AlreadyExists`](io::ErrorKind::AlreadyExists) above
/// all) arrive exactly as the filesystem said them. The other variants are
/// journal and path machinery a single created file never reaches; a bare
/// file name cannot escape the directory it is rooted in.
#[cfg(feature = "disk")]
fn io_error(error: fs_transaction::Error) -> io::Error {
    match error {
        fs_transaction::Error::Io(error) => error,
        other => io::Error::other(other),
    }
}

#[cfg(feature = "disk")]
fn stream_file(path: &Path, buffer: &mut [u8], each: &mut dyn FnMut(&[u8])) -> io::Result<()> {
    use io::Read as _;
    let mut file = std::fs::File::open(path)?;
    loop {
        let read = file.read(buffer)?;
        if read == 0 {
            return Ok(());
        }
        each(&buffer[..read]);
    }
}

/// How much of a file `Disk` holds at once while reading it in pieces.
///
/// Large enough that the per-read overhead is not the cost and small enough to
/// be nothing at all next to a file worth streaming. Nothing depends on the
/// number: the digest of a file is the digest of a file however it arrived.
#[cfg(feature = "disk")]
const PIECE: usize = 64 * 1024;

/// The order matters: a symlink to a directory is a symlink.
#[cfg(feature = "disk")]
fn kind_of(kind: std::fs::FileType) -> Kind {
    if kind.is_symlink() {
        Kind::Symlink
    } else if kind.is_dir() {
        Kind::Directory
    } else if kind.is_file() {
        Kind::File
    } else {
        Kind::Other
    }
}
