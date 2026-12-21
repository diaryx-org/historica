//! Every revision document a store opens, taking what a host kept of them.
//!
//! Decision 0058. Opening a store walks `revisions/` and performs one read and
//! one parse per file it finds, and since a revision document holds the whole
//! of the graph there is no command that does not pay it. What that costs is
//! the opens rather than the bytes: six hundred documents are 688 KB, a fifth
//! of a millisecond to read out of one file and nine milliseconds to read out
//! of six hundred.
//!
//! The library keeps nothing between commands ([`crate::cache`]). A host that
//! wants opening to cost one read hands the store a [`Cache`], and the store
//! hands it every document it read, verbatim, as a [`RevisionCopy`]. What
//! comes back is checked here, because these checks are what make a copy
//! unable to invent a history.
//!
//! # Bytes rather than facts
//!
//! A cache of parsed facts would be a second grammar for the revision
//! document, kept in step with the first by hand, and it would have to be
//! *believed*: there is nothing to check a claim about a document's parents
//! against except the document. Bytes cannot lie. A copy states the digest it
//! is, and hashing what it holds settles whether it is that.
//!
//! # When a copy is believed
//!
//! Three conditions, and anything else is a file this store opens:
//!
//! - its bytes hash to the digest it claims, which is what keeps a garbled
//!   cache from being read as a history;
//! - the filesystem reports the same size and the same modification time the
//!   copy was kept with, which is 0043's rule and the whole of the link
//!   between the copy and the file it stands for;
//! - and that time is strictly older than the time the host says it wrote
//!   the copies, which is 0043's racy-mtime rule, taken here for the reason
//!   it was taken there.
//!
//! The stamps are what a store of immutable files could be argued not to
//! need: documents are written with `create_new` and never overwritten. They
//! are here because the readable files are the authority and a person is
//! invited to open them. Somebody who edits a message by hand has made that
//! file a different revision, a corruption `check` reports and every command
//! notices, because every command reads the file. A copy believed on
//! immutability alone would go on printing the old message.
//!
//! Completeness is 0036's condition unchanged: the walk happens anyway, every
//! path it finds that the host did not keep is opened, and every copy whose
//! path the directory has lost is dropped.
//!
//! # The graph, kept as well
//!
//! Decision 0101, and the one thing here that is believed. 0058 kept nothing
//! derived: parents, heads, ancestry and supersession were computed from the
//! documents on every command, and a cache changed only where the documents
//! came from. That made every command hash and read all of them to learn
//! the graph, including the commands that want nothing else of most.
//!
//! So a host may also keep what each document says of the graph
//! ([`Cache::graph`]), and [`open`] takes it while the filesystem says
//! nothing under `revisions/` has moved: every directory and every document
//! reporting the stamp it was kept with. The store then holds no document
//! until something asks what one says, and the heads, ancestry and
//! supersession are derived as before from what the host says the documents
//! say. What keeps that honest is in `Store::bytes_of`: a document read later
//! is hashed, and held to what the graph said of it.

use std::collections::BTreeMap;
use std::ffi::OsString;
use std::path::Path;

use crate::cache::{Cache, KeptDirectory, KeptEntry, KeptRevision, RevisionCopy};
use crate::core::RevisionId;
use crate::format::{self, digest};
use crate::fs::{Filesystem, Stamp, nanoseconds};

use super::{REVISION_SUFFIXES, REVISIONS_DIR, StoreError, files_claiming};

/// How many revision documents a pass opens before it hands the host every
/// copy again.
///
/// Measured on Linux and btrfs: replacing the kept copies costs a flush of
/// three to five milliseconds whatever their size, and opening one document
/// costs about ten microseconds.
pub(super) const KEPT_AFTER: usize = 32;

/// Open the revisions: from the graph the host kept where that still
/// stands or can be mended ([`standing`]), and by reading `revisions/` where
/// it cannot.
///
/// Decision 0101. A kept graph stands while two things do. Every directory
/// at or under `revisions/` reports the stamp it was kept with, so nothing
/// has been added, removed or renamed there and the directory need not be
/// listed. And every revision document reports the stamp it was kept with,
/// which is 0058's condition unchanged: a document somebody edited by hand
/// is read, not believed. Each stamp must be older than the graph, 0043's
/// racy rule. Then the store opens holding each revision's place in the
/// graph and no document: those are read when something asks what one says
/// ([`Store::bytes_of`]), and each is hashed when it is.
///
/// [`Store::bytes_of`]: super::Store
pub(super) fn open<F: Filesystem + ?Sized, C: Cache>(
    files: &F,
    root: &Path,
    cache: Option<&C>,
) -> Result<BTreeMap<RevisionId, super::Document>, StoreError> {
    let Some(cache) = cache else {
        return load(files, root, cache);
    };
    if let Some(documents) = standing(files, root, cache) {
        return Ok(documents);
    }
    // The directories are stamped before they are listed, so that a file
    // arriving while this reads leaves a stamp the kept one does not match.
    let directories = directories(files, root);
    let (documents, stamps) = load_stamped(files, root, Some(cache))?;
    if let Some(directories) = directories
        && stamps.len() == documents.len()
    {
        keep(cache, root, &directories, &documents, &stamps);
    }
    Ok(documents)
}

/// Hand the host the graph these documents make, where every one of them
/// has a stamp and a path under `root`.
fn keep<C: Cache>(
    cache: &C,
    root: &Path,
    directories: &[KeptDirectory],
    documents: &BTreeMap<RevisionId, super::Document>,
    stamps: &BTreeMap<RevisionId, Stamp>,
) {
    let revisions: Vec<KeptRevision<'_>> = documents
        .iter()
        .filter_map(|(id, held)| {
            Some(KeptRevision {
                path: held.file.strip_prefix(root).ok()?,
                stamp: *stamps.get(id)?,
                revision: &held.revision,
            })
        })
        .collect();
    // All of it or none: a graph missing a revision is not the graph.
    if revisions.len() == documents.len() {
        cache.keep_graph(directories, &revisions);
    }
}

/// Whether `now` is the stamp `kept` and from before `written`.
///
/// 0043's rule and its racy half: the same stamp, and one strictly older
/// than the graph, since something written in the tick the graph was
/// written in would not have moved it.
fn same(now: Stamp, kept: Stamp, written: i128) -> bool {
    let Some(modified) = nanoseconds(now.modified) else {
        return false;
    };
    now.size == kept.size && Some(modified) == nanoseconds(kept.modified) && modified < written
}

/// The graph the host kept, as documents nobody has read: as it is where it
/// stands, and mended where a directory under `revisions/` has moved.
///
/// Mended is what the command after a `record` needs. The directories are
/// listed; each document that still reports the stamp it was kept with is
/// believed as before; each that does not, which is a revision that arrived,
/// is read and hashed; one the directory has lost is dropped; and the host
/// is handed the graph that makes. One document is read for one revision
/// arriving, not all of them.
///
/// `None` where there is no graph to start from, where a document's stamp
/// moved in a directory whose stamp did not (somebody edited it), or where
/// anything is out of the ordinary: a file that will not stamp, read or
/// parse, a revision at two paths. That leaves it to the pass that reads
/// everything and raises what there is to raise.
fn standing<F: Filesystem + ?Sized, C: Cache>(
    files: &F,
    root: &Path,
    cache: &C,
) -> Option<BTreeMap<RevisionId, super::Document>> {
    let kept = cache.graph()?;
    let written = nanoseconds(kept.written?)?;
    // The top of the walk is always one of them, so a graph naming no
    // directory is a graph let go.
    if !kept
        .directories
        .iter()
        .any(|directory| directory.path == Path::new(REVISIONS_DIR))
    {
        return None;
    }
    let listed = kept.directories.iter().all(|directory| {
        files
            .stamp(&root.join(&directory.path))
            .ok()
            .flatten()
            .is_some_and(|now| same(now, directory.stamp, written))
    });
    let mut documents = BTreeMap::new();
    if listed {
        // Nothing arrived or left, so a document whose stamp moved is one
        // somebody edited: the pass that reads everything says what it is.
        for entry in kept.revisions {
            let file = root.join(&entry.path);
            let now = files.stamp(&file).ok().flatten()?;
            if !same(now, entry.stamp, written) {
                return None;
            }
            let id = entry.revision.id;
            if documents
                .insert(id, super::Document::unread(entry.revision, file))
                .is_some()
            {
                return None;
            }
        }
        return Some(documents);
    }

    // Stamped before they are listed, for the reason `open` gives.
    let directories = directories(files, root)?;
    let paths = files_claiming(files, root, REVISIONS_DIR, &REVISION_SUFFIXES).ok()?;
    let mut held: BTreeMap<OsString, KeptEntry> = kept
        .revisions
        .into_iter()
        .map(|entry| (entry.path.clone().into_os_string(), entry))
        .collect();
    let mut stamps = BTreeMap::new();
    for path in paths {
        let relative = path.strip_prefix(root).ok()?;
        let now = files.stamp(&path).ok().flatten()?;
        let document = match held.remove(relative.as_os_str()) {
            Some(entry) if same(now, entry.stamp, written) => {
                super::Document::unread(entry.revision, path)
            }
            _ => {
                let bytes = files.read(&path).ok()?;
                let id = digest(&bytes);
                let revision = format::revision_graph(&bytes, id).ok()?;
                super::Document::new(revision, bytes, path)
            }
        };
        let id = document.revision.id;
        stamps.insert(id, now);
        if documents.insert(id, document).is_some() {
            return None;
        }
    }
    keep(cache, root, &directories, &documents, &stamps);
    Some(documents)
}

/// Every directory at or under `revisions/`, with its stamp, or `None` where
/// the filesystem will not stamp one: then no graph can be held to anything.
fn directories<F: Filesystem + ?Sized>(files: &F, root: &Path) -> Option<Vec<KeptDirectory>> {
    let mut found = Vec::new();
    let mut pending = vec![root.join(REVISIONS_DIR)];
    while let Some(next) = pending.pop() {
        // Stamped before it is listed, for the reason `open` gives.
        let stamp = files.stamp(&next).ok().flatten()?;
        for entry in files.entries(&next).ok()? {
            if entry.kind == crate::fs::Kind::Directory {
                pending.push(entry.path);
            }
        }
        found.push(KeptDirectory {
            path: next.strip_prefix(root).ok()?.to_path_buf(),
            stamp,
        });
    }
    found.sort_by(|one, other| one.path.cmp(&other.path));
    Some(found)
}

/// [`load_stamped`], for a caller with no use for the stamps.
pub(super) fn load<F: Filesystem + ?Sized, C: Cache>(
    files: &F,
    root: &Path,
    cache: Option<&C>,
) -> Result<BTreeMap<RevisionId, super::Document>, StoreError> {
    load_stamped(files, root, cache).map(|(documents, _)| documents)
}

/// Read every revision document, taking what the host kept where it still
/// stands.
///
/// `cache` is what the host gave the store, and `None` where it gave nothing —
/// and for the one caller that must not take anything: `check` exists to do
/// the work rather than to have the answer.
///
/// With the documents, the stamp each file reported before it was read or
/// believed, where the filesystem gave one.
#[allow(clippy::type_complexity)]
fn load_stamped<F: Filesystem + ?Sized, C: Cache>(
    files: &F,
    root: &Path,
    cache: Option<&C>,
) -> Result<
    (
        BTreeMap<RevisionId, super::Document>,
        BTreeMap<RevisionId, Stamp>,
    ),
    StoreError,
> {
    // The directory as it stands, which is names and no contents. This is the
    // walk opening performed anyway, and it is what every belief below is
    // checked against.
    let paths = files_claiming(files, root, REVISIONS_DIR, &REVISION_SUFFIXES)?;

    let (held, written) = match cache.and_then(Cache::revisions) {
        Some(kept) => (
            kept.entries
                .into_iter()
                .map(|copy| (copy.path.clone().into_os_string(), copy))
                .collect(),
            kept.written.and_then(nanoseconds),
        ),
        None => (BTreeMap::new(), None),
    };

    let mut documents = BTreeMap::new();
    let mut stamps = BTreeMap::new();
    // The paths this pass did not have to open, and the copies it made of the
    // ones it did. Kept apart because what is handed back is only built where
    // the two of them disagree with what was kept: handing a host the whole
    // store again for no change at all, on every command, is the cost a cache
    // exists to remove.
    let mut taken: Vec<&Path> = Vec::new();
    let mut opened: Vec<RevisionCopy> = Vec::new();

    for path in &paths {
        let relative = match path.strip_prefix(root) {
            Ok(relative) => relative,
            Err(_) => path.as_path(),
        };
        // What the directory says without the file being opened. An error is
        // silence: a filesystem that will not answer is one whose entries are
        // all unverifiable, and the consequence is a command reading what it
        // would have read anyway.
        //
        // Taken only where there is a cache to check it against or to hand
        // it to. With none it is a `stat` per revision for nobody.
        let stamp = match cache {
            Some(_) => files.stamp(path).ok().flatten(),
            None => None,
        };
        let copy = stamp
            .and_then(|stamp| believed(&held, relative, stamp, written))
            // A copy that will not read is not an error to raise from here:
            // the file is right there, and a cache must never turn a store
            // that reads into a store that does not. It costs one read, and
            // the error that follows names the file.
            .and_then(|copy| {
                // The digest `believed` just checked these bytes against,
                // which is the one the revision is named by.
                let revision = format::revision_graph(&copy.bytes, copy.digest).ok()?;
                Some((copy, revision))
            });

        match copy {
            Some((copy, revision)) => {
                // Two files with identical bytes are one revision stored
                // twice, which is harmless. Identical digests with differing
                // bytes cannot happen, and if they ever did it would mean a
                // broken read.
                documents.insert(
                    copy.digest,
                    super::Document::new(revision, copy.bytes.clone(), path.clone()),
                );
                stamps.insert(copy.digest, copy.stamp);
                taken.push(relative);
            }
            None => {
                let bytes = files
                    .read(path)
                    .map_err(|error| StoreError::io(path, error))?;
                let id = digest(&bytes);
                let revision =
                    format::revision_graph(&bytes, id).map_err(|error| StoreError::Unparsable {
                        file: path.clone(),
                        error,
                    })?;
                documents.insert(
                    id,
                    super::Document::new(revision, bytes.clone(), path.clone()),
                );
                // A file the filesystem will not stamp is one no copy of can
                // ever be believed, so there is nothing to hand over.
                if let Some(stamp) = stamp {
                    stamps.insert(id, stamp);
                    opened.push(RevisionCopy {
                        path: relative.to_path_buf(),
                        stamp,
                        digest: id,
                        bytes,
                    });
                }
            }
        }
    }

    // Handed back when this pass and the host disagreed by enough to be
    // worth a write: a host that kept nothing, a path it kept and the
    // directory has since lost, or [`KEPT_AFTER`] paths this had to open. A write is every document this
    // store holds, replaced durably, and a `record` adds one path, so handing
    // back for each made every capture rewrite the whole history for the
    // command after it. A few documents nobody kept cost that command one
    // open each, which is less than the write by a wide margin.
    if let Some(cache) = cache
        && (opened.len() >= KEPT_AFTER
            || taken.len() != held.len()
            || (held.is_empty() && !opened.is_empty()))
    {
        let mut copies: Vec<&RevisionCopy> = taken
            .iter()
            .filter_map(|path| held.get(path.as_os_str()))
            .chain(opened.iter())
            .collect();
        copies.sort_by(|one, other| one.path.cmp(&other.path));
        cache.keep_revisions(&copies);
    }
    Ok((documents, stamps))
}

/// The copy kept for this path, if everything about it still stands.
///
/// Borrowed rather than taken: a believed document is parsed where it lies,
/// and is only copied out into the store that holds it.
fn believed<'a>(
    held: &'a BTreeMap<OsString, RevisionCopy>,
    path: &Path,
    stamp: Stamp,
    written: Option<i128>,
) -> Option<&'a RevisionCopy> {
    let copy = held.get(path.as_os_str())?;
    let modified = nanoseconds(copy.stamp.modified)?;
    if copy.stamp.size != stamp.size || Some(modified) != nanoseconds(stamp.modified) {
        return None;
    }
    // The racy-mtime rule, and the only comparison here that is about time
    // rather than about equality. A file written twice inside one tick of the
    // filesystem's clock would report a stamp that has not moved while
    // holding bytes nobody hashed.
    if modified >= written? {
        return None;
    }
    // What keeps a garbled copy from being read as a history. Everything above
    // is about the file this copy stands for; this is about the copy itself.
    if digest(&copy.bytes) != copy.digest {
        return None;
    }
    Some(copy)
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;
    use std::time::{Duration, SystemTime};

    use super::*;

    fn stamp(size: u64, modified: i128) -> Stamp {
        Stamp {
            size,
            modified: SystemTime::UNIX_EPOCH + Duration::from_nanos(modified as u64),
        }
    }

    /// The three conditions, one at a time. Each of them alone is enough to
    /// send a reader to the file.
    #[test]
    fn a_copy_is_believed_only_where_everything_still_stands() {
        let path = PathBuf::from("revisions/a.rev.txt");
        let document = b"historica\n";
        let size = document.len() as u64;
        let held = |bytes: &[u8]| {
            BTreeMap::from([(
                path.clone().into_os_string(),
                RevisionCopy {
                    path: path.clone(),
                    stamp: stamp(size, 1_000),
                    digest: digest(document),
                    bytes: bytes.to_vec(),
                },
            )])
        };

        // Everything agrees, and the copy is taken.
        assert!(believed(&held(document), &path, stamp(size, 1_000), Some(2_000)).is_some());
        // The size moved.
        assert!(believed(&held(document), &path, stamp(99, 1_000), Some(2_000)).is_none());
        // The time moved.
        assert!(believed(&held(document), &path, stamp(size, 1_001), Some(2_000)).is_none());
        // The copy is not strictly older than the host says it wrote it.
        assert!(believed(&held(document), &path, stamp(size, 1_000), Some(1_000)).is_none());
        // Nothing said when the copies were written.
        assert!(believed(&held(document), &path, stamp(size, 1_000), None).is_none());
        // The copy does not hold what it says it holds.
        assert!(
            believed(
                &held(b"something else"),
                &path,
                stamp(size, 1_000),
                Some(2_000)
            )
            .is_none()
        );
        // A path nothing was kept for.
        assert!(
            believed(
                &held(document),
                Path::new("revisions/b.rev.txt"),
                stamp(size, 1_000),
                Some(2_000)
            )
            .is_none()
        );
    }
}
