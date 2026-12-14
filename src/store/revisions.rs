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
//! # What it is not
//!
//! **Not an index of the graph.** Nothing derived is kept. Parents, heads,
//! ancestry and supersession are computed from the documents on every
//! command; a cache changes where the documents come from and nothing
//! concluded from them.

use std::collections::BTreeMap;
use std::ffi::OsString;
use std::path::Path;

use crate::cache::{Cache, RevisionCopy};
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
const KEPT_AFTER: usize = 32;

/// Read every revision document, taking what the host kept where it still
/// stands.
///
/// `cache` is what the host gave the store, and `None` where it gave nothing —
/// and for the one caller that must not take anything: `check` exists to do
/// the work rather than to have the answer.
pub(super) fn load<F: Filesystem + ?Sized, C: Cache>(
    files: &F,
    root: &Path,
    cache: Option<&C>,
) -> Result<BTreeMap<RevisionId, super::Document>, StoreError> {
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
    Ok(documents)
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
