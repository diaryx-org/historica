//! What the folder hashed to last time, and when that may be believed.
//!
//! Decision 0043, on the terms decision 0036 already set for `operations/`.
//! Identity comes from content, so `status` and `record` answer every question
//! about a tracked file by hashing it — which means a folder holding a
//! fifty-megabyte photograph reads and hashes fifty megabytes to be told
//! nothing has changed, on every command.
//!
//! The library keeps nothing between commands ([`crate::cache`]). A host that
//! wants the next command to skip that work keeps a catalogue of the folder
//! through [`Cache`]: for every tracked path, the digest of the file's bytes
//! and the size and modification time the directory reported when those
//! bytes were hashed. What comes back is believed **per entry**, on the
//! condition that the directory still reports the same size and the same
//! modification time. An entry that matches supplies a digest without the
//! file being opened. Everything else — a path the host did not keep, a size
//! that moved, a time that moved, a host that kept nothing — is read and
//! hashed exactly as before.
//!
//! ## The racy-mtime rule
//!
//! A modification time is not a version number. A file written twice inside
//! one tick of the filesystem's clock, the second time after the catalogue
//! was kept, would still report the size and time the catalogue recorded
//! while holding bytes it never hashed. Git has the same exposure and the same
//! answer, and this takes it: **an entry whose recorded time is not strictly
//! older than the time the host says it kept the catalogue is unverifiable,
//! and its file is read and hashed.** That time is [`Kept::written`], which a
//! host reads from the filesystem the folder is on, so that it comes from the
//! same clock every entry's does.
//!
//! What that leaves is a file rewritten in the same tick as the catalogue, to
//! the same length — and the next command past that tick believes nothing
//! about it, because the entry it kept is no longer strictly older than a
//! catalogue that has since been kept again. Nothing about a store's contents
//! is at stake either way: the worst a wrong entry can do is make one command
//! describe a file as unchanged, and the file itself is untouched, unrecorded,
//! and still there to be described correctly by the next one.
//!
//! ## What it is not
//!
//! **Not an index.** Decision 0011 refuses one and 0039 says why: an index
//! holds a version of a file that is in neither the folder nor the history.
//! Nothing here holds content. Every entry is a claim about a file that is
//! present, in the folder, exactly as the folder has it, and the claim is
//! checked against the directory before it is used.

use std::collections::HashMap;

use crate::cache::{Cache, FolderEntry, Kept};
use crate::core::RevisionId;
use crate::fs::{Stamp, nanoseconds};

/// What may be believed about the folder, by path.
///
/// `stamps` is what the walk that just happened saw. An entry survives only
/// where the directory agrees with it in both numbers and where its time is
/// strictly older than the time the host kept it — so a folder nobody has
/// touched comes back whole, and a folder somebody has been working in comes
/// back missing exactly the files they touched.
pub(super) fn believed<C: Cache + ?Sized>(
    cache: &C,
    stamps: &HashMap<String, Stamp>,
) -> HashMap<String, RevisionId> {
    if stamps.is_empty() {
        return HashMap::new();
    }
    match cache.folder() {
        Some(kept) => standing(kept, stamps),
        None => HashMap::new(),
    }
}

/// The entries of `kept` the directory still agrees with.
///
/// Separated from the asking so that the rule can be tested without a host.
fn standing(
    kept: Kept<FolderEntry>,
    stamps: &HashMap<String, Stamp>,
) -> HashMap<String, RevisionId> {
    // A host that cannot say when it kept the catalogue loses the catalogue
    // rather than the rule, which is the safe half of the trade.
    let Some(written) = kept.written.and_then(nanoseconds) else {
        return HashMap::new();
    };
    let mut believed = HashMap::with_capacity(kept.entries.len());
    for entry in kept.entries {
        let Some(stamp) = stamps.get(&entry.path) else {
            // A path the folder no longer offers is not a file anybody is
            // about to ask about, and the entry goes with it.
            continue;
        };
        let Some(modified) = nanoseconds(entry.stamp.modified) else {
            continue;
        };
        if stamp.size != entry.stamp.size || nanoseconds(stamp.modified) != Some(modified) {
            continue;
        }
        // The racy-mtime rule, and the only line of this file that is about
        // time rather than about equality.
        if modified >= written {
            continue;
        }
        believed.insert(entry.path, entry.digest);
    }
    believed
}

/// The catalogue to hand a host: every digest worked out, with the stamp the
/// directory reported when it was.
///
/// Sorted by path only when handed back. A path whose stamp the directory
/// would not report is one nothing can be believed about later, so it is left
/// out rather than handed over with a made-up one.
pub(super) fn entries(
    digests: &HashMap<String, RevisionId>,
    stamps: &HashMap<String, Stamp>,
) -> Vec<FolderEntry> {
    let mut entries: Vec<_> = digests
        .iter()
        .filter_map(|(path, digest)| {
            Some(FolderEntry {
                path: path.clone(),
                stamp: *stamps.get(path)?,
                digest: *digest,
            })
        })
        .collect();
    entries.sort_unstable_by(|a, b| a.path.cmp(&b.path));
    entries
}

#[cfg(test)]
mod tests {
    use std::time::{Duration, SystemTime};

    use super::*;
    use crate::format::digest;

    fn stamp(size: u64, modified: i128) -> Stamp {
        let modified = if modified >= 0 {
            SystemTime::UNIX_EPOCH + Duration::from_nanos(modified as u64)
        } else {
            SystemTime::UNIX_EPOCH - Duration::from_nanos(-modified as u64)
        };
        Stamp { size, modified }
    }

    fn kept(entries: Vec<FolderEntry>, written: i128) -> Kept<FolderEntry> {
        Kept {
            entries,
            written: Some(stamp(0, written).modified),
        }
    }

    /// A path the directory reports no stamp for is left out rather than
    /// handed over with a made-up one, since an entry nothing can check is an
    /// entry the reader has to throw away.
    #[test]
    fn a_path_with_no_stamp_is_left_out() {
        let digests = HashMap::from([
            ("seen.md".to_owned(), digest(b"seen")),
            ("unseen.md".to_owned(), digest(b"unseen")),
        ]);
        let stamps = HashMap::from([("seen.md".to_owned(), stamp(4, 1))]);

        let handed = entries(&digests, &stamps);
        assert_eq!(handed.len(), 1);
        assert_eq!(handed[0].path, "seen.md");
    }

    /// Each condition alone is enough to send the reader to the file.
    #[test]
    fn an_entry_is_believed_only_where_everything_still_stands() {
        let entry = |path: &str, size: u64, modified: i128| FolderEntry {
            path: path.to_owned(),
            stamp: stamp(size, modified),
            digest: digest(path.as_bytes()),
        };
        let stamps = HashMap::from([
            ("same.md".to_owned(), stamp(4, 100)),
            ("grew.md".to_owned(), stamp(5, 100)),
            ("touched.md".to_owned(), stamp(4, 101)),
            ("racy.md".to_owned(), stamp(4, 500)),
        ]);
        let held = standing(
            kept(
                vec![
                    entry("same.md", 4, 100),
                    entry("grew.md", 4, 100),
                    entry("touched.md", 4, 100),
                    entry("racy.md", 4, 500),
                    entry("gone.md", 4, 100),
                ],
                500,
            ),
            &stamps,
        );
        assert_eq!(
            held.keys().map(String::as_str).collect::<Vec<_>>(),
            ["same.md"]
        );

        // And nothing at all where the host cannot say when it kept them.
        let unsaid = Kept {
            entries: vec![entry("same.md", 4, 100)],
            written: None,
        };
        assert!(standing(unsaid, &stamps).is_empty());
    }
}
