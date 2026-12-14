//! A [`Cache`] kept as readable files in one directory.
//!
//! The library keeps nothing between commands, and says what a host may keep
//! in [`historica::cache`]. This is the command line's answer, and an example
//! of one: every record in a file a person can open, in the directory
//! [`super::for_store`] names for each store. Nothing in it is information.
//! Delete any of it, or all of it, and the next command reads what it needs
//! and answers as it would have.
//!
//! ```text
//! <directory>/
//! ├── revisions.txt   # every revision document, verbatim (decision 0058)
//! ├── operations.txt  # where each digest in operations/ is (0036)
//! ├── working.txt     # what each tracked path hashed to (0043)
//! ├── fetched/        # what a fetch from each base applied (0080)
//! └── <digest>        # a file as it read at some revision (0035)
//! ```
//!
//! Each catalogue starts with a header naming its spelling, so that one
//! written by a version spelling it differently is discarded whole rather
//! than half-understood: a fixed name has no digest to check it against. A
//! state is named by the digest of its own bytes, and the library hashes it
//! before believing it.
//!
//! Every write is through the store's own [`Filesystem`], replaced atomically
//! where a file is replaced, and every failure is swallowed: a cache that
//! could not be kept is a slower next command, never a wrong one.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

use historica::cache::{Cache, FetchMemory, Filing, FolderEntry, Kept, RevisionCopy};
use historica::core::RevisionId;
use historica::fs::{Disk, Filesystem, Stamp};
use historica::store::{OfferKind, Offered};

/// Every revision document, verbatim, with a byte count in front of each.
///
/// ```text
/// historica-revisions-1
/// <digest> <size> <modified> <path>
/// <size bytes of the document>
/// ```
const REVISIONS_FILE: &str = "revisions.txt";
const REVISIONS_HEADER: &str = "historica-revisions-1";

/// Where each file in `operations/` is, one line each, by digest.
///
/// ```text
/// historica-catalogue-2
/// <digest> <forgets|-> <path>
/// ```
///
/// `-2` because what `-` means moved: a `-1` catalogue said `-` for every
/// resolution, a forgetting one included.
const CATALOGUE_FILE: &str = "operations.txt";
const CATALOGUE_HEADER: &str = "historica-catalogue-2";

/// What each tracked path of the folder hashed to.
///
/// ```text
/// historica-working-1
/// <digest> <size> <modified> <path>
/// ```
const FOLDER_FILE: &str = "working.txt";
const FOLDER_HEADER: &str = "historica-working-1";

/// One file per base a fetch applied, named `<base>.txt`.
///
/// ```text
/// historica-fetched-2
/// head <digest>
/// page <digest>
/// left <digest> <path>
/// left-document <digest> <path>
/// ```
///
/// `historica-fetched-1` said only the heads and the pages, and is still read.
const FETCHED_DIR: &str = "fetched";
const FETCHED_HEADER: &str = "historica-fetched-2";
const FETCHED_HEADER_1: &str = "historica-fetched-1";

/// A directory one store's caches are kept in.
///
/// The directory is this store's alone, and outside it: [`super::for_store`]
/// names one per store, below a base the person chose.
#[derive(Debug, Clone)]
pub struct Directory<F = Disk> {
    files: F,
    path: PathBuf,
}

impl Directory<Disk> {
    /// The directory at `path`, on disk. Made the first time anything is kept.
    pub fn new(path: impl Into<PathBuf>) -> Self {
        Self::on(Disk, path)
    }
}

impl<F: Filesystem> Directory<F> {
    /// The directory at `path` on `files`, which should be the filesystem the
    /// store is on: the times kept here are compared with the times it
    /// reports.
    pub fn on(files: F, path: impl Into<PathBuf>) -> Self {
        Directory {
            files,
            path: path.into(),
        }
    }

    /// Where it is.
    pub fn path(&self) -> &Path {
        &self.path
    }

    /// One file's bytes, and when it was written.
    fn read(&self, name: &str) -> Option<(Vec<u8>, Option<SystemTime>)> {
        let path = self.path.join(name);
        // Read from the same filesystem that reports every entry's time,
        // which is the clock the racy-mtime rule compares against.
        let written = self
            .files
            .stamp(&path)
            .ok()
            .flatten()
            .map(|stamp| stamp.modified);
        let bytes = self.files.read(&path).ok()?;
        Some((bytes, written))
    }

    /// Replace one file, and say nothing about whether it worked.
    fn keep(&self, name: &str, bytes: &[u8]) {
        let _ = self.files.create_directory(&self.path);
        let _ = self.files.write_cache(&self.path.join(name), bytes);
    }
}

impl<F: Filesystem> Cache for Directory<F> {
    fn revisions(&self) -> Option<Kept<RevisionCopy>> {
        let (bytes, written) = self.read(REVISIONS_FILE)?;
        Some(Kept {
            entries: parse_revisions(&bytes),
            written,
        })
    }

    fn keep_revisions(&self, copies: &[&RevisionCopy]) {
        self.keep(REVISIONS_FILE, &render_revisions(copies));
    }

    fn catalogue(&self) -> Option<Vec<Filing>> {
        let (bytes, _) = self.read(CATALOGUE_FILE)?;
        let filings = parse_catalogue(std::str::from_utf8(&bytes).ok()?);
        (!filings.is_empty()).then_some(filings)
    }

    fn keep_catalogue(&self, filings: &[Filing]) {
        self.keep(CATALOGUE_FILE, render_catalogue(filings).as_bytes());
    }

    fn state(&self, digest: &RevisionId) -> Option<Vec<u8>> {
        self.files.read(&self.path.join(digest.to_string())).ok()
    }

    fn keep_state(&self, digest: &RevisionId, bytes: &[u8]) {
        // `create_new`, so two commands racing to keep one state cannot meet
        // half a file: the loser's write fails, and the bytes were identical
        // anyway.
        let _ = self.files.create_directory(&self.path);
        let _ = self
            .files
            .create_new(&self.path.join(digest.to_string()), bytes);
    }

    fn forget_states(&self) {
        let Ok(entries) = self.files.entries(&self.path) else {
            return;
        };
        for entry in entries {
            // A person's own note in the directory is not a state: a state is
            // named by a digest and nothing else is.
            if entry.kind.is_file()
                && let Some(name) = entry.path.file_name().and_then(|name| name.to_str())
                && name.parse::<RevisionId>().is_ok()
            {
                let _ = self.files.remove_file(&entry.path);
            }
        }
    }

    fn folder(&self) -> Option<Kept<FolderEntry>> {
        let (bytes, written) = self.read(FOLDER_FILE)?;
        Some(Kept {
            entries: parse_folder(std::str::from_utf8(&bytes).ok()?),
            written,
        })
    }

    fn keep_folder(&self, entries: &[FolderEntry]) {
        self.keep(FOLDER_FILE, render_folder(entries).as_bytes());
    }

    fn fetched(&self, base: &RevisionId) -> Option<FetchMemory> {
        let (bytes, _) = self.read(&fetched_name(base))?;
        parse_fetched(std::str::from_utf8(&bytes).ok()?)
    }

    fn keep_fetched(&self, base: &RevisionId, fetched: Option<&FetchMemory>) {
        let name = fetched_name(base);
        match fetched {
            Some(fetched) => {
                let _ = self.files.create_directory(&self.path.join(FETCHED_DIR));
                self.keep(&name, render_fetched(fetched).as_bytes());
            }
            None => {
                let _ = self.files.remove_file(&self.path.join(name));
            }
        }
    }
}

fn fetched_name(base: &RevisionId) -> String {
    format!("{FETCHED_DIR}/{base}.txt")
}

/// A modification time as a whole number of nanoseconds either side of the
/// Unix epoch, which is how one is written down here.
fn nanoseconds(time: SystemTime) -> Option<i128> {
    match time.duration_since(SystemTime::UNIX_EPOCH) {
        Ok(since) => i128::try_from(since.as_nanos()).ok(),
        Err(before) => i128::try_from(before.duration().as_nanos())
            .ok()
            .map(|nanos| -nanos),
    }
}

/// [`nanoseconds`], read back.
fn instant(nanoseconds: i128) -> Option<SystemTime> {
    let magnitude = Duration::from_nanos(u64::try_from(nanoseconds.unsigned_abs()).ok()?);
    if nanoseconds >= 0 {
        SystemTime::UNIX_EPOCH.checked_add(magnitude)
    } else {
        SystemTime::UNIX_EPOCH.checked_sub(magnitude)
    }
}

/// A path that cannot go on one line of a readable file: not UTF-8, or holding
/// a newline that would end the line early. Left out, it costs the next
/// command one read of that file.
fn spellable(path: &Path) -> Option<&str> {
    path.to_str().filter(|path| !path.contains('\n'))
}

/// One line, and everything after it.
fn split_line(bytes: &[u8]) -> Option<(&[u8], &[u8])> {
    let end = bytes.iter().position(|byte| *byte == b'\n')?;
    Some((&bytes[..end], &bytes[end + 1..]))
}

/// The revision documents, as [`REVISIONS_FILE`] holds them. By path, so that
/// two stores holding one history write one set of bytes.
fn render_revisions(copies: &[&RevisionCopy]) -> Vec<u8> {
    let mut lines: Vec<(&str, &RevisionCopy, i128)> = copies
        .iter()
        .filter_map(|copy| {
            Some((
                spellable(&copy.path)?,
                *copy,
                nanoseconds(copy.stamp.modified)?,
            ))
        })
        .collect();
    lines.sort_by_key(|(path, _, _)| *path);
    let mut bytes = format!("{REVISIONS_HEADER}\n").into_bytes();
    for (path, copy, modified) in lines {
        bytes.extend_from_slice(
            format!("{} {} {modified} {path}\n", copy.digest, copy.stamp.size).as_bytes(),
        );
        bytes.extend_from_slice(&copy.bytes);
        bytes.push(b'\n');
    }
    bytes
}

/// [`render_revisions`], read back: every copy, or none at all.
fn parse_revisions(bytes: &[u8]) -> Vec<RevisionCopy> {
    let Some((header, mut rest)) = split_line(bytes) else {
        return Vec::new();
    };
    if header != REVISIONS_HEADER.as_bytes() {
        return Vec::new();
    }
    let mut copies = Vec::new();
    while !rest.is_empty() {
        let Some((line, after)) = split_line(rest) else {
            return Vec::new();
        };
        let Ok(line) = std::str::from_utf8(line) else {
            return Vec::new();
        };
        // `<digest> <size> <modified> <path>`, the path last because a path is
        // the one field that may hold a space.
        let mut fields = line.splitn(4, ' ');
        let (Some(digest), Some(size), Some(modified), Some(path)) =
            (fields.next(), fields.next(), fields.next(), fields.next())
        else {
            return Vec::new();
        };
        let (Ok(digest), Ok(size), Some(modified)) = (
            digest.parse::<RevisionId>(),
            size.parse::<u64>(),
            modified.parse::<i128>().ok().and_then(instant),
        ) else {
            return Vec::new();
        };
        if path.is_empty() {
            return Vec::new();
        }
        // Exactly that many bytes, and then the newline that ends them. A
        // count that runs past the end of the file is a file this cannot read,
        // not one it reads approximately.
        let Ok(length) = usize::try_from(size) else {
            return Vec::new();
        };
        let Some(document) = after.get(..length) else {
            return Vec::new();
        };
        if after.get(length) != Some(&b'\n') {
            return Vec::new();
        }
        rest = &after[length + 1..];
        copies.push(RevisionCopy {
            path: PathBuf::from(path),
            stamp: Stamp { size, modified },
            digest,
            bytes: document.to_vec(),
        });
    }
    copies
}

/// The catalogue of `operations/`, as [`CATALOGUE_FILE`] holds it. By digest,
/// a stable order.
fn render_catalogue(filings: &[Filing]) -> String {
    let mut lines: BTreeMap<String, String> = BTreeMap::new();
    for filing in filings {
        let Some(path) = spellable(&filing.path) else {
            continue;
        };
        let forgets = filing
            .forgets
            .map_or_else(|| "-".to_owned(), |target| target.to_string());
        lines.insert(
            filing.digest.to_string(),
            format!("{} {forgets} {path}\n", filing.digest),
        );
    }
    let mut text = format!("{CATALOGUE_HEADER}\n");
    text.extend(lines.into_values());
    text
}

/// [`render_catalogue`], read back: every filing, or none at all.
fn parse_catalogue(text: &str) -> Vec<Filing> {
    // Split on the one terminator the renderer writes. `str::lines` would also
    // take a `\r` before it, and read the line for `operations/a\r` as a
    // claim about `operations/a`, a different file a directory may hold.
    let mut lines = text.strip_suffix('\n').unwrap_or(text).split('\n');
    if lines.next() != Some(CATALOGUE_HEADER) {
        return Vec::new();
    }
    let mut filings = Vec::new();
    for line in lines {
        // `<digest> <forgets|-> <path>`, path last.
        let Some((digest, rest)) = line.split_once(' ') else {
            return Vec::new();
        };
        let Some((forgets, path)) = rest.split_once(' ') else {
            return Vec::new();
        };
        let Ok(digest) = digest.parse::<RevisionId>() else {
            return Vec::new();
        };
        let forgets = match forgets {
            "-" => None,
            stated => match stated.parse::<RevisionId>() {
                Ok(target) => Some(target),
                Err(_) => return Vec::new(),
            },
        };
        if path.is_empty() {
            return Vec::new();
        }
        filings.push(Filing {
            digest,
            path: PathBuf::from(path),
            forgets,
        });
    }
    filings
}

/// The catalogue of the folder, as [`FOLDER_FILE`] holds it. By path.
fn render_folder(entries: &[FolderEntry]) -> String {
    let mut lines: BTreeMap<&str, String> = BTreeMap::new();
    for entry in entries {
        let Some(modified) = nanoseconds(entry.stamp.modified) else {
            continue;
        };
        if entry.path.contains('\n') {
            continue;
        }
        lines.insert(
            &entry.path,
            format!(
                "{} {} {modified} {}\n",
                entry.digest, entry.stamp.size, entry.path
            ),
        );
    }
    let mut text = format!("{FOLDER_HEADER}\n");
    text.extend(lines.into_values());
    text
}

/// [`render_folder`], read back: every entry, or none at all.
fn parse_folder(text: &str) -> Vec<FolderEntry> {
    let mut lines = text.lines();
    if lines.next() != Some(FOLDER_HEADER) {
        return Vec::new();
    }
    let mut entries = Vec::new();
    for line in lines {
        // `<digest> <size> <modified> <path>`, path last.
        let mut fields = line.splitn(4, ' ');
        let (Some(digest), Some(size), Some(modified), Some(path)) =
            (fields.next(), fields.next(), fields.next(), fields.next())
        else {
            return Vec::new();
        };
        let (Ok(digest), Ok(size), Some(modified)) = (
            digest.parse::<RevisionId>(),
            size.parse::<u64>(),
            modified.parse::<i128>().ok().and_then(instant),
        ) else {
            return Vec::new();
        };
        if path.is_empty() {
            return Vec::new();
        }
        entries.push(FolderEntry {
            path: path.to_owned(),
            stamp: Stamp { size, modified },
            digest,
        });
    }
    entries
}

/// What a fetch applied, as a file under [`FETCHED_DIR`] holds it.
fn render_fetched(fetched: &FetchMemory) -> String {
    let mut text = format!("{FETCHED_HEADER}\n");
    for head in &fetched.heads {
        text.push_str(&format!("head {head}\n"));
    }
    for page in &fetched.pages {
        text.push_str(&format!("page {page}\n"));
    }
    for entry in &fetched.left {
        // A payload is `left`, as it was before content documents could be;
        // a document is `left-document` (decision 0089). A path is last,
        // because it is the one field that may hold a space.
        let kind = match entry.kind {
            OfferKind::Payload => "left",
            _ => "left-document",
        };
        text.push_str(&format!("{kind} {} {}\n", entry.digest, entry.path));
    }
    text
}

/// [`render_fetched`], read back, or nothing at all.
fn parse_fetched(text: &str) -> Option<FetchMemory> {
    let mut lines = text.lines();
    if !matches!(lines.next(), Some(FETCHED_HEADER | FETCHED_HEADER_1)) {
        return None;
    }
    let mut memory = FetchMemory::default();
    for line in lines {
        if let Some(head) = line.strip_prefix("head ") {
            memory.heads.push(head.parse().ok()?);
        } else if let Some((kind, left)) = line
            .strip_prefix("left ")
            .map(|left| (OfferKind::Payload, left))
            .or_else(|| {
                line.strip_prefix("left-document ")
                    .map(|left| (OfferKind::Operation, left))
            })
        {
            let (digest, path) = left.split_once(' ')?;
            memory.left.push(Offered::new(
                kind,
                digest.parse().ok()?,
                None,
                path.to_owned(),
            ));
        } else {
            memory.pages.push(line.strip_prefix("page ")?.parse().ok()?);
        }
    }
    Some(memory)
}

#[cfg(test)]
mod tests {
    use super::*;
    use historica::format::digest;

    fn stamp(size: u64, modified: i128) -> Stamp {
        Stamp {
            size,
            modified: instant(modified).unwrap(),
        }
    }

    fn copy(path: &str, bytes: &[u8], modified: i128) -> RevisionCopy {
        RevisionCopy {
            path: PathBuf::from(path),
            stamp: stamp(bytes.len() as u64, modified),
            digest: digest(bytes),
            bytes: bytes.to_vec(),
        }
    }

    /// A document with blank lines and a trailing newline in it survives,
    /// because an entry is counted rather than delimited; so does a path with
    /// a space in it, and a time before the epoch.
    #[test]
    fn every_revision_copy_comes_back_as_itself() {
        let copies = [
            copy("revisions/a.rev.txt", b"historica\n\nmessage\n\n", 1_000),
            copy("revisions/2026-01 x/b c.rev.txt", b"historica\n", 2_000),
            copy("revisions/old.rev.txt", b"historica\nold\n", -5_000),
        ];
        let refs: Vec<&RevisionCopy> = copies.iter().collect();
        let mut back = parse_revisions(&render_revisions(&refs));
        back.sort_by(|one, other| one.path.cmp(&other.path));
        let mut expected = copies.to_vec();
        expected.sort_by(|one, other| one.path.cmp(&other.path));
        assert_eq!(back, expected);
    }

    /// A file written by another spelling, or one whose count runs off its end,
    /// is discarded whole rather than read approximately.
    #[test]
    fn revisions_this_cannot_read_are_discarded_whole() {
        let id = digest(b"historica\n");
        for bad in [
            "historica-revisions-0\n".to_owned(),
            format!("{REVISIONS_HEADER}\n{id} 99 1 revisions/a.rev.txt\nhistorica\n"),
            format!("{REVISIONS_HEADER}\nnot-a-digest 10 1 revisions/a.rev.txt\nhistorica\n"),
            format!("{REVISIONS_HEADER}\n{id} 10 1 revisions/a.rev.txt\nhistorica\noh dear\n"),
        ] {
            assert!(parse_revisions(bad.as_bytes()).is_empty(), "{bad:?}");
        }
    }

    /// A path with a space, and what a forgetting document forgets, survive;
    /// a path with a newline is left out and the rest survive it.
    #[test]
    fn every_filing_comes_back_as_itself() {
        let target = digest(b"destroyed");
        let filings = [
            Filing {
                digest: digest(b"one"),
                path: PathBuf::from("operations/2026-01-01 a name/notes.md.ops.txt"),
                forgets: None,
            },
            Filing {
                digest: digest(b"stand-in"),
                path: PathBuf::from("operations/a.ops.txt"),
                forgets: Some(target),
            },
        ];
        let newline = Filing {
            digest: digest(b"odd"),
            path: PathBuf::from("operations/odd\nname.ops.txt"),
            forgets: None,
        };
        let mut all = filings.to_vec();
        all.push(newline);
        let mut back = parse_catalogue(&render_catalogue(&all));
        back.sort_by(|one, other| one.path.cmp(&other.path));
        let mut expected = filings.to_vec();
        expected.sort_by(|one, other| one.path.cmp(&other.path));
        assert_eq!(back, expected);
    }

    /// A filename ending in a carriage return is its own file, and its line
    /// says nothing about the file without one.
    #[test]
    fn a_path_ending_in_a_carriage_return_is_not_its_neighbour() {
        let filing = Filing {
            digest: digest(b"r"),
            path: PathBuf::from("operations/a\r"),
            forgets: None,
        };
        let back = parse_catalogue(&render_catalogue(std::slice::from_ref(&filing)));
        assert_eq!(back, [filing]);
    }

    /// One malformed line discards the whole catalogue, and so does another
    /// version's header.
    #[test]
    fn a_catalogue_this_cannot_read_is_discarded_whole() {
        let id = digest(b"one");
        for bad in [
            format!("historica-catalogue-1\n{id} - operations/a.ops.txt\n"),
            format!("{CATALOGUE_HEADER}\n{id} - operations/a.ops.txt\nnonsense\n"),
            format!("{CATALOGUE_HEADER}\n{id} not-a-digest operations/a.ops.txt\n"),
        ] {
            assert!(parse_catalogue(&bad).is_empty(), "{bad:?}");
        }
    }

    /// Every folder entry survives, a path with a space and a time before the
    /// epoch among them; another version's file is discarded.
    #[test]
    fn every_folder_entry_comes_back_as_itself() {
        let entries = [
            FolderEntry {
                path: "notes/a b.md".to_owned(),
                stamp: stamp(4, 1_000),
                digest: digest(b"a b"),
            },
            FolderEntry {
                path: "old.md".to_owned(),
                stamp: stamp(3, -2_000),
                digest: digest(b"old"),
            },
        ];
        let mut back = parse_folder(&render_folder(&entries));
        back.sort_by(|one, other| one.path.cmp(&other.path));
        let mut expected = entries.to_vec();
        expected.sort_by(|one, other| one.path.cmp(&other.path));
        assert_eq!(back, expected);
        assert!(parse_folder("historica-working-0\n").is_empty());
    }

    /// What a fetch applied survives, and one written before it remembered
    /// what was left behind is still read.
    #[test]
    fn what_a_fetch_applied_comes_back_as_itself() {
        let fetched = FetchMemory {
            heads: vec![digest(b"head")],
            pages: vec![digest(b"page one"), digest(b"page two")],
            left: vec![
                Offered::new(
                    OfferKind::Payload,
                    digest(b"photo"),
                    None,
                    "operations/a photo.jpg".to_owned(),
                ),
                Offered::new(
                    OfferKind::Operation,
                    digest(b"document"),
                    None,
                    "operations/a.ops.txt".to_owned(),
                ),
            ],
        };
        assert_eq!(parse_fetched(&render_fetched(&fetched)), Some(fetched));

        let head = digest(b"head");
        let older = format!("historica-fetched-1\nhead {head}\n");
        assert_eq!(
            parse_fetched(&older).map(|memory| memory.heads),
            Some(vec![head])
        );
    }

    /// The directory keeps and gives back each kind of record, and letting go
    /// of the states leaves everything else, and a person's own note, alone.
    #[test]
    fn the_directory_keeps_what_it_is_given() {
        let path =
            std::env::temp_dir().join(format!("historica-cli-directory-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        let directory = Directory::new(&path);
        assert!(directory.revisions().is_none());

        let state = b"a file, as it read\n";
        directory.keep_state(&digest(state), state);
        assert_eq!(directory.state(&digest(state)).as_deref(), Some(&state[..]));

        let filing = Filing {
            digest: digest(b"one"),
            path: PathBuf::from("operations/a.ops.txt"),
            forgets: None,
        };
        directory.keep_catalogue(std::slice::from_ref(&filing));
        std::fs::write(path.join("README"), "mine").unwrap();

        directory.forget_states();
        assert!(directory.state(&digest(state)).is_none());
        assert_eq!(directory.catalogue(), Some(vec![filing]));
        assert!(path.join("README").exists());

        let copy = copy("revisions/a.rev.txt", b"historica\n", 1_000);
        directory.keep_revisions(&[&copy]);
        let kept = directory.revisions().unwrap();
        assert_eq!(kept.entries, [copy]);
        assert!(kept.written.is_some());

        let _ = std::fs::remove_dir_all(&path);
    }
}
