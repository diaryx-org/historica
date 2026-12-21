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
//! ├── graph.txt       # what each revision says of the graph (0101)
//! ├── operations.txt  # where each digest in operations/ is (0036)
//! ├── working.txt     # what each tracked path hashed to (0043)
//! ├── fetched/        # what a fetch from each base applied (0080)
//! ├── trees/          # the file set at a revision, a few of them (0100)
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

use historica::cache::{
    Cache, FetchMemory, Filing, FolderEntry, Kept, KeptDirectory, KeptEntry, KeptFile, KeptGraph,
    KeptRevision, KeptStatement, KeptStater, KeptTree, RevisionCopy,
};
use historica::core::{ChangeId, FileId, Revision, RevisionId};
use historica::format::{LinkTarget, Mode};
use historica::fs::{Disk, Filesystem, Stamp};
use historica::store::{OfferKind, Offered};
use historica::tree::Kind;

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

/// The graph: every directory at or under `revisions/` as the filesystem
/// stamped it, and what each revision document says of the graph.
///
/// ```text
/// historica-graph-1
/// directory <size> <modified> <path>
/// revision <digest> <change> <parents> <superseded> <message bytes> <size> <modified> <path>
/// parent <digest>
/// supersedes <digest>
/// <the message, that many bytes, and a newline>
/// end <how many revisions>
/// ```
///
/// A revision's line counts the `parent` and `supersedes` lines under it and
/// the bytes of the message after those, so a message is never read for
/// where it ends, and then stamps the file the document is in. Believed while the directories stand (decision 0101), so
/// it is written whole, counted, and refused for anything that is not what
/// was written.
const GRAPH_FILE: &str = "graph.txt";
const GRAPH_HEADER: &str = "historica-graph-1";

/// The file set at one revision, and which revision states each file there.
///
/// ```text
/// historica-tree-1
/// <the revision>
/// placed <what the catalogue came to>
/// file <file> <lines|bytes|link> <plain|executable> <stated> <path>
/// <edit|text> <digest> [<result>]
/// payload <digest> [<size>]
/// target <where a link points>
/// end <how many files>
/// ```
///
/// `<stated>` is the revision stating the file's content, or `several`, or
/// `nothing`. Under a file a revision states is the line of that revision
/// doing so, and after an `edit` the result the document it names states,
/// where it states one. A `payload` or `target` line belongs to the file
/// above it too. `placed` is there where the store said everything every
/// revision names was held here ([`KeptTree::placed`]). The
/// path is last on its line because it is the field that may hold a space,
/// and the last line counts the files so that a file cut short is not read
/// as a smaller folder: this is the one record here nothing can be hashed
/// against (decision 0100), so what can be checked about it is.
const TREES_DIR: &str = "trees";
const TREE_HEADER: &str = "historica-tree-1";

/// How many file sets are kept. A person stands on one head, or on two while
/// joining them, and compares against the one before; a set for any other
/// revision is derived again the day somebody asks.
const TREES_KEPT: usize = 4;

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
        // A file set states the digest of each file's content, which for
        // content just destroyed is the one thing left to guess it against.
        if let Ok(entries) = self.files.entries(&self.path.join(TREES_DIR)) {
            for entry in entries {
                if entry.kind.is_file() {
                    let _ = self.files.remove_file(&entry.path);
                }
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

    fn graph(&self) -> Option<KeptGraph> {
        let (bytes, written) = self.read(GRAPH_FILE)?;
        let (directories, revisions) = parse_graph(&bytes)?;
        Some(KeptGraph {
            directories,
            revisions,
            written,
        })
    }

    fn keep_graph(&self, directories: &[KeptDirectory], revisions: &[KeptRevision<'_>]) {
        match render_graph(directories, revisions) {
            Some(bytes) if !directories.is_empty() => self.keep(GRAPH_FILE, &bytes),
            // Let go, or holding a path that cannot be written on a line:
            // no graph is better than one that is not all of it.
            _ => {
                let _ = self.files.remove_file(&self.path.join(GRAPH_FILE));
            }
        }
    }

    fn tree(&self, head: &RevisionId) -> Option<KeptTree> {
        let (bytes, _) = self.read(&tree_name(head))?;
        parse_tree(std::str::from_utf8(&bytes).ok()?, head)
    }

    fn keep_tree(&self, head: &RevisionId, tree: &KeptTree) {
        let Some(rendered) = render_tree(head, tree) else {
            return;
        };
        let directory = self.path.join(TREES_DIR);
        let _ = self.files.create_directory(&self.path);
        let _ = self.files.create_directory(&directory);
        // The oldest go first, so that the directory holds the few most
        // lately asked for and never grows with the history.
        if let Ok(entries) = self.files.entries(&directory) {
            let mut kept: Vec<(Option<SystemTime>, PathBuf)> = entries
                .into_iter()
                .filter(|entry| entry.kind.is_file())
                .map(|entry| {
                    let written = self.files.stamp(&entry.path).ok().flatten();
                    (written.map(|stamp| stamp.modified), entry.path)
                })
                .collect();
            kept.sort();
            let spare = (kept.len() + 1).saturating_sub(TREES_KEPT);
            for (_, path) in kept.into_iter().take(spare) {
                let _ = self.files.remove_file(&path);
            }
        }
        self.keep(&tree_name(head), rendered.as_bytes());
    }
}

fn tree_name(head: &RevisionId) -> String {
    format!("{TREES_DIR}/{head}.txt")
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
    // Not `position`: every kept file is read a line at a time through
    // here, and the standard search for one byte is the fast one.
    let end = bytes.split(|byte| *byte == b'\n').next()?.len();
    if end == bytes.len() {
        return None;
    }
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

/// The graph, as [`GRAPH_FILE`] holds it, or `None` where a path in it
/// cannot go on one line.
fn render_graph(directories: &[KeptDirectory], revisions: &[KeptRevision<'_>]) -> Option<Vec<u8>> {
    let mut out = format!("{GRAPH_HEADER}\n").into_bytes();
    for directory in directories {
        let line = format!(
            "directory {} {} {}\n",
            directory.stamp.size,
            nanoseconds(directory.stamp.modified)?,
            spellable(&directory.path)?
        );
        out.extend_from_slice(line.as_bytes());
    }
    for kept in revisions {
        let revision = kept.revision;
        let line = format!(
            "revision {} {} {} {} {} {} {} {}\n",
            revision.id,
            revision.change,
            revision.parents.len(),
            revision.supersedes.len(),
            revision.message.len(),
            kept.stamp.size,
            nanoseconds(kept.stamp.modified)?,
            spellable(kept.path)?
        );
        out.extend_from_slice(line.as_bytes());
        for parent in &revision.parents {
            out.extend_from_slice(format!("parent {parent}\n").as_bytes());
        }
        for superseded in &revision.supersedes {
            out.extend_from_slice(format!("supersedes {superseded}\n").as_bytes());
        }
        out.extend_from_slice(revision.message.as_bytes());
        out.push(b'\n');
    }
    out.extend_from_slice(format!("end {}\n", revisions.len()).as_bytes());
    Some(out)
}

/// [`render_graph`], read back, or `None` for anything that is not exactly
/// what it writes.
fn parse_graph(bytes: &[u8]) -> Option<(Vec<KeptDirectory>, Vec<KeptEntry>)> {
    let (header, mut rest) = split_line(bytes)?;
    if header != GRAPH_HEADER.as_bytes() {
        return None;
    }
    let mut directories = Vec::new();
    let mut revisions: Vec<KeptEntry> = Vec::new();
    loop {
        let (line, after) = split_line(rest)?;
        rest = after;
        let (key, value) = std::str::from_utf8(line).ok()?.split_once(' ')?;
        match key {
            "directory" if revisions.is_empty() => {
                let mut fields = value.splitn(3, ' ');
                let size = fields.next()?.parse().ok()?;
                let modified = instant(fields.next()?.parse().ok()?)?;
                let path = fields.next().filter(|path| !path.is_empty())?;
                directories.push(KeptDirectory {
                    path: PathBuf::from(path),
                    stamp: Stamp { size, modified },
                });
            }
            "revision" => {
                let mut fields = value.splitn(8, ' ');
                let id = fields.next()?.parse::<RevisionId>().ok()?;
                let change = fields.next()?.parse::<ChangeId>().ok()?;
                let parents = fields.next()?.parse::<usize>().ok()?;
                let superseded = fields.next()?.parse::<usize>().ok()?;
                let length = fields.next()?.parse::<usize>().ok()?;
                let size = fields.next()?.parse().ok()?;
                let modified = instant(fields.next()?.parse().ok()?)?;
                let path = fields.next().filter(|path| !path.is_empty())?;
                let mut revision = Revision::new(id, change, String::new());
                let mut edge = |key: &str| -> Option<RevisionId> {
                    let (line, after) = split_line(rest)?;
                    rest = after;
                    std::str::from_utf8(line)
                        .ok()?
                        .strip_prefix(key)?
                        .parse()
                        .ok()
                };
                for _ in 0..parents {
                    if !revision.parents.insert(edge("parent ")?) {
                        return None;
                    }
                }
                for _ in 0..superseded {
                    if !revision.supersedes.insert(edge("supersedes ")?) {
                        return None;
                    }
                }
                let message = rest.get(..length)?;
                if rest.get(length) != Some(&b'\n') {
                    return None;
                }
                rest = &rest[length + 1..];
                revision.message = String::from_utf8(message.to_vec()).ok()?;
                revisions.push(KeptEntry {
                    path: PathBuf::from(path),
                    stamp: Stamp { size, modified },
                    revision,
                });
            }
            "end" => {
                let counted = value.parse::<usize>().ok()? == revisions.len();
                return (counted && rest.is_empty()).then_some((directories, revisions));
            }
            _ => return None,
        }
    }
}

/// A file set, as a file under [`TREES_DIR`] holds it, or `None` where a path
/// or a target in it cannot go on one line.
fn render_tree(head: &RevisionId, tree: &KeptTree) -> Option<String> {
    let mut out = format!("{TREE_HEADER}\n{head}\n");
    if let Some(placed) = tree.placed {
        out.push_str(&format!("placed {placed:016x}\n"));
    }
    for file in &tree.files {
        if file.path.contains('\n') {
            return None;
        }
        let kind = match file.kind {
            Kind::Lines => "lines",
            Kind::Whole => "bytes",
            Kind::Link => "link",
        };
        let stated = match file.stated {
            KeptStatement::Nothing => "nothing".to_owned(),
            KeptStatement::Several => "several".to_owned(),
            KeptStatement::One(stater) => stater.at.to_string(),
        };
        out.push_str(&format!(
            "file {} {kind} {} {stated} {}\n",
            file.file,
            file.mode.spelling(),
            file.path
        ));
        if let KeptStatement::One(stater) = file.stated {
            match (stater.text, stater.result) {
                (true, None) => out.push_str(&format!("text {}\n", stater.names)),
                (true, Some(_)) => return None,
                (false, None) => out.push_str(&format!("edit {}\n", stater.names)),
                (false, Some(result)) => {
                    out.push_str(&format!("edit {} {result}\n", stater.names));
                }
            }
        }
        match (file.payload, file.size) {
            (Some(payload), Some(size)) => out.push_str(&format!("payload {payload} {size}\n")),
            (Some(payload), None) => out.push_str(&format!("payload {payload}\n")),
            (None, Some(_)) => return None,
            (None, None) => {}
        }
        if let Some(target) = &file.target {
            let target = target.spelling();
            if target.contains('\n') {
                return None;
            }
            out.push_str(&format!("target {target}\n"));
        }
    }
    out.push_str(&format!("end {}\n", tree.files.len()));
    Some(out)
}

/// [`render_tree`], read back, or `None` for anything that is not exactly
/// what it writes for `head`.
fn parse_tree(text: &str, head: &RevisionId) -> Option<KeptTree> {
    let mut lines = text.split_inclusive('\n');
    let mut line = || lines.next()?.strip_suffix('\n');
    if line()? != TREE_HEADER || line()?.parse::<RevisionId>().ok()? != *head {
        return None;
    }
    let mut files: Vec<KeptFile> = Vec::new();
    let mut placed = None;
    loop {
        let (key, rest) = line()?.split_once(' ')?;
        match key {
            "placed" => {
                if placed.is_some() || !files.is_empty() || rest.len() != 16 {
                    return None;
                }
                placed = Some(u64::from_str_radix(rest, 16).ok()?);
            }
            "file" => {
                let mut fields = rest.splitn(5, ' ');
                let file = fields.next()?.parse::<FileId>().ok()?;
                let kind = match fields.next()? {
                    "lines" => Kind::Lines,
                    "bytes" => Kind::Whole,
                    "link" => Kind::Link,
                    _ => return None,
                };
                let mode = match fields.next()? {
                    "plain" => Mode::Plain,
                    "executable" => Mode::Executable,
                    _ => return None,
                };
                let stated = match fields.next()? {
                    "nothing" => KeptStatement::Nothing,
                    "several" => KeptStatement::Several,
                    at => {
                        // The line under this one is the statement, and a
                        // file set without it is not one.
                        let at = at.parse().ok()?;
                        let path = fields.next()?.to_owned();
                        let (key, rest) = line()?.split_once(' ')?;
                        let (names, result) = match rest.split_once(' ') {
                            Some((names, result)) => (names, Some(result.parse().ok()?)),
                            None => (rest, None),
                        };
                        let text = match key {
                            "text" if result.is_none() => true,
                            "edit" => false,
                            _ => return None,
                        };
                        files.push(KeptFile {
                            file,
                            path,
                            kind,
                            mode,
                            payload: None,
                            size: None,
                            target: None,
                            stated: KeptStatement::One(KeptStater {
                                at,
                                names: names.parse().ok()?,
                                text,
                                result,
                            }),
                        });
                        continue;
                    }
                };
                files.push(KeptFile {
                    file,
                    path: fields.next()?.to_owned(),
                    kind,
                    mode,
                    payload: None,
                    size: None,
                    target: None,
                    stated,
                });
            }
            "payload" => {
                let file = files.last_mut().filter(|file| file.payload.is_none())?;
                let (payload, size) = match rest.split_once(' ') {
                    Some((payload, size)) => (payload, Some(size.parse().ok()?)),
                    None => (rest, None),
                };
                file.payload = Some(payload.parse().ok()?);
                file.size = size;
            }
            "target" => {
                let file = files.last_mut().filter(|file| file.target.is_none())?;
                file.target = Some(match rest.strip_prefix("file:") {
                    Some(named) => LinkTarget::Reference(named.parse().ok()?),
                    None => LinkTarget::Verbatim(rest.to_owned()),
                });
            }
            "end" => {
                let counted = rest.parse::<usize>().ok()? == files.len();
                return (counted && lines.next().is_none()).then_some(KeptTree { files, placed });
            }
            _ => return None,
        }
    }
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

    fn kept_tree() -> KeptTree {
        let file = |name: &[u8]| -> FileId {
            let hex = digest(name).to_string();
            let letters: String = hex
                .bytes()
                .take(24)
                .map(|b| char::from(b'z' - (b % 16)))
                .collect();
            letters.parse().expect("a file identifier")
        };
        let mut files = vec![
            KeptFile {
                file: file(b"one"),
                path: "notes with a space.md".to_owned(),
                kind: Kind::Lines,
                mode: Mode::Plain,
                payload: None,
                size: None,
                target: None,
                stated: KeptStatement::One(KeptStater {
                    at: digest(b"a revision"),
                    names: digest(b"a document"),
                    text: false,
                    result: Some(digest(b"a result")),
                }),
            },
            KeptFile {
                file: file(b"six"),
                path: "unedited.md".to_owned(),
                kind: Kind::Lines,
                mode: Mode::Plain,
                payload: None,
                size: None,
                target: None,
                stated: KeptStatement::One(KeptStater {
                    at: digest(b"a revision"),
                    names: digest(b"a payload"),
                    text: true,
                    result: None,
                }),
            },
            KeptFile {
                file: file(b"seven"),
                path: "by hand.md".to_owned(),
                kind: Kind::Lines,
                mode: Mode::Plain,
                payload: None,
                size: None,
                target: None,
                stated: KeptStatement::One(KeptStater {
                    at: digest(b"another revision"),
                    names: digest(b"a document stating no result"),
                    text: false,
                    result: None,
                }),
            },
            KeptFile {
                file: file(b"two"),
                path: "bin/tool".to_owned(),
                kind: Kind::Whole,
                mode: Mode::Executable,
                payload: Some(digest(b"bytes")),
                size: Some(5),
                target: None,
                stated: KeptStatement::Nothing,
            },
            KeptFile {
                file: file(b"three"),
                path: "old/picture.png".to_owned(),
                kind: Kind::Whole,
                mode: Mode::Plain,
                payload: Some(digest(b"more bytes")),
                size: None,
                target: None,
                stated: KeptStatement::Several,
            },
            KeptFile {
                file: file(b"four"),
                path: "latest".to_owned(),
                kind: Kind::Link,
                mode: Mode::Plain,
                payload: None,
                size: None,
                target: Some(LinkTarget::Verbatim("../some where".to_owned())),
                stated: KeptStatement::Nothing,
            },
        ];
        files.push(KeptFile {
            file: file(b"five"),
            path: "pointer".to_owned(),
            kind: Kind::Link,
            mode: Mode::Plain,
            payload: None,
            size: None,
            target: Some(LinkTarget::Reference(files[0].file)),
            stated: KeptStatement::Nothing,
        });
        KeptTree {
            files,
            placed: Some(0x00c0_ffee_0000_0001),
        }
    }

    fn graph() -> (Vec<KeptDirectory>, Vec<KeptEntry>) {
        let directories = vec![
            KeptDirectory {
                path: PathBuf::from("revisions"),
                stamp: stamp(4096, 1_000),
            },
            KeptDirectory {
                path: PathBuf::from("revisions/2026 12"),
                stamp: stamp(0, -5),
            },
        ];
        let change = |name: &[u8]| -> ChangeId {
            let letters: String = digest(name)
                .to_string()
                .bytes()
                .take(24)
                .map(|b| char::from(b'z' - (b % 16)))
                .collect();
            letters.parse().expect("a change identifier")
        };
        let root = Revision::new(digest(b"root"), change(b"one"), "A root.\n");
        let mut merge = Revision::new(
            digest(b"merge"),
            change(b"two"),
            // A message that looks like the lines around it is still the
            // message: it is counted, not read for where it ends.
            format!("parent {}\nend 2\nrevision\n\n", digest(b"root")),
        );
        merge.parents.insert(digest(b"root"));
        merge.parents.insert(digest(b"other"));
        merge.supersedes.insert(digest(b"before"));
        let silent = Revision::new(digest(b"silent"), change(b"two"), "");
        let entries = [root, merge, silent]
            .into_iter()
            .enumerate()
            .map(|(index, revision)| KeptEntry {
                path: PathBuf::from(format!("revisions/2026 12/{index} a name.rev.txt")),
                stamp: stamp(100 + index as u64, 2_000 + index as i128),
                revision,
            })
            .collect();
        (directories, entries)
    }

    fn rendered(directories: &[KeptDirectory], entries: &[KeptEntry]) -> Vec<u8> {
        let revisions: Vec<KeptRevision<'_>> = entries
            .iter()
            .map(|entry| KeptRevision {
                path: &entry.path,
                stamp: entry.stamp,
                revision: &entry.revision,
            })
            .collect();
        render_graph(directories, &revisions).expect("a graph that renders")
    }

    /// Decision 0101's record: every directory and every revision comes back
    /// as it was kept, whatever a message holds.
    #[test]
    fn a_graph_comes_back_as_itself() {
        let (directories, entries) = graph();
        let bytes = rendered(&directories, &entries);
        assert_eq!(parse_graph(&bytes), Some((directories.clone(), entries)));

        let bytes = rendered(&directories, &[]);
        assert_eq!(parse_graph(&bytes), Some((directories, Vec::new())));
    }

    /// A graph is believed, so a file that is not all of one is none of one.
    #[test]
    fn a_graph_cut_short_is_no_graph() {
        let (directories, entries) = graph();
        let bytes = rendered(&directories, &entries);
        for cut in 0..bytes.len() {
            assert_eq!(parse_graph(&bytes[..cut]), None, "cut at {cut}");
        }
        let mut longer = bytes.clone();
        longer.extend_from_slice(b"end 3\n");
        assert_eq!(parse_graph(&longer), None);
    }

    /// The directory keeps a graph, and lets it go when the store says to.
    #[test]
    fn the_directory_keeps_a_graph_until_it_is_let_go() {
        let path = std::env::temp_dir().join(format!(
            "historica-cli-directory-graph-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&path);
        let directory = Directory::new(&path);
        assert!(directory.graph().is_none());

        let (directories, entries) = graph();
        let revisions: Vec<KeptRevision<'_>> = entries
            .iter()
            .map(|entry| KeptRevision {
                path: &entry.path,
                stamp: entry.stamp,
                revision: &entry.revision,
            })
            .collect();
        directory.keep_graph(&directories, &revisions);
        let kept = directory.graph().expect("the graph");
        assert_eq!((kept.directories, kept.revisions), (directories, entries));
        assert!(kept.written.is_some());

        directory.keep_graph(&[], &[]);
        assert!(directory.graph().is_none());
        let _ = std::fs::remove_dir_all(&path);
    }

    /// Decision 0100's record: every field of every file comes back, for the
    /// revision it was kept under and no other.
    #[test]
    fn a_file_set_comes_back_as_itself() {
        let head = digest(b"a head");
        let tree = kept_tree();
        let text = render_tree(&head, &tree).expect("a file set that renders");
        assert_eq!(parse_tree(&text, &head), Some(tree));
        assert_eq!(parse_tree(&text, &digest(b"another head")), None);

        let empty = KeptTree::default();
        let text = render_tree(&head, &empty).expect("an empty file set");
        assert_eq!(parse_tree(&text, &head), Some(empty));

        let mut unsayable = kept_tree();
        unsayable.files[0].path = "two\nlines".to_owned();
        assert_eq!(render_tree(&head, &unsayable), None);
    }

    /// Nothing can be hashed against a file set, so a file that is not
    /// exactly what was written is no file set: cut short anywhere, it is not
    /// read as a smaller folder.
    #[test]
    fn a_file_set_cut_short_or_added_to_is_no_file_set() {
        let head = digest(b"a head");
        let text = render_tree(&head, &kept_tree()).expect("a file set that renders");
        for cut in 0..text.len() {
            if text.is_char_boundary(cut) {
                assert_eq!(parse_tree(&text[..cut], &head), None, "cut at {cut}");
            }
        }
        let lines: Vec<&str> = text.split_inclusive('\n').collect();
        for gone in 0..lines.len() {
            let mut without = lines.clone();
            without.remove(gone);
            let without = without.concat();
            // The lines a file set can lose and still be one are a file's
            // own `payload` or `target`, which the store, knowing what a
            // file of each kind must have, refuses; and `placed`, without
            // which the store asks again.
            let optional = ["payload ", "target ", "placed "]
                .iter()
                .any(|key| lines[gone].starts_with(key));
            if !optional {
                assert_eq!(parse_tree(&without, &head), None, "without line {gone}");
            }
        }
        assert_eq!(parse_tree(&format!("{text}file\n"), &head), None);
        assert_eq!(parse_tree(&format!("{text}\n"), &head), None);
        assert_eq!(parse_tree(&text.replace("plain", "holy"), &head), None);
        assert_eq!(
            parse_tree(&text.replace("historica-tree-1", "historica-tree-2"), &head),
            None
        );
    }

    /// The directory holds a few file sets and not one for every revision
    /// anybody ever stood on.
    #[test]
    fn only_a_few_file_sets_are_kept() {
        let path = std::env::temp_dir().join(format!(
            "historica-cli-directory-trees-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&path);
        let directory = Directory::new(&path);
        let tree = kept_tree();
        let heads: Vec<RevisionId> = (0..TREES_KEPT + 3)
            .map(|n| digest(format!("head {n}").as_bytes()))
            .collect();
        for head in &heads {
            assert!(directory.tree(head).is_none());
            directory.keep_tree(head, &tree);
            assert_eq!(
                directory.tree(head),
                Some(tree.clone()),
                "the latest is kept"
            );
        }
        let held = std::fs::read_dir(path.join(TREES_DIR)).unwrap().count();
        assert_eq!(held, TREES_KEPT);

        // They go when the states go: each names what its files hash to.
        directory.forget_states();
        assert!(heads.iter().all(|head| directory.tree(head).is_none()));
        let _ = std::fs::remove_dir_all(&path);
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
