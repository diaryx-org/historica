//! Restates a store an earlier Historica wrote in the form 1.0 reads.
//!
//! Historica 1.0 reads one format and refuses the rest (decision 0108), so a
//! store written before it is brought forward here, once, and outside the
//! library: nothing in `historica` knows an old form existed.
//!
//! A revision is named by the digest of its own bytes, so restating one renames
//! it, and every revision that cites it by `parent` or `supersedes` is restated
//! in turn. [`migrate`] therefore never works in place. It writes a second
//! store beside the first and leaves the first alone, and [`Outcome`] says
//! which revision became which.
//!
//! What it restates is listed in [`restate`], and is not every form a release
//! candidate ever wrote: a store holding one that is not listed fails the
//! `check` that ends the run, and nothing is claimed about the copy.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use historica::format::digest;
use historica::store::{FORMAT_FILE, FORMAT_NOTE, Store};

/// The line every document begins with.
const PREAMBLE: &str = "historica";

/// What a run did.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Outcome {
    /// How many revision documents the store holds.
    pub revisions: usize,
    /// Each revision that was restated, by the digest it had, and the digest it
    /// has in the new store.
    pub renamed: BTreeMap<String, String>,
    /// How many `bytes` lines were given the size they did not state.
    pub sized: usize,
    /// Bookmarks that pinned a restated revision and now pin what it became.
    pub names: Vec<PathBuf>,
    /// Files under `claims/` that name a restated revision, and so vouch for
    /// bytes the new store does not hold. They were not copied.
    pub claims_left: Vec<PathBuf>,
    /// Revisions cited by `parent` or `supersedes` that the store does not
    /// hold. They are cited as before; if another copy holds one and restates
    /// it, the citation here no longer names it.
    pub cited_elsewhere: BTreeSet<String>,
}

impl fmt::Display for Outcome {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(
            f,
            "{} revisions, {} restated ({} `bytes` lines given a size)",
            self.revisions,
            self.renamed.len(),
            self.sized
        )?;
        for (was, is) in &self.renamed {
            writeln!(f, "  {was} -> {is}")?;
        }
        for name in &self.names {
            writeln!(f, "bookmark repointed: {}", name.display())?;
        }
        for claim in &self.claims_left {
            writeln!(
                f,
                "claim left behind, it names a restated revision: {}",
                claim.display()
            )?;
        }
        for cited in &self.cited_elsewhere {
            writeln!(f, "cited but not held, so cited as before: {cited}")?;
        }
        Ok(())
    }
}

/// Why a store was not migrated.
#[derive(Debug)]
pub enum Error {
    /// Reading or writing a file failed.
    Io(PathBuf, io::Error),
    /// The folder to read has no `historica.txt` beginning with the preamble.
    NotAStore(PathBuf),
    /// The folder to write exists. Nothing is ever overwritten.
    Exists(PathBuf),
    /// A `bytes` line states no size and the store holds neither the payload
    /// nor the document that stands where a forgotten one was, so nothing here
    /// says how big it is.
    UnknownSize {
        /// The revision document holding the line.
        revision: PathBuf,
        /// The payload it names.
        payload: String,
    },
    /// The new store was written and `check` found it unsound: most likely the
    /// old one holds a form this crate does not restate. It is left where it
    /// was written, to be read.
    Unsound(PathBuf, Vec<String>),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(path, error) => write!(f, "{}: {error}", path.display()),
            Self::NotAStore(path) => write!(
                f,
                "{} is not a Historica store: it has no `historica.txt` beginning `{PREAMBLE}`",
                path.display()
            ),
            Self::Exists(path) => write!(
                f,
                "{} exists, and a migration only writes a store that does not",
                path.display()
            ),
            Self::UnknownSize { revision, payload } => write!(
                f,
                "{} names the bytes {payload} without their size, and this store does not hold \
                 them; fetch them with the Historica that wrote the store, then migrate",
                revision.display()
            ),
            Self::Unsound(path, findings) => {
                writeln!(
                    f,
                    "the store written at {} does not pass `check`, so it is not a migration:",
                    path.display()
                )?;
                for finding in findings {
                    writeln!(f, "  {finding}")?;
                }
                Ok(())
            }
        }
    }
}

impl std::error::Error for Error {}

/// One revision document as the old store holds it.
struct Old {
    /// Where it is, below the store.
    path: PathBuf,
    text: String,
}

/// Copies the store at `from` to `to`, restating what 1.0 would refuse.
///
/// `from` is read and never written. `to` must not exist. Every file is copied
/// to the path it had, since a path in a store is presentation; what differs
/// is the bytes of the restated revisions, the bookmarks that pinned them, the
/// claims left behind, and `format.txt`, which is the one this build writes.
///
/// # Errors
///
/// See [`Error`]. After [`Error::Unsound`] the new store is on disk; after any
/// other it may be partly written, and is safe to delete.
pub fn migrate(from: &Path, to: &Path) -> Result<Outcome, Error> {
    let about = from.join("historica.txt");
    match fs::read_to_string(&about) {
        Ok(text) if text.lines().next() == Some(PREAMBLE) => {}
        _ => return Err(Error::NotAStore(from.to_owned())),
    }
    if to.exists() {
        return Err(Error::Exists(to.to_owned()));
    }

    let files = walk(from)?;
    let mut olds = BTreeMap::new();
    for path in &files {
        if path.starts_with("revisions") && named(path, ".rev.txt") {
            let bytes = read(&from.join(path))?;
            // A document that is not UTF-8 is not one this can restate; it is
            // copied as it is and `check` says what it thinks of it.
            if let Ok(text) = String::from_utf8(bytes) {
                olds.insert(
                    digest(text.as_bytes()).to_string(),
                    Old {
                        path: path.clone(),
                        text,
                    },
                );
            }
        }
    }

    let mut outcome = Outcome {
        revisions: olds.len(),
        ..Outcome::default()
    };
    let mut sizes = None;
    let mut news: BTreeMap<String, String> = BTreeMap::new();
    // Parents first, so that a revision is restated against what its parents
    // became. Depth-first with a stack of its own, because a history is as
    // deep as it is long.
    for start in olds.keys() {
        let mut stack = vec![start.clone()];
        while let Some(id) = stack.last().cloned() {
            if news.contains_key(&id) {
                stack.pop();
                continue;
            }
            let old = &olds[&id];
            let waiting: Vec<String> = cited(&old.text)
                .filter(|cited| olds.contains_key(*cited) && !news.contains_key(*cited))
                .map(str::to_owned)
                .collect();
            if !waiting.is_empty() {
                stack.extend(waiting);
                continue;
            }
            for cited in cited(&old.text).filter(|cited| !olds.contains_key(*cited)) {
                outcome.cited_elsewhere.insert(cited.to_owned());
            }
            let text = restate(old, &outcome.renamed, &mut outcome.sized, &mut |payload| {
                if sizes.is_none() {
                    sizes = Some(payload_sizes(from, &files)?);
                }
                Ok(sizes.as_ref().and_then(|sizes| sizes.get(payload).copied()))
            })?;
            let now = digest(text.as_bytes()).to_string();
            if now != id {
                outcome.renamed.insert(id.clone(), now);
            }
            news.insert(id, text);
            stack.pop();
        }
    }

    let restated: BTreeMap<&Path, &str> = olds
        .iter()
        .map(|(id, old)| (old.path.as_path(), news[id].as_str()))
        .collect();
    for path in &files {
        let source = from.join(path);
        let bytes = if let Some(text) = restated.get(path.as_path()) {
            text.as_bytes().to_vec()
        } else if path == Path::new(FORMAT_FILE) {
            FORMAT_NOTE.as_bytes().to_vec()
        } else {
            read(&source)?
        };
        let bytes = if path.starts_with("names") {
            match repointed(&bytes, &outcome.renamed) {
                Some(bytes) => {
                    outcome.names.push(path.clone());
                    bytes
                }
                None => bytes,
            }
        } else {
            bytes
        };
        if path.starts_with("claims") && names_one(path, &bytes, &outcome.renamed) {
            outcome.claims_left.push(path.clone());
            continue;
        }
        let target = to.join(path);
        if let Some(parent) = target.parent() {
            fs::create_dir_all(parent).map_err(|error| Error::Io(parent.to_owned(), error))?;
        }
        fs::write(&target, bytes).map_err(|error| Error::Io(target.clone(), error))?;
    }

    let report = Store::check(to);
    if !report.is_ok() {
        return Err(Error::Unsound(
            to.to_owned(),
            report.errors().map(ToString::to_string).collect(),
        ));
    }
    Ok(outcome)
}

/// The header lines of a revision document: everything before the blank line
/// that begins its message, which is anybody's words and is never read here.
fn headers(text: &str) -> impl Iterator<Item = &str> {
    text.lines().take_while(|line| !line.is_empty())
}

/// The revisions a document cites.
fn cited(text: &str) -> impl Iterator<Item = &str> {
    headers(text).filter_map(|line| {
        line.strip_prefix("parent ")
            .or_else(|| line.strip_prefix("supersedes "))
    })
}

/// One revision document in the form 1.0 reads. Every old form this crate
/// knows is restated here, and there are two:
///
/// - a `parent` or `supersedes` line naming a revision that was itself
///   restated names what it became, and the run of such lines is sorted again,
///   since repeated headers are in the order of their values;
/// - a `bytes` line that stops at its digest, as written before decision 0083,
///   states the size `size_of` gives for the payload (decision 0102).
fn restate(
    old: &Old,
    renamed: &BTreeMap<String, String>,
    sized: &mut usize,
    size_of: &mut dyn FnMut(&str) -> Result<Option<u64>, Error>,
) -> Result<String, Error> {
    let (head, message) = match old.text.find("\n\n") {
        Some(at) => old.text.split_at(at + 1),
        None => (old.text.as_str(), ""),
    };
    let mut lines: Vec<String> = Vec::new();
    for line in head.lines() {
        let words: Vec<&str> = line.split(' ').collect();
        lines.push(match words[..] {
            ["parent" | "supersedes", cited] if renamed.contains_key(cited) => {
                format!("{} {}", words[0], renamed[cited])
            }
            ["bytes", file, payload] => {
                let Some(size) = size_of(payload)? else {
                    return Err(Error::UnknownSize {
                        revision: old.path.clone(),
                        payload: payload.to_owned(),
                    });
                };
                *sized += 1;
                format!("bytes {file} {payload} {size}")
            }
            _ => line.to_owned(),
        });
    }
    for keyword in ["parent ", "supersedes "] {
        let run: Vec<usize> = (0..lines.len())
            .filter(|&at| lines[at].starts_with(keyword))
            .collect();
        let mut values: Vec<String> = run.iter().map(|&at| lines[at].clone()).collect();
        values.sort();
        for (at, value) in run.into_iter().zip(values) {
            lines[at] = value;
        }
    }
    let mut text = lines.join("\n");
    if head.ends_with('\n') {
        text.push('\n');
    }
    text.push_str(message);
    Ok(text)
}

/// How many bytes each payload this store can speak for holds: every file in
/// `operations/` by its own digest, and every payload that was forgotten by
/// the `length` of the document standing where it was.
fn payload_sizes(from: &Path, files: &[PathBuf]) -> Result<BTreeMap<String, u64>, Error> {
    let mut sizes = BTreeMap::new();
    for path in files.iter().filter(|path| path.starts_with("operations")) {
        let bytes = read(&from.join(path))?;
        sizes.insert(digest(&bytes).to_string(), bytes.len() as u64);
        if named(path, ".ops.txt")
            && let Ok(text) = std::str::from_utf8(&bytes)
        {
            let header = |keyword: &str| headers(text).find_map(|line| line.strip_prefix(keyword));
            if let (Some(forgets), Some(length)) = (header("forgets "), header("length "))
                && let Ok(length) = length.parse()
            {
                sizes.insert(forgets.to_owned(), length);
            }
        }
    }
    Ok(sizes)
}

/// A bookmark's file with its pin moved to what the pinned revision became, or
/// `None` where it pins nothing that was restated.
fn repointed(bytes: &[u8], renamed: &BTreeMap<String, String>) -> Option<Vec<u8>> {
    let text = std::str::from_utf8(bytes).ok()?;
    let (first, rest) = text.split_once('\n').unwrap_or((text, ""));
    let now = renamed.get(first.strip_prefix("revision ")?)?;
    let end = if text.contains('\n') { "\n" } else { "" };
    Some(format!("revision {now}{end}{rest}").into_bytes())
}

/// Whether a file under `claims/` names a restated revision, in its path or in
/// what it says.
fn names_one(path: &Path, bytes: &[u8], renamed: &BTreeMap<String, String>) -> bool {
    let path = path.to_string_lossy();
    let text = String::from_utf8_lossy(bytes);
    renamed
        .keys()
        .any(|was| path.contains(was.as_str()) || text.contains(was.as_str()))
}

fn named(path: &Path, suffix: &str) -> bool {
    path.file_name()
        .is_some_and(|name| name.to_string_lossy().ends_with(suffix))
}

fn read(path: &Path) -> Result<Vec<u8>, Error> {
    fs::read(path).map_err(|error| Error::Io(path.to_owned(), error))
}

/// Every file below `root`, as a path relative to it, in a stable order.
fn walk(root: &Path) -> Result<Vec<PathBuf>, Error> {
    let mut files = Vec::new();
    let mut directories = vec![PathBuf::new()];
    while let Some(directory) = directories.pop() {
        let here = root.join(&directory);
        let entries = fs::read_dir(&here).map_err(|error| Error::Io(here.clone(), error))?;
        for entry in entries {
            let entry = entry.map_err(|error| Error::Io(here.clone(), error))?;
            let path = directory.join(entry.file_name());
            let kind = entry
                .file_type()
                .map_err(|error| Error::Io(root.join(&path), error))?;
            if kind.is_dir() {
                directories.push(path);
            } else if kind.is_file() {
                files.push(path);
            }
        }
    }
    files.sort();
    Ok(files)
}
