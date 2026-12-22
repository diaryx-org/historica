//! A store's files held in memory.
//!
//! A browser can fetch a file but not walk a directory, and historica's
//! [`Filesystem`] is synchronous where every fetch is not. So the page fetches
//! the files first and hands them over whole, and the store reads them from
//! here. Directories are not stored: a directory is any path some file sits
//! beneath.
//!
//! A host that keeps a store open for longer than a page is looked at, in
//! less memory than a browser has, need not hold every file as it is. It can
//! [`pack`](Memory::pack) one, which is then unpacked each time it is read,
//! and it can [`leave`](Memory::leave) one where it is: known by its digest
//! and its size, and read by nobody here. A file of bytes is one to leave,
//! since a page says that it is there and how big it is, and never what is in
//! it. Both are given the digest their bytes were found to have.
//!
//! Read-only. The view writes nothing, and a write reaching this is a bug
//! worth an error rather than a file that vanishes with the tab.

use std::collections::BTreeMap;
use std::io;
use std::path::{Component, Path, PathBuf};

use historica::core::RevisionId;
use historica::fs::{Entry, Filesystem, Kind};

/// Files by absolute path.
#[derive(Debug, Default, Clone)]
pub struct Memory {
    files: BTreeMap<PathBuf, Held>,
    /// The sizes of the files left where they are, by digest.
    left: BTreeMap<RevisionId, u64>,
    /// [`Memory::width`].
    width: usize,
}

/// One file, as it is held.
#[derive(Debug, Clone)]
enum Held {
    /// Its bytes.
    Whole(Vec<u8>),
    /// Its bytes, deflated, with how many there are and what they hash to.
    Packed {
        bytes: Box<[u8]>,
        size: usize,
        digest: RevisionId,
    },
    /// What its bytes hash to, and nothing else.
    Left(RevisionId),
}

impl Held {
    fn width(&self) -> usize {
        match self {
            Held::Whole(bytes) => bytes.len(),
            Held::Packed { bytes, .. } => bytes.len(),
            Held::Left(_) => 0,
        }
    }
}

/// How hard to deflate: the least, which costs a third of the default and
/// saves nearly as much of a file of lines.
const LEVEL: u8 = 1;

impl Memory {
    /// An empty folder.
    pub fn new() -> Self {
        Self::default()
    }

    /// Place a file at `path`, replacing whatever was there.
    pub fn insert(&mut self, path: impl Into<PathBuf>, bytes: Vec<u8>) {
        self.hold(path.into(), Held::Whole(bytes));
    }

    /// Place a file at `path`, deflated. `digest` is what `bytes` hash to,
    /// which is the caller's to have checked.
    pub fn pack(&mut self, path: impl Into<PathBuf>, bytes: &[u8], digest: RevisionId) {
        let packed = miniz_oxide::deflate::compress_to_vec(bytes, LEVEL);
        let held = match packed.len() < bytes.len() {
            true => Held::Packed {
                bytes: packed.into(),
                size: bytes.len(),
                digest,
            },
            false => Held::Whole(bytes.to_vec()),
        };
        self.hold(path.into(), held);
    }

    /// Say that a file of `size` bytes hashing to `digest` is at `path`, and
    /// leave its bytes where they are. Reading it is an error.
    pub fn leave(&mut self, path: impl Into<PathBuf>, digest: RevisionId, size: u64) {
        self.hold(path.into(), Held::Left(digest));
        self.left.insert(digest, size);
    }

    /// How many bytes the file hashing to `digest` has, where it was
    /// [left](Memory::leave).
    pub fn left(&self, digest: &RevisionId) -> Option<u64> {
        self.left.get(digest).copied()
    }

    /// How many bytes the files take as they are held: packed, and counting
    /// nothing for one that was left.
    pub fn width(&self) -> usize {
        self.width
    }

    fn hold(&mut self, path: PathBuf, held: Held) {
        self.width += held.width();
        if let Some(replaced) = self.files.insert(path, held) {
            self.width -= replaced.width();
        }
    }

    /// How many files are held.
    pub fn len(&self) -> usize {
        self.files.len()
    }

    /// Whether nothing is held.
    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }

    /// The files strictly beneath `directory`, in path order.
    fn beneath<'a>(&'a self, directory: &'a Path) -> impl Iterator<Item = &'a PathBuf> + 'a {
        self.files
            .range(directory.to_path_buf()..)
            .map(|(path, _)| path)
            .take_while(move |path| path.starts_with(directory))
            .filter(move |path| path.as_path() != directory)
    }
}

fn read_only(path: &Path) -> io::Error {
    io::Error::new(
        io::ErrorKind::Unsupported,
        format!("{} is in a read-only view", path.display()),
    )
}

impl Filesystem for Memory {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        match self.files.get(path) {
            Some(Held::Whole(bytes)) => Ok(bytes.clone()),
            Some(Held::Packed { bytes, size, .. }) => {
                miniz_oxide::inflate::decompress_to_vec_with_limit(bytes, *size).map_err(|error| {
                    io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("{}: {error}", path.display()),
                    )
                })
            }
            // Not `NotFound`: it is there, and a store told otherwise would
            // go looking for it.
            Some(Held::Left(_)) => Err(io::Error::other(format!(
                "the bytes of {} are not held here",
                path.display()
            ))),
            None => Err(io::Error::from(io::ErrorKind::NotFound)),
        }
    }

    /// What a file was packed or left with is what it hashes to, so placing
    /// every payload reads none of them.
    fn digest_batch(&self, paths: &[&Path]) -> Option<Vec<io::Result<RevisionId>>> {
        let digest = |path: &&Path| match self.files.get(*path) {
            Some(Held::Packed { digest, .. } | Held::Left(digest)) => Ok(*digest),
            Some(Held::Whole(bytes)) => Ok(historica::format::digest(bytes)),
            None => Err(io::Error::from(io::ErrorKind::NotFound)),
        };
        Some(paths.iter().map(digest).collect())
    }

    fn write(&self, path: &Path, _: &[u8]) -> io::Result<()> {
        Err(read_only(path))
    }

    fn create_new(&self, path: &Path, _: &[u8]) -> io::Result<()> {
        Err(read_only(path))
    }

    fn create_directory(&self, path: &Path) -> io::Result<()> {
        Err(read_only(path))
    }

    fn entries(&self, path: &Path) -> io::Result<Vec<Entry>> {
        if self.files.contains_key(path) {
            return Err(io::Error::new(
                io::ErrorKind::NotADirectory,
                format!("{} is a file", path.display()),
            ));
        }
        let mut entries: BTreeMap<PathBuf, Kind> = BTreeMap::new();
        for file in self.beneath(path) {
            let Ok(rest) = file.strip_prefix(path) else {
                continue;
            };
            let mut components = rest.components();
            let Some(Component::Normal(first)) = components.next() else {
                continue;
            };
            let kind = if components.next().is_some() {
                Kind::Directory
            } else {
                Kind::File
            };
            entries.insert(path.join(first), kind);
        }
        if entries.is_empty() {
            return Err(io::Error::from(io::ErrorKind::NotFound));
        }
        Ok(entries
            .into_iter()
            .map(|(path, kind)| Entry { path, kind })
            .collect())
    }

    fn look(&self, path: &Path) -> io::Result<Option<Kind>> {
        if self.files.contains_key(path) {
            return Ok(Some(Kind::File));
        }
        Ok(self.beneath(path).next().map(|_| Kind::Directory))
    }

    fn rename(&self, from: &Path, _: &Path) -> io::Result<()> {
        Err(read_only(from))
    }

    fn remove_file(&self, path: &Path) -> io::Result<()> {
        Err(read_only(path))
    }

    fn remove_directory(&self, path: &Path) -> io::Result<()> {
        Err(read_only(path))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn folder() -> Memory {
        let mut memory = Memory::new();
        memory.insert("/s/a.txt", b"a".to_vec());
        memory.insert("/s/d/b.txt", b"b".to_vec());
        memory.insert("/s/d/e/c.txt", b"c".to_vec());
        memory.insert("/sibling.txt", b"x".to_vec());
        memory
    }

    #[test]
    fn a_directory_lists_its_children_once_each() {
        let entries = folder().entries(Path::new("/s")).unwrap();
        let listed: Vec<_> = entries
            .iter()
            .map(|entry| (entry.path.to_str().unwrap(), entry.kind))
            .collect();
        assert_eq!(
            listed,
            [("/s/a.txt", Kind::File), ("/s/d", Kind::Directory)]
        );
    }

    #[test]
    fn a_packed_file_reads_as_it_was_and_a_left_one_does_not_read() {
        let lines = b"the same line\n".repeat(400);
        let digest = historica::format::digest;
        let mut memory = folder();
        memory.pack("/s/long.txt", &lines, digest(&lines));
        memory.pack("/s/short.txt", b"x", digest(b"x"));
        memory.leave("/s/photo", digest(b"photo"), 5);

        assert_eq!(memory.read(Path::new("/s/long.txt")).unwrap(), lines);
        assert_eq!(memory.read(Path::new("/s/short.txt")).unwrap(), b"x");
        let left = Path::new("/s/photo");
        assert_eq!(memory.look(left).unwrap(), Some(Kind::File));
        assert_eq!(memory.read(left).unwrap_err().kind(), io::ErrorKind::Other);
        assert_eq!(memory.left(&digest(b"photo")), Some(5));

        // Four files of a byte, `short.txt`, and what the long one packs to.
        let packed = memory.width() - 5;
        assert!(packed < lines.len() / 10, "{packed}");
        memory.insert("/s/long.txt", b"x".to_vec());
        assert_eq!(memory.width(), 6);
        memory.pack("/s/long.txt", &lines, digest(&lines));

        let paths = ["/s/long.txt", "/s/short.txt", "/s/photo", "/s/a.txt"].map(Path::new);
        let digests: Vec<_> = memory
            .digest_batch(&paths)
            .unwrap()
            .into_iter()
            .map(Result::unwrap)
            .collect();
        assert_eq!(
            digests,
            [digest(&lines), digest(b"x"), digest(b"photo"), digest(b"a")]
        );
    }

    #[test]
    fn a_prefix_of_a_name_is_not_a_directory() {
        // `/s` is a prefix of `/sibling.txt` as a string and not as a path.
        let entries = folder().entries(Path::new("/s")).unwrap();
        assert!(entries.iter().all(|entry| entry.path.starts_with("/s")));
    }

    #[test]
    fn look_tells_files_from_directories_from_nothing() {
        let memory = folder();
        assert_eq!(
            memory.look(Path::new("/s/d")).unwrap(),
            Some(Kind::Directory)
        );
        assert_eq!(
            memory.look(Path::new("/s/a.txt")).unwrap(),
            Some(Kind::File)
        );
        assert_eq!(memory.look(Path::new("/s/nope")).unwrap(), None);
        assert_eq!(
            memory.entries(Path::new("/s/nope")).unwrap_err().kind(),
            io::ErrorKind::NotFound
        );
    }
}
