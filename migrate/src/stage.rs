//! A store on its way from one form to another.
//!
//! The store being read is never written. A [`Stage`] is every path the new
//! store will hold, each either still the old store's file or bytes a step
//! has written, and it reaches the disk only once every step has run. A
//! payload nothing restates is read when it is copied, and not before, so a
//! migration holds the revision documents it rewrites in memory and not the
//! photographs.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use historica::fs::{Filesystem, Kind};

use crate::Error;

/// What a path in the new store holds.
enum Content {
    /// The old store's file at the same path, unchanged.
    Source,
    /// Bytes a step wrote.
    Written(Vec<u8>),
}

/// The store being migrated, between steps.
pub(crate) struct Stage<'f> {
    files: &'f (dyn Filesystem + 'f),
    /// The store being read.
    source: PathBuf,
    contents: BTreeMap<PathBuf, Content>,
    /// Directories the store read holds that hold nothing, which the new store
    /// holds too: a store `init` wrote and nobody wrote to is all of these.
    empty: BTreeSet<PathBuf>,
    /// Each revision renamed so far, by the digest it had in the store read,
    /// and the digest it has now.
    renamed: BTreeMap<String, String>,
    /// The same, the other way round, so that a step renaming a revision an
    /// earlier step renamed extends the entry rather than adding one.
    originally: BTreeMap<String, String>,
    /// Bookmarks a step repointed.
    pub(crate) names: BTreeSet<PathBuf>,
    /// Revisions cited by a document and not held by the store.
    pub(crate) cited_elsewhere: BTreeSet<String>,
}

impl<'f> Stage<'f> {
    /// Every file below `source`, unchanged.
    pub(crate) fn read(files: &'f (dyn Filesystem + 'f), source: &Path) -> Result<Self, Error> {
        let mut contents = BTreeMap::new();
        let mut empty = BTreeSet::new();
        let mut directories = vec![PathBuf::new()];
        while let Some(directory) = directories.pop() {
            let here = source.join(&directory);
            let entries = files
                .entries(&here)
                .map_err(|error| Error::Io(here.clone(), error))?;
            if entries.is_empty() && directory != Path::new("") {
                empty.insert(directory.clone());
            }
            for entry in entries {
                let Some(name) = entry.path.file_name() else {
                    continue;
                };
                let path = directory.join(name);
                match entry.kind {
                    Kind::Directory => directories.push(path),
                    Kind::File => {
                        contents.insert(path, Content::Source);
                    }
                    // A store holds files and directories. Anything else is
                    // not copied, and `check` says whether it was missed.
                    _ => {}
                }
            }
        }
        Ok(Self {
            files,
            source: source.to_owned(),
            contents,
            empty,
            renamed: BTreeMap::new(),
            originally: BTreeMap::new(),
            names: BTreeSet::new(),
            cited_elsewhere: BTreeSet::new(),
        })
    }

    /// Every path the new store will hold, in order.
    pub(crate) fn paths(&self) -> impl Iterator<Item = &Path> {
        self.contents.keys().map(PathBuf::as_path)
    }

    /// Every path below `directory`, in order.
    pub(crate) fn paths_in<'a>(&'a self, directory: &'a str) -> impl Iterator<Item = &'a Path> {
        self.paths().filter(move |path| path.starts_with(directory))
    }

    /// Whether the new store will hold `path`.
    pub(crate) fn holds(&self, path: &Path) -> bool {
        self.contents.contains_key(path)
    }

    /// What `path` holds now.
    pub(crate) fn bytes(&self, path: &Path) -> Result<Cow<'_, [u8]>, Error> {
        match self.contents.get(path) {
            Some(Content::Written(bytes)) => Ok(Cow::Borrowed(bytes)),
            Some(Content::Source) => {
                let at = self.source.join(path);
                self.files
                    .read(&at)
                    .map(Cow::Owned)
                    .map_err(|error| Error::Io(at, error))
            }
            None => Err(Error::Io(
                self.source.join(path),
                std::io::ErrorKind::NotFound.into(),
            )),
        }
    }

    /// The first line `path` holds, if it is text.
    pub(crate) fn first_line(&self, path: &Path) -> Result<Option<String>, Error> {
        let bytes = self.bytes(path)?;
        let line = bytes.split(|&byte| byte == b'\n').next().unwrap_or(&[]);
        Ok(std::str::from_utf8(line).ok().map(str::to_owned))
    }

    /// Put `bytes` at `path`, replacing what was there.
    pub(crate) fn write(&mut self, path: PathBuf, bytes: Vec<u8>) {
        self.contents.insert(path, Content::Written(bytes));
    }

    /// Leave `directory`, and everything below it, out of the new store, and
    /// say how many files that was.
    pub(crate) fn remove_directory(&mut self, directory: &str) -> usize {
        let files: Vec<PathBuf> = self.paths_in(directory).map(Path::to_owned).collect();
        for path in &files {
            self.contents.remove(path);
        }
        self.empty.retain(|path| !path.starts_with(directory));
        files.len()
    }

    /// Leave `path` out of the new store.
    pub(crate) fn remove(&mut self, path: &Path) {
        self.contents.remove(path);
    }

    /// Note that a step renamed revisions, by the digests they had before it
    /// and the ones they have after.
    pub(crate) fn renamed_by_step(&mut self, step: &BTreeMap<String, String>) {
        for (was, is) in step {
            let first = self.originally.remove(was).unwrap_or_else(|| was.clone());
            if first == *is {
                self.renamed.remove(&first);
            } else {
                self.renamed.insert(first.clone(), is.clone());
                self.originally.insert(is.clone(), first);
            }
        }
    }

    /// Every revision renamed, by the digest it had in the store read and the
    /// one it has now.
    pub(crate) fn renamed(&self) -> &BTreeMap<String, String> {
        &self.renamed
    }

    /// Write every path to `to`, which must not exist, creating each file
    /// rather than replacing one.
    pub(crate) fn write_to(&self, to: &Path) -> Result<(), Error> {
        let mut made = BTreeSet::new();
        for directory in &self.empty {
            let target = to.join(directory);
            self.files
                .create_directory(&target)
                .map_err(|error| Error::Io(target.clone(), error))?;
        }
        for path in self.contents.keys() {
            let target = to.join(path);
            if let Some(parent) = target.parent()
                && made.insert(parent.to_owned())
            {
                self.files
                    .create_directory(parent)
                    .map_err(|error| Error::Io(parent.to_owned(), error))?;
            }
            let bytes = self.bytes(path)?;
            self.files
                .create_new(&target, &bytes)
                .map_err(|error| Error::Io(target.clone(), error))?;
        }
        // Everything on the device before the run says it succeeded, since
        // the next thing a person does may be to delete the store it came from.
        self.files
            .barrier(to)
            .map_err(|error| Error::Io(to.to_owned(), error))
    }
}
