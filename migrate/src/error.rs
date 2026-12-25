//! Why a store was not migrated.

use std::fmt;
use std::io;
use std::path::PathBuf;

use crate::Form;

/// Why a store was not migrated.
///
/// Every variant is a refusal made before anything is written, except
/// [`Error::Io`] during writing, which may leave a partial new store, and
/// [`Error::Unsound`], which leaves a whole one. Neither is ever the store
/// that was read.
#[derive(Debug)]
#[non_exhaustive]
pub enum Error {
    /// Reading or writing a file failed.
    Io(PathBuf, io::Error),
    /// The folder to read has no `historica.txt` whose first line begins
    /// `historica`.
    NotAStore(PathBuf),
    /// The folder to write exists. Nothing is ever overwritten.
    Exists(PathBuf),
    /// The store holds a form no step brings forward.
    Unsupported {
        /// The oldest form the store was found to hold.
        form: Form,
        /// A file, below the store, that is in that form.
        evidence: PathBuf,
    },
    /// The form asked for is older than the one the store is in. A migration
    /// only goes forward.
    Behind {
        /// The form the store is in.
        store: Form,
        /// The form asked for.
        target: Form,
    },
    /// A `bytes` line states no size and the store holds neither the payload
    /// nor the document that stands where a forgotten one was, so nothing here
    /// says how big it is.
    UnknownSize {
        /// The revision document holding the line, below the store.
        revision: PathBuf,
        /// The payload it names.
        payload: String,
    },
    /// The new store was written in the form the library reads and its
    /// `check` found it unsound: most likely the old store holds something no
    /// step restates. It is left where it was written, to be read.
    Unsound(PathBuf, Vec<String>),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(path, error) => write!(f, "{}: {error}", path.display()),
            Self::NotAStore(path) => write!(
                f,
                "{} is not a Historica store: it has no `historica.txt` beginning `historica`",
                path.display()
            ),
            Self::Exists(path) => write!(
                f,
                "{} exists, and a migration only writes a store that does not",
                path.display()
            ),
            Self::Unsupported { form, evidence } => write!(
                f,
                "{evidence} is in {form}, and nothing here brings that form forward; \
                 read the store with that release",
                evidence = evidence.display()
            ),
            Self::Behind { store, target } => write!(
                f,
                "the store is in {store}, which is newer than {target}; a migration only goes \
                 forward"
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

impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Io(_, error) => Some(error),
            _ => None,
        }
    }
}
