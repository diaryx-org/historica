//! Where this machine keeps what a store has already read.
//!
//! The library keeps nothing between commands; a host keeps what it wants
//! through [`historica::cache::Cache`] (decision 0078). The command line is a
//! host, and [`Directory`] is what it keeps: readable files in one directory
//! per store, below a base it finds in this order:
//!
//! 1. `--cache-dir <dir>`, before the command
//! 2. `HISTORICA_CACHE_DIR`
//! 3. `XDG_CACHE_HOME/historica` — honored on every platform, because a user
//!    who has set it has said where caches go
//! 4. `~/Library/Caches/historica` on macOS, `~/.cache/historica` elsewhere
//! 5. nowhere, if none of those can be determined — the store caches nothing
//!
//! Below the base, a store's directory is named by the digest of the path it
//! was found at. A store that moves starts again with nothing kept, which costs
//! one slow command; two stores never share a directory, which is the one
//! thing `Store::open_caching_on` asks of its caller.

use std::env;
use std::path::{Path, PathBuf};
use std::sync::Mutex;

use historica::format::digest;
use historica::fs::Disk;
use historica::store::StoreError;
use historica::working::{Working, WorkingError};

mod directory;

pub use directory::Directory;

/// A store as the command line opens it: keeping its caches in a
/// [`Directory`] where this run found a base, and keeping nothing where it
/// found none. One type for both, so every command is written once.
pub type Store = historica::store::Store<Disk, Directory>;

/// The base the command line decided on, for this run.
///
/// A lock rather than a `OnceLock` because [`super::run`] may be called more
/// than once in one process, and each call decides afresh.
static BASE: Mutex<(Option<PathBuf>, bool)> = Mutex::new((None, false));

/// Decide the base for this run, from the flag if it was given.
pub(super) fn init(flag: Option<PathBuf>, disabled: bool) {
    let base = flag
        .or_else(|| given("HISTORICA_CACHE_DIR"))
        .or_else(|| {
            given("XDG_CACHE_HOME")
                .filter(|path| path.is_absolute())
                .map(|path| path.join("historica"))
        })
        .or_else(platform)
        .map(|path| match path.is_absolute() {
            true => path,
            false => env::current_dir().map_or(path.clone(), |here| here.join(&path)),
        });
    *BASE.lock().unwrap_or_else(|poisoned| poisoned.into_inner()) = (base, disabled);
}

/// An environment variable that holds a path, where it holds anything.
fn given(name: &str) -> Option<PathBuf> {
    env::var_os(name)
        .filter(|value| !value.is_empty())
        .map(PathBuf::from)
}

#[cfg(target_os = "macos")]
fn platform() -> Option<PathBuf> {
    given("HOME").map(|home| home.join("Library/Caches/historica"))
}

#[cfg(not(target_os = "macos"))]
fn platform() -> Option<PathBuf> {
    given("HOME").map(|home| home.join(".cache/historica"))
}

/// The directory one store's caches go in, or `None` where there is no base.
/// Where caches are kept, as this process settled it.
///
/// Decision 0099: what `historica` hands the program it starts as
/// `--cache-dir`, so that the two agree whichever of the flag, the
/// environment and the platform decided it. That program starts nothing, and
/// in it nothing asks.
#[allow(dead_code)]
pub(crate) fn base() -> Option<PathBuf> {
    let (base, disabled) = settings();
    if disabled { None } else { base }
}

fn settings() -> (Option<PathBuf>, bool) {
    BASE.lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
        .clone()
}

fn for_store(root: &Path, base: PathBuf) -> PathBuf {
    // Canonical, so that `offer .` and a command run from a subdirectory name
    // the same store by the same path, and so the same directory.
    let root = root.canonicalize().unwrap_or_else(|_| root.to_path_buf());
    let named = digest(root.as_os_str().as_encoded_bytes()).to_string();
    base.join(&named[..16])
}

/// Open the store at `root`, caching where this run decided.
///
/// Never inside the store: a cache there is one a sync carries to devices it
/// was never true for, which is what decision 0078 moved it out of. A base
/// that would put it there keeps nothing.
pub(crate) fn open(root: &Path) -> Result<Store, StoreError> {
    let (base, disabled) = settings();
    let directory = base
        .map(|base| for_store(root, base))
        .filter(|cache| !cache.starts_with(root))
        .map(Directory::new);
    match directory {
        Some(cache) if disabled => Ok(Store::open_caching(root, None)?.with_state_cleanup(cache)),
        directory => Store::open_caching(root, directory),
    }
}

/// The directory `store` keeps its caches in, where it keeps any.
pub(crate) fn directory(store: &Store) -> Option<&Directory> {
    store.cache()
}

/// Walk the folder beside `store`, believing what the store's cache kept of
/// it. Never a cache inside the folder, which would be walked.
pub(crate) fn working(repository: &Path, store: &Store) -> Result<Working, WorkingError> {
    folder_reader(repository, store)()
}

/// Borrow just the rules and cache so the walk can overlap store reads.
pub(crate) fn folder_reader<'a>(
    repository: &'a Path,
    store: &'a Store,
) -> impl Fn() -> Result<Working, WorkingError> + Send + Copy + 'a {
    let cache = directory(store).filter(|cache| !cache.path().starts_with(repository));
    let skipped = store.skipped();
    move || match cache {
        Some(cache) => Working::read_caching(repository, skipped, cache),
        None => Working::read(repository, skipped),
    }
}
