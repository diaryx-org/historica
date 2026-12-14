//! Content held elsewhere, fetched when a command needs it.
//!
//! Decision 0089. A copy that took the history without the content holds
//! every revision and not every file's text. A command that reads a file asks
//! the store which content it lacks, fetches that from the copy this store
//! last fetched from, and goes on; where it cannot reach the copy it refuses,
//! naming the files and the `fetch` that brings them, and never answers from
//! part of a file.
//!
//! The copy is remembered in the host's cache beside the store's other
//! caches (decision 0078), so deleting the cache costs the next such command
//! a refusal and nothing else. A command never fetches from a copy the
//! person did not fetch from first.

use historica::core::RevisionId;
use historica::store::TextElsewhere;
use historica::working::Working;

use super::Failure;
use super::cache::{self, Store};

/// The file in a store's cache directory that names the copy it last fetched
/// from.
pub(crate) const SOURCE: &str = "source.txt";

/// The copy this store last fetched from, where the cache still says.
pub fn remembered_source(store: &Store) -> Option<String> {
    let text = std::fs::read_to_string(cache::directory(store)?.path().join(SOURCE)).ok()?;
    let url = text.trim();
    (!url.is_empty()).then(|| url.to_owned())
}

/// Hold whole every file of lines at `revisions`, narrowed to `paths`,
/// fetching what this store lacks, or refuse. True if the store reopened.
pub fn held_whole(
    store: &mut Store,
    revisions: &[RevisionId],
    paths: Option<&[String]>,
) -> Result<bool, Failure> {
    let elsewhere = store
        .text_elsewhere(revisions, paths)
        .map_err(Failure::error)?;
    take(store, &elsewhere)?;
    Ok(!elsewhere.is_empty())
}

/// Walk the folder while the store checks which text it lacks. The
/// fetch still waits for both reads so only files actually present qualify.
pub fn read_folder(
    store: &mut Store,
    repository: &std::path::Path,
    parents: &[RevisionId],
    paths: Option<&[String]>,
) -> Result<Working, Failure> {
    let (working, elsewhere) = std::thread::scope(|scope| {
        let walk = cache::folder_reader(repository, store);
        let reader = std::thread::Builder::new().spawn_scoped(scope, walk);
        let elsewhere = store.text_elsewhere(parents, paths);
        let working = match reader {
            Ok(reader) => reader
                .join()
                .unwrap_or_else(|e| std::panic::resume_unwind(e)),
            Err(_) => walk(),
        };
        (working, elsewhere)
    });
    let working = working.map_err(Failure::error)?;
    let mut elsewhere = elsewhere.map_err(Failure::error)?;
    elsewhere.files.retain(|path, _| working.holds(path));
    take(store, &elsewhere)?;
    Ok(working)
}

/// Fetch what `elsewhere` lacks from the remembered copy, then open the store
/// again so nothing read before the fetch is believed after it.
fn take(store: &mut Store, elsewhere: &TextElsewhere) -> Result<(), Failure> {
    if elsewhere.is_empty() {
        return Ok(());
    }
    let paths: Vec<&str> = elsewhere.paths().collect();
    let Some(url) = remembered_source(store) else {
        return Err(Failure::error(format!(
            "{} held elsewhere: this copy took the history without that \
             content, and does not remember the copy it came from; \
             `historica fetch <url> {}` brings it:{}",
            files(&paths),
            paths.join(" "),
            listed(&paths)
        )));
    };
    let digests: Vec<RevisionId> = elsewhere.digests().into_iter().collect();
    fetched(store, &url, &digests).map_err(|because| {
        let because = because.trim_end_matches('.');
        Failure::error(format!(
            "{} held elsewhere, and the copy at {url} could not be asked for \
             it: {because}. no part of a file is read without all of it, so \
             nothing was done; `historica fetch {url} {}` brings it once the \
             copy can be reached:{}",
            files(&paths),
            paths.join(" "),
            listed(&paths)
        ))
    })?;
    let root = store.root().to_path_buf();
    *store = cache::open(&root)?;
    Ok(())
}

#[cfg(feature = "http")]
fn fetched(store: &mut Store, url: &str, digests: &[RevisionId]) -> Result<(), String> {
    crate::transport::content(store, url, digests)
}

/// A build without a transport fetches nothing, so it says so.
#[cfg(not(feature = "http"))]
fn fetched(_: &mut Store, _: &str, _: &[RevisionId]) -> Result<(), String> {
    Err("this historica was built without `fetch`".to_owned())
}

fn files(paths: &[&str]) -> String {
    match paths {
        [one] => format!("the content of `{one}` is"),
        several => format!("the content of {} files is", several.len()),
    }
}

fn listed(paths: &[&str]) -> String {
    paths.iter().map(|path| format!("\n  {path}")).collect()
}
