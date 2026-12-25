//! From what rc.1 to rc.7 wrote to the form 1.0 reads.
//!
//! Two things differ, and a store may hold either without the other:
//!
//! - **A `bytes` line that stops at its digest.** Decision 0083 gave the line
//!   its size for rc.8, and 0102 and 0108 made 1.0 refuse a line without
//!   one. It is given the size of the payload the store holds, or the
//!   `length` of the document standing where a forgotten one was, and every
//!   revision citing a restated one is restated in turn. Where the store
//!   holds neither, the step stops and names the line.
//! - **A `cache/` directory inside the store.** rc.1 to rc.4 kept what they
//!   had read there, and decision 0078 moved it outside for rc.5. Everything
//!   in it is derived, and it names revisions by the digests they had, so it
//!   is left out.
//!
//! An rc.8 store can hold the first as well: rc.8 read a line without a size,
//! and its carry and squash restated one as they found it. The step looks at
//! what a store holds, not at which release wrote it.
//!
//! `format.txt` is replaced with the note a 1.0 store carries, kept here as
//! it was when this step was written.

use std::collections::BTreeMap;
use std::path::PathBuf;

use super::Step;
use super::revision::{self, headers, is_revision, named};
use crate::digest::digest;
use crate::stage::Stage;
use crate::{Error, Form, Restated, StepOutcome};

pub(super) const STEP: Step = Step {
    from: Form::Rc1,
    to: Form::V1,
    holds,
    restate,
};

/// The note in `format.txt` of a store in the form this step writes.
pub(crate) const FORMAT_NOTE: &str = include_str!("format.txt");

/// The directory rc.1 to rc.4 kept their caches in.
const CACHE: &str = "cache";

/// `cache/`'s first file, or the first revision with a `bytes` line that
/// states no size.
fn holds(stage: &Stage<'_>) -> Result<Option<PathBuf>, Error> {
    if let Some(path) = stage.paths_in(CACHE).next() {
        return Ok(Some(path.to_owned()));
    }
    for path in stage.paths().filter(|path| is_revision(path)) {
        if let Ok(text) = std::str::from_utf8(&stage.bytes(path)?)
            && headers(text).any(|line| sizeless(line).is_some())
        {
            return Ok(Some(path.to_owned()));
        }
    }
    Ok(None)
}

fn restate(stage: &mut Stage<'_>) -> Result<StepOutcome, Error> {
    let cache = stage.remove_directory(CACHE);

    let mut sizes: Option<BTreeMap<String, u64>> = None;
    let mut sized = 0;
    let renamed = revision::restate(stage, &mut |stage, path, line| {
        let Some((file, payload)) = sizeless(line) else {
            return Ok(None);
        };
        if sizes.is_none() {
            sizes = Some(payload_sizes(stage)?);
        }
        let Some(size) = sizes.as_ref().and_then(|sizes| sizes.get(payload)) else {
            return Err(Error::UnknownSize {
                revision: path.to_owned(),
                payload: payload.to_owned(),
            });
        };
        sized += 1;
        Ok(Some(format!("bytes {file} {payload} {size}")))
    })?;

    stage.write(PathBuf::from("format.txt"), FORMAT_NOTE.as_bytes().to_vec());

    Ok(StepOutcome {
        from: STEP.from,
        to: STEP.to,
        renamed: renamed.len(),
        restated: vec![
            Restated {
                what: "`bytes` lines given their size",
                count: sized,
            },
            Restated {
                what: "files of `cache/` left out",
                count: cache,
            },
        ],
    })
}

/// The file and payload of a `bytes` line that stops at its digest.
fn sizeless(line: &str) -> Option<(&str, &str)> {
    let mut words = line.split(' ');
    match (words.next(), words.next(), words.next(), words.next()) {
        (Some("bytes"), Some(file), Some(payload), None) => Some((file, payload)),
        _ => None,
    }
}

/// How many bytes each payload this store can speak for holds: every file in
/// `operations/` by its own digest, and every payload that was forgotten by
/// the `length` of the document standing where it was.
fn payload_sizes(stage: &Stage<'_>) -> Result<BTreeMap<String, u64>, Error> {
    let mut sizes = BTreeMap::new();
    for path in stage.paths_in("operations") {
        let bytes = stage.bytes(path)?;
        sizes.insert(digest(&bytes), bytes.len() as u64);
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

#[cfg(test)]
mod tests {
    use super::FORMAT_NOTE;

    /// The note this step writes is the one the library writes, while the
    /// library reads the form this step writes. When this fails, the library's
    /// `format.txt` changed: if the form it describes changed, that is a new
    /// form and a new step, and this note stays; if only its words did, copy
    /// them here.
    #[test]
    fn the_note_written_is_the_librarys_while_it_reads_this_form() {
        assert_eq!(super::STEP.to, crate::Form::LATEST);
        assert_eq!(FORMAT_NOTE, historica::store::FORMAT_NOTE);
    }
}
