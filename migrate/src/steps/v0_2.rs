//! v0.2.0's form, with numbered preambles, which no step brings forward.
//!
//! v0.2.0 began `historica.txt` and every document with `historica-vN`, the
//! lowest version that could express it (decision 0004), and decision 0047
//! retired the numbers for rc.1. A step to rc.1 would re-preamble every
//! document, which renames every operation document and carries through each
//! `edit`, `keep` and `forgets` line as well as each `parent`; would move
//! `skipped.txt`'s rules into `skipped/` (decision 0045); and would have to
//! restate the `add` with `edit` creation of `historica-v0` as a payload
//! (decision 0017). That is more than a step can be trusted with on the one
//! fixture there is, so a store in this form is refused by name.

use std::path::{Path, PathBuf};

use super::Unsupported;
use super::revision::{REVISIONS, named};
use crate::stage::Stage;
use crate::{Error, Form};

pub(super) const UNSUPPORTED: Unsupported = Unsupported {
    form: Form::V0_2,
    holds,
};

/// `historica.txt` when it begins with a numbered preamble, or the first
/// document that does.
fn holds(stage: &Stage<'_>) -> Result<Option<PathBuf>, Error> {
    let header = Path::new("historica.txt");
    let documents = stage.paths().filter(|path| {
        (path.starts_with(REVISIONS) && named(path, ".rev.txt"))
            || (path.starts_with("operations") && named(path, ".ops.txt"))
    });
    for path in std::iter::once(header).chain(documents) {
        if stage.holds(path) && stage.first_line(path)?.as_deref().is_some_and(numbered) {
            return Ok(Some(path.to_owned()));
        }
    }
    Ok(None)
}

/// Whether `line` is a numbered preamble: `historica-v` and a version.
fn numbered(line: &str) -> bool {
    line.strip_prefix("historica-v")
        .is_some_and(|number| !number.is_empty() && number.bytes().all(|b| b.is_ascii_digit()))
}
