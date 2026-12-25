//! The revision document, and the bookmark that pins one, as every form from
//! v1.0.0-rc.1 to 1.0 spells them.
//!
//! A step whose forms spell them this way restates revisions with
//! [`restate`], which carries a rename through every revision citing the one
//! renamed. Nothing here changes once a step depends on it: a form that spells
//! a revision another way brings a module of its own, so that the steps
//! written before it go on writing what they wrote (decision 0109).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use crate::Error;
use crate::digest::digest;
use crate::stage::Stage;

/// The directory revision documents are filed in.
pub(crate) const REVISIONS: &str = "revisions";
/// The directory bookmarks are filed in.
pub(crate) const NAMES: &str = "names";
/// What a revision document's name ends with.
pub(crate) const SUFFIX: &str = ".rev.txt";

/// Whether `path` is filed as a revision document.
pub(crate) fn is_revision(path: &Path) -> bool {
    path.starts_with(REVISIONS) && named(path, SUFFIX)
}

/// Whether `path`'s last component ends with `suffix`.
pub(crate) fn named(path: &Path, suffix: &str) -> bool {
    path.file_name()
        .is_some_and(|name| name.to_string_lossy().ends_with(suffix))
}

/// The header lines of a document: everything before the blank line that
/// begins its message, which is anybody's words and is never read here.
pub(crate) fn headers(text: &str) -> impl Iterator<Item = &str> {
    text.lines().take_while(|line| !line.is_empty())
}

/// The revisions a document cites.
fn cited(text: &str) -> impl Iterator<Item = &str> {
    headers(text).filter_map(|line| {
        line.strip_prefix("parent ")
            .or_else(|| line.strip_prefix("supersedes "))
    })
}

/// Every revision document the stage holds that is UTF-8, by its digest, with
/// the paths it is filed at. A document filed twice is one revision.
///
/// One that is not UTF-8 is not one this can restate; it is copied as it is
/// and `check` says what it thinks of it.
pub(crate) fn revisions(stage: &Stage<'_>) -> Result<BTreeMap<String, Revision>, Error> {
    let mut found: BTreeMap<String, Revision> = BTreeMap::new();
    for path in stage.paths().filter(|path| is_revision(path)) {
        if let Ok(text) = String::from_utf8(stage.bytes(path)?.into_owned()) {
            found
                .entry(digest(text.as_bytes()))
                .or_insert_with(|| Revision {
                    paths: Vec::new(),
                    text,
                })
                .paths
                .push(path.to_owned());
        }
    }
    Ok(found)
}

/// One revision document.
pub(crate) struct Revision {
    /// Where it is filed, below the store; first in order first.
    pub(crate) paths: Vec<PathBuf>,
    pub(crate) text: String,
}

/// What a step does to one header line of a revision document: a line to put
/// in its place, or `None` to keep it.
pub(crate) type LineRestater<'a> =
    dyn FnMut(&Stage<'_>, &Path, &str) -> Result<Option<String>, Error> + 'a;

/// Restate every revision document, parents first, so that each is restated
/// against what its parents became.
///
/// `line` sees every header line that does not cite a revision, with the
/// stage and the document's path, and says what replaces it. A `parent` or
/// `supersedes` line naming a revision restated here names what it became,
/// and each run of them is sorted again, since repeated headers are in the
/// order of their values. The message is never read or changed.
///
/// Each bookmark pinning a renamed revision is repointed, and the stage is
/// told what was renamed. The answer is this step's renames, by the digest a
/// revision had before it and the one it has after.
pub(crate) fn restate(
    stage: &mut Stage<'_>,
    line: &mut LineRestater<'_>,
) -> Result<BTreeMap<String, String>, Error> {
    let olds = revisions(stage)?;
    let mut renamed: BTreeMap<String, String> = BTreeMap::new();
    let mut news: BTreeMap<String, String> = BTreeMap::new();
    // Depth-first with a stack of its own, because a history is as deep as it
    // is long.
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
                stage.cited_elsewhere.insert(cited.to_owned());
            }
            let text = restate_one(stage, &old.paths[0], &old.text, &renamed, line)?;
            let now = digest(text.as_bytes());
            if now != id {
                renamed.insert(id.clone(), now);
            }
            news.insert(id, text);
            stack.pop();
        }
    }

    for (id, old) in olds {
        if renamed.contains_key(&id) {
            for path in old.paths {
                stage.write(path, news[&id].clone().into_bytes());
            }
        }
    }
    let names: Vec<PathBuf> = stage.paths_in(NAMES).map(Path::to_owned).collect();
    for path in names {
        if let Some(bytes) = repointed(&stage.bytes(&path)?, &renamed) {
            stage.write(path.clone(), bytes);
            stage.names.insert(path);
        }
    }
    stage.renamed_by_step(&renamed);
    Ok(renamed)
}

/// One revision document restated.
fn restate_one(
    stage: &Stage<'_>,
    path: &Path,
    text: &str,
    renamed: &BTreeMap<String, String>,
    line: &mut LineRestater<'_>,
) -> Result<String, Error> {
    let (head, message) = match text.find("\n\n") {
        Some(at) => text.split_at(at + 1),
        None => (text, ""),
    };
    let mut lines: Vec<String> = Vec::new();
    for old in head.lines() {
        let citation = ["parent ", "supersedes "].into_iter().find_map(|keyword| {
            let cited = old.strip_prefix(keyword)?;
            Some(format!("{keyword}{}", renamed.get(cited)?))
        });
        lines.push(match citation {
            Some(new) => new,
            None if old.starts_with("parent ") || old.starts_with("supersedes ") => old.to_owned(),
            None => line(stage, path, old)?.unwrap_or_else(|| old.to_owned()),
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

/// A bookmark's file with its pin moved to what the pinned revision became, or
/// `None` where it pins nothing that was restated.
fn repointed(bytes: &[u8], renamed: &BTreeMap<String, String>) -> Option<Vec<u8>> {
    let text = std::str::from_utf8(bytes).ok()?;
    let (first, rest) = text.split_once('\n').unwrap_or((text, ""));
    let now = renamed.get(first.strip_prefix("revision ")?)?;
    let end = if text.contains('\n') { "\n" } else { "" };
    Some(format!("revision {now}{end}{rest}").into_bytes())
}
