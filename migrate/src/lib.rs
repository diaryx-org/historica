//! Brings a store an earlier Historica wrote forward to the form this one
//! reads, one version at a time.
//!
//! Historica 1.0 reads one format and refuses the rest (decision 0108), and
//! the library knows nothing of the forms before it. This crate is where they
//! are known. It is a series of steps, one for each boundary at which the
//! stored form changed, oldest first, and a migration runs every step from the
//! form the store is in to the one asked for, as a database applies its
//! migrations (decision 0109).
//!
//! # The forms
//!
//! What each release wrote, from the tags and the decisions. A form is named
//! for the first release that wrote it.
//!
//! | Form | Written by | What marks it | Here |
//! |------|-----------|---------------|------|
//! | [`Form::V0_2`] | v0.2.0, and development builds before rc.1 | `historica-v0` to `historica-v5` at the top of `historica.txt` and every document; rules in `skipped.txt` | refused: [`Error::Unsupported`] |
//! | [`Form::Rc1`] | v1.0.0-rc.1 to rc.7 (there is no rc.3 tag) | a `bytes` line with no size; rc.1 to rc.4 also a `cache/` inside the store | restated to [`Form::V1`] |
//! | [`Form::V1`] | v1.0.0-rc.8 and later | a `bytes` line always states its size | the form 1.0 reads |
//!
//! Releases that changed something without a new form:
//!
//! - **rc.5** kept its caches outside the store (decision 0078) and deletes a
//!   `cache/` it finds. The step from [`Form::Rc1`] leaves one out.
//! - **rc.6** let a copy go without the bytes of a file of bytes (the
//!   proposal `bytes-held-elsewhere`). Nothing is spelled differently; a
//!   payload is just absent.
//! - **rc.8** wrote a size on every new `bytes` line (decision 0083), went on
//!   reading a line without one, and a carry or a squash restated such a line
//!   as it found it. So an rc.8 store can hold the older line, and is then in
//!   [`Form::Rc1`] here.
//! - **After rc.8**, a resolution that empties its file is spelled `nothing`,
//!   and bookmarks under `names/change-sets/` are change sets (decision
//!   0091). Both are new spellings, which no older store holds, so they need
//!   no step.
//!
//! Before v0.2.0 the store had other markers and suffixes (decisions 0020
//! and 0021); no tag wrote them, and such a folder is [`Error::NotAStore`].
//!
//! # How a store's form is known
//!
//! It is read from what the store holds. From rc.1 on, `historica.txt` begins
//! with the unnumbered preamble and its header block is empty, so nothing
//! says which release wrote a store, and a store an rc.1 wrote and nobody
//! gave a file of bytes is already in the form 1.0 reads. [`survey`] asks
//! each form no step brings forward, then each step, oldest first, for a
//! file in its form, and the first that names one is the store's form.
//!
//! # What a migration does
//!
//! A revision is named by the digest of its bytes, so a restated revision
//! has a new name, and so does every revision citing it by `parent` or
//! `supersedes`. A migration therefore never works in place: it writes a
//! second store, and the one it reads is never written. [`Outcome::renamed`]
//! maps each revision's digest in the store read to its digest in the one
//! written, across every step. A bookmark pinning a renamed revision pins
//! what it became. A file under `claims/` naming one vouches for bytes the new
//! store does not hold, so it is left out and listed in
//! [`Outcome::claims_left`]. The same store in always gives the same store
//! out, so copies migrated apart agree.
//!
//! A store brought to [`Form::LATEST`] is checked by the library's `check`
//! before the run succeeds, which is what lets the steps be incomplete: a
//! store holding something no step restates is reported as
//! [`Error::Unsound`] rather than passed off as migrated.
//!
//! Nothing here prints or exits, and every file is reached through the
//! [`Filesystem`] a host hands over: [`migrate_on`] for an app, [`migrate`]
//! for a folder on disk.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::{Path, PathBuf};

use historica::fs::{Disk, Filesystem};
use historica::store::Store;

mod digest;
mod error;
mod form;
mod stage;
mod steps;

pub use error::Error;
pub use form::Form;

use stage::Stage;
use steps::revision::is_revision;
use steps::{STEPS, Step, UNSUPPORTED, Unsupported};

/// What [`survey`] found.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Survey {
    /// The oldest form the store holds anything in.
    pub form: Form,
    /// A file below the store in that form, or `None` where the store is in
    /// [`Form::LATEST`] and so holds nothing older.
    pub evidence: Option<PathBuf>,
    /// Whether a step brings the store forward from its form.
    pub supported: bool,
    /// How many revision documents the store holds.
    pub revisions: usize,
}

impl Survey {
    /// Whether the store is in an older form than the library reads.
    pub fn needs_migration(&self) -> bool {
        self.form < Form::LATEST
    }
}

impl fmt::Display for Survey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} revisions, in {}", self.revisions, self.form)?;
        if let Some(evidence) = &self.evidence {
            write!(f, " (as {} shows)", evidence.display())?;
        }
        if !self.needs_migration() {
            writeln!(f, "; nothing to migrate")
        } else if self.supported {
            writeln!(f, "; a migration brings it to {}", Form::LATEST)
        } else {
            writeln!(f, "; nothing here brings it forward")
        }
    }
}

/// What a run did.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Outcome {
    /// The form the store read was in.
    pub from: Form,
    /// The form the store written is in.
    pub to: Form,
    /// How many revision documents the store holds.
    pub revisions: usize,
    /// What each step did, in the order they ran.
    pub steps: Vec<StepOutcome>,
    /// Each revision that was restated, by the digest it had in the store
    /// read, and the digest it has in the store written.
    pub renamed: BTreeMap<String, String>,
    /// Bookmarks that pinned a restated revision and now pin what it became.
    pub names: Vec<PathBuf>,
    /// Files under `claims/` that name a restated revision, and so vouch for
    /// bytes the new store does not hold. They were not copied.
    pub claims_left: Vec<PathBuf>,
    /// Revisions cited by `parent` or `supersedes` that the store does not
    /// hold. They are cited as before; if another copy holds one and restates
    /// it, the citation here no longer names it.
    pub cited_elsewhere: BTreeSet<String>,
    /// Whether the library's `check` judged the store written. It does when
    /// [`Outcome::to`] is [`Form::LATEST`], and cannot otherwise.
    pub checked: bool,
}

/// What one step did.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StepOutcome {
    /// The form it read.
    pub from: Form,
    /// The form it wrote.
    pub to: Form,
    /// How many revisions it renamed.
    pub renamed: usize,
    /// What it restated, and how many of each.
    pub restated: Vec<Restated>,
}

/// A kind of thing a step restated, and how many.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Restated {
    /// What it was, for a person: "`bytes` lines given their size".
    pub what: &'static str,
    /// How many.
    pub count: usize,
}

impl fmt::Display for Outcome {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(
            f,
            "{} revisions, {} restated, from {} to {}",
            self.revisions,
            self.renamed.len(),
            self.from,
            self.to
        )?;
        for step in &self.steps {
            write!(
                f,
                "step {} -> {}:",
                step.from.first_written_by(),
                step.to.first_written_by()
            )?;
            for restated in &step.restated {
                write!(f, " {} {};", restated.count, restated.what)?;
            }
            writeln!(f, " {} revisions renamed", step.renamed)?;
        }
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
        if !self.checked {
            writeln!(f, "not checked: the library reads {}", Form::LATEST)?;
        }
        Ok(())
    }
}

/// The form of the store at `store`, on disk. See [`survey_on`].
///
/// # Errors
///
/// [`Error::NotAStore`], or [`Error::Io`] where a file cannot be read.
pub fn survey(store: &Path) -> Result<Survey, Error> {
    survey_on(&Disk, store)
}

/// The form of the store at `store` on `files`, read from what it holds.
/// Nothing is written.
///
/// # Errors
///
/// [`Error::NotAStore`], or [`Error::Io`] where a file cannot be read.
pub fn survey_on<F: Filesystem>(files: &F, store: &Path) -> Result<Survey, Error> {
    let stage = open(files, store)?;
    surveyed(&stage, UNSUPPORTED, STEPS)
}

/// Copies the store at `from` to `to`, on disk, in [`Form::LATEST`]. See
/// [`migrate_on`].
///
/// # Errors
///
/// See [`migrate_on`].
pub fn migrate(from: &Path, to: &Path) -> Result<Outcome, Error> {
    migrate_on(&Disk, from, to, Form::LATEST)
}

/// Copies the store at `from` to `to` on `files`, in `target`, running every
/// step from the store's form to `target` in order.
///
/// `from` is read and never written. `to` must not exist. Every file is copied
/// to the path it had, since a path in a store is presentation; what differs
/// is what the steps restate, the revisions renamed because of it, the
/// bookmarks that pinned them, and the claims left out. A store already in
/// `target` is copied as it is.
///
/// # Errors
///
/// See [`Error`]. After [`Error::Unsound`] the new store is on disk; after an
/// [`Error::Io`] it may be partly written, and is safe to delete; after any
/// other, nothing was written.
pub fn migrate_on<F: Filesystem>(
    files: &F,
    from: &Path,
    to: &Path,
    target: Form,
) -> Result<Outcome, Error> {
    run(files, from, to, target, UNSUPPORTED, STEPS)
}

/// The store at `root`, with every file it holds, refused unless its
/// `historica.txt` begins with a preamble.
fn open<'f, F: Filesystem>(files: &'f F, root: &Path) -> Result<Stage<'f>, Error> {
    let about = root.join("historica.txt");
    match files.read(&about) {
        Ok(text) if text.starts_with(b"historica") => {}
        _ => return Err(Error::NotAStore(root.to_owned())),
    }
    Stage::read(files, root)
}

fn surveyed(
    stage: &Stage<'_>,
    unsupported: &[Unsupported],
    steps: &[Step],
) -> Result<Survey, Error> {
    let revisions = stage.paths().filter(|path| is_revision(path)).count();
    for form in unsupported {
        if let Some(evidence) = (form.holds)(stage)? {
            return Ok(Survey {
                form: form.form,
                evidence: Some(evidence),
                supported: false,
                revisions,
            });
        }
    }
    for step in steps {
        if let Some(evidence) = (step.holds)(stage)? {
            return Ok(Survey {
                form: step.from,
                evidence: Some(evidence),
                supported: true,
                revisions,
            });
        }
    }
    Ok(Survey {
        form: Form::LATEST,
        evidence: None,
        supported: true,
        revisions,
    })
}

/// [`migrate_on`] with the lists of forms given, so a test can run steps of
/// its own.
fn run<F: Filesystem>(
    files: &F,
    from: &Path,
    to: &Path,
    target: Form,
    unsupported: &[Unsupported],
    steps: &[Step],
) -> Result<Outcome, Error> {
    let mut stage = open(files, from)?;
    if files
        .look(to)
        .map_err(|error| Error::Io(to.to_owned(), error))?
        .is_some()
    {
        return Err(Error::Exists(to.to_owned()));
    }
    let survey = surveyed(&stage, unsupported, steps)?;
    if !survey.supported {
        return Err(Error::Unsupported {
            form: survey.form,
            evidence: survey.evidence.unwrap_or_default(),
        });
    }
    if target < survey.form {
        return Err(Error::Behind {
            store: survey.form,
            target,
        });
    }

    let mut outcome = Outcome {
        from: survey.form,
        to: target,
        revisions: survey.revisions,
        steps: Vec::new(),
        renamed: BTreeMap::new(),
        names: Vec::new(),
        claims_left: Vec::new(),
        cited_elsewhere: BTreeSet::new(),
        checked: false,
    };
    for step in steps
        .iter()
        .filter(|step| step.from >= survey.form && step.to <= target)
    {
        outcome.steps.push((step.restate)(&mut stage)?);
    }
    outcome.renamed = stage.renamed().clone();
    outcome.names = stage.names.iter().cloned().collect();
    outcome.cited_elsewhere = std::mem::take(&mut stage.cited_elsewhere);

    let claims: Vec<PathBuf> = stage.paths_in("claims").map(Path::to_owned).collect();
    for path in claims {
        if names_one(&path, &stage.bytes(&path)?, &outcome.renamed) {
            stage.remove(&path);
            outcome.claims_left.push(path);
        }
    }

    stage.write_to(to)?;

    if target == Form::LATEST {
        let report = Store::<F>::check_on(files, to);
        if !report.is_ok() {
            return Err(Error::Unsound(
                to.to_owned(),
                report.errors().map(ToString::to_string).collect(),
            ));
        }
        outcome.checked = true;
    }
    Ok(outcome)
}

/// Whether a file under `claims/` names a revision the store read held and
/// the store written does not, in its path or in what it says.
fn names_one(path: &Path, bytes: &[u8], renamed: &BTreeMap<String, String>) -> bool {
    let path = path.to_string_lossy();
    let text = String::from_utf8_lossy(bytes);
    renamed
        .keys()
        .any(|was| path.contains(was.as_str()) || text.contains(was.as_str()))
}

#[cfg(test)]
mod tests;
