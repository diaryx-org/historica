//! A git repository, converted into a Historica store.
//!
//! The shape decision 0002 leaves: `git fast-export` writes a stream, the
//! reader parses it, the replay works out the tree at each commit, and this
//! puts that tree in a folder and asks [`historica::record`] to record it.
//! historica does its own diffing — it reads a folder, not a patch — so the
//! conversion's job is to present each commit as a folder and to state the
//! facts a folder cannot carry: who wrote it, when, what was renamed, and what
//! it stands on.
//!
//! Decision 0007 lets a conversion run onto a store it made before. The
//! commits the store already holds are left out of the export, a commit
//! standing on one names it by object ID, and the folder — a person's working
//! copy, by then — is not touched: what a second conversion writes goes into
//! `history/` and nowhere else, and `historica update` is what brings the
//! folder forward.
//!
//! Nothing of a person's is ever deleted here. A fresh target must be empty or
//! absent, and the only paths this removes are ones it wrote itself on a
//! previous commit.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::{Command as Process, Stdio};
use std::rc::Rc;

use historica::core::{ChangeState, FileId, History, RevisionId};
use historica::format::Timestamp;
use historica::record::{self, Recording, Restriction};
use historica::store::{Bookmark, Name, STORE_DIR, Store, StoreError};
use historica::working::{Rule, Scope, Skipped, Working};

use crate::carried;
use crate::identity::Identity;
use crate::ignored;
use crate::plumbing::{Pointed, Repository};
use crate::remembered::{Commits, Left, Refs};
use crate::signed;
use crate::stream::{Change, Command, Commit, DataRef, Mark, Person, Reader};
use crate::tagged::{self, Object, Tag};
use crate::tree::{Tree, Trees};

mod error;
mod folder;

pub use error::Error;

/// What a conversion did, and what it could not carry.
///
/// Decision 0001 requires the second half: each side holds facts the other has
/// no place for, and dropping them quietly is the failure that matters, because
/// the person holding the result believes it is the thing it came from.
#[derive(Clone, Default, Debug)]
pub struct Report {
    /// Commits read from the stream.
    pub commits: usize,
    /// Revisions written to the store.
    pub revisions: usize,
    /// Commits the store already held, which were recognised and not
    /// converted again.
    pub held: usize,
    /// Bookmarks named at a converted revision.
    pub bookmarks: Vec<String>,
    /// Bookmarks that existed and were moved to where git's ref now is.
    pub moved: Vec<String>,
    /// Bookmarks removed because git deleted their branch, and the store had
    /// not moved them since the last time the two sides agreed.
    pub removed: Vec<String>,
    /// Whether the store existed before this conversion, in which case the
    /// folder beside it was left exactly as it was.
    pub onto: bool,
    /// Whether the folder is behind what this conversion recorded: something
    /// arrived that the folder does not hold yet, and `historica update` is
    /// what brings it. A colocated folder that git already brought up to the
    /// branch HEAD names is not behind, however much arrived.
    pub behind: bool,
    /// One line per kind of fact that did not cross, for a person to read.
    pub uncarried: Vec<String>,
    /// Decision 0010: the facts that did not cross and are true of every run
    /// against this repository, such as its remote-tracking refs. A whole
    /// conversion says them; a run onto what it made before need not, since
    /// the first one already did.
    pub standing: Vec<String>,
    /// Decision 0011: the skip rules this conversion added to the store, read
    /// from git's ignore files, as the lines `historica skip` prints.
    pub skipped: Vec<String>,
}

impl Report {
    fn note(&mut self, line: String) {
        self.uncarried.push(line);
    }
}

/// Convert the repository at `repository` into the store under `folder`.
///
/// A folder holding no store gets a fresh one and ends as the last commit left
/// it. When repository and folder are the same path, commits are replayed in
/// scratch space and the existing working tree is never touched. A folder
/// holding a store this tool made before gets what the repository has gained
/// since, and nothing else about it is touched.
///
/// Runs `git fast-export` and reads what it writes. The flags are decision
/// 0002's and 0003's: `-M` so a rename arrives as a rename,
/// `--show-original-ids` because a change ID is derived from the object ID, and
/// the two signature modes because git otherwise refuses outright at the first
/// signed tag. Decision 0007 adds the commits already held as exclusions, and
/// `--reference-excluded-parents` so that what stands on them says so.
pub fn from_repository(repository: &Path, folder: &Path) -> Result<Report, Error> {
    let repository = Repository::at(repository).ok_or_else(|| Error::NotARepository {
        at: repository.to_path_buf(),
    })?;
    let onto = folder.join(STORE_DIR).exists();
    let colocated = repository.path() == folder;

    let mut store = if onto {
        Store::open(folder.join(STORE_DIR))?
    } else {
        if !colocated {
            folder::must_be_free(folder)?;
        }
        fs::create_dir_all(folder).map_err(|error| Error::io(folder, error))?;
        Store::init(folder.join(STORE_DIR))?
    };

    let git_dir = repository.git_dir()?;
    let known = Known {
        commits: Commits::read(&git_dir)?,
        refs: Refs::read(&git_dir)?,
        history: store.history(),
    };
    let mut current = repository.refs()?;
    // Decision 0011: colocated, the store follows the branch this folder has
    // checked out, and not every branch the repository holds.
    let stayed = match colocated {
        true => follow(&repository, &store, &mut current)?,
        false => None,
    };

    // Branches and tags, and not `--all`. Decision 0006: a ref that is neither
    // is a fact about somewhere else, and so is everything reachable only
    // through it. `--all` would bring that along as history: a tool's
    // checkpoint refs, each at a parentless snapshot commit, would arrive as
    // one root per ref, and a store with eight roots cannot record a merge
    // over any path they all placed.
    //
    // Every ref whose commit the store already holds is excluded from the
    // export, and with it everything beneath. A held commit that is reachable
    // only through a ref that has since moved on still arrives, and is
    // recognised when it does.
    let mut arguments = vec!["fast-export".to_owned()];
    match &stayed {
        Some(_) => arguments.extend(
            current
                .keys()
                .filter(|reference| {
                    reference.starts_with("refs/heads/") || reference.starts_with("refs/tags/")
                })
                .cloned(),
        ),
        None => arguments.extend(["--branches".to_owned(), "--tags".to_owned()]),
    }
    arguments.extend([
        "-M".to_owned(),
        "--show-original-ids".to_owned(),
        "--reencode=yes".to_owned(),
        // The signature comes across verbatim and is recorded as a header this
        // tool owns (historica's 0070), since a signed commit does not
        // round-trip without it. `strip` would throw away the one fact that
        // makes the commit what it is.
        "--signed-commits=verbatim".to_owned(),
        "--signed-tags=strip".to_owned(),
        "--reference-excluded-parents".to_owned(),
        // An annotated tag on a commit the store already holds is excluded
        // with it, and git refuses the whole export over the tag rather than
        // leave it out. Nothing is lost by leaving it out: a tag is read from
        // git's refs and git's objects, not from the stream.
        "--tag-of-filtered-object=drop".to_owned(),
    ]);
    for pointed in current.values() {
        if known.revision_of(&pointed.commit).is_some() {
            arguments.push(format!("^{}", pointed.commit));
        }
    }

    let mut child = Process::new("git")
        .arg("-C")
        .arg(repository.path())
        .args(&arguments)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(Error::Spawn)?;

    // Drained on its own thread. git writes a warning per signed commit, and a
    // pipe nobody reads fills and stops the export halfway through.
    let complaints = child.stderr.take().expect("stderr was piped");
    let listening = std::thread::spawn(move || {
        BufReader::new(complaints)
            .lines()
            .map_while(Result::ok)
            .filter(|line| !line.trim().is_empty())
            .collect::<Vec<_>>()
    });

    // A second conversion materialises each commit somewhere of its own. The
    // folder beside the store is a person's working copy by now, and historica's
    // 0029 keeps working folders outside a receive; this is the same rule.
    let scratch = (onto || colocated).then(Scratch::make).transpose()?;
    let materialise_in = match &scratch {
        Some(scratch) => scratch.path().to_path_buf(),
        None => folder.to_path_buf(),
    };

    let stream = child.stdout.take().expect("stdout was piped");
    let outcome = convert(
        BufReader::new(stream),
        &mut store,
        &materialise_in,
        known,
        Some(&repository),
        Some(Asked {
            current,
            stayed: stayed.unwrap_or_default(),
        }),
        colocated,
    );
    drop(scratch);

    let said = listening.join().unwrap_or_default();
    let status = child.wait().map_err(Error::Spawn)?;
    let converted = outcome?;
    if !status.success() {
        return Err(Error::GitFailed {
            status: status.code(),
            said,
        });
    }

    // The repository's record, kept by both conversions. A commit recorded
    // here is a revision the store now holds, and a write that learned that
    // names it rather than sending it again; a ref the store now agrees with
    // is one a write may move, rather than one git moved behind its back.
    let mut commits = converted.known.commits;
    for (oid, revision) in &converted.recorded {
        commits.insert(*revision, oid.clone());
    }
    commits.write(&git_dir)?;
    // Carried forward and amended, never rewritten from scratch: a ref that
    // was held back keeps its line, and a ref a write made stays marked as
    // made even once an import finds the two sides agreeing about it again.
    let head = repository.head()?;
    let head_agreed = head
        .as_ref()
        .is_some_and(|head| converted.agreed.contains_key(head));
    let mut left = converted.known.refs.to_map();
    for (reference, oid) in converted.agreed {
        // A tag at another object than a write left it at is one somebody made
        // again in git, and is theirs from here on.
        let made = converted.known.refs.made(&reference)
            && (!reference.starts_with("refs/tags/")
                || converted.known.refs.left(&reference) == Some(oid.as_str()));
        left.insert(reference, Left { oid, made });
    }
    // A branch whose bookmark went with it leaves the record too: the line
    // was only there so that a write would not recreate what git deleted.
    for reference in &converted.removed {
        left.remove(reference);
    }
    Refs::write(&git_dir, &left)?;

    if colocated {
        store.add_skipped(&[
            Rule::private(Scope::Under(".git".to_owned())),
            Rule::private(Scope::Path(".git".to_owned())),
        ])?;
        repository.exclude_history()?;
        repository.reset_index()?;
    }
    let mut report = converted.report;
    if colocated {
        let tracked = repository.tracked()?;
        let translated = ignored::translate(
            &ignore_files(&repository, folder)?,
            &nested_ignore_files(&tracked, folder)?,
            &tracked,
        );
        report.skipped = translated
            .rules
            .iter()
            .filter(|rule| !store.skipped().rules().any(|had| had == *rule))
            .map(ToString::to_string)
            .collect();
        store.add_skipped(&translated.rules)?;
        if !translated.left.is_empty() {
            let left = translated
                .left
                .iter()
                .map(|(place, because)| format!("{place}, because {because}"))
                .collect::<Vec<_>>()
                .join("; ");
            report.standing.push(format!(
                "{} of git's ignore lines did not become skip rules, so `record` may \
                 take what they match; `historica skip` says each by hand: {left}",
                translated.left.len()
            ));
        }
    }

    report.onto = onto;
    // What arrived is in `history/` and the folder was not touched, which is
    // worth saying only where the folder does not already hold it. After a
    // `git pull` in a colocated directory it does: git wrote the files, the
    // branch HEAD names now has a bookmark at the same commit, and the index
    // just refreshed shows nothing tracked differing from it.
    let arrived = report.revisions > 0 || !report.moved.is_empty();
    report.behind = onto && arrived && !(colocated && head_agreed && repository.is_clean()?);
    Ok(report)
}

/// The same conversion, from a stream somebody else produced.
///
/// This is where the work is, and it needs no git: a stream in a file converts
/// exactly as a stream from a pipe does, which is what makes the whole of it
/// testable against the corpus. It is always a fresh conversion: a stream
/// names nothing this tool could ask git about, so a commit it only names is
/// refused rather than looked up.
pub fn from_stream<R: BufRead>(input: R, folder: &Path) -> Result<Report, Error> {
    folder::must_be_free(folder)?;
    fs::create_dir_all(folder).map_err(|error| Error::io(folder, error))?;
    let mut store = Store::init(folder.join(STORE_DIR))?;
    let known = Known {
        commits: Commits::default(),
        refs: Refs::none(),
        history: store.history(),
    };
    convert(input, &mut store, folder, known, None, None, false).map(|converted| converted.report)
}

/// Where git's refs stand, where git can be asked.
struct Asked {
    /// Every ref the conversion crosses, and the commit it reaches.
    current: BTreeMap<String, Pointed>,
    /// Decision 0011: the branches and tags a colocated store does not follow.
    stayed: BTreeMap<String, Pointed>,
}

/// What a conversion leaves for the repository's record, beside its report.
struct Converted {
    report: Report,
    known: Known,
    /// Every commit recorded this time, and the revision it became.
    recorded: BTreeMap<String, RevisionId>,
    /// Every ref whose bookmark now says what git says, and the object git
    /// has it at.
    agreed: BTreeMap<String, String>,
    /// Every branch git deleted whose bookmark went with it, so that the
    /// record stops holding the line that kept it.
    removed: BTreeSet<String>,
}

/// What the store and the repository already know about each other.
struct Known {
    /// The commits this tool wrote, from the repository's own record.
    commits: Commits,
    /// Where the last write left each ref.
    refs: Refs,
    /// The store's history as it stood before this conversion.
    history: History,
}

impl Known {
    /// The revision a commit already is, if the store holds it.
    ///
    /// Two ways to be held. A commit this tool *wrote* is in the repository's
    /// own record; a commit this tool *imported* has a change ID that is its
    /// object ID's first twelve bytes (decision 0003), and the revision that
    /// came from the commit is the one of that change that supersedes nothing.
    ///
    /// The record is the repository's, and says what *a* store held, not this
    /// one: an import into a new folder, after the repository was imported
    /// somewhere else, finds a record naming revisions it has never seen. So an
    /// entry counts only where this store holds the revision it names.
    fn revision_of(&self, oid: &str) -> Option<RevisionId> {
        if let Some(revision) = self.commits.revision_of(oid)
            && self.history.get(&revision).is_some()
        {
            return Some(revision);
        }
        let change = Identity::from_oid(oid).ok()?.change_id();
        let mut originals = self
            .history
            .revisions_of(&change)
            .filter(|revision| revision.supersedes.is_empty());
        let first = originals.next()?;
        // A change with two revisions that supersede nothing is one two
        // conversions disagreed about, which decision 0003 says cannot happen;
        // it is treated as not held rather than guessed between.
        originals.next().is_none().then_some(first.id)
    }
}

/// A folder that exists for one conversion and is removed after it.
struct Scratch(PathBuf);

impl Scratch {
    fn make() -> Result<Self, Error> {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|since| since.as_nanos())
            .unwrap_or_default();
        let at = std::env::temp_dir().join(format!("historica-git-{}-{nanos}", std::process::id()));
        fs::create_dir_all(&at).map_err(|error| Error::io(&at, error))?;
        Ok(Scratch(at))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn convert<R: BufRead>(
    input: R,
    store: &mut Store,
    folder: &Path,
    known: Known,
    repository: Option<&Repository>,
    asked: Option<Asked>,
    git_wins: bool,
) -> Result<Converted, Error> {
    let mut conversion = Conversion {
        repository,
        git_wins,
        folder: folder.to_path_buf(),
        trees: Trees::new(),
        written: Rc::new(Tree::default()),
        revisions: BTreeMap::new(),
        by_oid: BTreeMap::new(),
        recorded: BTreeMap::new(),
        known,
        report: Report::default(),
        committers: 0,
        signatures: 0,
        encodings: 0,
        tags: 0,
        tagged: BTreeMap::new(),
        refs: BTreeMap::new(),
        ref_oids: BTreeMap::new(),
        agreed: BTreeMap::new(),
        unnameable: Vec::new(),
        elsewhere: BTreeSet::new(),
        unheld: BTreeSet::new(),
        ahead: BTreeSet::new(),
        stayed_held: BTreeSet::new(),
        stayed_unheld: BTreeSet::new(),
        removed: BTreeSet::new(),
        dangling: 0,
        conflicts: Vec::new(),
    };

    for command in Reader::new(input) {
        let command = command?;
        match &command {
            Command::Commit(commit) => {
                // A parent the export left out is named rather than carried,
                // and the replay needs its tree before this commit can be
                // applied to it. Git is the only party that has it exactly.
                for named in commit.from.iter().chain(&commit.merges) {
                    if let DataRef::Oid(oid) = named
                        && !conversion.trees.is_seeded(oid)
                    {
                        let Some(repository) = repository else {
                            return Err(Error::ParentNotCarried);
                        };
                        let tree = repository.tree_of(oid)?;
                        conversion.trees.seed(oid.clone(), tree);
                    }
                }
            }
            // A ref left pointing at an excluded commit. The replay has no
            // tree for it and needs none — git emits these after the last
            // commit — and where the ref stands is read from git rather than
            // from here. Only where git *can* be read: a stream on its own that
            // names a commit it did not carry is still refused, by the replay.
            Command::Reset(reset)
                if repository.is_some() && matches!(reset.from, Some(DataRef::Oid(_))) =>
            {
                continue;
            }
            _ => {}
        }
        // Asked before the commit is applied, because applying it moves the
        // ref it continues — see `Trees::parent_of`.
        let parent = match &command {
            Command::Commit(commit) => Some(conversion.trees.parent_of(commit)?),
            _ => None,
        };
        let tree = conversion.trees.apply(&command)?;
        match (&command, tree, parent) {
            (Command::Commit(commit), Some(tree), Some(parent)) => {
                conversion.commit(store, commit, tree, parent)?;
            }
            // An annotated tag crosses as the object git has (decision 0018),
            // and a stream only describes one: `--signed-tags=strip` has taken
            // the signature out, and the object ID is the commit's as rewritten.
            // Its `from` is not followed into a bookmark, because a bookmark
            // alone would say the tag was a lightweight one. Counted here only
            // where the stream is the sole account of the refs.
            (Command::Tag(_), _, _) if asked.is_none() => conversion.tags += 1,
            (Command::Reset(reset), _, _) => conversion.moved(reset),
            _ => {}
        }
    }

    // Where the refs stand: from git where git can be asked, since an
    // excluded commit's ref never reaches the stream; from the stream
    // otherwise.
    if let Some(Asked { current, stayed }) = asked {
        conversion.refs.clear();
        let mut tags = annotated(repository, &current)?;
        for (reference, pointed) in current {
            if pointed.annotated {
                let Some(tag) = tags.remove(&reference) else {
                    continue;
                };
                // On a tree or a blob, there is no revision for it to be on.
                if tag.commit().is_none() {
                    conversion.tags += 1;
                    continue;
                }
                conversion.tagged.insert(reference.clone(), tag);
            }
            // Neither a branch nor a tag was asked of the export, so its
            // commit is not dangling: it was never meant to arrive. It is
            // reported by directory, as decision 0006 says, and not counted
            // as a ref the stream failed to deliver. What it names is asked
            // about, because "every commit they named is in the store" is a
            // claim, and after a `git fetch` a remote-tracking ref names work
            // no branch has reached yet.
            if !reference.starts_with("refs/heads/") && !reference.starts_with("refs/tags/") {
                if conversion.resolve(&pointed.commit).is_some() {
                    conversion.elsewhere.insert(elsewhere(&reference));
                } else if reference.starts_with(REMOTES) {
                    // `refs/remotes/origin/HEAD` is git's note of which branch
                    // the remote checks out, and names whatever that does.
                    if !reference.ends_with("/HEAD") {
                        conversion.ahead.insert(reference);
                    }
                } else {
                    conversion.unheld.insert(elsewhere(&reference));
                }
                continue;
            }
            match conversion.resolve(&pointed.commit) {
                Some(revision) => {
                    conversion
                        .ref_oids
                        .insert(reference.clone(), pointed.object);
                    conversion.refs.insert(reference, revision);
                }
                None => conversion.dangling += 1,
            }
        }
        // Branches and tags the colocated store does not follow. Like a
        // remote-tracking ref, each is a fact about somewhere else — another
        // worktree, a line of work not checked out here — and what is said
        // about it depends on whether the store holds its work anyway.
        for (reference, pointed) in stayed {
            match conversion.resolve(&pointed.commit) {
                Some(_) => conversion.stayed_held.insert(reference),
                None => conversion.stayed_unheld.insert(reference),
            };
        }
    }
    conversion.name(store)?;
    let recorded = std::mem::take(&mut conversion.recorded);
    let agreed = std::mem::take(&mut conversion.agreed);
    let removed = std::mem::take(&mut conversion.removed);
    let known = std::mem::replace(
        &mut conversion.known,
        Known {
            commits: Commits::default(),
            refs: Refs::none(),
            history: History::default(),
        },
    );
    Ok(Converted {
        report: conversion.finish(),
        known,
        recorded,
        agreed,
        removed,
    })
}

/// Every ref under `refs/tags/` that names a tag object, with the object, and
/// the one that is on where it is on another tag.
fn annotated(
    repository: Option<&Repository>,
    current: &BTreeMap<String, Pointed>,
) -> Result<BTreeMap<String, Tag>, Error> {
    let Some(repository) = repository else {
        return Ok(BTreeMap::new());
    };
    let mut found = BTreeMap::new();
    let mut wanted: Vec<(String, String)> = current
        .iter()
        .filter(|(reference, pointed)| pointed.annotated && reference.starts_with("refs/tags/"))
        .map(|(reference, pointed)| (reference.clone(), pointed.object.clone()))
        .collect();
    // One question to git for each depth, and there is nearly always one.
    while !wanted.is_empty() {
        let oids: Vec<&str> = wanted.iter().map(|(_, oid)| oid.as_str()).collect();
        let objects = repository.tags_bytes(&oids)?;
        let mut beneath = Vec::new();
        for ((reference, oid), bytes) in wanted.into_iter().zip(objects) {
            let object = Object { oid, bytes };
            if let Some((on, "tag")) = object.on() {
                beneath.push((reference.clone(), on.to_owned()));
            }
            let name = reference["refs/tags/".len()..].to_owned();
            found
                .entry(reference)
                .or_insert(Tag {
                    name,
                    objects: Vec::new(),
                })
                .objects
                .push(object);
        }
        wanted = beneath;
    }
    Ok(found)
}

/// One conversion in progress.
struct Conversion<'a> {
    /// The repository, where there is one to ask questions of.
    repository: Option<&'a Repository>,
    /// An explicit import naming one colocated directory resolves crossed refs
    /// in git's favour, even if the store moved too.
    git_wins: bool,
    folder: PathBuf,
    trees: Trees,
    /// What is on disk right now, so that materialising the next commit writes
    /// the difference rather than the whole tree.
    written: Rc<Tree>,
    /// Where each commit of the stream landed in the store.
    revisions: BTreeMap<Mark, RevisionId>,
    /// The same, by object ID, for the refs git is asked about afterwards.
    by_oid: BTreeMap<String, RevisionId>,
    /// The commits actually recorded this time, for the repository's record.
    recorded: BTreeMap<String, RevisionId>,
    known: Known,
    report: Report,
    committers: usize,
    signatures: usize,
    encodings: usize,
    /// Annotated tags that did not cross.
    tags: usize,
    /// Annotated tags that do, by ref.
    tagged: BTreeMap<String, Tag>,
    /// Where each ref of the stream ended up, played forward exactly as the
    /// stream moves them: a `commit` moves the ref it names, and a `reset`
    /// moves the ref it names to wherever it says.
    refs: BTreeMap<String, RevisionId>,
    /// The object each of git's refs names, where git was asked.
    ref_oids: BTreeMap<String, String>,
    /// Every ref whose bookmark now says what git says.
    agreed: BTreeMap<String, String>,
    unnameable: Vec<(String, String)>,
    /// Directories of refs that are neither branches nor tags, whose commits
    /// the store holds anyway.
    elsewhere: BTreeSet<String>,
    /// The same, for refs naming a commit the store does not hold.
    unheld: BTreeSet<String>,
    /// Remote-tracking refs naming work the store does not hold: fetched, and
    /// not yet merged into any branch.
    ahead: BTreeSet<String>,
    /// Decision 0011: branches and tags a colocated store does not follow,
    /// whose work it holds anyway.
    stayed_held: BTreeSet<String>,
    /// The same, naming work the store does not hold.
    stayed_unheld: BTreeSet<String>,
    /// Branches git deleted whose bookmarks this conversion removed.
    removed: BTreeSet<String>,
    dangling: usize,
    /// Bookmarks that could not be moved, and why.
    conflicts: Vec<String>,
}

impl Conversion<'_> {
    fn commit(
        &mut self,
        store: &mut Store,
        commit: &Commit,
        tree: Rc<Tree>,
        parent: Rc<Tree>,
    ) -> Result<(), Error> {
        self.report.commits += 1;
        let mut identity = Identity::of(commit)?;
        let oid = commit
            .original_oid
            .clone()
            .expect("checked by Identity::of");
        let reference = String::from_utf8_lossy(&commit.reference).into_owned();

        // A commit the store already holds arrives when it is reachable only
        // through a ref that has moved on. It is recognised by what it is
        // rather than converted again, and what stands on it stands on the
        // revision it already is.
        if let Some(revision) = self.known.revision_of(&oid) {
            self.report.held += 1;
            self.landed(commit, &reference, &oid, revision, false);
            return Ok(());
        }

        // The folder, as this commit has it.
        let on_disk = Rc::clone(&self.written);
        folder::materialise(&self.folder, &on_disk, &tree)?;
        self.written = Rc::clone(&tree);

        let working = Working::read(&self.folder, &Skipped::none())?;
        let parents = self.parents(commit)?;
        // A rename is expanded against the tree the commit started from —
        // its parent's, which the replay knows — rather than against whatever
        // was on disk last, which is the previous commit in *stream* order
        // and another branch's whenever the stream switches.
        let moves = self.moves(commit, &parent)?;
        // A merge records against the tree historica's parents leave between
        // them, which is not git's first parent's, so its renames are stated
        // by file rather than by path, and what the merge left two files
        // claiming is settled the way git's tree settles it.
        let (moves, at) = match parents.len() > 1 {
            true => across(store, &parents, moves, &tree)?,
            false => (moves, Vec::new()),
        };
        // A commit with one parent stands on historica's copy of git's
        // parent tree (decision 0013), so the paths whose entry it changed are
        // all its record has to look at. A merge is surveyed whole, since
        // historica's 0032 has it state every file its parents left apart.
        let only = match parents.len() {
            1 => touched(&parent, &tree, &moves)?,
            _ => Restriction::Everything,
        };

        // Git states an author and a committer; historica records one person,
        // and the author is the one it keeps. The committer is not thrown away
        // for it — historica's decision 0070 lets this tool state a header of
        // its own, and the committer is in the commit's bytes, so a revision
        // that could not carry it could not be written back as the commit it
        // came from.
        let author = commit.author.as_ref().unwrap_or(&commit.committer);
        let mut extensions = BTreeMap::new();
        if commit.author.is_some() && commit.author.as_ref() != Some(&commit.committer) {
            self.committers += 1;
            extensions.insert(
                carried::COMMITTER.to_owned(),
                carried::spell_person(&commit.committer),
            );
        }
        if let Some(signature) = &commit.signature {
            self.signatures += 1;
            extensions.insert(
                carried::SIGNATURE.to_owned(),
                carried::spell(&signature.data),
            );
            extensions.insert(
                carried::SIGNATURE_KIND.to_owned(),
                carried::spell(&signature.kind),
            );
        }
        // A merge's parents are an ordered list in git and a set in historica,
        // which writes them sorted by digest. The first parent is the line the
        // merge was made on, and the order is in the commit's bytes, so it is
        // carried on every merge — decision 0012 — rather than only where the
        // sort happens to disagree with it now, which a rewrite can change.
        if parents.len() > 1 {
            let changes: Option<Vec<_>> = parents
                .iter()
                .map(|parent| store.revision(parent).map(|revision| revision.change))
                .collect();
            if let Some(changes) = changes {
                extensions.insert(
                    carried::PARENTS.to_owned(),
                    carried::spell_parents(&changes),
                );
            }
        }
        if commit.encoding.is_some() {
            self.encodings += 1;
        }
        // A message historica would refuse, or would hold as other bytes than
        // git has, is recorded readable and carried exact.
        let message = carried::plain(&commit.message);
        if message.as_bytes() != commit.message {
            extensions.insert(carried::MESSAGE.to_owned(), carried::spell(&commit.message));
        }

        let mut recording = Recording {
            parents,
            author: spell(author),
            when: when(author)?,
            message,
            moves,
            at,
            accepted: Default::default(),
            taking: Default::default(),
            only,
            extensions,
            // Nothing stated, so every added file is sniffed. Git has no
            // better answer to hand over: a blob carries a mode and bytes and
            // no notion of text, and git's own tools sniff exactly as
            // historica's do. `.gitattributes` is the one place a repository
            // ever says otherwise, and reading it is a feature this importer
            // does not have rather than a fact it is discarding here.
            kinds: Default::default(),
        };

        // Historica's decision 0011 has `record` carry forward every bookmark
        // that named a parent's change, which is right for a person recording
        // onto a branch and wrong here: where git's refs stand is git's to
        // say, and is said once the stream is read. So what `record` advanced
        // is put back where it was, and the one thing a conversion does to a
        // bookmark is done in `name`.
        let standing: BTreeMap<String, Name> = {
            let followed: BTreeSet<_> = recording
                .parents
                .iter()
                .filter_map(|parent| store.revision(parent).map(|revision| revision.change))
                .collect();
            store
                .names()
                .iter()
                .filter(|(_, bookmark)| match &bookmark.target {
                    Name::Change(change) => followed.contains(change),
                    _ => false,
                })
                .map(|(name, bookmark)| (name.clone(), bookmark.target))
                .collect()
        };

        // A commit that changed nothing still happened, and what stands on it
        // names it, so it is a revision that states no file.
        let mut outcome = record::record_even_unchanged(store, &working, &recording, &mut identity);
        // Two branches that each wrote a file of bytes leave a merge that
        // has to say which it keeps, and git's tree already said: the folder
        // holds what the merge commit holds. Asked after the refusal rather
        // than surveyed before, since only a merge of bytes is ever refused.
        if let Err(record::RecordError::UnacceptedAttachments { paths }) = &outcome {
            recording.accepted = paths.iter().cloned().collect();
            outcome = record::record_even_unchanged(store, &working, &recording, &mut identity);
        }
        match outcome {
            Ok(recorded) => {
                self.report.revisions += 1;
                for name in &recorded.advanced {
                    if let Some(target) = standing.get(name) {
                        store.set_name(name, *target)?;
                    }
                }
                self.landed(commit, &reference, &oid, recorded.revision, true);
            }
            Err(other) => return Err(Error::Record(Box::new(other))),
        }
        Ok(())
    }

    /// Note where a commit landed, by every name the rest of the stream or
    /// git might use for it — and, where it was recorded rather than
    /// recognised, for the repository's record.
    fn landed(
        &mut self,
        commit: &Commit,
        reference: &str,
        oid: &str,
        revision: RevisionId,
        recorded: bool,
    ) {
        self.refs.insert(reference.to_owned(), revision);
        self.by_oid.insert(oid.to_owned(), revision);
        if recorded {
            self.recorded.insert(oid.to_owned(), revision);
        }
        if let Some(mark) = commit.mark {
            self.revisions.insert(mark, revision);
        }
    }

    /// The revision an object ID is, whether it landed in this conversion or
    /// was already held.
    fn resolve(&self, oid: &str) -> Option<RevisionId> {
        self.by_oid
            .get(oid)
            .copied()
            .or_else(|| self.known.revision_of(oid))
    }

    /// A `reset`: a ref moved with no commit of its own.
    ///
    /// Lightweight tags and branch creation both arrive this way, and a reset
    /// with no `from` only deletes, which leaves the ref where the stream has
    /// nothing further to say about it.
    fn moved(&mut self, reset: &crate::stream::Reset) {
        let reference = String::from_utf8_lossy(&reset.reference).into_owned();
        match &reset.from {
            Some(DataRef::Mark(mark)) => match self.revisions.get(mark) {
                Some(revision) => {
                    self.refs.insert(reference, *revision);
                }
                None => self.dangling += 1,
            },
            // An object ID rather than a mark: content this stream did not
            // carry, so there is no revision here to point at.
            Some(DataRef::Oid(_)) => self.dangling += 1,
            None => {
                self.refs.remove(&reference);
            }
        }
    }

    /// Name a bookmark at each ref, or move the one that is there.
    ///
    /// Decision 0006: a branch follows the work, so it becomes a bookmark on
    /// the change; a tag names one version and does not move, so it becomes a
    /// bookmark on the revision. Historica's two kinds of target are the
    /// distinction git spells with two directories, which is what lets both
    /// cross without this inventing a grammar for either.
    ///
    /// Decision 0007, for a bookmark that already exists and points elsewhere:
    /// where the repository remembers where the last write left the ref, the
    /// side that moved is the side that is right, and both having moved is a
    /// conflict said out loud. Where it remembers nothing, a bookmark follows
    /// the ref only if that is a step forward along its own history.
    fn name(&mut self, store: &mut Store) -> Result<(), Error> {
        let history = store.history();
        for (reference, revision) in std::mem::take(&mut self.refs) {
            let (name, target, pinned) = if let Some(branch) = reference.strip_prefix("refs/heads/")
            {
                let Some(change) = store.revision(&revision).map(|revision| revision.change) else {
                    self.dangling += 1;
                    continue;
                };
                (branch.to_owned(), Name::Change(change), false)
            } else if let Some(tag) = reference.strip_prefix("refs/tags/") {
                (tag.to_owned(), Name::Revision(revision), true)
            } else {
                // `refs/remotes/`, `refs/notes/`, and whatever else a
                // repository keeps. Each is a fact about somewhere else, and a
                // bookmark that claimed otherwise would be this tool deciding
                // what somebody's remote-tracking ref meant.
                self.elsewhere.insert(elsewhere(&reference));
                continue;
            };

            let outcome = match store.bookmark(&name) {
                None => match store.set_bookmark(&name, Bookmark::shared(target)) {
                    Ok(()) => Ok(Named::New),
                    Err(error) => Err(error),
                },
                Some(had) if had.target == target => Ok(Named::Same),
                Some(had) => {
                    if pinned {
                        self.conflicts.push(format!(
                            "tag `{name}` points elsewhere in the store, and a bookmark on \
                             a revision is pinned; it was not moved"
                        ));
                        continue;
                    }
                    let Some(standing) = current_revision(&history, &had.target) else {
                        self.conflicts.push(format!(
                            "branch `{name}` has a bookmark whose change is not resolved \
                             in the store; it was not moved"
                        ));
                        continue;
                    };
                    match self.may_follow(&history, &reference, standing, revision) {
                        Ok(()) => store.set_name(&name, target).map(|()| Named::Moved),
                        Err(because) => {
                            self.conflicts
                                .push(format!("branch `{name}` was not moved: {because}"));
                            continue;
                        }
                    }
                }
            };

            if let (Ok(_), Some(oid)) = (&outcome, self.ref_oids.get(&reference)) {
                self.agreed.insert(reference.clone(), oid.clone());
                // The object beside the bookmark, and only where the bookmark
                // says where it is: a write asks for one by the other.
                if let Some(tag) = self.tagged.get(&reference) {
                    tagged::write(store.root(), &revision, tag)
                        .map_err(|error| Error::io(store.root().join(signed::DIRECTORY), error))?;
                }
            }
            match outcome {
                Ok(Named::New) => self.report.bookmarks.push(name),
                Ok(Named::Moved) => self.report.moved.push(name),
                Ok(Named::Same) => {}
                // Historica decides what a bookmark may be called and this
                // reports what it decided, rather than keeping a second copy of
                // the rule that would drift from it.
                Err(StoreError::UnusableName { because, .. }) => {
                    self.unnameable.push((reference, because))
                }
                // A branch called exactly what a change ID looks like. Rare to
                // the point of contrivance, and still a ref rather than a
                // conversion that should stop: decision 0024 refuses the name
                // because it would shadow the identifier it is spelled like.
                Err(StoreError::NameIsAnIdentifier { .. }) => self.unnameable.push((
                    reference,
                    "it is spelled as an identifier, and a bookmark that is one \
                     would stop that identifier naming its own file"
                        .to_owned(),
                )),
                Err(other) => return Err(other.into()),
            }
        }

        // A branch the last write left and git no longer has was deleted in
        // git. Decision 0007's rule is the one for a move: where the store
        // still has the bookmark where the branch was, git is the side that
        // changed, and the bookmark goes, through historica's own
        // `remove_name` (its 0073). Where the store moved it since, both sides
        // changed, and that is said rather than settled.
        let mut deleted = Vec::new();
        for (reference, left) in self.known.refs.iter() {
            let Some(branch) = reference.strip_prefix("refs/heads/") else {
                continue;
            };
            // Still there, wherever it points: not this loop's concern.
            if self.ref_oids.contains_key(reference) {
                continue;
            }
            let Some(had) = store.bookmark(branch) else {
                continue;
            };
            let still_there = current_revision(&history, &had.target)
                .and_then(|standing| self.resolve(&left.oid).map(|was| was == standing))
                .unwrap_or(false);
            if still_there {
                deleted.push((reference.to_owned(), branch.to_owned()));
            } else {
                self.conflicts.push(format!(
                    "branch `{branch}` was deleted in git after the store moved its \
                     bookmark; the bookmark stays where the store put it"
                ));
            }
        }
        for (reference, branch) in deleted {
            store.remove_name(&branch)?;
            self.removed.insert(reference);
            self.report.removed.push(branch);
        }
        Ok(())
    }

    /// Whether a bookmark standing at `standing` may follow its ref to
    /// `arriving`, or why not.
    fn may_follow(
        &self,
        history: &History,
        reference: &str,
        standing: RevisionId,
        arriving: RevisionId,
    ) -> Result<(), String> {
        if self.git_wins {
            return Ok(());
        }
        // A remembered commit that resolves to no revision — the record names
        // a commit neither side can place — is a record that answers nothing,
        // and is treated as absent rather than read as both sides having moved.
        match self
            .known
            .refs
            .left(reference)
            .and_then(|left| self.resolve(left))
        {
            Some(left) => {
                let store_moved = left != standing;
                let git_moved = left != arriving;
                match (git_moved, store_moved) {
                    (true, false) => Ok(()),
                    (false, _) => Err(
                        "git has it where the last write left it, and the store moved \
                         it since; `write` is what carries that across"
                            .to_owned(),
                    ),
                    (true, true) => Err(
                        "git and the store both moved it since the last write; point one \
                         at the other and run this again"
                            .to_owned(),
                    ),
                }
            }
            None => {
                if descends(history, arriving, standing) {
                    Ok(())
                } else {
                    Err(
                        "where git has it is not a step forward from where the store \
                         has it, and nothing remembers which side moved"
                            .to_owned(),
                    )
                }
            }
        }
    }

    /// The revisions this commit stands on, in the order git states them.
    fn parents(&self, commit: &Commit) -> Result<Vec<RevisionId>, Error> {
        let mut parents = Vec::new();
        for named in commit.from.iter().chain(&commit.merges) {
            let revision = match named {
                DataRef::Mark(mark) => *self
                    .revisions
                    .get(mark)
                    .ok_or(Error::ParentNotConverted { mark: *mark })?,
                // Named rather than carried: a commit the export left out
                // because the store already holds it.
                DataRef::Oid(oid) => self.named(oid)?,
            };
            // Two commits are one revision where an older store folded one that
            // changed nothing into its parent ([`Conversion::named`]), and a
            // merge can name both. historica takes a set of parents, not a list.
            if !parents.contains(&revision) {
                parents.push(revision);
            }
        }
        Ok(parents)
    }

    /// The revision a commit the export left out already is.
    ///
    /// Usually the record or the store answers at once. The exception is a
    /// commit that changed nothing, in a store converted before decision 0018:
    /// it was folded into its parent, so a new branch grown from it names a
    /// commit neither side can place. Its tree is its parent's, so its
    /// revision is its parent's too, and git is asked for the parent — up the
    /// first-parent line, as many times as it takes.
    fn named(&self, oid: &str) -> Result<RevisionId, Error> {
        let mut at = oid.to_owned();
        let mut steps = 0;
        loop {
            if let Some(revision) = self.known.revision_of(&at) {
                return Ok(revision);
            }
            let Some(repository) = self.repository else {
                return Err(Error::ParentNotHeld { oid: at });
            };
            let parents = repository.parents_of(&at)?;
            let Some(parent) = parents.into_iter().next() else {
                return Err(Error::ParentNotHeld {
                    oid: oid.to_owned(),
                });
            };
            at = parent;
            steps += 1;
            if steps > 10_000 {
                return Err(Error::ParentNotHeld {
                    oid: oid.to_owned(),
                });
            }
        }
    }

    /// Renames, as historica wants them: one file at a time.
    ///
    /// Git has no directories, so `R sub other` moves everything beneath `sub`,
    /// and historica's `moves` names one file per entry — so the rename is
    /// expanded against the tree the commit started from.
    fn moves(&self, commit: &Commit, parent: &Tree) -> Result<Vec<(String, String)>, Error> {
        let mut moves = Vec::new();
        for change in &commit.changes {
            let Change::Rename {
                source,
                destination,
            } = change
            else {
                continue;
            };
            for (path, _) in parent.iter() {
                if let Some(rest) = under(path, source) {
                    let mut moved = destination.clone();
                    moved.extend_from_slice(rest);
                    moves.push((folder::path_of(path)?, folder::path_of(&moved)?));
                }
            }
        }
        Ok(moves)
    }

    fn finish(mut self) -> Report {
        if self.committers > 0 {
            let committers = self.committers;
            self.report.note(if committers == 1 {
                "one commit names a committer other than its author; historica \
                 records one person, so the author is the revision's and the \
                 committer is a `git.committer` header beside it"
                    .to_owned()
            } else {
                format!(
                    "{committers} commits name a committer other than their author; \
                     historica records one person, so the author is the revision's \
                     and the committer is a `git.committer` header beside it"
                )
            });
        }
        if self.encodings > 0 {
            let encodings = self.encodings;
            self.report.note(if encodings == 1 {
                "one commit stated a message encoding; the message was re-encoded \
                 to UTF-8 on the way out and the declaration is gone"
                    .to_owned()
            } else {
                format!(
                    "{encodings} commits stated a message encoding; the messages \
                     were re-encoded to UTF-8 on the way out and the declarations \
                     are gone"
                )
            });
        }
        if self.tags > 0 {
            let tags = self.tags;
            self.report.note(if tags == 1 {
                "one annotated tag did not cross; the ones that do are on a commit, \
                 and read from the repository that has them"
                    .to_owned()
            } else {
                format!(
                    "{tags} annotated tags did not cross; the ones that do are on a \
                     commit, and read from the repository that has them"
                )
            });
        }
        // Historica says which rule the name broke, and this repeats what it
        // said rather than paraphrasing it: a second copy of the rule here
        // would drift from the one that is actually enforced.
        for (reference, because) in std::mem::take(&mut self.unnameable) {
            self.report.note(format!(
                "`{reference}` did not cross: {because} — and a name this tool \
                 spelled some other way would be a name nobody could type"
            ));
        }
        for conflict in std::mem::take(&mut self.conflicts) {
            self.report.note(conflict);
        }
        if !self.elsewhere.is_empty() {
            let elsewhere = self
                .elsewhere
                .iter()
                .cloned()
                .collect::<Vec<_>>()
                .join(", ");
            self.report.standing.push(format!(
                "refs under {elsewhere} did not cross; each is a fact about \
                 somewhere else, and every commit they named is in the store"
            ));
        }
        if !self.unheld.is_empty() {
            let unheld = self.unheld.iter().cloned().collect::<Vec<_>>().join(", ");
            self.report.standing.push(format!(
                "refs under {unheld} did not cross; each is a fact about somewhere \
                 else, and what only they reach did not cross either"
            ));
        }
        if !self.ahead.is_empty() {
            let ahead = quoted(&self.ahead);
            self.report.note(format!(
                "{ahead} {} work the store does not hold; a remote-tracking ref is a \
                 fact about somewhere else, so that work crosses when a branch \
                 reaches it — `git merge` or `git pull`, then `import`",
                if self.ahead.len() == 1 {
                    "names"
                } else {
                    "name"
                }
            ));
        }
        if !self.stayed_held.is_empty() {
            let held = quoted(&self.stayed_held);
            self.report.standing.push(format!(
                "{held} did not cross; colocated, the store follows the branch HEAD \
                 is on and the bookmarks it already has, and the work {} is in the \
                 store anyway",
                if self.stayed_held.len() == 1 {
                    "that ref names"
                } else {
                    "those refs name"
                }
            ));
        }
        if !self.stayed_unheld.is_empty() {
            let unheld = quoted(&self.stayed_unheld);
            self.report.note(format!(
                "{unheld} {} work the store does not hold, and stayed in git; \
                 colocated, the store follows the branch HEAD is on and the bookmarks \
                 it already has, so that work crosses when one of those reaches it — \
                 `git merge`, then `import` — or when HEAD is on it for an `import`",
                if self.stayed_unheld.len() == 1 {
                    "names"
                } else {
                    "name"
                }
            ));
        }
        if self.dangling > 0 {
            let dangling = self.dangling;
            self.report.note(format!(
                "{dangling} refs named something this stream did not carry, and \
                 nothing names them now"
            ));
        }
        self.report
    }
}

/// A merge's renames and contested paths, stated against the tree historica's
/// parents leave between them — decision 0013.
///
/// `git fast-export` writes a merge as its difference from the first parent,
/// so `moves` names paths as that parent has them. The tree a merge records
/// against is the parents' merged one, where a file the other side renamed or
/// dropped is somewhere else or nowhere, and a path both sides added is held by
/// two files. So each rename is turned into the file the first parent held at
/// its source, placed by `at` wherever the merged tree holds it — and dropped
/// where it holds it nowhere, which leaves the destination to arrive as a file
/// git's tree has and historica's does not.
///
/// A path two files claim keeps one of them: the first parent's, since that
/// is the line the merge was made on, or the least identifier where neither
/// came from it. The rest are placed at a path the merge commit does not hold,
/// so the walk finds them missing and drops them. A `drop` names no path, so
/// the one chosen is written nowhere.
#[allow(clippy::type_complexity)]
fn across(
    store: &Store,
    parents: &[RevisionId],
    moves: Vec<(String, String)>,
    merged_into: &Tree,
) -> Result<(Vec<(String, String)>, Vec<(FileId, String)>), Error> {
    let materialise = |error| Error::Record(Box::new(record::RecordError::from(error)));
    let first = store.merged_tree(&parents[0]).map_err(materialise)?.tree;
    let merged = store.merged_tree_of(parents).map_err(materialise)?.tree;
    let mut placed: BTreeMap<FileId, String> = merged
        .files()
        .map(|(file, path)| (*file, path.to_owned()))
        .collect();

    let mut at: BTreeMap<FileId, String> = BTreeMap::new();
    for (from, to) in moves {
        if let [file] = first.at(&from).as_slice()
            && placed.contains_key(file)
        {
            placed.insert(*file, to.clone());
            at.insert(*file, to);
        }
    }

    let mut claimants: BTreeMap<String, Vec<FileId>> = BTreeMap::new();
    for (file, path) in &placed {
        claimants.entry(path.clone()).or_default().push(*file);
    }
    for (path, files) in claimants {
        if files.len() < 2 {
            continue;
        }
        let held_first = first.at(&path);
        let keeper = files
            .iter()
            .find(|file| held_first.contains(file))
            .or_else(|| files.iter().find(|file| first.entry(file).is_some()))
            .copied()
            .unwrap_or(files[0]);
        for file in files.into_iter().filter(|file| *file != keeper) {
            let mut nowhere = format!("{path}~{file}");
            while merged_into.get(nowhere.as_bytes()).is_some() {
                nowhere.push('~');
            }
            at.insert(file, nowhere);
        }
    }
    carried_in(store, parents, &merged, merged_into, &mut at)?;
    Ok((Vec::new(), at.into_iter().collect()))
}

/// Place the files a merge moved without git saying so: the ones a parent
/// other than the first brought, which the merge commit holds at another
/// path.
///
/// Git states a merge as its difference from the first parent, so a file
/// that came in from another parent and was put somewhere else on the way is
/// stated as a file added. A history merged in under a directory of its own
/// is all of that: every file of it is at `dir/path` in the merge and at
/// `path` in the parent it came from. Recorded as git states it, each of
/// those files ends at the merge and a new one begins, and `log --path` and
/// `blame` stop there.
///
/// So a file the parents hold that the merge commit has no place for (its
/// path is gone, or it lost the path to another file) is looked for among
/// the paths of the merge commit that no file of the parents is at. It is
/// placed where the bytes it had at its parent are, at the path that ends
/// most like its own, which is the path under the directory for a history
/// brought in under one. A file that kept its name is taken on its bytes;
/// one that did not, only where nothing else has those bytes. And where
/// every file placed that way went under one directory, a file of the same
/// parent whose path under that directory is still free is placed there
/// too: the merge changed it as it moved it.
///
/// Whatever is not found stays as [`across`] left it, dropped, with the path
/// arriving as a file git's tree has and historica's does not.
fn carried_in(
    store: &Store,
    parents: &[RevisionId],
    merged: &historica::tree::Tree,
    merged_into: &Tree,
    at: &mut BTreeMap<FileId, String>,
) -> Result<(), Error> {
    let materialise = |error| Error::Record(Box::new(record::RecordError::from(error)));
    // Where everything stands once `across` has had its say.
    let standing = |file: &FileId, path: &str, at: &BTreeMap<FileId, String>| {
        at.get(file).cloned().unwrap_or_else(|| path.to_owned())
    };
    let occupied: BTreeSet<String> = merged
        .files()
        .map(|(file, path)| standing(file, path, at))
        .collect();
    let mut vacant: BTreeMap<String, &[u8]> = BTreeMap::new();
    for (path, entry) in merged_into.iter() {
        let crate::tree::Held::Bytes(bytes) = &entry.content else {
            continue;
        };
        let Ok(path) = folder::path_of(path) else {
            continue;
        };
        if entry.mode != crate::stream::Mode::Symlink && !occupied.contains(&path) {
            vacant.insert(path, bytes);
        }
    }
    let homeless: Vec<(FileId, String)> = merged
        .files()
        .filter(|(file, path)| {
            merged_into
                .get(standing(file, path, at).as_bytes())
                .is_none()
        })
        .filter(|(file, _)| merged.kind(file) != Some(historica::tree::Kind::Link))
        .map(|(file, path)| (*file, path.to_owned()))
        .collect();
    if vacant.is_empty() || homeless.is_empty() {
        return Ok(());
    }

    // What each of those files held at the parent that brought it, the
    // first parent asked last: what it holds, git already compared.
    let mut trees = Vec::new();
    for parent in parents.iter().skip(1).chain(parents.first()) {
        trees.push((
            *parent,
            store.merged_tree(parent).map_err(materialise)?.tree,
        ));
    }
    let mut held: BTreeMap<FileId, (usize, Vec<u8>)> = BTreeMap::new();
    for (file, _) in &homeless {
        for (index, (parent, tree)) in trees.iter().enumerate() {
            let Some(entry) = tree.entry(file) else {
                continue;
            };
            let bytes = match entry.kind {
                historica::tree::Kind::Whole => match entry.payload {
                    Some(payload) => store.payload(&payload).ok().flatten(),
                    None => None,
                },
                _ => match store.content_at(parent, file) {
                    Ok(historica::store::Content::Lines(state)) => Some(state.text().into_bytes()),
                    _ => None,
                },
            };
            if let Some(bytes) = bytes {
                held.insert(*file, (index, bytes));
            }
            break;
        }
    }

    // How alike two paths end, in whole names.
    let alike = |one: &str, other: &str| {
        one.rsplit('/')
            .zip(other.rsplit('/'))
            .take_while(|(a, b)| a == b)
            .count()
    };
    let mut pairs: Vec<(usize, FileId, &str, &str)> = Vec::new();
    for (file, path) in &homeless {
        let Some((_, bytes)) = held.get(file) else {
            continue;
        };
        if bytes.is_empty() {
            continue;
        }
        for (to, there) in &vacant {
            if *there == bytes.as_slice() {
                pairs.push((alike(path, to), *file, path.as_str(), to.as_str()));
            }
        }
    }
    // The likeliest first, and after that by identifier and path, so that
    // converting twice places everything the same way (0003).
    pairs.sort_by(|one, other| {
        other
            .0
            .cmp(&one.0)
            .then(one.1.cmp(&other.1))
            .then(one.3.cmp(other.3))
    });
    let mut placed: BTreeMap<FileId, (String, String)> = BTreeMap::new();
    let mut taken: BTreeSet<&str> = BTreeSet::new();
    for (score, file, from, to) in &pairs {
        if placed.contains_key(file) || taken.contains(to) {
            continue;
        }
        // A file under another name is taken only where the bytes leave no
        // choice about which file and which path.
        let only = || {
            pairs.iter().filter(|pair| pair.1 == *file).count() == 1
                && pairs.iter().filter(|pair| pair.3 == *to).count() == 1
        };
        if *score == 0 && !only() {
            continue;
        }
        placed.insert(*file, ((*from).to_owned(), (*to).to_owned()));
        taken.insert(to);
    }

    // One directory everything of a parent went under, and the files of
    // that parent the merge changed on the way there.
    let mut under: BTreeMap<usize, BTreeSet<Option<String>>> = BTreeMap::new();
    for (file, (from, to)) in &placed {
        let Some((index, _)) = held.get(file) else {
            continue;
        };
        let prefix = to
            .strip_suffix(from.as_str())
            .and_then(|prefix| prefix.strip_suffix('/'))
            .filter(|prefix| !prefix.is_empty())
            .map(str::to_owned);
        under.entry(*index).or_default().insert(prefix);
    }
    let mut more: Vec<(FileId, String)> = Vec::new();
    for (file, path) in &homeless {
        if placed.contains_key(file) {
            continue;
        }
        // Asked of the tree and not of `held`: a file this could not read
        // still came from somewhere.
        let Some(index) = trees
            .iter()
            .position(|(_, tree)| tree.entry(file).is_some())
        else {
            continue;
        };
        let Some(prefixes) = under.get(&index) else {
            continue;
        };
        let (Some(Some(prefix)), 1) = (prefixes.iter().next(), prefixes.len()) else {
            continue;
        };
        let to = format!("{prefix}/{path}");
        if vacant.contains_key(&to)
            && !taken.contains(to.as_str())
            && !more.iter().any(|(_, held)| *held == to)
        {
            more.push((*file, to));
        }
    }

    for (file, (_, to)) in placed {
        at.insert(file, to);
    }
    for (file, to) in more {
        at.insert(file, to);
    }
    Ok(())
}

/// What a commit with one parent changed, as the paths its record looks at.
///
/// Every path whose entry differs between the parent's tree and the commit's,
/// and both ends of every rename. A submodule is left out where it is the
/// only thing on either side of the change, because the folder holds nothing
/// for it and a path that answers to nothing is refused. Every link is in,
/// changed or not: historica's 0040 writes a link's target down by the file
/// it names, so a record that moves or drops a file has to look at whatever
/// points at it, and `record` refuses rather than guess which those are. The
/// whole folder where the commit changed nothing, or most of it, since looking
/// at it all is then the cheaper way to say the same.
fn touched(parent: &Tree, tree: &Tree, moves: &[(String, String)]) -> Result<Restriction, Error> {
    let file = |entry: Option<&crate::tree::Entry>| {
        entry.is_some_and(|entry| matches!(entry.content, crate::tree::Held::Bytes(_)))
    };
    let mut paths = BTreeSet::new();
    let changed = tree
        .iter()
        .filter(|(path, entry)| parent.get(path) != Some(entry))
        .map(|(path, _)| path);
    let gone = parent
        .iter()
        .filter(|(path, _)| tree.get(path).is_none())
        .map(|(path, _)| path);
    for path in changed.chain(gone) {
        if file(parent.get(path)) || file(tree.get(path)) {
            paths.insert(folder::path_of(path)?);
        }
    }
    for (from, to) in moves {
        paths.insert(from.clone());
        paths.insert(to.clone());
    }
    let changes_anything = !paths.is_empty();
    for (path, entry) in parent.iter().chain(tree.iter()) {
        if entry.mode == crate::stream::Mode::Symlink {
            paths.insert(folder::path_of(path)?);
        }
    }
    if !changes_anything || paths.len() * 4 > tree.len() {
        return Ok(Restriction::Everything);
    }
    Ok(Restriction::Paths(paths))
}

/// Refs as a note names them.
fn quoted(references: &BTreeSet<String>) -> String {
    references
        .iter()
        .map(|reference| format!("`{reference}`"))
        .collect::<Vec<_>>()
        .join(", ")
}

/// Decision 0011: narrow `current` to what a colocated store follows, and hand
/// back the branches and tags that stay in git.
///
/// The store follows the branch HEAD is on, every branch it already has a
/// bookmark for, and the tags those reach or it already names. Every other
/// branch, and every other tag, is another line of work: a worktree beside
/// this one, a branch an agent made, a release on a line not checked out. In a
/// store, any of them ahead of HEAD's branch would be the head that `record`,
/// `status` and `update` default to, and the folder holds HEAD's branch.
///
/// A HEAD on no branch follows everything, since there is no branch to say
/// which line is the folder's.
fn follow(
    repository: &Repository,
    store: &Store,
    current: &mut BTreeMap<String, Pointed>,
) -> Result<Option<BTreeMap<String, Pointed>>, Error> {
    let Some(head) = repository.head()? else {
        return Ok(None);
    };
    let named = |reference: &str, directory: &str| {
        reference
            .strip_prefix(directory)
            .is_some_and(|name| store.bookmark(name).is_some())
    };
    let followed: BTreeSet<String> = current
        .keys()
        .filter(|reference| **reference == head || named(reference, "refs/heads/"))
        .cloned()
        .collect();
    let mut reached = BTreeSet::new();
    for branch in &followed {
        reached.extend(repository.tags_reached_from(branch)?);
    }
    let staying: Vec<String> = current
        .keys()
        .filter(|reference| {
            (reference.starts_with("refs/heads/") && !followed.contains(*reference))
                || (reference.starts_with("refs/tags/")
                    && !reached.contains(*reference)
                    && !named(reference, "refs/tags/"))
        })
        .cloned()
        .collect();
    let mut stayed = BTreeMap::new();
    for reference in staying {
        if let Some(pointed) = current.remove(&reference) {
            stayed.insert(reference, pointed);
        }
    }
    Ok(Some(stayed))
}

/// git's ignore files that apply to the whole folder, lowest precedence first.
fn ignore_files(repository: &Repository, folder: &Path) -> Result<Vec<ignored::Source>, Error> {
    let read = |path: &Path, name: String, shared: bool| {
        ignored::Source::read(path, name, shared).map_err(|error| Error::io(path, error))
    };
    let mut sources = Vec::new();
    if let Some(global) = repository.excludes_file()? {
        sources.extend(read(&global, global.display().to_string(), false)?);
    }
    let exclude = repository.info_exclude()?;
    if let Some(mut source) = read(&exclude, ".git/info/exclude".to_owned(), false)? {
        // 0008's own line, which keeps the store out of git; historica's walk
        // already skips its own store directory.
        source.text = source
            .text
            .lines()
            .map(|line| if line.trim() == "/history/" { "" } else { line })
            .collect::<Vec<_>>()
            .join("\n");
        sources.push(source);
    }
    sources.extend(read(
        &folder.join(".gitignore"),
        ".gitignore".to_owned(),
        true,
    )?);
    Ok(sources)
}

/// Every tracked `.gitignore` below the root.
fn nested_ignore_files(tracked: &[String], folder: &Path) -> Result<Vec<ignored::Source>, Error> {
    let mut sources = Vec::new();
    for path in tracked {
        if !path.ends_with("/.gitignore") {
            continue;
        }
        let at = folder.join(path);
        sources.extend(
            ignored::Source::read(&at, path.clone(), true)
                .map_err(|error| Error::io(&at, error))?,
        );
    }
    Ok(sources)
}

/// What naming a bookmark did.
enum Named {
    New,
    Moved,
    Same,
}

/// The revision a bookmark stands at now, for the one kind that can move.
fn current_revision(history: &History, target: &Name) -> Option<RevisionId> {
    match target {
        Name::Change(change) => match history.change_state(change) {
            ChangeState::Resolved(revision) => Some(revision.id),
            _ => None,
        },
        Name::Revision(revision) => Some(*revision),
        Name::File(_) => None,
    }
}

/// Whether `ancestor` is `descendant` or lies on some path of parents above it.
fn descends(history: &History, descendant: RevisionId, ancestor: RevisionId) -> bool {
    let mut seen = BTreeSet::new();
    let mut pending = vec![descendant];
    while let Some(at) = pending.pop() {
        if at == ancestor {
            return true;
        }
        if !seen.insert(at) {
            continue;
        }
        if let Some(revision) = history.get(&at) {
            pending.extend(revision.parents.iter().copied());
        }
    }
    false
}

/// Where git keeps what it last fetched from each remote.
const REMOTES: &str = "refs/remotes/";

/// The directory a ref that is neither a branch nor a tag sits in, so that a
/// hundred remote-tracking refs are reported as `refs/remotes/` once.
fn elsewhere(reference: &str) -> String {
    match reference.rfind('/') {
        Some(at) => reference[..=at].to_owned(),
        None => reference.to_owned(),
    }
}

/// `Name <email>`, which is how both git and historica spell a person.
fn spell(person: &Person) -> String {
    format!(
        "{} <{}>",
        String::from_utf8_lossy(&person.name),
        String::from_utf8_lossy(&person.email)
    )
}

/// The stream's seconds-and-offset, as historica's timestamp.
///
/// Formatted in the offset the commit carried rather than in the converter's
/// own, because "when this was written, where it was written" is the fact git
/// recorded and resolving it to UTC would throw half of it away.
fn when(person: &Person) -> Result<Timestamp, Error> {
    let offset =
        jiff::tz::Offset::from_seconds(person.offset_minutes * 60).map_err(|_| Error::Time {
            seconds: person.seconds,
        })?;
    let moment = jiff::Timestamp::from_second(person.seconds).map_err(|_| Error::Time {
        seconds: person.seconds,
    })?;
    let spelled = moment
        .to_zoned(offset.to_time_zone())
        .strftime("%Y-%m-%dT%H:%M:%S%:z")
        .to_string();
    spelled.parse().map_err(|_| Error::Time {
        seconds: person.seconds,
    })
}

/// What is left of `path` after `prefix`, if `path` is at or beneath it.
fn under<'a>(path: &'a [u8], prefix: &[u8]) -> Option<&'a [u8]> {
    if path == prefix {
        return Some(&[]);
    }
    if path.len() > prefix.len() && path.starts_with(prefix) && path[prefix.len()] == b'/' {
        return Some(&path[prefix.len()..]);
    }
    None
}
