//! A whole history recorded into a filesystem that is not one.
//!
//! Decision 0025 claims the library reaches the folder only through
//! [`Filesystem`], and that the trait is small enough for somebody who is not
//! `std::fs` to implement. Neither half of that is checkable by reading the
//! source: the `bare` CI job proves the library *compiles* without `std::fs`,
//! and this proves it *works* without one.
//!
//! [`Memory`] below is the whole implementation — nine methods over two
//! `BTreeMap`s, with no path resolution, no links, and no cleverness — and
//! everything after it is a store driven through it end to end: init, record,
//! reopen, bookmark, check, prune. If the trait were the wrong shape, this
//! file is where that would show, because a test that has to reach around the
//! abstraction has found a hole in it.

/// The command line's [`historica::cache::Cache`], used here as the host a
/// test opens a caching store with: the library keeps no cache of its own.
#[path = "../cli/src/cli/cache/directory.rs"]
#[allow(dead_code)]
mod directory;
use directory::Directory;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::io;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::{Arc, Mutex};

use historica::core::{FileId, RevisionId};
use historica::format::{LinkTarget, Mode, RevisionDocument};
use historica::fs::{Entry, Filesystem, Kind};
use historica::record::{Clock as _, Platform, Recording, Restriction, record};
use historica::store::{Name, Placement, Severity, Store};
use historica::working::{Rule, Working};

// ---------------------------------------------------------------------------
// A filesystem made of two maps
// ---------------------------------------------------------------------------

/// Files and directories in memory, and nothing else.
///
/// Paths are the keys, exactly as they arrive. Nothing is canonicalised,
/// because nothing in the library asks for that — which is itself part of what
/// this file is checking.
#[derive(Debug, Default)]
struct Memory {
    held: Mutex<Held>,
}

#[derive(Debug, Default)]
struct Held {
    files: BTreeMap<PathBuf, Vec<u8>>,
    directories: BTreeSet<PathBuf>,
}

impl Memory {
    fn new() -> Arc<Self> {
        Arc::new(Self::default())
    }

    /// How many files are held, for the assertions that count them.
    fn count(&self) -> usize {
        self.held.lock().expect("the lock").files.len()
    }
}

fn missing(path: &Path) -> io::Error {
    io::Error::new(io::ErrorKind::NotFound, format!("{}", path.display()))
}

impl Filesystem for Memory {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        let held = self.held.lock().expect("the lock");
        held.files.get(path).cloned().ok_or_else(|| missing(path))
    }

    fn write(&self, path: &Path, bytes: &[u8]) -> io::Result<()> {
        let mut held = self.held.lock().expect("the lock");
        held.files.insert(path.to_path_buf(), bytes.to_vec());
        Ok(())
    }

    fn create_new(&self, path: &Path, bytes: &[u8]) -> io::Result<()> {
        let mut held = self.held.lock().expect("the lock");
        if held.files.contains_key(path) {
            return Err(io::Error::new(
                io::ErrorKind::AlreadyExists,
                format!("{}", path.display()),
            ));
        }
        held.files.insert(path.to_path_buf(), bytes.to_vec());
        Ok(())
    }

    fn create_directory(&self, path: &Path) -> io::Result<()> {
        let mut held = self.held.lock().expect("the lock");
        for ancestor in path.ancestors() {
            held.directories.insert(ancestor.to_path_buf());
        }
        Ok(())
    }

    fn entries(&self, path: &Path) -> io::Result<Vec<Entry>> {
        let held = self.held.lock().expect("the lock");
        if !held.directories.contains(path) {
            return Err(missing(path));
        }
        // Whatever sits directly under `path`, however it got there — a file
        // written into a directory nobody declared is still in that directory.
        let mut found = BTreeMap::new();
        let children = held
            .files
            .keys()
            .map(|file| (file, Kind::File))
            .chain(held.directories.iter().map(|dir| (dir, Kind::Directory)));
        for (candidate, kind) in children {
            if candidate == path {
                continue;
            }
            let Ok(relative) = candidate.strip_prefix(path) else {
                continue;
            };
            let mut components = relative.components();
            let Some(first) = components.next() else {
                continue;
            };
            let here = path.join(first);
            // Deeper than one level: the thing directly under `path` is the
            // directory on the way to it.
            let kind = if components.next().is_some() {
                Kind::Directory
            } else {
                kind
            };
            found.insert(here, kind);
        }
        // Returned in reverse, on purpose. The trait promises no order and the
        // library says it sorts what it needs sorted; a memory filesystem that
        // happened to be sorted would let a missing sort pass unnoticed.
        Ok(found
            .into_iter()
            .rev()
            .map(|(path, kind)| Entry { path, kind })
            .collect())
    }

    fn look(&self, path: &Path) -> io::Result<Option<Kind>> {
        let held = self.held.lock().expect("the lock");
        if held.files.contains_key(path) {
            return Ok(Some(Kind::File));
        }
        if held.directories.contains(path) {
            return Ok(Some(Kind::Directory));
        }
        Ok(None)
    }

    fn rename(&self, from: &Path, to: &Path) -> io::Result<()> {
        let mut held = self.held.lock().expect("the lock");
        let bytes = held.files.remove(from).ok_or_else(|| missing(from))?;
        held.files.insert(to.to_path_buf(), bytes);
        Ok(())
    }

    fn remove_file(&self, path: &Path) -> io::Result<()> {
        let mut held = self.held.lock().expect("the lock");
        held.files
            .remove(path)
            .map(|_| ())
            .ok_or_else(|| missing(path))
    }

    fn remove_directory(&self, path: &Path) -> io::Result<()> {
        let mut held = self.held.lock().expect("the lock");
        if !held.directories.contains(path) {
            return Err(missing(path));
        }
        let occupied = held
            .files
            .keys()
            .chain(held.directories.iter())
            .any(|held| held != path && held.starts_with(path));
        if occupied {
            // What `rmdir` says, and what `arrange` and `prune` read as "stop
            // tidying upwards, this one holds something".
            return Err(io::Error::new(
                io::ErrorKind::DirectoryNotEmpty,
                format!("{}", path.display()),
            ));
        }
        held.directories.remove(path);
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// A history, in it
// ---------------------------------------------------------------------------

/// A store over the map. `Arc<Memory>` is a `Filesystem` because a smart
/// pointer to one is — which is also what makes `Store<Arc<dyn Filesystem>>`
/// available to anyone who wants to choose a filesystem at run time.
type MemoryStore = Store<Arc<Memory>>;

const ROOT: &str = "/nowhere";
/// Where a caching store keeps what it has read: somewhere the host owns,
/// outside the store and the folder both (decision 0078).
const CACHE: &str = "/caches/nowhere";
const AUTHOR: &str = "Adam Harris <adam@example.com>";

/// Put a file in the working copy, which here is just the map.
fn put(memory: &Memory, path: &str, contents: &str) {
    let path = Path::new(ROOT).join(path);
    if let Some(parent) = path.parent() {
        memory.create_directory(parent).expect("a directory");
    }
    memory.write(&path, contents.as_bytes()).expect("a file");
}

fn record_folder(
    memory: &Arc<Memory>,
    store: &mut MemoryStore,
    parents: Vec<RevisionId>,
    message: &str,
) -> RevisionId {
    let mut platform = Platform;
    let working = Working::read_on(memory.clone(), Path::new(ROOT), store.skipped())
        .expect("the folder in memory");
    record(
        store,
        &working,
        &Recording {
            parents,
            author: AUTHOR.to_owned(),
            when: platform.now().expect("a clock"),
            message: message.to_owned(),
            moves: Vec::new(),
            at: Vec::new(),
            accepted: BTreeSet::new(),
            taking: std::collections::BTreeMap::new(),
            only: Restriction::Everything,
            kinds: Default::default(),
            extensions: Default::default(),
        },
        &mut platform,
    )
    .expect("recording")
    .revision
}

fn history() -> (Arc<Memory>, MemoryStore, RevisionId, RevisionId) {
    let memory = Memory::new();
    memory
        .create_directory(Path::new(ROOT))
        .expect("the working copy");
    let mut store =
        Store::init_on(memory.clone(), Path::new(ROOT).join("history")).expect("a new store");

    put(&memory, "notes.md", "First thought.\n");
    put(&memory, "docs/plan.md", "One: begin.\n");
    let first = record_folder(&memory, &mut store, Vec::new(), "Start a journal");

    put(&memory, "notes.md", "First thought.\nA second one.\n");
    let second = record_folder(&memory, &mut store, vec![first], "A second thought");

    (memory, store, first, second)
}

#[test]
fn a_history_is_recorded_and_read_back_with_no_filesystem_at_all() {
    let (memory, store, first, second) = history();

    assert_eq!(store.len(), 2, "two revisions");
    assert!(store.holds(&first) && store.holds(&second));

    // Every byte of it is in the map and nowhere else — including the header
    // and the note `init` writes into `skipped/`.
    assert!(memory.count() >= 4, "held {} files", memory.count());
    assert!(
        !Path::new(ROOT).exists(),
        "`/nowhere` is not a place on this machine, and nothing created it"
    );

    // Reopening reads the documents back out of the map, by digest, with the
    // graph rebuilt from what the documents themselves say.
    let reopened = Store::open_on(memory.clone(), store.root()).expect("reopening from memory");
    assert_eq!(reopened.len(), 2);
    let history = reopened.history();
    assert_eq!(history.childless(), BTreeSet::from([second]));

    // And the content materialises, which is the whole stack — walk, payload
    // index, replay, merge — over a filesystem that is two maps.
    let tree = reopened.tree(&second).expect("a tree");
    let mut paths: Vec<&str> = tree.files().map(|(_, path)| path).collect();
    paths.sort_unstable();
    assert_eq!(paths, ["docs/plan.md", "notes.md"]);
}

#[test]
fn the_directories_a_path_needs_are_made_in_memory_too() {
    let (memory, _store, _first, _second) = history();
    let held = memory.held.lock().expect("the lock");

    // Decision 0018 files a path as a path, and `create_directory` is what the
    // writer asks for on the way. `docs/plan.md` is filed under `docs/`, in a
    // filesystem that only has directories because it was told to make them.
    let filed: Vec<&PathBuf> = held
        .files
        .keys()
        .filter(|path| path.to_string_lossy().contains("/operations/"))
        .collect();
    assert!(
        filed
            .iter()
            .any(|path| path.to_string_lossy().contains("/docs/")),
        "an operation document should be filed under `docs/`: {filed:?}"
    );
}

#[test]
fn a_bookmark_and_the_skipped_rules_survive_a_reopen() {
    let (memory, mut store, _first, second) = history();

    store
        .set_name("main", Name::Revision(second))
        .expect("a bookmark");
    let rule = Rule::parse("skip build.log").expect("a rule");
    let written = store.add_skipped(&[rule]).expect("a rule");
    assert_eq!(written, vec!["build.log.txt".to_owned()]);

    let reopened = Store::open_on(memory.clone(), store.root()).expect("reopening");
    assert_eq!(reopened.name("main"), Some(Name::Revision(second)));
    assert!(
        reopened.skipped().skips("build.log"),
        "the written rule should be read back"
    );
}

#[test]
fn check_reports_a_healthy_store_it_never_touched_a_disk_to_read() {
    let (memory, store, _first, _second) = history();

    let report = Store::check_on(memory.as_ref(), store.root());
    let errors: Vec<String> = report
        .findings()
        .iter()
        .filter(|finding| finding.severity() == Severity::Error)
        .map(|finding| finding.to_string())
        .collect();
    assert!(errors.is_empty(), "a store recorded cleanly: {errors:?}");
}

#[test]
fn pruning_removes_files_from_the_map_and_tidies_what_it_empties() {
    let (memory, mut store, first, _second) = history();

    // A revision written and then not referenced by anything: prune is
    // decision 0013's, and what it removes here is entries in a `BTreeMap`.
    let orphan = store
        .insert_operation(&historica::format::OperationDocument {
            forgets: None,
            result: None,
            // A document with an operation in it, because a document with
            // none is not one the format parses — and prune reads what the
            // directory holds rather than what this process remembers
            // inserting.
            operations: vec![historica::format::Operation::insert(
                0,
                [historica::format::Item::line("nothing names this")],
            )],
        })
        .expect("an operation document nothing names");
    assert!(store.operation(&orphan).unwrap().is_some());

    let before = memory.count();
    let pruned = store.prune().expect("pruning");
    assert!(
        pruned.operations.contains(&orphan),
        "the unreferenced document should go: {pruned:?}"
    );
    assert!(memory.count() < before, "a file left the map");

    // And the store still reads, with the history untouched.
    let reopened = Store::open_on(memory.clone(), store.root()).expect("reopening after pruning");
    assert_eq!(reopened.len(), 2);
    assert!(reopened.holds(&first));
}

#[test]
fn create_new_is_what_makes_two_writers_of_one_revision_agree() {
    let memory = Memory::new();
    let path = Path::new("/nowhere/once.txt");
    memory
        .create_directory(Path::new("/nowhere"))
        .expect("a directory");

    memory.create_new(path, b"first").expect("the first write");
    let again = memory
        .create_new(path, b"second")
        .expect_err("the second must be refused");
    assert_eq!(again.kind(), io::ErrorKind::AlreadyExists);
    assert_eq!(memory.read(path).expect("the file"), b"first");
}

#[test]
fn arranging_gives_a_folder_readable_names_without_a_folder() {
    let (memory, store, _first, _second) = history();

    // Recording already writes readable names — decision 0019 — so a store
    // this tool wrote has nothing to arrange, and that is the first claim.
    let settled = store.arrangement(Placement::Kept).expect("a plan");
    assert!(
        settled.is_empty(),
        "a store written by `record` is already arranged: {:?}",
        settled.renames
    );

    // Now the digest-named store 0003 says is equally legal. Rewrite every
    // file in `operations/` under its own digest, which is the default writer
    // and the least readable thing a correct store can be.
    let scattered: Vec<PathBuf> = {
        let held = memory.held.lock().expect("the lock");
        held.files
            .keys()
            .filter(|path| path.to_string_lossy().contains("/operations/"))
            .cloned()
            .collect()
    };
    assert!(!scattered.is_empty());
    let operations = Path::new(ROOT).join("history").join("operations");
    for path in &scattered {
        let bytes = memory.read(path).expect("a file");
        let mut digest = format!("{:x?}", bytes.len());
        digest.push_str(&path.to_string_lossy().len().to_string());
        memory.remove_file(path).expect("moving it aside");
        memory
            .write(&operations.join(&digest), &bytes)
            .expect("a digest name");
    }

    let mut store = Store::open_on(memory.clone(), store.root()).expect("reopening the flat store");
    let plan = store.arrangement(Placement::Kept).expect("a plan");
    assert_eq!(
        plan.renames.len(),
        scattered.len(),
        "every flattened file should have somewhere to go"
    );

    let done = store.arrange(Placement::Kept).expect("arranging");
    assert_eq!(done.renames, plan.renames, "the plan is what was done");

    // Decision 0018: the name of a thing is the path, as directories. The
    // entry two revisions down is filed under a folder called `docs`.
    let held = memory.held.lock().expect("the lock");
    let names: Vec<String> = held
        .files
        .keys()
        .filter(|path| path.starts_with(&operations))
        .map(|path| {
            path.strip_prefix(&operations)
                .expect("under operations")
                .to_string_lossy()
                .into_owned()
        })
        .collect();
    assert!(
        names.iter().any(|name| name.contains("docs/plan.md")),
        "the entry belongs under its own path: {names:?}"
    );
    assert!(
        names.iter().all(|name| name.contains('/')),
        "everything is filed under the revision that named it: {names:?}"
    );
    drop(held);

    // And arranging an arranged store moves nothing, in memory as on disk —
    // under either placement, since `operations/` is filed the same way by
    // both and the revisions here never left their month.
    assert!(store.arrange(Placement::Kept).expect("again").is_empty());
    assert!(
        store
            .arrange(Placement::Refiled)
            .expect("and refiling")
            .is_empty()
    );
}

// ---------------------------------------------------------------------------
// The capability the type parameter buys

/// A filesystem with no executable bit must never record one changing.
///
/// Decision 0034's safety property, and the reason `Filesystem::executable`
/// answers `Option<bool>` rather than `bool`. `Memory` models no modes, so it
/// takes the default and says `None`. A recorder that read that as `false`
/// would state `mode <file> plain` for every executable file in the history,
/// and a person's two machines would then take turns flipping the bit off and
/// on, each recording a change the other had to undo.
#[test]
fn a_filesystem_that_models_no_modes_records_none_and_erases_none() {
    let memory = Memory::new();
    memory
        .create_directory(Path::new(ROOT))
        .expect("the working copy");
    let mut store =
        Store::init_on(memory.clone(), Path::new(ROOT).join("history")).expect("a new store");

    put(&memory, "run.sh", "#!/bin/sh\necho hi\n");
    let root = record_folder(&memory, &mut store, Vec::new(), "a script");

    // The map has no such bit, and says so rather than guessing.
    assert_eq!(
        memory
            .executable(&Path::new(ROOT).join("run.sh"))
            .expect("asking is not an error"),
        None
    );

    // Somebody else's machine, which could see the bit, recorded it.
    let held = store
        .get(&root)
        .expect("readable")
        .expect("the root")
        .clone();
    let file = *held.added.keys().next().expect("the script");
    let runnable = RevisionDocument {
        change: "kxryzmorwlvtnsqpkzmuprys".parse().expect("a change ID"),
        parents: BTreeSet::from([root]),
        supersedes: BTreeSet::new(),
        author: AUTHOR.to_owned(),
        when: held.when.clone(),
        revised_by: None,
        revised: None,
        added: BTreeMap::new(),
        moved: BTreeMap::new(),
        modes: BTreeMap::from([(file, Mode::Executable)]),
        links: BTreeMap::new(),
        dropped: BTreeSet::new(),
        edited: BTreeMap::new(),
        text: BTreeMap::new(),
        bytes: BTreeMap::new(),
        sizes: BTreeMap::new(),
        extensions: BTreeMap::new(),
        message: "make it runnable".to_owned(),
    };
    let runnable = store.insert(&runnable).expect("writing the revision");
    assert_eq!(
        store.tree(&runnable).expect("the tree").mode(&file),
        Some(Mode::Executable)
    );

    // Now record an ordinary edit here, where the bit cannot be seen. What
    // the folder cannot observe, it must not state.
    put(&memory, "run.sh", "#!/bin/sh\necho there\n");
    let after = record_folder(&memory, &mut store, vec![runnable], "edit the script");
    let document = store.get(&after).expect("readable").expect("the edit");
    assert!(
        document.modes.is_empty(),
        "a folder that cannot see the bit stated one: {:?}",
        document.modes
    );
    assert_eq!(
        store.tree(&after).expect("the tree").mode(&file),
        Some(Mode::Executable),
        "the recorded bit survived a machine that cannot see it"
    );
    assert!(Store::check_on(memory.as_ref(), Path::new(ROOT).join("history")).is_ok());
}

/// A folder with no links refuses the update, naming the links and the reason.
///
/// Decision 0040's other half. `Memory` models no links, so `link_target`
/// takes the default and answers `Ok(None)` — which the contract reserves for
/// exactly that, so one question settles it. Writing a plain file holding the
/// target would invent content no revision stated, which is what git's
/// `core.symlinks=false` does and then explains forever; skipping it silently
/// would leave a folder half-holding a head, which decision 0030 refuses. So
/// it refuses, whole, and says which files and why.
#[test]
fn a_folder_that_models_no_links_refuses_rather_than_inventing_one() {
    let memory = Memory::new();
    memory
        .create_directory(Path::new(ROOT))
        .expect("the working copy");
    let mut store =
        Store::init_on(memory.clone(), Path::new(ROOT).join("history")).expect("a new store");

    put(&memory, "2026/july.md", "July\n");
    let root = record_folder(&memory, &mut store, Vec::new(), "a month");

    // The map has no such thing, and says so rather than guessing.
    assert_eq!(
        memory
            .link_target(&Path::new(ROOT).join("2026/july.md"))
            .expect("asking is not an error"),
        None
    );

    // Somebody else's machine, which has links, recorded one.
    let held = store
        .get(&root)
        .expect("readable")
        .expect("the root")
        .clone();
    let month = *held.added.keys().next().expect("the month");
    let current: FileId = "lqxstvnmpkwyzrolvtsqnkxm".parse().expect("a file ID");
    let linked = RevisionDocument {
        change: "kxryzmorwlvtnsqpkzmuprys".parse().expect("a change ID"),
        parents: BTreeSet::from([root]),
        supersedes: BTreeSet::new(),
        author: AUTHOR.to_owned(),
        when: held.when.clone(),
        revised_by: None,
        revised: None,
        added: BTreeMap::from([(current, "current".to_owned())]),
        moved: BTreeMap::new(),
        modes: BTreeMap::new(),
        links: BTreeMap::from([(current, LinkTarget::Reference(month))]),
        dropped: BTreeSet::new(),
        edited: BTreeMap::new(),
        text: BTreeMap::new(),
        bytes: BTreeMap::new(),
        sizes: BTreeMap::new(),
        extensions: BTreeMap::new(),
        message: "point at the month".to_owned(),
    };
    let linked = store.insert(&linked).expect("writing the revision");
    assert_eq!(
        store.tree(&linked).expect("the tree").target(&current),
        Some(&LinkTarget::Reference(month))
    );

    let working = Working::read_on(memory.clone(), Path::new(ROOT), store.skipped())
        .expect("the working copy");
    let refused = historica::update::plan(
        &store,
        &working,
        Path::new(ROOT),
        &linked,
        &historica::following::Following::Everything,
    )
    .expect_err("a folder with no links cannot hold this tree");
    let said = refused.to_string();
    assert!(said.contains("current"), "{said}: it names the link");
    assert!(
        said.contains("cannot hold a symbolic link"),
        "{said}: and the reason"
    );

    // Nothing was written, and nothing was invented in its place.
    assert_eq!(
        memory
            .look(&Path::new(ROOT).join("current"))
            .expect("asking is not an error"),
        None
    );
}

// ---------------------------------------------------------------------------
// Decision 0043's capability, declined and taken
// ---------------------------------------------------------------------------

/// The same two maps, with a modification time and a read counter.
///
/// `Memory` above models no [`Stamp`], so it takes the default and says
/// `None` — which is the case decision 0043 has to lose nothing on, and the
/// case the tests before this one have been exercising all along. This one
/// models one: a tick that advances on every write, which is what a
/// modification time is for the purpose the catalogue puts it to. Between the
/// two, the same history is recorded and described with the capability and
/// without it, and the reads are counted so that "the folder was not read
/// again" is an assertion rather than a stopwatch.
struct Stamped {
    held: Arc<Memory>,
    /// A tick per write. Nanoseconds, so that the times are far enough apart
    /// for a real filesystem's granularity to be irrelevant to the test.
    ticks: Mutex<u64>,
    times: Mutex<BTreeMap<PathBuf, std::time::SystemTime>>,
    reads: Mutex<BTreeMap<PathBuf, usize>>,
    listings: Mutex<BTreeMap<PathBuf, usize>>,
}

impl Stamped {
    fn new() -> Arc<Self> {
        Arc::new(Self {
            held: Memory::new(),
            ticks: Mutex::new(0),
            times: Mutex::new(BTreeMap::new()),
            reads: Mutex::new(BTreeMap::new()),
            listings: Mutex::new(BTreeMap::new()),
        })
    }

    /// Stamp a path with the next tick, as writing to it does.
    fn touch(&self, path: &Path) {
        let mut ticks = self.ticks.lock().expect("the lock");
        *ticks += 1;
        self.times.lock().expect("the lock").insert(
            path.to_path_buf(),
            std::time::SystemTime::UNIX_EPOCH + std::time::Duration::from_nanos(*ticks),
        );
    }

    /// Stamp `path` and every directory under it, as a filesystem does a
    /// directory something was added to or removed from. A write here does
    /// not, so that the tests written before a directory's stamp meant
    /// anything still see none; the tests it means something to say when.
    fn touch_directories(&self, path: &str) {
        let mut pending = vec![Path::new(ROOT).join(path)];
        while let Some(next) = pending.pop() {
            for entry in self.held.entries(&next).expect("a directory") {
                if entry.kind == Kind::Directory {
                    pending.push(entry.path);
                }
            }
            self.touch(&next);
        }
    }

    /// How many times a directory at or under `path` has been listed.
    fn listings_under(&self, path: &str) -> usize {
        let path = Path::new(ROOT).join(path);
        self.listings
            .lock()
            .expect("the lock")
            .iter()
            .filter(|(listed, _)| listed.starts_with(&path))
            .map(|(_, count)| count)
            .sum()
    }

    /// How many times one path has been read.
    fn reads_of(&self, path: &str) -> usize {
        let path = Path::new(ROOT).join(path);
        *self
            .reads
            .lock()
            .expect("the lock")
            .get(&path)
            .unwrap_or(&0)
    }
}

impl Filesystem for Stamped {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        *self
            .reads
            .lock()
            .expect("the lock")
            .entry(path.to_path_buf())
            .or_default() += 1;
        self.held.read(path)
    }
    fn write(&self, path: &Path, bytes: &[u8]) -> io::Result<()> {
        self.held.write(path, bytes)?;
        self.touch(path);
        Ok(())
    }
    fn create_new(&self, path: &Path, bytes: &[u8]) -> io::Result<()> {
        self.held.create_new(path, bytes)?;
        self.touch(path);
        Ok(())
    }
    fn create_directory(&self, path: &Path) -> io::Result<()> {
        self.held.create_directory(path)
    }
    fn entries(&self, path: &Path) -> io::Result<Vec<Entry>> {
        *self
            .listings
            .lock()
            .expect("the lock")
            .entry(path.to_path_buf())
            .or_default() += 1;
        self.held.entries(path)
    }
    fn look(&self, path: &Path) -> io::Result<Option<Kind>> {
        self.held.look(path)
    }
    fn rename(&self, from: &Path, to: &Path) -> io::Result<()> {
        self.held.rename(from, to)?;
        self.touch(to);
        Ok(())
    }
    fn remove_file(&self, path: &Path) -> io::Result<()> {
        self.held.remove_file(path)
    }
    fn remove_directory(&self, path: &Path) -> io::Result<()> {
        self.held.remove_directory(path)
    }
    fn stamp(&self, path: &Path) -> io::Result<Option<historica::fs::Stamp>> {
        // Straight out of the map, and deliberately not through `read` above:
        // asking a directory what it already knows is not a read, which is the
        // whole of what this capability is for.
        let Some(modified) = self.times.lock().expect("the lock").get(path).copied() else {
            return Ok(None);
        };
        // A directory has a time here only where a test gave it one
        // ([`Stamped::touch_directories`]), and no bytes to count.
        let size = match self.held.read(path) {
            Ok(bytes) => bytes.len() as u64,
            Err(_) if self.held.look(path)? == Some(Kind::Directory) => 0,
            Err(error) => return Err(error),
        };
        Ok(Some(historica::fs::Stamp { size, modified }))
    }
}

/// Describe the folder, and say what recording it would state.
fn describe<F: Filesystem>(
    store: &Store<F>,
    working: &Working<F>,
    parents: Vec<RevisionId>,
) -> String {
    let surveyed = historica::record::survey(
        store,
        working,
        &parents,
        &[],
        &[],
        &Restriction::Everything,
        &Default::default(),
    )
    .expect("surveying the folder");
    format!(
        "added {:?} dropped {:?} edited {:?} modes {:?}",
        surveyed.added,
        surveyed.dropped.values().collect::<Vec<_>>(),
        surveyed.edited.keys().collect::<Vec<_>>(),
        surveyed.modes,
    )
}

/// A folder nobody has touched is described without being read again.
///
/// Decision 0043's whole claim, made countable. The first survey hashes the
/// photograph because nothing has ever said what it holds; the second is
/// answered out of `working.txt` in the cache directory, because the directory reports
/// the same size and the same modification time it reported then — and reports
/// them without the file being opened.
#[test]
fn a_folder_nobody_has_touched_is_not_read_a_second_time() {
    let files = Stamped::new();
    files
        .create_directory(Path::new(ROOT))
        .expect("the working copy");
    let mut store =
        Store::init_on(files.clone(), Path::new(ROOT).join("history")).expect("a new store");

    // A file of bytes, which is the case that costs: 0017 stores it whole, so
    // "has it changed" used to be both copies of it read and compared.
    let photograph = Path::new(ROOT).join("photo.png");
    files
        .write(&photograph, &[0u8, 1, 2, 0, 255, 3])
        .expect("a picture");
    let root = record_at(&files, &mut store, Vec::new(), "a picture");

    let working = Working::read_caching_on(
        files.clone(),
        Path::new(ROOT),
        store.skipped(),
        &Directory::on(files.clone(), CACHE),
    )
    .expect("the folder in memory");
    let first = describe(&store, &working, vec![root]);
    let reads = files.reads_of("photo.png");
    assert!(reads > 0, "the first pass has to read it");
    // The store here keeps nothing, so nothing hands the folder's catalogue to
    // the host but the host: a survey keeps it where the store keeps its own.
    working.remember(&Directory::on(files.clone(), CACHE));

    let working = Working::read_caching_on(
        files.clone(),
        Path::new(ROOT),
        store.skipped(),
        &Directory::on(files.clone(), CACHE),
    )
    .expect("the folder again");
    assert_eq!(describe(&store, &working, vec![root]), first);
    assert_eq!(
        files.reads_of("photo.png"),
        reads,
        "the second pass read a file the directory said nobody had written to"
    );

    // And a file somebody *has* written to is read, whatever the catalogue
    // says about it, because the stamp it was catalogued under is gone.
    files
        .write(&photograph, &[0u8, 1, 2, 0, 255, 4])
        .expect("editing the picture");
    let working = Working::read_caching_on(
        files.clone(),
        Path::new(ROOT),
        store.skipped(),
        &Directory::on(files.clone(), CACHE),
    )
    .expect("the folder once more");
    let said = describe(&store, &working, vec![root]);
    assert!(said.contains("edited [\"photo.png\"]"), "{said}");
    assert!(files.reads_of("photo.png") > reads);
}

/// A filesystem that reports no stamp keeps every answer and none of the
/// saving.
///
/// The other half of the same claim, and the reason both new methods are
/// defaulted: `Memory` models neither, so it reads the folder on every command
/// exactly as it did before decision 0043 — and says the same things about it
/// as the filesystem that models both. Nothing about correctness may turn on a
/// capability a host does not have.
#[test]
fn a_filesystem_that_reports_no_stamp_answers_alike_and_writes_no_catalogue() {
    let plain = Memory::new();
    plain
        .create_directory(Path::new(ROOT))
        .expect("the working copy");
    let mut store =
        Store::init_on(plain.clone(), Path::new(ROOT).join("history")).expect("a new store");
    put(&plain, "notes.md", "First thought.\n");
    plain
        .write(&Path::new(ROOT).join("photo.png"), &[0u8, 1, 2, 0, 255, 3])
        .expect("a picture");
    let root = record_folder(&plain, &mut store, Vec::new(), "a journal and a picture");

    assert_eq!(
        plain
            .stamp(&Path::new(ROOT).join("photo.png"))
            .expect("asking is not an error"),
        None,
        "a filesystem with nothing to report must say so rather than guess"
    );

    let working = Working::read_caching_on(
        plain.clone(),
        Path::new(ROOT),
        store.skipped(),
        &Directory::on(plain.clone(), CACHE),
    )
    .expect("the folder in memory");
    let said = describe(&store, &working, vec![root]);
    // Twice, because a folder that reads the same twice is the property, and
    // because the second pass is where a catalogue would have been consulted.
    let working = Working::read_caching_on(
        plain.clone(),
        Path::new(ROOT),
        store.skipped(),
        &Directory::on(plain.clone(), CACHE),
    )
    .expect("the folder again");
    assert_eq!(describe(&store, &working, vec![root]), said);
    assert!(said.contains("edited []"), "nothing differs: {said}");

    // And nothing was written to the cache about a folder nothing can be
    // believed about: a catalogue no reader could ever check is a file with no
    // reason to exist.
    let held = plain.held.lock().expect("the lock");
    assert!(
        !held
            .files
            .contains_key(&Path::new(CACHE).join("working.txt")),
        "a filesystem that reports no stamp wrote a catalogue anyway"
    );
}

/// The same as `record_folder`, for a filesystem that is not `Memory`.
fn record_at<F: Filesystem + Clone, C: historica::cache::Cache>(
    files: &F,
    store: &mut Store<F, C>,
    parents: Vec<RevisionId>,
    message: &str,
) -> RevisionId {
    let mut platform = Platform;
    let working =
        Working::read_on(files.clone(), Path::new(ROOT), store.skipped()).expect("the folder");
    record(
        store,
        &working,
        &Recording {
            parents,
            author: AUTHOR.to_owned(),
            when: platform.now().expect("a clock"),
            message: message.to_owned(),
            moves: Vec::new(),
            at: Vec::new(),
            accepted: BTreeSet::new(),
            taking: std::collections::BTreeMap::new(),
            only: Restriction::Everything,
            kinds: Default::default(),
            extensions: Default::default(),
        },
        &mut platform,
    )
    .expect("recording")
    .revision
}

// ---------------------------------------------------------------------------

/// A filesystem that is `!Send`, `!Sync`, and not `Debug`.
///
/// This is the shape a host's handle actually arrives in — a Swift object
/// behind an FFI pointer, a `JsValue` on a single-threaded WASM target. Under
/// an `Arc<dyn Filesystem>` the trait would have had to require all three, and
/// a host in this position would have had to write `unsafe impl Send` to be
/// allowed in at all. Here it is an ordinary `F`, and the store it makes has
/// exactly the capabilities it does.
struct Awkward {
    held: Rc<Memory>,
    reads: Cell<usize>,
}

impl Filesystem for Awkward {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.reads.set(self.reads.get() + 1);
        self.held.read(path)
    }
    fn write(&self, path: &Path, bytes: &[u8]) -> io::Result<()> {
        self.held.write(path, bytes)
    }
    fn create_new(&self, path: &Path, bytes: &[u8]) -> io::Result<()> {
        self.held.create_new(path, bytes)
    }
    fn create_directory(&self, path: &Path) -> io::Result<()> {
        self.held.create_directory(path)
    }
    fn entries(&self, path: &Path) -> io::Result<Vec<Entry>> {
        self.held.entries(path)
    }
    fn look(&self, path: &Path) -> io::Result<Option<Kind>> {
        self.held.look(path)
    }
    fn rename(&self, from: &Path, to: &Path) -> io::Result<()> {
        self.held.rename(from, to)
    }
    fn remove_file(&self, path: &Path) -> io::Result<()> {
        self.held.remove_file(path)
    }
    fn remove_directory(&self, path: &Path) -> io::Result<()> {
        self.held.remove_directory(path)
    }
}

#[test]
fn a_filesystem_that_is_neither_send_sync_nor_debug_still_makes_a_store() {
    let files = Awkward {
        held: Rc::new(Memory::default()),
        reads: Cell::new(0),
    };
    files
        .create_directory(Path::new(ROOT))
        .expect("the working copy");

    let store =
        Store::init_on(files, Path::new(ROOT).join("history")).expect("a store over a handle");
    assert!(store.is_empty());

    // It really read through it: `init` opens the store it has just written.
    assert!(store.filesystem().reads.get() > 0);
}

#[test]
fn the_disk_store_keeps_every_capability_it_had() {
    // The derives are conditional on `F`, so this is the assertion that the
    // ordinary case lost nothing when the filesystem became a parameter.
    fn is_send<T: Send>() {}
    fn is_clone<T: Clone>() {}
    fn is_debug<T: std::fmt::Debug>() {}

    is_send::<Store<historica::fs::Disk>>();
    is_clone::<Store<historica::fs::Disk>>();
    is_debug::<Store<historica::fs::Disk>>();

    is_send::<historica::working::Working<historica::fs::Disk>>();
    is_clone::<historica::working::Working<historica::fs::Disk>>();
}

/// Decision 0030 over decision 0025: the folder catches up to a head through
/// the trait, so a host holding its documents in maps — or an iCloud folder —
/// updates them the way a person at a terminal does.
#[test]
fn the_folder_updates_in_memory_too() {
    let (memory, store, _first, second) = history();

    // Stand the folder at the first revision by hand — every byte recorded —
    // and leave a stray beside it that nothing has recorded.
    put(&memory, "notes.md", "First thought.\n");
    put(&memory, "stray.md", "unrecorded\n");

    let working = Working::read_on(memory.clone(), Path::new(ROOT), store.skipped())
        .expect("the folder in memory");
    let plan = historica::update::plan(
        &store,
        &working,
        Path::new(ROOT),
        &second,
        &historica::following::Following::Everything,
    )
    .expect("a plan");
    assert_eq!(plan.writes.len(), 1, "one file differs");
    let applied = historica::update::apply(&store, &working, Path::new(ROOT), &plan)
        .expect("applying the plan");
    assert_eq!(applied.wrote, ["notes.md"]);
    assert!(applied.left.is_empty() && applied.folded.is_empty());
    assert_eq!(
        memory
            .read(&Path::new(ROOT).join("notes.md"))
            .expect("the file"),
        b"First thought.\nA second one.\n"
    );
    assert_eq!(
        memory
            .read(&Path::new(ROOT).join("stray.md"))
            .expect("still here"),
        b"unrecorded\n",
        "a stray unrecorded file is not update's to touch"
    );

    // Unrecorded bytes at a path the head holds refuse the whole update.
    put(&memory, "notes.md", "an unrecorded edit\n");
    let working = Working::read_on(memory.clone(), Path::new(ROOT), store.skipped())
        .expect("the folder in memory");
    let refused = historica::update::plan(
        &store,
        &working,
        Path::new(ROOT),
        &second,
        &historica::following::Following::Everything,
    );
    assert!(matches!(
        refused,
        Err(historica::update::UpdateError::Refused { .. })
    ));
}

/// Decision 0025's per-file rule, held through the trait's own guard:
/// `Filesystem::write_if` is handed what the plan saw, and a file that moved
/// between the plan's look and the apply is left where it stands and
/// reported — not written over, and not an error. `Memory` takes the trait's
/// default, so this is the read-compare-write every host that declines the
/// capability performs.
#[test]
fn a_file_that_moved_between_plan_and_apply_is_left_and_reported() {
    let (memory, store, _first, second) = history();

    // The folder stands at the first revision, every byte recorded.
    put(&memory, "notes.md", "First thought.\n");
    let working = Working::read_on(memory.clone(), Path::new(ROOT), store.skipped())
        .expect("the folder in memory");
    let plan = historica::update::plan(
        &store,
        &working,
        Path::new(ROOT),
        &second,
        &historica::following::Following::Everything,
    )
    .expect("a plan");
    assert_eq!(plan.writes.len(), 1, "one file differs");

    // The race: an edit lands after the plan looked and before apply does.
    put(&memory, "notes.md", "work the plan never saw\n");

    let applied = historica::update::apply(&store, &working, Path::new(ROOT), &plan)
        .expect("applying the plan");
    assert!(applied.wrote.is_empty(), "{applied:?}");
    assert_eq!(
        applied.left,
        [(
            "notes.md".to_owned(),
            "it changed underneath the update".to_owned()
        )]
    );
    assert_eq!(
        memory
            .read(&Path::new(ROOT).join("notes.md"))
            .expect("still here"),
        b"work the plan never saw\n",
        "a raced edit is not update's to clobber"
    );
}

/// A read places a digest without asking what the directory holds.
///
/// Decision 0036 believed a catalogue only once a walk had proved the set of
/// paths it names is the set the directory holds, and every content command
/// paid for that walk. A lookup does not need the proof: the catalogue says
/// where to look, the reader hashes what it finds there, and a catalogue that
/// is wrong costs the pass every reader already falls back to. So the walk is
/// what an *absence* costs, and this is the presence.
#[test]
fn a_content_read_does_not_list_the_directory_the_catalogue_places_it_in() {
    let files = Stamped::new();
    files
        .create_directory(Path::new(ROOT))
        .expect("the working copy");
    let mut store =
        Store::init_on(files.clone(), Path::new(ROOT).join("history")).expect("a new store");
    files
        .write(&Path::new(ROOT).join("notes.md"), b"First thought.\n")
        .expect("a journal");
    let root = record_at(&files, &mut store, Vec::new(), "a journal");
    files
        .write(
            &Path::new(ROOT).join("notes.md"),
            b"First thought.\nSecond thought.\n",
        )
        .expect("a second thought");
    let second = record_at(&files, &mut store, vec![root], "a second thought");
    let file = *store
        .tree(&second)
        .expect("a tree")
        .files()
        .next()
        .expect("the file")
        .0;

    // One read first, for the answer to compare against, and to catalogue
    // what a store that cached nothing recorded.
    let opened = Store::open_caching_on(
        files.clone(),
        Path::new(ROOT).join("history"),
        Some(Directory::on(files.clone(), CACHE)),
    )
    .expect("the store");
    let first = opened.content(&second, &file).expect("the content");
    drop(opened);

    let listings = files.listings_under("history/operations");
    let opened = Store::open_caching_on(
        files.clone(),
        Path::new(ROOT).join("history"),
        Some(Directory::on(files.clone(), CACHE)),
    )
    .expect("the store");
    assert_eq!(
        opened.content(&second, &file).expect("the content"),
        first,
        "the same file, read the cheap way"
    );
    // One listing, of `operations/` itself and nothing below it: decision
    // 0079's look at the top, where `forget` files a stand-in. Names, and no
    // walk.
    assert_eq!(
        files.listings_under("history/operations"),
        listings + 1,
        "a read asked the directory what it holds"
    );
    let listings = listings + 1;

    // And a digest nothing places still costs the pass, because *not here* is
    // the answer a catalogue may not give.
    let absent = historica::format::digest(b"nothing wrote these bytes");
    assert!(opened.operation(&absent).expect("a lookup").is_none());
    assert!(
        files.listings_under("history/operations") > listings,
        "an absence was reported without reading the directory"
    );
}

/// Decision 0032 lets a `keep` count into the lines of a file as it arrived,
/// so a merge that kept some of them names a payload where a document would
/// be. The catalogue files that digest as a payload, which is the catalogue
/// answering: the bytes are here, hashed, and 0049 makes holding them the
/// answer to whether anything forgot them. So reading the merged file lists
/// nothing below the top of `operations/`, where it used to walk all of it.
#[test]
fn a_merge_that_kept_lines_of_a_payload_is_read_without_a_walk() {
    let files = Stamped::new();
    files
        .create_directory(Path::new(ROOT))
        .expect("the working copy");
    let notes = Path::new(ROOT).join("notes.md");
    let mut store =
        Store::init_on(files.clone(), Path::new(ROOT).join("history")).expect("a new store");
    files
        .write(&notes, b"one\ntwo\nthree\n")
        .expect("a journal");
    let root = record_at(&files, &mut store, Vec::new(), "a journal");
    files.write(&notes, b"ONE\ntwo\nthree\n").expect("one side");
    let left = record_at(&files, &mut store, vec![root], "one side");
    files
        .write(&notes, b"one\ntwo\nTHREE\n")
        .expect("the other");
    let right = record_at(&files, &mut store, vec![root], "the other");
    files
        .write(&notes, b"ONE\ntwo\nTHREE\n")
        .expect("both together");
    let merge = record_at(&files, &mut store, vec![left, right], "both together");
    let file = *store
        .tree(&merge)
        .expect("a tree")
        .files()
        .next()
        .expect("the file")
        .0;
    let payload = *store
        .get(&root)
        .expect("readable")
        .expect("held")
        .text
        .get(&file)
        .expect("the file arrived whole");
    let named = *store
        .get(&merge)
        .expect("readable")
        .expect("held")
        .edited
        .get(&file)
        .expect("the merge states the file");
    let resolution = store
        .resolution(&named)
        .expect("readable")
        .expect("a merge whose sides differ states a resolution");
    assert!(
        resolution.pieces.iter().any(|piece| matches!(
            piece,
            historica::format::Piece::Keep { document, .. } if *document == payload
        )),
        "this history does not keep a line of the payload, so it tests nothing: {resolution:?}"
    );

    // One read first, for the answer to compare against, and to catalogue
    // what a store that cached nothing recorded.
    let open = || {
        Store::open_caching_on(
            files.clone(),
            Path::new(ROOT).join("history"),
            Some(Directory::on(files.clone(), CACHE)),
        )
        .expect("the store")
    };
    let first = open().content(&merge, &file).expect("the content");
    assert_eq!(first.text(), "ONE\ntwo\nTHREE\n");

    let listings = files.listings_under("history/operations");
    assert_eq!(
        open().content(&merge, &file).expect("the content"),
        first,
        "the same file, read the cheap way"
    );
    // Decision 0079's look at the top of `operations/`, and nothing else.
    assert_eq!(
        files.listings_under("history/operations"),
        listings + 1,
        "a `keep` into a payload the store holds walked the directory"
    );
}

/// Decision 0077: a writer asks the catalogue it holds whether the bytes it is
/// about to file are there, rather than walking `operations/` to find out, and
/// keeps the catalogue as the revision lands. So a record into a store whose
/// `cache/` is current lists nothing under `operations/`, and the next reader
/// places what it wrote without listing either. The walk this removes grew
/// with every revision the store had ever held, and was most of what a
/// one-file record cost on a long history.
#[test]
fn a_record_lists_nothing_its_catalogue_already_names() {
    let files = Stamped::new();
    files
        .create_directory(Path::new(ROOT))
        .expect("the working copy");
    let history = Path::new(ROOT).join("history");
    let notes = Path::new(ROOT).join("notes.md");
    Store::init_on(files.clone(), &history).expect("a new store");
    let mut store = Store::open_caching_on(
        files.clone(),
        &history,
        Some(Directory::on(files.clone(), CACHE)),
    )
    .expect("the store");
    files.write(&notes, b"First thought.\n").expect("a journal");
    let first = record_at(&files, &mut store, Vec::new(), "a journal");
    drop(store);

    // A later command, as every command is: a store opened afresh, over a
    // cache the last one kept.
    files
        .write(&notes, b"First thought.\nSecond thought.\n")
        .expect("a second thought");
    let mut store = Store::open_caching_on(
        files.clone(),
        &history,
        Some(Directory::on(files.clone(), CACHE)),
    )
    .expect("the store");
    let listings = files.listings_under("history/operations");
    let second = record_at(&files, &mut store, vec![first], "a second thought");
    // The top of `operations/` once, for decision 0079, and nothing below it.
    assert_eq!(
        files.listings_under("history/operations"),
        listings + 1,
        "recording walked operations/ to learn what it already held"
    );
    let listings = listings + 1;
    drop(store);

    let store = Store::open_caching_on(
        files.clone(),
        &history,
        Some(Directory::on(files.clone(), CACHE)),
    )
    .expect("the store");
    let file = *store
        .tree(&second)
        .expect("a tree")
        .files()
        .next()
        .expect("the file")
        .0;
    let cheap = store.content(&second, &file).expect("the content");
    assert_eq!(
        files.listings_under("history/operations"),
        listings + 1,
        "a reader walked for what the record had just filed"
    );
    let read =
        Store::open_reading_everything_on(files.clone(), &history).expect("the store, read whole");
    assert_eq!(
        cheap,
        read.content(&second, &file).expect("the content"),
        "the kept catalogue changed an answer"
    );
}

/// The price 0077 names. A `no` from a catalogue taken from `cache/` is
/// believed, so bytes that reached `operations/` without passing through a
/// writer — copied there by hand, or by a sync that knows nothing of historica
/// — and are then filed again land as a second copy. A digest held twice is
/// one every reader already resolves and `check` already notes, so nothing is
/// lost and no answer changes; what it costs is the bytes.
#[test]
fn bytes_the_catalogue_does_not_name_are_filed_again_and_only_noted() {
    let (memory, store, _, second) = history();
    let edited = *store
        .get(&second)
        .expect("readable")
        .expect("held")
        .edited
        .values()
        .next()
        .expect("the second revision edited a file");
    let document = store
        .operation(&edited)
        .expect("readable")
        .expect("the document it names");
    let file = *store
        .get(&second)
        .expect("readable")
        .expect("held")
        .edited
        .keys()
        .next()
        .expect("the file");
    drop(store);
    // A store that caches, whose first read catalogues what the recording
    // left.
    let store = Store::open_caching_on(
        memory.clone(),
        Path::new(ROOT).join("history"),
        Some(Directory::on(memory.clone(), CACHE)),
    )
    .expect("the store");
    let before = store.content(&second, &file).expect("the content");
    drop(store);

    // A catalogue that does not name the document: what the cache holds when
    // the document arrived by a copy rather than through a writer.
    let catalogue = Path::new(CACHE).join("operations.txt");
    let text = String::from_utf8(memory.read(&catalogue).expect("a kept catalogue")).expect("text");
    let wanted = edited.to_string();
    let stale: String = text
        .lines()
        .filter(|line| !line.starts_with(&wanted))
        .map(|line| format!("{line}\n"))
        .collect();
    assert_ne!(
        stale, text,
        "the catalogue named the document to begin with"
    );
    memory
        .write(&catalogue, stale.as_bytes())
        .expect("a stale catalogue");

    let mut store = Store::open_caching_on(
        memory.clone(),
        Path::new(ROOT).join("history"),
        Some(Directory::on(memory.clone(), CACHE)),
    )
    .expect("the store");
    let files_before = memory.count();
    let filed = store
        .insert_operation_at(
            &document,
            &format!("again{}", historica::store::OPERATION_SUFFIX),
        )
        .expect("filed");
    assert_eq!(filed, edited, "the same bytes are the same digest");
    assert_eq!(
        memory.count(),
        files_before + 1,
        "believing the catalogue files the bytes a second time"
    );
    assert_eq!(
        store.content(&second, &file).expect("the content"),
        before,
        "a digest held twice changed an answer"
    );

    let report = Store::check_on(&memory.clone(), Path::new(ROOT).join("history"));
    let duplicates: Vec<_> = report
        .findings()
        .iter()
        .filter(|finding| matches!(finding, historica::store::Finding::DuplicateContent { .. }))
        .collect();
    assert_eq!(duplicates.len(), 1, "check names the second copy");
    assert!(
        report
            .findings()
            .iter()
            .all(|finding| finding.severity() != Severity::Error),
        "a second copy is a note, never a fault: {:?}",
        report.findings()
    );
}

/// `Store::comply_with_stand_ins`: a tool that moves documents into a store
/// itself files the stand-ins it was sent, then complies with them, then files
/// the revisions — `receive`'s order. What each stand-in forgets is destroyed,
/// found through the catalogue rather than by walking `operations/`, and a
/// digest that is not a held stand-in is refused before anything goes.
#[test]
fn a_tool_that_files_stand_ins_itself_complies_with_them_without_a_walk() {
    let files = Stamped::new();
    files
        .create_directory(Path::new(ROOT))
        .expect("the working copy");
    let history = Path::new(ROOT).join("history");
    let notes = Path::new(ROOT).join("notes.md");
    Store::init_on(files.clone(), &history).expect("a new store");
    let mut store = Store::open_caching_on(
        files.clone(),
        &history,
        Some(Directory::on(files.clone(), CACHE)),
    )
    .expect("the store");
    files.write(&notes, b"secret\nkept\n").expect("a journal");
    files
        .write(
            &Path::new(ROOT).join("photo.png"),
            b"\x89PNG\x00the secret picture\x00",
        )
        .expect("a photograph");
    let first = record_at(&files, &mut store, Vec::new(), "first");
    files
        .write(&notes, b"secret\nkept\nmore\n")
        .expect("a second thought");
    let second = record_at(&files, &mut store, vec![first], "second");
    let tree = store.tree(&second).expect("a tree");
    let text = tree.at("notes.md")[0];
    let photo = tree.at("photo.png")[0];
    let payload = tree
        .entry(&photo)
        .and_then(|entry| entry.payload)
        .expect("a payload");
    let content = *store
        .get(&second)
        .expect("readable")
        .expect("held")
        .edited
        .get(&text)
        .expect("the second revision edited notes.md");

    // What another replica's `forget` wrote, without this one destroying
    // anything: the stand-ins a transport would deliver.
    let mut sent = Vec::new();
    let mut originals = Vec::new();
    for forgetting in [
        historica::store::Forgetting {
            revision: first,
            file: text,
            extent: historica::store::Extent::Lines { first: 1, last: 1 },
        },
        historica::store::Forgetting {
            revision: first,
            file: photo,
            extent: historica::store::Extent::Whole,
        },
    ] {
        let plan = store.forget_plan(&forgetting).expect("a plan");
        sent.extend(plan.writes);
        originals.extend(plan.destroys);
    }
    assert_eq!(sent.len(), 2, "one stand-in for each");
    drop(store);

    // A later exchange: the store opened afresh over the cache it kept.
    let mut store = Store::open_caching_on(
        files.clone(),
        &history,
        Some(Directory::on(files.clone(), CACHE)),
    )
    .expect("the store");
    assert!(
        store
            .content(&second, &text)
            .expect("the content")
            .text()
            .contains("secret")
    );
    let listings = files.listings_under("history/operations");
    let mut filed = Vec::new();
    for body in &sent {
        let id = historica::format::digest(&body.write());
        let name = format!("{id}{}", historica::store::OPERATION_SUFFIX);
        filed.push(
            match body {
                historica::store::Body::Operation(document) => {
                    store.insert_operation_at(document, &name)
                }
                historica::store::Body::Resolution(document) => {
                    store.insert_resolution_at(document, &name)
                }
                historica::store::Body::Forgotten(document) => {
                    store.insert_forgotten_payload_at(document, &name)
                }
            }
            .expect("filed"),
        );
    }

    // Naming content rather than what forgets it is refused, and destroys
    // nothing, whatever else was named with it.
    let before = files.held.count();
    let refused = store.comply_with_stand_ins(&[filed[0], content]);
    assert!(
        matches!(refused, Err(historica::store::StoreError::NotAStandIn { document }) if document == content),
        "{refused:?}"
    );
    assert_eq!(files.held.count(), before, "a refusal destroyed something");

    let destroyed = store.comply_with_stand_ins(&filed).expect("complying");
    assert_eq!(destroyed, originals.len());
    assert!(
        files.listings_under("history/operations") <= listings + 1,
        "complying walked operations/"
    );
    for original in &originals {
        assert!(
            files.held.read(&history.join(original)).is_err(),
            "{} is still here",
            original.display()
        );
    }
    drop(store);

    // The next reader, over the catalogue this kept, reads the redaction and
    // finds no original beside it.
    let store = Store::open_caching_on(
        files.clone(),
        &history,
        Some(Directory::on(files.clone(), CACHE)),
    )
    .expect("the store");
    let shown = store.content(&second, &text).expect("the content").text();
    assert!(
        !shown.contains("secret") && shown.contains("kept"),
        "{shown}"
    );
    assert!(store.payload(&payload).expect("a lookup").is_none());
    assert!(
        store
            .forgotten_payload(&payload)
            .expect("a lookup")
            .is_some()
    );
    let report = Store::check_on(&files.clone(), &history);
    assert!(report.is_ok());
    assert!(
        !report
            .notes()
            .any(|finding| matches!(finding, historica::store::Finding::Resurrected { .. })),
        "an original survived complying"
    );
}

// ---------------------------------------------------------------------------
// The file set a host keeps (decision 0100)
// ---------------------------------------------------------------------------

fn caching(memory: &Arc<Memory>) -> Store<Arc<Memory>, Directory<Arc<Memory>>> {
    Store::open_caching_on(
        memory.clone(),
        Path::new(ROOT).join("history"),
        Some(Directory::on(memory.clone(), CACHE)),
    )
    .expect("a store that caches")
}

/// Decision 0100: a reader asking what one revision leaves hands the host
/// the answer, with the revision stating each file, and the next store to
/// ask is given it back as the same file set, reading the same content.
#[test]
fn the_file_set_a_host_kept_is_the_one_the_store_derives() {
    use historica::cache::{Cache as _, KeptStatement};

    let (memory, plain, first, second) = history();
    let derived = plain.merged_tree(&second).expect("the file set, derived");

    let store = caching(&memory);
    let cache = Directory::on(memory.clone(), CACHE);
    assert!(cache.tree(&second).is_none(), "nothing asked, nothing kept");
    assert_eq!(
        *store.resolved_tree(&[second]).expect("a file set"),
        derived
    );

    let kept = cache
        .tree(&second)
        .expect("the host was handed the file set");
    let stated: BTreeMap<&str, KeptStatement> = kept
        .files
        .iter()
        .map(|file| (file.path.as_str(), file.stated))
        .collect();
    let (KeptStatement::One(plan), KeptStatement::One(notes)) =
        (stated["docs/plan.md"], stated["notes.md"])
    else {
        panic!("each file has one revision stating it: {stated:?}");
    };
    assert_eq!(
        (plan.at, notes.at),
        (first, second),
        "the revision that last stated each"
    );
    // The line each of those revisions states it with, and for an edit the
    // result its document states, which is the digest of the file.
    assert!(!notes.text, "the second revision edited the notes");
    assert_eq!(
        notes.result,
        Some(historica::format::digest(
            b"First thought.\nA second one.\n"
        ))
    );
    assert_eq!(plan.result.is_some(), !plan.text);
    assert!(cache.tree(&first).is_none(), "one revision was asked about");

    let again = caching(&memory);
    assert_eq!(
        *again.resolved_tree(&[second]).expect("a file set"),
        derived
    );
    assert_eq!(again.merged_tree(&second).expect("a file set"), derived);
    for (file, _) in derived.tree.entries() {
        assert_eq!(
            again.content(&second, file).expect("content"),
            plain.content(&second, file).expect("content"),
            "a file read through the kept set is the file"
        );
        assert_eq!(
            again.stated_alike(&first, &second, file),
            plain.stated_alike(&first, &second, file)
        );
    }
}

/// What decision 0100 gives up, stated as a test so that nobody is surprised
/// by it: a kept file set is believed, and one saying something else is what
/// a reader is told. The store that reads everything — `check`'s — is handed
/// none, and derives.
#[test]
fn a_kept_file_set_is_believed_and_check_is_handed_none() {
    use historica::cache::Cache as _;

    let (memory, _, _, second) = history();
    let cache = Directory::on(memory.clone(), CACHE);
    caching(&memory)
        .resolved_tree(&[second])
        .expect("a file set");

    let mut kept = cache.tree(&second).expect("a kept file set");
    for file in &mut kept.files {
        if file.path == "notes.md" {
            file.path = "elsewhere.md".to_owned();
        }
    }
    cache.keep_tree(&second, &kept);

    let paths = |tree: &historica::tree::Tree| -> BTreeSet<String> {
        tree.files().map(|(_, path)| path.to_owned()).collect()
    };
    let told = caching(&memory).tree(&second).expect("a file set");
    assert!(paths(&told).contains("elsewhere.md"), "{told:?}");

    let everything = caching(&memory).reading_everything();
    let derived = everything.tree(&second).expect("a file set");
    assert!(paths(&derived).contains("notes.md"), "{derived:?}");
    assert!(
        Store::check_on(&memory, Path::new(ROOT).join("history")).is_ok(),
        "the store is as it was: only a cache says otherwise"
    );
}

/// A kept file set that could not be one of this store's — a file named
/// twice, a path no revision could state, a statement by a revision this
/// store does not hold — is not believed: the store derives, and hands the
/// host the answer in its place.
#[test]
fn a_kept_file_set_that_could_not_be_one_is_derived_again() {
    use historica::cache::{Cache as _, KeptStatement, KeptTree};

    let (memory, plain, first, second) = history();
    let derived = plain.merged_tree(&second).expect("the file set, derived");
    let cache = Directory::on(memory.clone(), CACHE);
    caching(&memory)
        .resolved_tree(&[second])
        .expect("a file set");
    let good = cache.tree(&second).expect("a kept file set");

    let twice = KeptTree {
        files: vec![good.files[0].clone(), good.files[0].clone()],
        placed: None,
    };
    let mut climbing = good.clone();
    climbing.files[0].path = "../outside.md".to_owned();
    let mut unheld = good.clone();
    let KeptStatement::One(mut stater) = unheld.files[0].stated else {
        panic!("a file one revision states");
    };
    stater.at = historica::format::digest(b"no revision of this store");
    unheld.files[0].stated = KeptStatement::One(stater);
    let mut shapeless = good.clone();
    shapeless.files[0].payload = Some(first);

    for (what, bad) in [
        ("a file twice", twice),
        ("a path that climbs", climbing),
        ("a revision not held", unheld),
        ("a payload for lines", shapeless),
    ] {
        cache.keep_tree(&second, &bad);
        let store = caching(&memory);
        assert_eq!(
            *store.resolved_tree(&[second]).expect("a file set"),
            derived,
            "{what} was believed"
        );
        assert_eq!(cache.tree(&second), Some(good.clone()), "{what} was left");
    }
}

/// A file set is kept under the revision it is at, so recording, which moves
/// the head, leaves nothing stale behind: the new head is derived, and the
/// old one is still what was kept for it.
#[test]
fn a_new_revision_is_not_read_from_the_file_set_kept_for_its_parent() {
    let (memory, _, _, second) = history();
    let mut store = caching(&memory);
    store.resolved_tree(&[second]).expect("a file set");

    put(&memory, "third.md", "A third file.\n");
    let working = Working::read_on(memory.clone(), Path::new(ROOT), store.skipped())
        .expect("the folder in memory");
    let mut platform = Platform;
    let third = record(
        &mut store,
        &working,
        &Recording {
            parents: vec![second],
            author: AUTHOR.to_owned(),
            when: platform.now().expect("a clock"),
            message: "A third file".to_owned(),
            moves: Vec::new(),
            at: Vec::new(),
            accepted: BTreeSet::new(),
            taking: std::collections::BTreeMap::new(),
            only: Restriction::Everything,
            kinds: Default::default(),
            extensions: Default::default(),
        },
        &mut platform,
    )
    .expect("recording")
    .revision;

    let after = store.resolved_tree(&[third]).expect("a file set");
    assert_eq!(after.tree.len(), 3);
    assert_eq!(
        store
            .resolved_tree(&[second])
            .expect("a file set")
            .tree
            .len(),
        2,
        "and the parent is still what it was"
    );
    let reopened = caching(&memory);
    assert_eq!(
        *reopened.resolved_tree(&[third]).expect("a file set"),
        *after
    );
}

/// A file set was derived from every revision below the one it is at. A
/// store that has lost one of them cannot derive it and says which is
/// missing; a host that kept the answer does not get to give it instead.
#[test]
fn a_kept_file_set_does_not_answer_for_a_store_missing_a_revision() {
    let (memory, plain, first, second) = history();
    caching(&memory)
        .resolved_tree(&[second])
        .expect("a file set");
    assert!(caching(&memory).tree(&second).is_ok());

    let gone = memory
        .held
        .lock()
        .expect("the lock")
        .files
        .iter()
        .find(|(_, bytes)| historica::format::digest(bytes) == first)
        .map(|(path, _)| path.clone())
        .expect("the first revision's document");
    drop(plain);
    memory.remove_file(&gone).expect("removing it");

    let error = caching(&memory)
        .resolved_tree(&[second])
        .expect_err("a file set for a history that is not all here");
    assert!(
        error.to_string().contains("does not hold"),
        "refused, but not for the missing parent: {error}"
    );
}

// ---------------------------------------------------------------------------
// The graph a host keeps (decision 0101)
// ---------------------------------------------------------------------------

fn stamped_caching(files: &Arc<Stamped>) -> Store<Arc<Stamped>, Directory<Arc<Stamped>>> {
    Store::open_caching_on(
        files.clone(),
        Path::new(ROOT).join("history"),
        Some(Directory::on(files.clone(), CACHE)),
    )
    .expect("a store that caches")
}

/// One revision in a store on [`Stamped`], its directories stamped, and the
/// file its document is in.
fn stamped_history() -> (Arc<Stamped>, RevisionId, PathBuf) {
    let files = Stamped::new();
    files
        .create_directory(Path::new(ROOT))
        .expect("the working copy");
    let mut store =
        Store::init_on(files.clone(), Path::new(ROOT).join("history")).expect("a new store");
    files
        .write(&Path::new(ROOT).join("notes.md"), b"First thought.\n")
        .expect("a file");
    let first = record_at(&files, &mut store, Vec::new(), "a first thought");
    files.touch_directories("history/revisions");
    let document = revision_file(&files, &first);
    (files, first, document)
}

/// The file under `revisions/` holding `revision`.
fn revision_file(files: &Stamped, revision: &RevisionId) -> PathBuf {
    let held = files.held.held.lock().expect("the lock");
    held.files
        .iter()
        .find(|(path, bytes)| {
            path.starts_with(Path::new(ROOT).join("history/revisions"))
                && historica::format::digest(bytes) == *revision
        })
        .map(|(path, _)| path.clone())
        .expect("the revision's document")
}

/// Decision 0101: a store whose host kept the graph opens from it. No
/// directory under `revisions/` is listed and no document is read, until
/// something asks what a document says, and then that one is.
#[test]
fn a_store_opens_from_the_graph_its_host_kept() {
    let (files, first, document) = stamped_history();
    let relative = document.strip_prefix(ROOT).unwrap().to_str().unwrap();

    // The first opening reads the directory, and hands the host the graph.
    let read = stamped_caching(&files);
    assert_eq!(read.len(), 1);
    drop(read);
    assert!(files.held.read(&Path::new(CACHE).join("graph.txt")).is_ok());
    let (listings, reads) = (
        files.listings_under("history/revisions"),
        files.reads_of(relative),
    );

    let store = stamped_caching(&files);
    assert_eq!(store.len(), 1);
    assert!(store.holds(&first));
    assert_eq!(store.history().childless(), BTreeSet::from([first]));
    assert_eq!(
        (
            files.listings_under("history/revisions"),
            files.reads_of(relative)
        ),
        (listings, reads),
        "the graph was there, and the directory was read anyway"
    );

    // What the document says beyond the graph is in the document.
    let whole = store.get(&first).expect("the document").expect("held");
    assert_eq!(whole.message, "a first thought");
    assert_eq!(files.reads_of(relative), reads + 1, "read once, when asked");
    let _ = store.get(&first).expect("the document");
    assert_eq!(files.reads_of(relative), reads + 1, "and held after");
}

/// A revision arriving, by this store's hand or anybody's, moves the stamp
/// of the directory it lands in, and the graph kept before it is not
/// believed: the directory is read, and the graph kept again.
#[test]
fn a_kept_graph_is_not_believed_past_a_revision_arriving() {
    let (files, first, _) = stamped_history();
    drop(stamped_caching(&files));

    let mut store = stamped_caching(&files);
    files
        .write(
            &Path::new(ROOT).join("notes.md"),
            b"First thought.\nSecond.\n",
        )
        .expect("an edit");
    let second = record_at(&files, &mut store, vec![first], "a second thought");
    drop(store);
    files.touch_directories("history/revisions");

    let listings = files.listings_under("history/revisions");
    let store = stamped_caching(&files);
    assert!(store.holds(&second), "the new revision is in the graph");
    assert_eq!(store.history().childless(), BTreeSet::from([second]));
    assert!(
        files.listings_under("history/revisions") > listings,
        "a directory that changed was not read"
    );
    drop(store);

    // And the next opening is from the graph that one kept.
    let listings = files.listings_under("history/revisions");
    let store = stamped_caching(&files);
    assert_eq!(store.len(), 2);
    assert_eq!(files.listings_under("history/revisions"), listings);
    // Both documents read, from the host's copies, by a reader that wants
    // more than the graph.
    let tree = store.tree(&second).expect("a tree");
    assert_eq!(tree.len(), 1);

    // A revision gone moves the stamp too.
    let gone = revision_file(&files, &second);
    drop(store);
    files.remove_file(&gone).expect("removing it");
    files.touch_directories("history/revisions");
    let store = stamped_caching(&files);
    assert!(!store.holds(&second));
    assert_eq!(store.history().childless(), BTreeSet::from([first]));
}

/// 0058's condition, unchanged by 0101: a document somebody edited where it
/// lies reports another stamp, and is read. A kept graph does not go on
/// saying what the document used to.
#[test]
fn a_kept_graph_is_not_believed_past_a_document_edited_by_hand() {
    let (files, first, document) = stamped_history();
    drop(stamped_caching(&files));
    assert!(stamped_caching(&files).holds(&first));

    let text = String::from_utf8(files.held.read(&document).expect("the document")).unwrap();
    assert!(text.contains("a first thought"));
    files
        .write(
            &document,
            text.replace("a first thought", "typed in by hand")
                .as_bytes(),
        )
        .expect("editing it");

    let store = stamped_caching(&files);
    assert!(!store.holds(&first), "the graph was believed over the file");
    let (edited, _) = store.revisions().next().expect("the edited revision");
    let whole = store.get(edited).expect("a document").expect("held");
    assert_eq!(whole.message, "typed in by hand");
}

/// 0043's racy rule, for the stamps a graph is held to: one no older than
/// the graph could belong to something written after the graph was.
#[test]
fn a_kept_graph_no_older_than_what_it_names_is_not_believed() {
    let (files, first, _) = stamped_history();
    // The directory, stamped far ahead of anything written after it.
    let revisions = Path::new(ROOT).join("history/revisions");
    files.times.lock().expect("the lock").insert(
        revisions,
        std::time::SystemTime::UNIX_EPOCH + std::time::Duration::from_secs(1),
    );
    drop(stamped_caching(&files));
    assert!(files.held.read(&Path::new(CACHE).join("graph.txt")).is_ok());

    let listings = files.listings_under("history/revisions");
    let store = stamped_caching(&files);
    assert!(store.holds(&first));
    assert!(
        files.listings_under("history/revisions") > listings,
        "a graph older than the directory it names was believed"
    );
}

/// What decision 0101 gives up, and where it is caught. A graph is not
/// hashed against anything, so one that says something false of a revision
/// is what a command asking only about the graph is told. A command that
/// reads the document finds the two disagree, stops, and lets the graph go;
/// the next reads the store.
#[test]
fn a_kept_graph_that_is_wrong_is_let_go_when_a_document_says_otherwise() {
    let (files, first, _) = stamped_history();
    drop(stamped_caching(&files));
    let mut store = stamped_caching(&files);
    files
        .write(
            &Path::new(ROOT).join("notes.md"),
            b"First thought.\nSecond.\n",
        )
        .expect("an edit");
    let second = record_at(&files, &mut store, vec![first], "a second thought");
    drop(store);
    files.touch_directories("history/revisions");
    drop(stamped_caching(&files));

    // The graph, rewritten to say the second revision stands on nothing.
    let graph = Path::new(CACHE).join("graph.txt");
    let text = String::from_utf8(files.held.read(&graph).expect("the graph")).unwrap();
    let parent = format!("parent {first}\n");
    assert!(text.contains(&parent), "{text}");
    let lied = text.replace(&parent, "").replace(
        &format!("revision {second} "),
        &format!("revision {second} X"),
    );
    let lied = {
        // The count of parents is the third field of that revision's line.
        let at = lied.find(&format!("revision {second} X")).unwrap();
        let line_end = at + lied[at..].find('\n').unwrap();
        let line = lied[at..line_end].replace(" X", " ");
        let mut fields: Vec<&str> = line.splitn(8, ' ').collect();
        assert_eq!(fields[3], "1");
        fields[3] = "0";
        format!("{}{}{}", &lied[..at], fields.join(" "), &lied[line_end..])
    };
    files.write(&graph, lied.as_bytes()).expect("the lie");

    let store = stamped_caching(&files);
    assert_eq!(
        store.history().childless(),
        BTreeSet::from([first, second]),
        "believed: two tips, since nothing stands on the first"
    );
    let error = store.get(&second).expect_err("the document says otherwise");
    assert!(error.to_string().contains("cache"), "{error}");
    assert!(
        files.held.read(&graph).is_err(),
        "the graph was kept after it was caught"
    );
    drop(store);

    let store = stamped_caching(&files);
    assert_eq!(store.history().childless(), BTreeSet::from([second]));
    assert!(store.get(&second).is_ok());
}

/// Decision 0100's result, and what holds it to this copy. A file one
/// revision edited is compared by the digest its document states, which the
/// kept file set carries; and where that document is no longer in the file
/// the catalogue has it in, as after another device forgot it and a sync
/// removed it, the file set is not what answers.
#[test]
fn a_kept_result_answers_only_while_its_document_stands() {
    use historica::cache::{Cache as _, KeptStatement};

    let (memory, plain, _, second) = history();
    let cache = Directory::on(memory.clone(), CACHE);
    caching(&memory)
        .resolved_tree(&[second])
        .expect("a file set");
    let kept = cache.tree(&second).expect("a kept file set");
    let notes = kept
        .files
        .iter()
        .find(|file| file.path == "notes.md")
        .expect("the notes");
    let KeptStatement::One(stater) = notes.stated else {
        panic!("one revision states the notes");
    };
    let result = stater.result.expect("the edit's result");

    assert_eq!(
        plain.stated_digest(&second, &notes.file).expect("a digest"),
        Some(result)
    );
    assert_eq!(
        caching(&memory)
            .stated_digest(&second, &notes.file)
            .expect("a digest"),
        Some(result)
    );

    // The document the edit names, gone from where it was filed.
    let document = memory
        .held
        .lock()
        .expect("the lock")
        .files
        .iter()
        .find(|(_, bytes)| historica::format::digest(bytes) == stater.names)
        .map(|(path, _)| path.clone())
        .expect("the operation document");
    drop(plain);
    memory.remove_file(&document).expect("removing it");

    let derived = Store::open_on(memory.clone(), Path::new(ROOT).join("history"))
        .expect("the store")
        .stated_digest(&second, &notes.file)
        .map_err(|error| error.to_string());
    let told = caching(&memory)
        .stated_digest(&second, &notes.file)
        .map_err(|error| error.to_string());
    assert_ne!(told, Ok(Some(result)), "the file set answered for it");
    assert_eq!(told, derived, "a store with a file set, and one without");
}

/// Decision 0089's question, whether any text is held elsewhere, is answered
/// once for a catalogue and kept with the file set: the next command is
/// given the answer while the catalogue comes to what it came to.
#[test]
fn that_nothing_is_held_elsewhere_is_kept_with_the_file_set() {
    use historica::cache::Cache as _;

    let (memory, plain, _, second) = history();
    let cache = Directory::on(memory.clone(), CACHE);
    let store = caching(&memory);
    let asked = store.text_elsewhere(&[second], None).expect("an answer");
    assert!(asked.is_empty());
    assert_eq!(
        plain.text_elsewhere(&[second], None).expect("an answer"),
        asked
    );
    let placed = cache.tree(&second).expect("a kept file set").placed;
    assert!(placed.is_some(), "the answer was not kept");

    let again = caching(&memory);
    assert!(again.text_elsewhere(&[second], None).unwrap().is_empty());
    assert_eq!(cache.tree(&second).expect("still kept").placed, placed);
}

/// Where a path under [`ROOT`] is, as [`Stamped::reads_of`] is asked.
fn below_root(path: &Path) -> String {
    path.strip_prefix(ROOT)
        .expect("a path under the root")
        .to_str()
        .expect("a path in UTF-8")
        .to_owned()
}

/// A second revision on [`stamped_history`]'s first, recorded by a store
/// whose host was already keeping the file set there: it edits the one file
/// and adds another.
fn stamped_second(files: &Arc<Stamped>, first: RevisionId) -> RevisionId {
    let mut store = stamped_caching(files);
    assert!(
        store
            .text_elsewhere(&[first], None)
            .expect("an answer")
            .is_empty()
    );
    files
        .write(
            &Path::new(ROOT).join("notes.md"),
            b"First thought.\nSecond.\n",
        )
        .expect("an edit");
    files
        .write(&Path::new(ROOT).join("added.md"), b"Another file.\n")
        .expect("a file");
    let second = record_at(files, &mut store, vec![first], "a second thought");
    drop(store);
    files.touch_directories("history/revisions");
    second
}

/// A store on the same files whose host keeps its records somewhere else,
/// and so starts with none.
fn stamped_afresh(files: &Arc<Stamped>) -> Store<Arc<Stamped>, Directory<Arc<Stamped>>> {
    Store::open_caching_on(
        files.clone(),
        Path::new(ROOT).join("history"),
        Some(Directory::on(files.clone(), "/caches/elsewhere")),
    )
    .expect("a store that caches")
}

/// Decision 0100, for the command after a `record`: the file set at a
/// revision with one parent, where the host kept the parent's, is the
/// parent's and what the one new document adds. It is the set a store with
/// nothing kept derives, statement for statement, and the parent's document
/// is not read to make it.
#[test]
fn the_file_set_at_a_new_revision_is_stepped_from_its_parents() {
    use historica::cache::{Cache as _, KeptStatement};

    let (files, first, document) = stamped_history();
    let second = stamped_second(&files, first);
    let cache = Directory::on(files.clone(), CACHE);
    assert!(cache.tree(&first).is_some(), "the parent's set is kept");
    assert!(cache.tree(&second).is_none(), "nothing asked, nothing kept");

    let parent = below_root(&document);
    let copies = format!("{CACHE}/revisions.txt");
    let read = (files.reads_of(&parent), files.reads_of(&copies));
    let store = stamped_caching(&files);
    let stepped = store.resolved_tree(&[second]).expect("a file set");
    assert_eq!(
        (files.reads_of(&parent), files.reads_of(&copies)),
        read,
        "the parent's document was read for a set its own was kept for"
    );

    let plain =
        Store::open_on(files.clone(), Path::new(ROOT).join("history")).expect("a plain store");
    let derived = plain.merged_tree(&second).expect("the file set, derived");
    assert_eq!(*stepped, derived);
    for (file, _) in derived.tree.entries() {
        assert_eq!(
            store.content(&second, file).expect("content"),
            plain.content(&second, file).expect("content"),
        );
    }

    let kept = cache.tree(&second).expect("the host was handed the set");
    assert!(
        kept.placed.is_some(),
        "the parent's answer was not carried past the documents this one names"
    );
    let stated: BTreeMap<&str, KeptStatement> = kept
        .files
        .iter()
        .map(|file| (file.path.as_str(), file.stated))
        .collect();
    let (KeptStatement::One(notes), KeptStatement::One(added)) =
        (stated["notes.md"], stated["added.md"])
    else {
        panic!("the new revision states both: {stated:?}");
    };
    assert_eq!((notes.at, added.at), (second, second));
    assert_eq!(
        notes.result,
        Some(historica::format::digest(b"First thought.\nSecond.\n"))
    );

    // And it is what a host that kept nothing is handed for the same
    // revision, by a store that derived it and asked every document.
    let afresh = stamped_afresh(&files);
    assert_eq!(
        *afresh.resolved_tree(&[second]).expect("a file set"),
        derived
    );
    assert!(afresh.text_elsewhere(&[second], None).unwrap().is_empty());
    let elsewhere = Directory::on(files.clone(), "/caches/elsewhere");
    assert_eq!(elsewhere.tree(&second), Some(kept));
}

/// What [`the_file_set_at_a_new_revision_is_stepped_from_its_parents`] does
/// not cover is left to the rules that decide it: a revision that removes a
/// file is derived from every document, and is the same set either way.
#[test]
fn a_revision_that_removes_a_file_is_derived_and_not_stepped() {
    use historica::cache::Cache as _;

    let (files, first, _) = stamped_history();
    let second = stamped_second(&files, first);
    let mut store = stamped_caching(&files);
    assert!(store.text_elsewhere(&[second], None).unwrap().is_empty());
    files
        .remove_file(&Path::new(ROOT).join("added.md"))
        .expect("removing it");
    let third = record_at(&files, &mut store, vec![second], "without it");
    drop(store);
    files.touch_directories("history/revisions");

    let store = stamped_caching(&files);
    let plain =
        Store::open_on(files.clone(), Path::new(ROOT).join("history")).expect("a plain store");
    let derived = plain.merged_tree(&third).expect("the file set, derived");
    assert_eq!(derived.tree.len(), 1);
    assert_eq!(*store.resolved_tree(&[third]).expect("a file set"), derived);
    assert!(store.text_elsewhere(&[third], None).unwrap().is_empty());

    let afresh = stamped_afresh(&files);
    assert_eq!(
        *afresh.resolved_tree(&[third]).expect("a file set"),
        derived
    );
    assert!(afresh.text_elsewhere(&[third], None).unwrap().is_empty());
    assert_eq!(
        Directory::on(files.clone(), CACHE).tree(&third),
        Directory::on(files.clone(), "/caches/elsewhere").tree(&third)
    );
}

/// Decision 0101, for the command after a `record`: a kept graph a revision
/// arrived past is mended. The directory is listed, the document that
/// arrived is read, and the documents already in the graph are not.
#[test]
fn a_kept_graph_is_mended_by_reading_what_arrived() {
    let (files, first, document) = stamped_history();
    drop(stamped_caching(&files));
    let second = stamped_second(&files, first);

    let was = below_root(&document);
    let arrived = below_root(&revision_file(&files, &second));
    let copies = format!("{CACHE}/revisions.txt");
    let read = (
        files.reads_of(&was),
        files.reads_of(&arrived),
        files.reads_of(&copies),
    );
    let store = stamped_caching(&files);
    assert_eq!(store.history().childless(), BTreeSet::from([second]));
    assert_eq!(
        (
            files.reads_of(&was),
            files.reads_of(&arrived),
            files.reads_of(&copies),
        ),
        (read.0, read.1 + 1, read.2),
        "the one document that arrived is the one read"
    );
    drop(store);

    // What that opening handed the host stands for the next.
    let listings = files.listings_under("history/revisions");
    let store = stamped_caching(&files);
    assert_eq!(store.len(), 2);
    assert_eq!(files.listings_under("history/revisions"), listings);
    assert_eq!(files.reads_of(&arrived), read.1 + 1);
}
