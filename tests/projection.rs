//! A projection (`historica::project`), searched from a seed.
//!
//! Random branching histories are projected through a toy rule with the
//! three shapes a real one has:
//!
//! - a file is withheld whole when `gate.md` names its path, so what is shown
//!   changes without the file being edited;
//! - a line beginning `!` is dropped;
//! - a line beginning `~` is replaced by `~`.
//!
//! and the projection is held to what the module says of itself: every
//! projected revision holds exactly what the rule shows of its source
//! revision, `check` passes, a run made in pieces writes what one run does,
//! two copies projecting parts of the history meet by union, and a
//! forgetting in the source reaches every projected line that stood for
//! what was forgotten.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use historica::cache::Cache;
use historica::core::{FileId, RevisionId};
use historica::format::{Timestamp, digest};
use historica::fs::Filesystem;
use historica::project::{
    Answer, Bytes, Line, Projected, Projecting, Projection, Showing, Shown, Snapshot,
    forget_through, project,
};
use historica::record::{Entropy, Recording, Restriction, SourceError, record};
use historica::store::{Extent, Forgetting, Store};
use historica::tree::{Kind, TreeContest};
use historica::working::Working;

const GATE: &str = "gate.md";
const PATHS: &[&str] = &["a.md", "b.md", "c.md", "notes/d.md", GATE];

// ---------------------------------------------------------------------------
// Randomness, seeded
// ---------------------------------------------------------------------------

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 >> 33
    }
    fn below(&mut self, bound: usize) -> usize {
        (self.next() % bound.max(1) as u64) as usize
    }
    fn chance(&mut self, percent: u64) -> bool {
        self.next() % 100 < percent
    }
}

impl Entropy for Rng {
    fn fill(&mut self, bytes: &mut [u8]) -> Result<(), SourceError> {
        for byte in bytes {
            *byte = self.next() as u8;
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Folders
// ---------------------------------------------------------------------------

fn scratch(name: &str) -> PathBuf {
    let directory = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("projection")
        .join(name);
    let _ = fs::remove_dir_all(&directory);
    fs::create_dir_all(&directory).expect("a scratch directory");
    directory
}

fn init(root: &Path) {
    fs::create_dir_all(root).expect("a folder");
    Store::init(root.join("history")).expect("a store");
}

fn open(root: &Path) -> Store {
    Store::open(root.join("history")).expect("the store")
}

fn clear(root: &Path, under: &Path) {
    for entry in fs::read_dir(under).expect("a listing") {
        let entry = entry.expect("an entry");
        let path = entry.path();
        if under == root && entry.file_name() == "history" {
            continue;
        }
        if entry.file_type().expect("a type").is_dir() {
            fs::remove_dir_all(&path).expect("removing a directory");
        } else {
            fs::remove_file(&path).expect("removing a file");
        }
    }
}

/// Make the folder hold exactly `files`.
fn lay(root: &Path, files: &BTreeMap<String, String>) {
    clear(root, root);
    for (path, text) in files {
        let to = root.join(path);
        fs::create_dir_all(to.parent().expect("a parent")).expect("a directory");
        fs::write(to, text).expect("a file");
    }
}

// ---------------------------------------------------------------------------
// What a revision holds, and what of it is shown
// ---------------------------------------------------------------------------

/// A revision's files of lines: identifier, path, text.
type Held = BTreeMap<FileId, (String, String)>;

fn held_at(store: &Store, revision: &RevisionId) -> Held {
    let tree = store.tree(revision).expect("a tree");
    let mut out = Held::new();
    for (file, entry) in tree.entries() {
        if entry.kind != Kind::Lines {
            continue;
        }
        let text = store.content(revision, file).expect("content").text();
        out.insert(*file, (entry.path.clone(), text));
    }
    out
}

fn shape_text(text: &str, rule: Rule) -> String {
    let mut out = String::new();
    for line in text.split_inclusive('\n') {
        if line.starts_with('!') && rule == Rule::Wider {
            continue;
        }
        if line.starts_with('~') {
            out.push('~');
            if line.ends_with('\n') {
                out.push('\n');
            }
            continue;
        }
        out.push_str(line);
    }
    out
}

/// Which rule a projection shows by. Two of them, as two circles: both obey
/// the gate and both rewrite `~` lines, and the closer one is also shown the
/// `!` lines. So a file with no `!` line is the same file to both.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Rule {
    Wider,
    Closer,
}

/// The rule: what of one revision's files is shown.
fn shown(held: &Held, rule: Rule) -> Held {
    let withheld: BTreeSet<&str> = held
        .values()
        .find(|(path, _)| path == GATE)
        .map(|(_, text)| text.lines().collect())
        .unwrap_or_default();
    held.iter()
        .filter(|(_, (path, _))| path != GATE && !withheld.contains(path.as_str()))
        .map(|(file, (path, text))| (*file, (path.clone(), shape_text(text, rule))))
        .collect()
}

// ---------------------------------------------------------------------------
// A source history, drawn from a seed
// ---------------------------------------------------------------------------

fn moment(step: usize) -> Timestamp {
    format!(
        "2026-12-09T{:02}:{:02}:{:02}-07:00",
        8 + step / 3600,
        (step / 60) % 60,
        step % 60
    )
    .parse()
    .expect("a moment")
}

fn recording(parents: Vec<RevisionId>, step: usize, message: &str) -> Recording {
    Recording {
        parents,
        author: "Adam Harris <adam@example.com>".to_owned(),
        when: moment(step),
        message: format!("{message} {step}"),
        moves: Vec::new(),
        at: Vec::new(),
        accepted: BTreeSet::new(),
        taking: BTreeMap::new(),
        only: Restriction::Everything,
        kinds: Default::default(),
        extensions: Default::default(),
    }
}

fn line(rng: &mut Rng, step: usize) -> String {
    let prefix = match rng.below(10) {
        0 | 1 => "!",
        2 => "~",
        _ => "",
    };
    // A few lines repeat, because repeated text is where a diff has a choice.
    let word = if rng.chance(15) {
        "same".to_owned()
    } else {
        format!("line {step}.{}", rng.below(1000))
    };
    format!("{prefix}{word}\n")
}

fn edit(rng: &mut Rng, step: usize, folder: &mut BTreeMap<String, String>) {
    let path = PATHS[rng.below(PATHS.len())];
    if path == GATE {
        let mut text = String::new();
        for candidate in &PATHS[..PATHS.len() - 1] {
            if rng.chance(30) {
                text.push_str(candidate);
                text.push('\n');
            }
        }
        if text.is_empty() {
            folder.remove(GATE);
        } else {
            folder.insert(GATE.to_owned(), text);
        }
        return;
    }
    let Some(text) = folder.get(path).cloned() else {
        let mut text = String::new();
        for _ in 0..3 + rng.below(4) {
            text.push_str(&line(rng, step));
        }
        folder.insert(path.to_owned(), text);
        return;
    };
    if rng.chance(5) {
        folder.remove(path);
        return;
    }
    let mut lines: Vec<String> = text.split_inclusive('\n').map(str::to_owned).collect();
    for _ in 0..1 + rng.below(3) {
        match rng.below(4) {
            0 | 1 => {
                let at = rng.below(lines.len() + 1);
                lines.insert(at, line(rng, step));
            }
            2 if !lines.is_empty() => {
                let at = rng.below(lines.len());
                lines.remove(at);
            }
            _ if !lines.is_empty() => {
                let at = rng.below(lines.len());
                lines[at] = line(rng, step);
            }
            _ => {}
        }
    }
    if lines.is_empty() {
        lines.push(line(rng, step));
    }
    folder.insert(path.to_owned(), lines.concat());
}

fn folder_of(held: &Held) -> BTreeMap<String, String> {
    held.values().cloned().collect()
}

fn ancestors(store: &Store, of: &RevisionId) -> BTreeSet<RevisionId> {
    store
        .reachable_from(&[*of])
        .expect("ancestry")
        .into_iter()
        .map(|(id, _)| id)
        .collect()
}

/// What a round of source work did.
#[derive(Default, Debug)]
struct Drawn {
    recorded: usize,
    merges: usize,
    refused: usize,
}

fn draw(root: &Path, seed: u64, steps: usize) -> Drawn {
    init(root);
    let mut rng = Rng(seed);
    let mut minting = Rng(seed ^ 0x9e37_79b9_7f4a_7c15);
    let mut revisions: Vec<RevisionId> = Vec::new();
    let mut drawn = Drawn::default();
    for step in 0..steps {
        let mut store = open(root);
        let merge = revisions.len() >= 3 && rng.chance(25);
        if merge {
            let one = revisions[rng.below(revisions.len())];
            let other = revisions[rng.below(revisions.len())];
            if one == other
                || ancestors(&store, &one).contains(&other)
                || ancestors(&store, &other).contains(&one)
            {
                continue;
            }
            let heads = vec![one, other];
            let Ok(merged) = store.merged_tree_of(&heads) else {
                drawn.refused += 1;
                continue;
            };
            let mut beside: BTreeMap<FileId, String> = BTreeMap::new();
            for contest in &merged.contested {
                if let TreeContest::Path { path, files } = contest {
                    for (index, file) in files.iter().enumerate().skip(1) {
                        beside.insert(*file, format!("{path}.{index}"));
                    }
                }
            }
            let mut folder = BTreeMap::new();
            let mut whole = true;
            for (file, entry) in merged.tree.entries() {
                let placed = beside.get(file).unwrap_or(&entry.path).clone();
                match store.merged_content_of(&heads, file) {
                    Ok(content) => {
                        folder.insert(placed, content.state.text());
                    }
                    Err(_) => whole = false,
                }
            }
            if !whole {
                drawn.refused += 1;
                continue;
            }
            // Sometimes the person merging also writes something.
            let wrote = rng.chance(30);
            if wrote {
                edit(&mut rng, step, &mut folder);
            }
            lay(root, &folder);
            let working = Working::read(root, store.skipped()).expect("the folder");
            let mut recording =
                recording(heads, step, if wrote { "merge and write" } else { "merge" });
            recording.at = beside.into_iter().collect();
            match record(&mut store, &working, &recording, &mut minting) {
                Ok(done) => {
                    revisions.push(done.revision);
                    drawn.recorded += 1;
                    drawn.merges += 1;
                }
                Err(_) => drawn.refused += 1,
            }
            continue;
        }
        let parent = (!revisions.is_empty()).then(|| revisions[rng.below(revisions.len())]);
        let mut folder = match &parent {
            Some(parent) => folder_of(&held_at(&store, parent)),
            None => BTreeMap::new(),
        };
        for _ in 0..1 + rng.below(2) {
            edit(&mut rng, step, &mut folder);
        }
        lay(root, &folder);
        let working = Working::read(root, store.skipped()).expect("the folder");
        let recording = recording(parent.into_iter().collect(), step, "work");
        match record(&mut store, &working, &recording, &mut minting) {
            Ok(done) => {
                revisions.push(done.revision);
                drawn.recorded += 1;
            }
            Err(_) => drawn.refused += 1,
        }
    }
    drawn
}

/// Every revision, parents before children, ties broken by the seed.
fn order(store: &Store, seed: u64) -> Vec<RevisionId> {
    let mut rng = Rng(seed);
    let documents = store.documents().expect("documents");
    let mut waiting: BTreeMap<RevisionId, BTreeSet<RevisionId>> = documents
        .iter()
        .map(|(id, document)| (**id, document.parents.clone()))
        .collect();
    let mut out = Vec::new();
    while !waiting.is_empty() {
        let ready: Vec<RevisionId> = waiting
            .iter()
            .filter(|(_, parents)| parents.iter().all(|parent| out.contains(parent)))
            .map(|(id, _)| *id)
            .collect();
        assert!(!ready.is_empty(), "a history is acyclic");
        let next = ready[rng.below(ready.len())];
        waiting.remove(&next);
        out.push(next);
    }
    out
}

// ---------------------------------------------------------------------------
// The projection
// ---------------------------------------------------------------------------

fn projection(bytes: Bytes) -> Projection {
    Projection {
        header: "projection.source".to_owned(),
        // One salt for both rules: a file shown to two circles is one file.
        salt: "toy".to_owned(),
        bytes,
    }
}

/// The rule, as the module asks it: file by file, line by line.
fn answer<F: Filesystem, C: Cache>(
    snapshot: &Snapshot<'_, F, C>,
    rule: Rule,
) -> Result<Answer, String> {
    let tree = snapshot.tree();
    let mut withheld: BTreeSet<String> = BTreeSet::new();
    for (file, path) in tree.files() {
        if path == GATE {
            let text = snapshot
                .lines(file)
                .map_err(|error| error.to_string())?
                .text();
            withheld.extend(text.lines().map(str::to_owned));
        }
    }
    let mut showing = Showing::default();
    for (file, entry) in tree.entries() {
        if entry.path == GATE || withheld.contains(&entry.path) {
            continue;
        }
        if entry.kind != Kind::Lines {
            showing.files.insert(*file, Shown::Whole);
            continue;
        }
        let lines = snapshot.lines(file).map_err(|error| error.to_string())?;
        let answers = lines
            .items()
            .iter()
            .map(|item| {
                if item.text.starts_with('!') && rule == Rule::Wider {
                    Line::Dropped
                } else if item.text.starts_with('~') {
                    Line::Rewritten("~".to_owned())
                } else {
                    Line::Kept
                }
            })
            .collect();
        showing.files.insert(*file, Shown::Lines(answers));
    }
    Ok(Answer::Shown(showing))
}

fn tips(store: &Store) -> Vec<RevisionId> {
    store.history().tips().into_iter().collect()
}

/// Project `heads` into the store at `target_root`, which may hold an earlier
/// run.
fn projected(
    source_root: &Path,
    target_root: &Path,
    heads: &[RevisionId],
    rule: Rule,
    known: &BTreeMap<RevisionId, Option<RevisionId>>,
) -> Projected {
    if !target_root.join("history").exists() {
        init(target_root);
    }
    let source = open(source_root);
    let mut target = open(target_root);
    project(
        &source,
        &mut target,
        &Projecting {
            projection: &projection(Bytes::Copied),
            heads,
            known,
            adopt: false,
        },
        |snapshot| answer(snapshot, rule),
    )
    .unwrap_or_else(|error| panic!("projecting: {error}"))
}

/// Every projected revision holds what the rule shows of its source
/// revision, by an account of the rule that shares nothing with the one the
/// module was given.
fn holds_what_was_shown(source_root: &Path, target_root: &Path, done: &Projected, rule: Rule) {
    let (source, target) = (open(source_root), open(target_root));
    for (revision, at) in &done.at {
        let shown = folder_of(&shown(&held_at(&source, revision), rule));
        let holds = match at {
            Some(at) => folder_of(&held_at(&target, at)),
            None => BTreeMap::new(),
        };
        assert_eq!(
            holds,
            shown,
            "the projection of {} holds what was shown",
            revision.abbreviate(8)
        );
    }
}

fn files_of(root: &Path) -> BTreeMap<PathBuf, Vec<u8>> {
    fn walk(root: &Path, under: &Path, out: &mut BTreeMap<PathBuf, Vec<u8>>) {
        let Ok(listing) = fs::read_dir(under) else {
            return;
        };
        for entry in listing {
            let path = entry.expect("an entry").path();
            if path.is_dir() {
                walk(root, &path, out);
            } else {
                let name = path.strip_prefix(root).expect("under the root").to_owned();
                out.insert(name, fs::read(&path).expect("a file"));
            }
        }
    }
    let mut out = BTreeMap::new();
    walk(root, root, &mut out);
    out
}

/// Every content document a store holds, by digest: operation documents,
/// resolutions and the lines files were created with.
fn content_of(root: &Path) -> BTreeSet<RevisionId> {
    files_of(&root.join("history/operations"))
        .values()
        .map(|bytes| digest(bytes))
        .collect()
}

fn revisions_of(root: &Path) -> BTreeSet<RevisionId> {
    files_of(&root.join("history/revisions"))
        .values()
        .map(|bytes| digest(bytes))
        .collect()
}

/// Copy every file of one store into another, as a sync that knows nothing
/// does (0003): a file already there is left alone.
fn copy_into(from: &Path, to: &Path) {
    for (name, bytes) in files_of(from) {
        let target = to.join(&name);
        if target.exists() {
            continue;
        }
        fs::create_dir_all(target.parent().expect("a parent")).expect("a directory");
        fs::write(target, bytes).expect("a file");
    }
}

fn checked(root: &Path, what: &str) {
    let report = Store::check(root.join("history"));
    let errors: Vec<_> = report.errors().map(ToString::to_string).collect();
    assert!(errors.is_empty(), "{what}: check reports {errors:?}");
}

fn seeds() -> Vec<u64> {
    match std::env::var("HISTORICA_PROJECTION_SEED") {
        Ok(seed) => vec![seed.parse().expect("a seed")],
        Err(_) => (1..=std::env::var("HISTORICA_PROJECTION_ROUNDS")
            .ok()
            .and_then(|rounds| rounds.parse().ok())
            .unwrap_or(20))
            .collect(),
    }
}

#[test]
fn a_projection_holds_what_was_shown_however_it_is_made() {
    let nothing = BTreeMap::new();
    let (mut written, mut merges, mut silent) = (0, 0, 0);
    let (mut wider_content, mut closer_content, mut shared_content) = (0, 0, 0);
    for seed in seeds() {
        let directory = scratch(&format!("seed-{seed}"));
        let source_root = directory.join("source");
        draw(&source_root, seed, 60);
        checked(&source_root, &format!("seed {seed}: the source"));
        let source = open(&source_root);
        let heads = tips(&source);
        let whole = order(&source, seed);

        let first_root = directory.join("first");
        let first = projected(&source_root, &first_root, &heads, Rule::Wider, &nothing);
        checked(&first_root, &format!("seed {seed}: the projection"));
        holds_what_was_shown(&source_root, &first_root, &first, Rule::Wider);
        assert_eq!(
            first.at.len(),
            whole.len(),
            "seed {seed}: every revision is placed"
        );

        // A second run finds everything written and writes nothing. Told
        // what the first run found silent, it asks the rule nothing either.
        let again = projected(&source_root, &first_root, &heads, Rule::Wider, &nothing);
        assert_eq!(again.at, first.at, "seed {seed}: a second run");
        assert!(again.written.is_empty(), "seed {seed}: a second run wrote");
        let told = projected(&source_root, &first_root, &heads, Rule::Wider, &first.at);
        assert_eq!(told.at, first.at, "seed {seed}: a run told what was judged");
        assert_eq!(told.judged, 0, "seed {seed}: a run told what was judged");

        // Made a revision at a time, each run opening the stores afresh and
        // knowing nothing but what the projection's store says, it is the
        // same history.
        let pieces_root = directory.join("pieces");
        for revision in &whole {
            projected(
                &source_root,
                &pieces_root,
                &[*revision],
                Rule::Wider,
                &nothing,
            );
        }
        let pieces = projected(&source_root, &pieces_root, &heads, Rule::Wider, &nothing);
        checked(&pieces_root, &format!("seed {seed}: made in pieces"));
        assert_eq!(pieces.at, first.at, "seed {seed}: made in pieces");
        assert_eq!(
            revisions_of(&pieces_root),
            revisions_of(&first_root),
            "seed {seed}: made in pieces"
        );

        // Two devices that each hold part of the history project what they
        // hold, and their projections are unioned by copying files.
        let mut rng = Rng(seed ^ 0x5eed);
        let union_root = directory.join("union");
        init(&union_root);
        let mut together = BTreeSet::new();
        for device in 0..2 {
            let head = whole[rng.below(whole.len())];
            let part_root = directory.join(format!("device-{device}"));
            let part = projected(&source_root, &part_root, &[head], Rule::Wider, &nothing);
            for (revision, at) in &part.at {
                assert_eq!(
                    first.at[revision],
                    *at,
                    "seed {seed}: a device holding part projected {} otherwise",
                    revision.abbreviate(8)
                );
            }
            together.extend(revisions_of(&part_root));
            copy_into(&part_root.join("history"), &union_root.join("history"));
        }
        checked(
            &union_root,
            &format!("seed {seed}: the union of two devices' projections"),
        );
        assert_eq!(
            revisions_of(&union_root),
            together,
            "seed {seed}: the union"
        );
        assert!(together.is_subset(&revisions_of(&first_root)));

        // A second circle, shown a little more. What the two are shown alike
        // is, document for document, the same bytes.
        let closer_root = directory.join("closer");
        let closer = projected(&source_root, &closer_root, &heads, Rule::Closer, &nothing);
        checked(&closer_root, &format!("seed {seed}: the closer projection"));
        holds_what_was_shown(&source_root, &closer_root, &closer, Rule::Closer);
        let (wider, closer) = (content_of(&first_root), content_of(&closer_root));
        wider_content += wider.len();
        closer_content += closer.len();
        shared_content += wider.intersection(&closer).count();

        let target = open(&first_root);
        written += first.written.len();
        merges += first
            .written
            .iter()
            .filter(|id| {
                target
                    .get(id)
                    .expect("readable")
                    .is_some_and(|document| document.parents.len() > 1)
            })
            .count();
        silent += first.at.len() - first.written.len();
    }
    eprintln!("projected: written {written}, of them merges {merges}; silent {silent}");
    eprintln!(
        "content documents: wider {wider_content}, closer {closer_content}, the same in both {shared_content}"
    );
}

const MARKER: &str = "\\ forgotten";

/// Forgetting some of a source file forgets it in the projection: at every
/// projected revision, the lines standing for the forgotten ones are
/// forgotten, and nothing else is, but for a line that reads as another does.
#[test]
fn a_forgetting_reaches_the_projection() {
    let nothing = BTreeMap::new();
    let (mut rounds, mut reached, mut spared) = (0, 0, 0);
    let mut gone = 0;
    for seed in seeds().into_iter().take(12) {
        let directory = scratch(&format!("forget-{seed}"));
        let source_root = directory.join("source");
        draw(&source_root, seed, 40);
        let whole = order(&open(&source_root), seed);
        let heads = tips(&open(&source_root));
        let target_root = directory.join("projected");
        let done = projected(&source_root, &target_root, &heads, Rule::Wider, &nothing);
        let mut rng = Rng(seed ^ 0xf0f0);

        // Some lines of one file, at one revision.
        let at = whole[rng.below(whole.len())];
        let held = held_at(&open(&source_root), &at);
        let candidates: Vec<(&FileId, &String)> = held
            .iter()
            .filter(|(_, (path, text))| path != GATE && !text.is_empty())
            .map(|(file, (_, text))| (file, text))
            .collect();
        if candidates.is_empty() {
            continue;
        }
        let (file, text) = candidates[rng.below(candidates.len())];
        let file = *file;
        let count = text.split_inclusive('\n').count();
        let first = rng.below(count);
        let last = first + rng.below(3.min(count - first));
        let marks: Vec<String> = text
            .lines()
            .skip(first)
            .take(last - first + 1)
            .filter(|line| !line.ends_with("same"))
            .map(str::to_owned)
            .collect();

        // What the rule selects of the file at every revision, before
        // anything is destroyed.
        let before: BTreeMap<RevisionId, String> = whole
            .iter()
            .filter_map(|revision| {
                let held = held_at(&open(&source_root), revision);
                shown(&held, Rule::Wider)
                    .contains_key(&file)
                    .then(|| (*revision, held[&file].1.clone()))
            })
            .collect();

        let (mut source, mut target) = (open(&source_root), open(&target_root));
        let outcome = forget_through(
            &mut source,
            &mut target,
            &projection(Bytes::Copied),
            &Forgetting {
                revision: at,
                file,
                extent: Extent::Lines {
                    first: first + 1,
                    last: last + 1,
                },
            },
            |snapshot| answer(snapshot, Rule::Wider),
        )
        .unwrap_or_else(|error| panic!("seed {seed}: forgetting through: {error}"));
        rounds += 1;
        reached += outcome.projected;
        checked(&source_root, &format!("seed {seed}: the source"));
        checked(&target_root, &format!("seed {seed}: the projection"));

        // The projection is what the rule selected of the source as it now
        // stands: a forgotten line is forgotten, and every other line is
        // what it was.
        let (source, target) = (open(&source_root), open(&target_root));
        for (revision, was) in &before {
            let Some(landed) = done.at[revision] else {
                continue;
            };
            let now: Vec<String> = held_at(&source, revision)[&file]
                .1
                .split_inclusive('\n')
                .map(str::to_owned)
                .collect();
            let expected: String = was
                .split_inclusive('\n')
                .zip(&now)
                .filter(|(was, _)| !was.starts_with('!'))
                .map(|(was, now)| {
                    if now.starts_with(MARKER) {
                        now.clone()
                    } else if was.starts_with('~') {
                        "~\n".to_owned()
                    } else {
                        now.clone()
                    }
                })
                .collect();
            let landed_tree = held_at(&target, &landed);
            let path = &held_at(&source, revision)[&file].0;
            let holds = landed_tree
                .values()
                .find(|(at, _)| at == path)
                .map(|(_, text)| text.clone())
                .expect("the projected file");
            if holds != expected {
                // A projected line may be forgotten where the source's is
                // not only where the two read alike: the projection names its
                // lines by its own diff, and two lines that read alike are
                // one line to a diff.
                let differing = holds
                    .lines()
                    .zip(expected.lines())
                    .filter(|(held, wanted)| held != wanted)
                    .collect::<Vec<_>>();
                assert!(
                    holds.lines().count() == expected.lines().count()
                        && differing.iter().all(|(held, wanted)| {
                            held.starts_with(MARKER) && (*wanted == "~" || wanted.ends_with("same"))
                        }),
                    "seed {seed}: at {} the projection holds\n{holds}\nand the rule selects\n{expected}",
                    revision.abbreviate(8)
                );
                spared += differing.len();
            }
        }

        // And the bytes are gone from both stores, stand-ins included.
        let holds = |root: &Path, mark: &str| {
            files_of(&root.join("history")).values().any(|bytes| {
                String::from_utf8_lossy(bytes)
                    .lines()
                    .any(|line| line.trim_start_matches(['+', '-']) == mark)
            })
        };
        for mark in &marks {
            if holds(&source_root, mark) {
                // Still in the source under another name: typed twice, or
                // stated anew by a merge. Not what this forgetting destroys.
                continue;
            }
            gone += 1;
            assert!(
                !holds(&target_root, mark),
                "seed {seed}: the projection still holds a forgotten line, {mark:?}"
            );
        }
    }
    eprintln!(
        "forgettings {rounds}: asked of projections {reached}, lines forgotten there beyond \
         the source's {spared}; forgotten lines gone from both stores {gone}"
    );
}

/// A file of bytes is shown by digest. Its bytes come with it or are held
/// elsewhere, as the projection is told, and forgetting them reaches it.
#[test]
fn a_file_of_bytes_is_shown_by_digest() {
    let nothing = BTreeMap::new();
    let directory = scratch("bytes");
    let source_root = directory.join("source");
    init(&source_root);
    let mut minting = Rng(3);
    let photo: Vec<u8> = vec![0, 159, 146, 150, 0, 1, 2, 3];
    let record_folder = |parents: Vec<RevisionId>, step: usize, minting: &mut Rng| {
        let mut store = open(&source_root);
        let working = Working::read(&source_root, store.skipped()).expect("the folder");
        record(
            &mut store,
            &working,
            &recording(parents, step, "work"),
            minting,
        )
        .expect("a record")
        .revision
    };
    fs::write(source_root.join("a.md"), "shown\n!hidden\n").expect("a file");
    fs::write(source_root.join("photo.bin"), &photo).expect("a file");
    let first = record_folder(Vec::new(), 0, &mut minting);
    // Withheld, and shown again: 0008's new file, holding the same bytes.
    fs::write(source_root.join(GATE), "photo.bin\n").expect("a file");
    let second = record_folder(vec![first], 1, &mut minting);
    fs::remove_file(source_root.join(GATE)).expect("removing the gate");
    let third = record_folder(vec![second], 2, &mut minting);

    let payload = digest(&photo);
    for (bytes, name) in [(Bytes::Copied, "copied"), (Bytes::Named, "named")] {
        let target_root = directory.join(name);
        init(&target_root);
        let source = open(&source_root);
        let mut target = open(&target_root);
        let done = project(
            &source,
            &mut target,
            &Projecting {
                projection: &projection(bytes),
                heads: &[third],
                known: &nothing,
                adopt: false,
            },
            |snapshot| answer(snapshot, Rule::Wider),
        )
        .expect("a projection");
        checked(&target_root, name);
        let target = open(&target_root);
        let at = |revision: &RevisionId| {
            target
                .tree(&done.at[revision].expect("shown"))
                .expect("a tree")
        };
        let shows = |tree: &historica::tree::Tree| {
            tree.entries()
                .find(|(_, entry)| entry.path == "photo.bin")
                .map(|(file, entry)| (*file, entry.payload))
        };
        let (was, held) = shows(&at(&first)).expect("the photograph is shown");
        assert_eq!(held, Some(payload));
        assert_eq!(shows(&at(&second)), None, "withheld");
        let (is, held) = shows(&at(&third)).expect("shown again");
        assert_eq!(held, Some(payload));
        assert_ne!(was, is, "a file that comes back is a new file");
        assert_eq!(
            target.payload(&payload).expect("readable").is_some(),
            bytes == Bytes::Copied,
            "{name}: whether the bytes came"
        );
    }

    // Forgetting the photograph destroys it in the projection that holds it.
    let target_root = directory.join("copied");
    let (mut source, mut target) = (open(&source_root), open(&target_root));
    let file = *source
        .tree(&third)
        .expect("a tree")
        .entries()
        .find(|(_, entry)| entry.path == "photo.bin")
        .expect("the photograph")
        .0;
    let outcome = forget_through(
        &mut source,
        &mut target,
        &projection(Bytes::Copied),
        &Forgetting {
            revision: third,
            file,
            extent: Extent::Whole,
        },
        |snapshot| answer(snapshot, Rule::Wider),
    )
    .expect("forgetting through");
    assert_eq!(outcome.projected, 1);
    for root in [&source_root, &target_root] {
        assert!(
            !files_of(&root.join("history"))
                .values()
                .any(|bytes| *bytes == photo),
            "the bytes are gone from {}",
            root.display()
        );
        checked(root, "after forgetting the photograph");
    }
}

// ---------------------------------------------------------------------------
// By hand: the shapes a caller's history takes
// ---------------------------------------------------------------------------

/// Record the folder as it stands, on `parents`.
fn recorded(root: &Path, parents: Vec<RevisionId>, step: usize, minting: &mut Rng) -> RevisionId {
    let mut store = open(root);
    let working = Working::read(root, store.skipped()).expect("the folder");
    record(
        &mut store,
        &working,
        &recording(parents, step, "work"),
        minting,
    )
    .expect("a record")
    .revision
}

fn projecting_with<E: std::fmt::Display>(
    source_root: &Path,
    target_root: &Path,
    heads: &[RevisionId],
    adopt: bool,
    rule: impl FnMut(&Snapshot<'_, historica::fs::Disk, historica::cache::NoCache>) -> Result<Answer, E>,
) -> Projected {
    if !target_root.join("history").exists() {
        init(target_root);
    }
    let source = open(source_root);
    let mut target = open(target_root);
    project(
        &source,
        &mut target,
        &Projecting {
            projection: &projection(Bytes::Copied),
            heads,
            known: &BTreeMap::new(),
            adopt,
        },
        rule,
    )
    .unwrap_or_else(|error| panic!("projecting: {error}"))
}

/// A run a copy projected and then folded into one revision: the projection
/// goes on from what it had written, and is not begun again beside itself.
#[test]
fn what_supersedes_projected_work_stands_on_its_projection() {
    use historica::record::squash::{Squashing, squash};
    let nothing = BTreeMap::new();
    let directory = scratch("superseded");
    let source_root = directory.join("source");
    init(&source_root);
    let mut minting = Rng(5);
    let write = |text: &str| fs::write(source_root.join("a.md"), text).expect("a file");
    write("one\n");
    let base = recorded(&source_root, Vec::new(), 0, &mut minting);
    write("one\ntwo\n");
    let middle = recorded(&source_root, vec![base], 1, &mut minting);
    write("one\ntwo\nthree\n");
    let tip = recorded(&source_root, vec![middle], 2, &mut minting);

    let target_root = directory.join("projected");
    let before = projected(&source_root, &target_root, &[tip], Rule::Wider, &nothing);
    let published = before.at[&tip].expect("shown");

    // The sitting is folded, and the writing goes on.
    let folded = squash(
        &mut open(&source_root),
        &Squashing {
            base,
            tip,
            message: None,
            reviser: "Adam Harris <adam@example.com>".to_owned(),
            revised: moment(3),
        },
        &mut minting,
    )
    .expect("a squash")
    .revision;
    write("one\ntwo\nthree\nfour\n");
    let after = recorded(&source_root, vec![folded], 4, &mut minting);

    let done = projected(&source_root, &target_root, &[after], Rule::Wider, &nothing);
    assert_eq!(
        done.at[&folded],
        Some(published),
        "the fold shows what was published"
    );
    assert_eq!(
        done.written.len(),
        1,
        "and the next revision is the only one written"
    );
    let target = open(&target_root);
    let head = done.at[&after].expect("shown");
    assert_eq!(
        target.get(&head).expect("readable").expect("held").parents,
        BTreeSet::from([published]),
        "standing on what was published"
    );
    assert_eq!(target.history().tips(), BTreeSet::from([head]), "one line");
    checked(&target_root, "after a fold");

    // A copy that only ever saw the fold projects the same files and text,
    // on a line of its own: the one place two copies differ.
    let other_root = directory.join("other");
    let other = projected(&source_root, &other_root, &[after], Rule::Wider, &nothing);
    holds_what_was_shown(&source_root, &other_root, &other, Rule::Wider);
    assert_ne!(other.at[&after], done.at[&after]);
}

/// A rule that hands back text writes what one that selects lines writes, and
/// one that cannot judge a revision leaves it standing where its parent does.
#[test]
fn a_rule_may_answer_with_text_or_not_at_all() {
    let nothing = BTreeMap::new();
    let directory = scratch("text");
    let source_root = directory.join("source");
    draw(&source_root, 7, 40);
    let source = open(&source_root);
    let heads = tips(&source);

    let selected_root = directory.join("selected");
    let selected = projected(&source_root, &selected_root, &heads, Rule::Wider, &nothing);

    let as_text = |snapshot: &Snapshot<'_, historica::fs::Disk, historica::cache::NoCache>| {
        let Answer::Shown(mut showing) = answer(snapshot, Rule::Wider)? else {
            unreachable!("the toy rule always answers");
        };
        for (file, shown) in &mut showing.files {
            if matches!(shown, Shown::Lines(_)) {
                let text = snapshot
                    .lines(file)
                    .map_err(|error| error.to_string())?
                    .text();
                *shown = Shown::Text(shape_text(&text, Rule::Wider));
            }
        }
        Ok::<_, String>(Answer::Shown(showing))
    };
    let text_root = directory.join("text");
    let text = projecting_with(&source_root, &text_root, &heads, false, as_text);
    assert_eq!(
        text.at, selected.at,
        "text and a selection are one projection"
    );

    // What `project` will ask about is what it asks about.
    let fresh = directory.join("fresh");
    init(&fresh);
    let asked = historica::project::unjudged(
        &source,
        &open(&fresh),
        &Projecting {
            projection: &projection(Bytes::Copied),
            heads: &heads,
            known: &nothing,
            adopt: false,
        },
    )
    .expect("the revisions to judge");
    assert_eq!(asked.len(), selected.judged);

    // A rule that stops part of the way leaves a run another finishes.
    let stopped_root = directory.join("stopped");
    let mut asked_so_far = 0;
    let part = projecting_with(&source_root, &stopped_root, &heads, false, |snapshot| {
        asked_so_far += 1;
        if asked_so_far > 10 {
            return Ok::<_, String>(Answer::Stop);
        }
        answer(snapshot, Rule::Wider)
    });
    assert!(part.stopped);
    assert_eq!(part.judged, 10);
    let rest = projected(&source_root, &stopped_root, &heads, Rule::Wider, &part.at);
    assert!(!rest.stopped);
    assert_eq!(rest.at, selected.at, "stopped and gone on with");

    // One revision the rule cannot judge.
    let skipped = asked[asked.len() / 2];
    let partial_root = directory.join("partial");
    let partial = projecting_with(&source_root, &partial_root, &heads, false, |snapshot| {
        if *snapshot.revision() == skipped {
            return Ok::<_, String>(Answer::Unjudged);
        }
        answer(snapshot, Rule::Wider)
    });
    assert_eq!(partial.unjudged, vec![skipped]);
    checked(&partial_root, "with a revision unjudged");
    let source_document = source
        .get(&skipped)
        .expect("readable")
        .expect("held")
        .clone();
    if let Some(parent) = source_document.parents.iter().next()
        && source_document.parents.len() == 1
    {
        assert_eq!(
            partial.at[&skipped], partial.at[parent],
            "it stands where its parent does"
        );
    }
}

/// A rule that knows a file did not change, nor anything its showing turns
/// on, may say it shows as it did, and the projection is the one it would
/// have written from the text. Said of a file the projection does not show
/// yet, it is refused.
#[test]
fn a_rule_may_say_a_file_shows_as_it_did() {
    let nothing = BTreeMap::new();
    let directory = scratch("held");
    let source_root = directory.join("source");
    draw(&source_root, 7, 40);
    let source = open(&source_root);
    let heads = tips(&source);
    let selected_root = directory.join("selected");
    let selected = projected(&source_root, &selected_root, &heads, Rule::Wider, &nothing);

    // Held where the revision has one parent and touched neither the file
    // nor the gate; the text otherwise.
    let mut held = 0;
    let rule = |snapshot: &Snapshot<'_, historica::fs::Disk, historica::cache::NoCache>| {
        let document = source
            .get(snapshot.revision())
            .map_err(|error| error.to_string())?
            .expect("held")
            .clone();
        let touched = |file: &FileId| {
            document.added.contains_key(file)
                || document.edited.contains_key(file)
                || document.moved.contains_key(file)
                || document.modes.contains_key(file)
                || document.links.contains_key(file)
                || document.dropped.contains(file)
        };
        // A dropped gate is not in the tree to ask about, so a revision
        // that drops anything is not taken for quiet.
        let gate_touched = !document.dropped.is_empty()
            || snapshot
                .tree()
                .files()
                .any(|(file, path)| path == GATE && touched(file));
        let quiet = document.parents.len() == 1 && document.supersedes.is_empty() && !gate_touched;
        let Answer::Shown(mut showing) = answer(snapshot, Rule::Wider)? else {
            unreachable!("the toy rule always answers");
        };
        for (file, shown) in &mut showing.files {
            if quiet && !touched(file) {
                *shown = Shown::Held;
                held += 1;
            } else if matches!(shown, Shown::Lines(_)) {
                let text = snapshot
                    .lines(file)
                    .map_err(|error| error.to_string())?
                    .text();
                *shown = Shown::Text(shape_text(&text, Rule::Wider));
            }
        }
        Ok::<_, String>(Answer::Shown(showing))
    };
    let held_root = directory.join("held");
    let done = projecting_with(&source_root, &held_root, &heads, false, rule);
    assert!(held > 0, "the rule said some file was held");
    assert_eq!(done.at, selected.at, "held and shown are one projection");
    assert_eq!(
        revisions_of(&held_root),
        revisions_of(&selected_root),
        "the same revisions, byte for byte"
    );
    checked(&held_root, "a projection with held files");

    // Said of everything, it is refused where nothing is shown yet.
    let eager_root = directory.join("eager");
    init(&eager_root);
    let refused = project(
        &open(&source_root),
        &mut open(&eager_root),
        &Projecting {
            projection: &projection(Bytes::Copied),
            heads: &heads,
            known: &nothing,
            adopt: false,
        },
        |snapshot| {
            let Answer::Shown(mut showing) = answer(snapshot, Rule::Wider)? else {
                unreachable!("the toy rule always answers");
            };
            for shown in showing.files.values_mut() {
                *shown = Shown::Held;
            }
            Ok::<_, String>(Answer::Shown(showing))
        },
    );
    assert!(
        matches!(
            refused,
            Err(historica::project::ProjectError::NotHeld { .. })
        ),
        "{refused:?}"
    );
}

/// A store another writer began, its files named as that writer named them
/// and its revisions naming their source in the same header, is continued:
/// with `adopt`, its files stay the files they are.
#[test]
fn a_store_another_writer_began_is_continued() {
    let directory = scratch("adopted");
    let source_root = directory.join("source");
    init(&source_root);
    let mut minting = Rng(9);
    fs::write(source_root.join("a.md"), "one\n!hidden\n").expect("a file");
    let first = recorded(&source_root, Vec::new(), 0, &mut minting);
    fs::write(source_root.join("a.md"), "one\n!hidden\ntwo\n").expect("a file");
    let second = recorded(&source_root, vec![first], 1, &mut minting);

    for (adopt, name) in [(true, "adopting"), (false, "not")] {
        // The older writer: the shown folder, recorded, as a folder is.
        let target_root = directory.join(name);
        init(&target_root);
        fs::write(target_root.join("a.md"), "one\n").expect("a file");
        let mut store = open(&target_root);
        let working = Working::read(&target_root, store.skipped()).expect("the folder");
        let mut older = recording(Vec::new(), 0, "work");
        older.extensions = BTreeMap::from([("projection.source".to_owned(), first.to_string())]);
        let began = record(&mut store, &working, &older, &mut minting).expect("a record");
        let file = *began.plan.added.keys().next().expect("a file");

        let done = projecting_with(&source_root, &target_root, &[second], adopt, |snapshot| {
            answer(snapshot, Rule::Wider)
        });
        assert_eq!(
            done.at[&first],
            Some(began.revision),
            "what it wrote is read"
        );
        let target = open(&target_root);
        let head = done.at[&second].expect("shown");
        let tree = target.tree(&head).expect("a tree");
        assert_eq!(tree.len(), 1);
        assert_eq!(
            tree.entry(&file).is_some(),
            adopt,
            "{name}: whether the file is the one the older writer added"
        );
        assert_eq!(
            folder_of(&held_at(&target, &head)),
            BTreeMap::from([("a.md".to_owned(), "one\ntwo\n".to_owned())])
        );
        checked(&target_root, name);
    }
}
