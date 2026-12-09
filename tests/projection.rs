//! A projection, prototyped: one history re-recorded through a rule that says
//! what of each revision is shown.
//!
//! This is an experiment, not a decision. The question it asks is whether a
//! second history derived from a first can keep the first's *shape* — a
//! projected revision standing on the projections of its source's parents,
//! merges included — and be a pure function of the source, so that two copies
//! projecting the same revisions write the same bytes.
//!
//! Each projected revision is stated whole (`record::state`): the shown
//! files, by identifier, on the projected parents. So what a projected merge
//! says about a file is what `record` says at any merge (0032's resolution
//! where the parents differ, the walk proposing and the shown text deciding),
//! and nothing is minted: the change is derived from the source's, and a file
//! from the source file and the revision that begins showing it.
//!
//! The rule here is a toy with the three shapes a real one has:
//!
//! - a file is withheld whole when `gate.md` names its path, so what is shown
//!   changes without the file being edited;
//! - a line beginning `!` is dropped;
//! - a line beginning `~` is replaced by `~`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use historica::core::{ChangeId, FileId, RevisionId};
use historica::format::{Timestamp, digest};
use historica::record::state::{Stated, StatedContent, Statement, state};
use historica::record::{Entropy, RecordError, Recording, Restriction, SourceError, record};
use historica::store::{Extent, Forgetting, Store};
use historica::tree::{Kind, TreeContest};
use historica::working::Working;

const GATE: &str = "gate.md";
const SOURCE_HEADER: &str = "projection.source";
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

/// What projecting a history did.
#[derive(Default, Debug)]
struct Projected {
    /// Where each source revision's shown state is held: the projected
    /// revision, or `None` where nothing has been shown yet.
    at: BTreeMap<RevisionId, Option<RevisionId>>,
    /// At each projected revision, which of its files shows which source
    /// file. Decision 0008 makes a file that comes back a new file, so a page
    /// withheld and shown again is not the file it was, and the projection
    /// has to say which one it is now.
    names: BTreeMap<RevisionId, BTreeMap<FileId, FileId>>,
    /// Revisions written.
    written: usize,
    /// Of those, merges.
    merges: usize,
    /// Source revisions that changed nothing shown.
    silent: usize,
    /// Files a merge dropped because two of its parents each began showing
    /// one source file, under two names.
    second_copies: usize,
    /// Files at a projected merge, and how many the algorithm alone would
    /// have merged to what the source's merge shows.
    merged_files: usize,
    commuting_files: usize,
    /// Resolutions written, the lines they kept by reference, and the lines
    /// they stated anew.
    resolutions: usize,
    kept: usize,
    restated: usize,
    /// Set where the projection met something `record` has no spelling for
    /// from a folder, and stopped: what, in words.
    stopped: Option<String>,
}

fn derived_change(source: &ChangeId) -> ChangeId {
    let named = digest(format!("projection\n{source}\n").as_bytes());
    let mut bytes = [0u8; 12];
    bytes.copy_from_slice(&named.as_bytes()[..12]);
    ChangeId::from_bytes(bytes)
}

/// The file a source file is shown as, where the projection adds it at the
/// projection of `at`. Derived, so every copy projecting `at` names it alike;
/// and from `at`, so a file shown a second time is 0008's new file.
fn derived_file(source: &FileId, at: &RevisionId) -> FileId {
    let named = digest(format!("projection\n{source}\n{at}\n").as_bytes());
    let mut bytes = [0u8; 12];
    bytes.copy_from_slice(&named.as_bytes()[..12]);
    FileId::from_bytes(bytes)
}

fn project(source_root: &Path, target_root: &Path, order: &[RevisionId], rule: Rule) -> Projected {
    init(target_root);
    let source = open(source_root);
    let mut out = Projected::default();
    for revision in order {
        let document = source
            .get(revision)
            .expect("readable")
            .expect("held")
            .clone();
        let mut target = open(target_root);

        // Where this revision stands in the projection: its parents'
        // projections, less any that another of them already stands on.
        let stood: BTreeSet<RevisionId> = document
            .parents
            .iter()
            .filter_map(|parent| out.at[parent])
            .collect();
        let bases: Vec<RevisionId> = stood
            .iter()
            .filter(|base| {
                !stood
                    .iter()
                    .any(|other| other != *base && ancestors(&target, other).contains(base))
            })
            .copied()
            .collect();

        let shown_source = shown(&held_at(&source, revision), rule);
        if bases.is_empty() && shown_source.is_empty() {
            out.at.insert(*revision, None);
            out.silent += 1;
            continue;
        }

        let before = match bases.len() {
            0 => None,
            _ => Some(target.merged_tree_of(&bases).expect("a merged tree").tree),
        };

        // Which projected file each shown file is: the one a base already
        // shows it as, if the merged tree still holds it, and otherwise a new
        // one. Two bases that each began showing it name it differently, and
        // the lower name is kept; the other is not stated, and so is dropped.
        let mut names: BTreeMap<FileId, FileId> = BTreeMap::new();
        for file in shown_source.keys() {
            let alive: BTreeSet<FileId> = bases
                .iter()
                .filter_map(|base| out.names[base].get(file))
                .filter(|named| {
                    before
                        .as_ref()
                        .is_some_and(|tree| tree.entry(named).is_some())
                })
                .copied()
                .collect();
            out.second_copies += alive.len().saturating_sub(1);
            names.insert(
                *file,
                alive
                    .first()
                    .copied()
                    .unwrap_or_else(|| derived_file(file, revision)),
            );
        }
        let shown: Held = shown_source
            .iter()
            .map(|(file, held)| (names[file], held.clone()))
            .collect();

        // What the algorithm alone would make of these parents, before the
        // statement says what the source's merge shows.
        if bases.len() > 1 && !document.message.starts_with("merge and write") {
            for (file, (_, text)) in &shown {
                if before
                    .as_ref()
                    .is_none_or(|tree| tree.entry(file).is_none())
                {
                    continue;
                }
                out.merged_files += 1;
                if let Ok(proposed) = target.proposed_content_of(&bases, file)
                    && proposed.state.text() == *text
                {
                    out.commuting_files += 1;
                }
            }
        }

        let statement = Statement {
            parents: bases.clone(),
            author: document.author.clone(),
            when: document.when.clone(),
            message: document.message.clone(),
            change: derived_change(&document.change),
            extensions: BTreeMap::from([(SOURCE_HEADER.to_owned(), revision.to_string())]),
            files: shown
                .iter()
                .map(|(file, (path, text))| {
                    (
                        *file,
                        Stated {
                            path: path.clone(),
                            mode: Default::default(),
                            content: StatedContent::Lines(text.clone()),
                        },
                    )
                })
                .collect(),
        };
        match state(&mut target, &statement) {
            Ok(done) => {
                out.written += 1;
                out.merges += usize::from(bases.len() > 1);
                for change in done.plan.edited.values() {
                    if let historica::record::Change::Resolution(resolution) = change {
                        out.resolutions += 1;
                        for piece in &resolution.pieces {
                            match piece {
                                historica::format::Piece::Keep { count, .. } => {
                                    out.kept += count;
                                }
                                historica::format::Piece::Insert { items } => {
                                    out.restated += items.len();
                                }
                            }
                        }
                    }
                }
                out.at.insert(*revision, Some(done.revision));
                out.names.insert(done.revision, names);
            }
            Err(RecordError::NothingToRecord) if bases.len() == 1 => {
                out.silent += 1;
                out.at.insert(*revision, Some(bases[0]));
            }
            Err(RecordError::EmptiedByMerge { paths }) => {
                out.stopped = Some(format!("a merge would leave {paths:?} empty"));
                return out;
            }
            Err(error) => panic!(
                "projecting {} onto {:?}: {error}",
                revision.abbreviate(8),
                bases
                    .iter()
                    .map(|base| base.abbreviate(8))
                    .collect::<Vec<_>>(),
            ),
        }

        // The projection holds what the rule showed, as the files it was
        // told they are.
        let target = open(target_root);
        let landed = out.at[revision].expect("something is shown");
        assert_eq!(
            held_at(&target, &landed),
            shown,
            "the projection of {} holds what was shown",
            revision.abbreviate(8)
        );
    }
    out
}

fn files_of(root: &Path) -> BTreeMap<PathBuf, Vec<u8>> {
    fn walk(root: &Path, under: &Path, out: &mut BTreeMap<PathBuf, Vec<u8>>) {
        for entry in fs::read_dir(under).expect("a listing") {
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
fn a_projection_holds_what_was_shown_and_is_the_same_in_any_order() {
    let mut total = Projected::default();
    let mut drawn_merges = 0;
    let mut stopped = 0;
    let (mut wider_content, mut closer_content, mut shared_content) = (0, 0, 0);
    for seed in seeds() {
        let directory = scratch(&format!("seed-{seed}"));
        let source_root = directory.join("source");
        let drawn = draw(&source_root, seed, 60);
        drawn_merges += drawn.merges;
        let source = open(&source_root);
        let report = Store::check(source_root.join("history"));
        let errors: Vec<_> = report.errors().collect();
        assert!(
            errors.is_empty(),
            "seed {seed}: the source's check reports {errors:?}"
        );

        let checked = |root: &Path, what: &str| {
            let report = Store::check(root.join("history"));
            let errors: Vec<_> = report.errors().collect();
            assert!(
                errors.is_empty(),
                "seed {seed}: {what}: check reports {errors:?}"
            );
        };

        let whole = order(&source, seed);
        let first_root = directory.join("first");
        let first = project(&source_root, &first_root, &whole, Rule::Wider);
        checked(&first_root, "the projection");
        if let Some(why) = &first.stopped {
            eprintln!("seed {seed}: stopped, {why}");
            stopped += 1;
            continue;
        }

        // The same history, projected in another order, is the same history.
        let second_root = directory.join("second");
        let second = project(
            &source_root,
            &second_root,
            &order(&source, seed ^ 0xabcdef),
            Rule::Wider,
        );
        assert_eq!(
            first.at, second.at,
            "seed {seed}: an order changed a projection"
        );
        assert_eq!(
            revisions_of(&first_root),
            revisions_of(&second_root),
            "seed {seed}: the two stores hold different revisions"
        );

        // Two devices that each hold part of the history project what they
        // hold, and their projections are unioned by copying files. Each part
        // is what the whole projection says of those revisions, and the union
        // is a store.
        let mut rng = Rng(seed ^ 0x5eed);
        let union_root = directory.join("union");
        init(&union_root);
        let mut together = BTreeSet::new();
        for device in 0..2 {
            let head = whole[rng.below(whole.len())];
            let holds = ancestors(&source, &head);
            let part: Vec<RevisionId> = whole
                .iter()
                .filter(|revision| holds.contains(revision))
                .copied()
                .collect();
            let part_root = directory.join(format!("device-{device}"));
            let projected = project(&source_root, &part_root, &part, Rule::Wider);
            for (revision, at) in &projected.at {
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
        checked(&union_root, "the union of two devices' projections");
        assert_eq!(
            revisions_of(&union_root),
            together,
            "seed {seed}: the union"
        );
        assert!(
            together.is_subset(&revisions_of(&first_root)),
            "seed {seed}: a device wrote a revision the whole projection does not hold"
        );

        // A second circle, shown a little more. What the two are shown alike
        // is, document for document, the same bytes.
        let closer_root = directory.join("closer");
        let closer = project(&source_root, &closer_root, &whole, Rule::Closer);
        checked(&closer_root, "the closer projection");
        if closer.stopped.is_none() {
            let (wider, closer) = (content_of(&first_root), content_of(&closer_root));
            wider_content += wider.len();
            closer_content += closer.len();
            shared_content += wider.intersection(&closer).count();
        }

        total.written += first.written;
        total.merges += first.merges;
        total.silent += first.silent;
        total.second_copies += first.second_copies;
        total.merged_files += first.merged_files;
        total.commuting_files += first.commuting_files;
        total.resolutions += first.resolutions;
        total.kept += first.kept;
        total.restated += first.restated;
    }
    eprintln!("seeds stopped early: {stopped}");
    eprintln!(
        "source merges {drawn_merges}; projected: written {}, merges {}, silent {}, \
         second copies dropped at merges {}",
        total.written, total.merges, total.silent, total.second_copies,
    );
    eprintln!(
        "at merges where nobody wrote: {} files, the algorithm alone agreed on {}",
        total.merged_files, total.commuting_files
    );
    eprintln!(
        "resolutions {}: lines kept by reference {}, lines stated anew {}",
        total.resolutions, total.kept, total.restated
    );
    eprintln!(
        "content documents: wider {wider_content}, closer {closer_content}, the same in both {shared_content}"
    );
}

/// Which of a file's lines the rule shows, by index, and whether each is
/// rewritten: the rule's answer as a selection rather than as text.
fn selected(text: &str, rule: Rule) -> Vec<(usize, bool)> {
    text.split_inclusive('\n')
        .enumerate()
        .filter(|(_, line)| !(line.starts_with('!') && rule == Rule::Wider))
        .map(|(at, line)| (at, line.starts_with('~')))
        .collect()
}

const MARKER: &str = "\\ forgotten";

/// Forgetting some of a source file forgets it in the projection: at every
/// projected revision, the lines standing for the forgotten ones are
/// forgotten, and nothing else is.
///
/// The device that forgets does both while it still holds the text, because
/// the rule cannot be asked about lines whose bytes are gone. The projected
/// lines are found exactly, from the rule's selection: line `j` of a
/// projected file is the `j`th line the rule selected of the source file.
#[test]
fn a_forgetting_reaches_the_projection() {
    let (mut rounds, mut reached, mut spared) = (0, 0, 0);
    let (mut gone, mut kept_by_source, mut left_in_stand_ins) = (0, 0, 0);
    for seed in seeds().into_iter().take(12) {
        let directory = scratch(&format!("forget-{seed}"));
        let source_root = directory.join("source");
        draw(&source_root, seed, 40);
        let whole = order(&open(&source_root), seed);
        let target_root = directory.join("projected");
        let projected = project(&source_root, &target_root, &whole, Rule::Wider);
        if projected.stopped.is_some() {
            continue;
        }
        let mut rng = Rng(seed ^ 0xf0f0);
        let mut source = open(&source_root);

        // Some lines of one file, at one revision.
        let at = whole[rng.below(whole.len())];
        let held = held_at(&source, &at);
        let Some((file, (_, text))) = held
            .iter()
            .filter(|(_, (path, _))| path != GATE)
            .nth(rng.below(held.len().max(1)) % held.len().max(1))
            .or_else(|| held.iter().find(|(_, (path, _))| path != GATE))
        else {
            continue;
        };
        let file = *file;
        let count = text.split_inclusive('\n').count();
        if count == 0 {
            continue;
        }
        let first = rng.below(count);
        let last = first + rng.below(3.min(count - first));
        let named = source.merged_content(&at, &file).expect("the file's items");
        if named.state.text() != *text {
            continue;
        }
        let forgotten: BTreeSet<(RevisionId, usize)> =
            named.references[first..=last].iter().copied().collect();
        let marks: Vec<String> = named.state.items()[first..=last]
            .iter()
            .map(|item| item.text.clone())
            .filter(|text| !text.ends_with("same"))
            .collect();

        // Before anything is destroyed: at every revision, which lines the
        // rule selects, and which projected lines stand for forgotten ones.
        let mut selections: BTreeMap<RevisionId, Vec<(usize, bool)>> = BTreeMap::new();
        let mut spans: BTreeSet<(RevisionId, FileId, usize, usize)> = BTreeSet::new();
        let mut usable = true;
        for revision in &whole {
            let Some(landed) = projected.at[revision] else {
                continue;
            };
            let held = held_at(&source, revision);
            if !shown(&held, Rule::Wider).contains_key(&file) {
                continue;
            }
            let text = &held[&file].1;
            let items = source.merged_content(revision, &file).expect("items");
            if items.state.text() != *text {
                usable = false;
                break;
            }
            let selection = selected(text, Rule::Wider);
            let as_file = projected.names[&landed][&file];
            let mut run: Option<(usize, usize)> = None;
            for (line, (index, _)) in selection.iter().enumerate() {
                if forgotten.contains(&items.references[*index]) {
                    run = Some(match run {
                        Some((from, to)) if to + 1 == line => (from, line),
                        Some((from, to)) => {
                            spans.insert((landed, as_file, from + 1, to + 1));
                            (line, line)
                        }
                        None => (line, line),
                    });
                }
            }
            if let Some((from, to)) = run {
                spans.insert((landed, as_file, from + 1, to + 1));
            }
            selections.insert(*revision, selection);
        }
        if !usable {
            continue;
        }
        rounds += 1;

        for (revision, file, first, last) in &spans {
            let mut target = open(&target_root);
            target
                .forget(&Forgetting {
                    revision: *revision,
                    file: *file,
                    extent: Extent::Lines {
                        first: *first,
                        last: *last,
                    },
                })
                .expect("forgetting in the projection");
            reached += 1;
        }
        source
            .forget(&Forgetting {
                revision: at,
                file,
                extent: Extent::Lines {
                    first: first + 1,
                    last: last + 1,
                },
            })
            .expect("forgetting in the source");

        for (root, what) in [
            (&source_root, "the source"),
            (&target_root, "the projection"),
        ] {
            let report = Store::check(root.join("history"));
            let errors: Vec<_> = report.errors().collect();
            assert!(
                errors.is_empty(),
                "seed {seed}: {what}: check reports {errors:?}"
            );
        }

        // The projection is what the rule selected of the source as it now
        // stands: a forgotten line is forgotten, and every other line is
        // what it was.
        let (source, target) = (open(&source_root), open(&target_root));
        for (revision, selection) in &selections {
            let landed = projected.at[revision].expect("it was shown");
            let now: Vec<String> = held_at(&source, revision)[&file]
                .1
                .split_inclusive('\n')
                .map(str::to_owned)
                .collect();
            let expected: String = selection
                .iter()
                .map(|(index, rewritten)| {
                    let line = &now[*index];
                    if line.starts_with(MARKER) || !rewritten {
                        line.clone()
                    } else if line.ends_with('\n') {
                        "~\n".to_owned()
                    } else {
                        "~".to_owned()
                    }
                })
                .collect();
            let as_file = projected.names[&landed][&file];
            let holds = target.content(&landed, &as_file).expect("content").text();
            if holds != expected {
                // A projected line may be forgotten where the source's is
                // not only where the two held the same text: the projection
                // names its lines by its own diff, and two lines that read
                // alike are one line to a diff.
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

        // And the bytes are gone from the projection's store, wherever they
        // are gone from the source's. (A line the source still holds under
        // another name, because it was typed twice or a merge stated it
        // anew, is not one this forgetting was asked to destroy.)
        //
        // A forgetting document is counted apart. The projection is forgotten
        // span by span, so one document may be forgotten twice, and the first
        // stand-in is left holding what the second forgot: see
        // `two_forgettings_of_one_document_leave_no_forgotten_line`, which is
        // historica's alone and has nothing of a projection in it.
        let holds = |root: &Path, mark: &str, stand_ins: bool| {
            files_of(&root.join("history")).values().any(|bytes| {
                let text = String::from_utf8_lossy(bytes);
                text.lines().any(|line| line.starts_with("forgets ")) == stand_ins
                    && text
                        .lines()
                        .any(|line| line.trim_start_matches(['+', '-']) == mark)
            })
        };
        for mark in &marks {
            if holds(&source_root, mark, false) {
                kept_by_source += 1;
                continue;
            }
            gone += 1;
            assert!(
                !holds(&target_root, mark, false),
                "seed {seed}: the projection still holds a forgotten line, {mark:?}"
            );
            left_in_stand_ins += usize::from(holds(&target_root, mark, true));
        }
    }
    eprintln!(
        "forgettings {rounds}: spans forgotten in projections {reached}, \
         lines forgotten there beyond the source's {spared}; \
         forgotten lines gone from both stores {gone}, still in the source under another name \
         {kept_by_source}, left in an earlier stand-in of the projection {left_in_stand_ins}"
    );
}

/// Not about projection: what two forgettings of one file leave on disk.
///
/// The second forgetting writes a stand-in that forgets both lines, and the
/// first stand-in, which still spells the second line, stays where it was.
/// A reader shows neither line (0014's intersection), and the bytes are in
/// the store and travel with it.
#[test]
#[ignore = "fails today: an earlier, less thorough stand-in is left holding a line forgotten since"]
fn two_forgettings_of_one_document_leave_no_forgotten_line() {
    let root = scratch("two-forgettings");
    init(&root);
    let mut minting = Rng(7);
    lay(
        &root,
        &BTreeMap::from([("a.md".to_owned(), "one\ntwo\nthree\n".to_owned())]),
    );
    let mut store = open(&root);
    let working = Working::read(&root, store.skipped()).expect("the folder");
    let done = record(
        &mut store,
        &working,
        &recording(Vec::new(), 0, "work"),
        &mut minting,
    )
    .expect("a record");
    let file = *done.plan.added.keys().next().expect("a file");
    for line in [1, 2] {
        let mut store = open(&root);
        store
            .forget(&Forgetting {
                revision: done.revision,
                file,
                extent: Extent::Lines {
                    first: line,
                    last: line,
                },
            })
            .expect("a forgetting");
    }
    let held: Vec<String> = files_of(&root.join("history"))
        .iter()
        .filter(|(_, bytes)| {
            String::from_utf8_lossy(bytes)
                .lines()
                .any(|line| line == "two" || line == "+two")
        })
        .map(|(name, _)| name.display().to_string())
        .collect();
    assert!(
        held.is_empty(),
        "still holding the second forgotten line: {held:?}"
    );
}
