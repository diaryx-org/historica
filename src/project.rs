//! Projection: a second history written from a first, through a rule that
//! says what of each revision is shown.
//!
//! An experiment, with no decision behind it yet. A copy made by `export` is
//! a replica (0042): it carries its revisions verbatim or it is not one. A
//! reader who may see only some of a history, or some lines of some of its
//! files, cannot be handed a replica, because a revision document names every
//! file it touched and an operation document holds every line its file ever
//! held. So what such a reader is given is a history of its own: each source
//! revision stated again as what the rule shows of it ([`crate::record::state`]),
//! standing on the projections of that revision's parents.
//!
//! # What makes it a function
//!
//! Nothing is minted. A projected revision's change is derived from the
//! source's, its author, moment and message are the source's, and a file it
//! adds is named from the source file and the source revision that began
//! showing it. So two copies that project the same revisions by the same
//! rule write the same bytes, in any order, and their projections meet by
//! union as the histories they came from do (0003).
//!
//! A revision that changes nothing shown writes nothing: its shown state is
//! its parent's projection. A merge whose parents' projections are one
//! revision, or one standing on the other, is not a merge here. Where they
//! are two, the projected revision joins them, and states what a merge
//! states (0032): nothing for a file they agree about, a resolution by
//! reference where they differ.
//!
//! # What a file is, shown again
//!
//! Decision 0008 makes a file that comes back after being dropped a new
//! file. A file the rule withholds leaves the projection, and one it shows
//! again arrives under a new name, derived from the revision that shows it.
//! Two lines of history that each begin showing one source file therefore
//! name it differently, and the revision joining them keeps the lower name
//! and drops the other.
//!
//! # What is read back, and what is not kept
//!
//! A projected revision names the source revision it states, in a header of
//! the caller's (0065). That is everything a later run needs of an earlier
//! one: which source revisions are written, and from the names of the files
//! they added, which source file each projected file shows. A source
//! revision that wrote nothing leaves no mark, and is judged again unless
//! the caller says it was judged before ([`Projecting::known`]); a host keeps
//! that as it keeps any cache (0078), and losing it costs the judging.
//!
//! # What a projection does not do
//!
//! It does not follow a source revision that something supersedes: what
//! superseded it holds its work, and stands in its place. Where a copy had
//! already projected the work that was superseded, the projection of what
//! superseded it stands on that, so a history a reader was given goes on
//! and is never begun again beside itself. That is the one place two copies
//! can differ: one that projected a run before it was rewritten, and one
//! that only ever saw the rewriting. So a projection every copy agrees on is
//! made of work that is not rewritten afterwards, which for a library that
//! syncs is the work it has sent. And it is a function of the source *as it
//! stands*: a line forgotten in the source (0014) cannot be shown again, so
//! a copy projecting after a forgetting what another projected before it
//! writes a different revision. [`forget_through`] is how one copy forgets
//! in both at once; the projection's own stand-ins then travel with it.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::cache::Cache;
use crate::core::{ChangeId, FileId, RevisionId};
use crate::format::{Item, LinkTarget, digest};
use crate::fs::Filesystem;
use crate::record::RecordError;
use crate::record::state::{Stated, StatedContent, Statement, state};
use crate::replay::State;
use crate::store::{
    Extent, ForgetError, Forgetting, Forgotten, MaterialiseError, Store, StoreError,
};
use crate::tree::{Kind, Tree};

/// Which projection this is.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Projection {
    /// The header a projected revision names its source revision in. A key
    /// with a dot in it, which belongs to the tool the dot names (0065).
    pub header: String,
    /// What tells this projection's identifiers from another's: two
    /// projections of one history by two rules share a salt only if they
    /// mean their files and changes to be the same ones.
    pub salt: String,
    /// Whether a shown file of bytes brings its bytes, where the source
    /// holds them, or is only named (*Bytes held elsewhere*).
    pub bytes: Bytes,
}

/// What a projection does with the bytes of a file of bytes it shows.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Bytes {
    /// Named by digest and no more. The projection holds them elsewhere.
    Named,
    /// Copied from the source store, where it holds them.
    Copied,
}

/// What the rule says of one line of a file of lines.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Line {
    /// Shown as it is.
    Kept,
    /// Not shown.
    Dropped,
    /// Shown as other text, on one line, its terminator the line's own.
    Rewritten(String),
}

/// What the rule says of one file it shows.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Shown {
    /// All of it: every line, or the bytes, or the link.
    Whole,
    /// A file of lines, line by line: one answer per line the file holds at
    /// this revision, in order.
    ///
    /// A selection and not the shown text, because the lines are what a
    /// forgetting follows ([`forget_through`]): line `n` of the projected
    /// file is the `n`th line shown here.
    Lines(Vec<Line>),
    /// A file of lines, as this text.
    ///
    /// For a rule that has the text it shows and not which lines it kept.
    /// [`forget_through`] cannot follow a forgetting into a file shown so,
    /// and refuses; a caller that shows text finds the lines some other way.
    Text(String),
    /// As the projection already shows it where this revision stands: the
    /// file the revision's parents' projections show it as, holding what
    /// they hold.
    ///
    /// For a rule that knows a file, and everything its showing turns on,
    /// did not change since the revision's parent: nothing of it is read,
    /// here or in the projection, so a revision that touched one file of
    /// thousands costs one file. Refused for a file no parent's projection
    /// shows, and where two parents' projections hold it differently.
    /// [`forget_through`] refuses it as it refuses [`Shown::Text`].
    Held,
}

/// The rule's whole answer for one revision.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Showing {
    /// The files shown. One not named here is withheld.
    pub files: BTreeMap<FileId, Shown>,
    /// The message the projected revision carries, or `None` for the
    /// source's own.
    pub message: Option<String>,
    /// Whose work the projected revision says it is, or `None` for the
    /// source's own author.
    pub author: Option<String>,
}

/// What the rule says of one revision.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Answer {
    /// What it shows.
    Shown(Showing),
    /// It cannot be judged. The revision shows nothing it did not already,
    /// and stands where its parents do: on the lower of them where they
    /// stand apart, which every copy picks alike, until a revision that can
    /// be judged joins them.
    Unjudged,
    /// Stop here. What is written stays, and a later run goes on from it.
    Stop,
}

/// One source revision, as the rule is asked about it.
pub struct Snapshot<'a, F: Filesystem, C: Cache> {
    store: &'a Store<F, C>,
    revision: RevisionId,
    tree: Tree,
}

impl<F: Filesystem, C: Cache> Snapshot<'_, F, C> {
    /// The revision.
    pub fn revision(&self) -> &RevisionId {
        &self.revision
    }

    /// Its file set.
    pub fn tree(&self) -> &Tree {
        &self.tree
    }

    /// One of its files of lines.
    pub fn lines(&self, file: &FileId) -> Result<State, MaterialiseError> {
        self.store.content(&self.revision, file)
    }
}

/// What to project, beside the rule.
#[derive(Debug, Clone)]
pub struct Projecting<'a> {
    /// Which projection.
    pub projection: &'a Projection,
    /// The source revisions to project, with everything they stand on.
    pub heads: &'a [RevisionId],
    /// Source revisions judged before that wrote nothing, and where their
    /// shown state is held: a cache the caller keeps. An entry naming a
    /// revision the projection does not hold is not believed.
    pub known: &'a BTreeMap<RevisionId, Option<RevisionId>>,
    /// Whether a file the projection holds without saying which source file
    /// it shows is taken for the shown file at its path.
    ///
    /// For a store some other writer began, whose files are named as that
    /// writer named them: its revisions name their source revisions in the
    /// same header and are continued, and without this every file it holds
    /// would be dropped and added again under the name this module derives.
    pub adopt: bool,
}

/// What projecting did.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct Projected {
    /// Where each source revision's shown state is held: a projected
    /// revision, or `None` where nothing has been shown yet.
    pub at: BTreeMap<RevisionId, Option<RevisionId>>,
    /// The revisions this run wrote, in the order it wrote them.
    pub written: Vec<RevisionId>,
    /// How many source revisions this run asked the rule about.
    pub judged: usize,
    /// The source revisions the rule could not judge.
    pub unjudged: Vec<RevisionId>,
    /// Whether the rule stopped the run before every revision was placed.
    pub stopped: bool,
}

/// Why a projection stopped.
#[derive(Debug)]
#[non_exhaustive]
pub enum ProjectError<E> {
    /// The rule refused.
    Rule(E),
    /// The rule answered line by line for a file with another number of
    /// lines, or for one that has none.
    Selection {
        /// The source revision.
        revision: RevisionId,
        /// The file.
        file: FileId,
        /// How many lines it holds, or `None` for a file that is not lines.
        lines: Option<usize>,
        /// How many the rule answered for.
        answered: usize,
    },
    /// A shown file of bytes its revision leaves undecided between two
    /// payloads (0008).
    Undecided {
        /// The source revision.
        revision: RevisionId,
        /// The file.
        file: FileId,
    },
    /// A shown file of bytes whose size nothing here knows: its line was
    /// written before sizes were and the source does not hold the bytes
    /// (decision 0107).
    UnknownSize {
        /// The source revision.
        revision: RevisionId,
        /// The file.
        file: FileId,
    },
    /// A file the rule said was [held](Shown::Held) that no parent's
    /// projection shows, or that two of them show differently.
    NotHeld {
        /// The source revision.
        revision: RevisionId,
        /// The file.
        file: FileId,
    },
    /// A file whose lines the source cannot name one by one at a revision,
    /// so a forgetting cannot be followed into the projection there.
    Unnamed {
        /// The source revision.
        revision: RevisionId,
        /// The file.
        file: FileId,
    },
    /// Stating a projected revision was refused.
    Record(RecordError),
    /// A store could not be read.
    Materialise(MaterialiseError),
    /// A store could not be read or written.
    Store(StoreError),
    /// A forgetting was refused.
    Forget(ForgetError),
}

impl<E: fmt::Display> fmt::Display for ProjectError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ProjectError::Rule(error) => write!(f, "{error}"),
            ProjectError::Selection {
                revision,
                file,
                lines: Some(lines),
                answered,
            } => write!(
                f,
                "the file {file} holds {lines} lines at {} and the rule answered for {answered}",
                revision.abbreviate(12)
            ),
            ProjectError::Selection { revision, file, .. } => write!(
                f,
                "the file {file} is not a file of lines at {} and the rule answered line by line",
                revision.abbreviate(12)
            ),
            ProjectError::Undecided { revision, file } => write!(
                f,
                "{} leaves the file {file} undecided between two versions, and a projection \
                 would have to pick one",
                revision.abbreviate(12)
            ),
            ProjectError::UnknownSize { revision, file } => write!(
                f,
                "{} states the file {file} without its size and its bytes are held \
                 elsewhere, so the size a projection would state is unknown",
                revision.abbreviate(12)
            ),
            ProjectError::NotHeld { revision, file } => write!(
                f,
                "the rule says the file {file} shows at {} as it did before, and the \
                 projection does not hold it one way where that revision stands",
                revision.abbreviate(12)
            ),
            ProjectError::Unnamed { revision, file } => write!(
                f,
                "the lines of the file {file} cannot be named one by one at {}",
                revision.abbreviate(12)
            ),
            ProjectError::Record(error) => write!(f, "{error}"),
            ProjectError::Materialise(error) => write!(f, "{error}"),
            ProjectError::Store(error) => write!(f, "{error}"),
            ProjectError::Forget(error) => write!(f, "{error}"),
        }
    }
}

impl<E: fmt::Debug + fmt::Display> std::error::Error for ProjectError<E> {}

impl<E> From<RecordError> for ProjectError<E> {
    fn from(error: RecordError) -> Self {
        ProjectError::Record(error)
    }
}

impl<E> From<MaterialiseError> for ProjectError<E> {
    fn from(error: MaterialiseError) -> Self {
        ProjectError::Materialise(error)
    }
}

impl<E> From<StoreError> for ProjectError<E> {
    fn from(error: StoreError) -> Self {
        ProjectError::Store(error)
    }
}

impl<E> From<ForgetError> for ProjectError<E> {
    fn from(error: ForgetError) -> Self {
        ProjectError::Forget(error)
    }
}

fn derived(parts: &[&str]) -> [u8; 12] {
    let mut spelled = String::from("historica projection\n");
    for part in parts {
        spelled.push_str(part);
        spelled.push('\n');
    }
    let named = digest(spelled.as_bytes());
    let mut bytes = [0u8; 12];
    bytes.copy_from_slice(&named.as_bytes()[..12]);
    bytes
}

/// The change a projected revision belongs to: the source's, under this
/// projection's salt.
pub fn derived_change(projection: &Projection, source: &ChangeId) -> ChangeId {
    ChangeId::from_bytes(derived(&[&projection.salt, "change", &source.to_string()]))
}

/// The file a source file is shown as, where the projection of `at` adds it.
pub fn derived_file(projection: &Projection, source: &FileId, at: &RevisionId) -> FileId {
    FileId::from_bytes(derived(&[
        &projection.salt,
        "file",
        &source.to_string(),
        &at.to_string(),
    ]))
}

/// What a projection's store says of an earlier run.
struct Read {
    /// The projected revision stating each source revision.
    stating: BTreeMap<RevisionId, RevisionId>,
    /// The source file each projected file shows.
    origin: BTreeMap<FileId, FileId>,
}

fn read<F: Filesystem, C: Cache, G: Filesystem, D: Cache>(
    source: &Store<F, C>,
    target: &Store<G, D>,
    projection: &Projection,
) -> Result<Read, StoreError> {
    let mut out = Read {
        stating: BTreeMap::new(),
        origin: BTreeMap::new(),
    };
    for (id, document) in target.documents()? {
        let Some(named) = document
            .extensions
            .get(&projection.header)
            .and_then(|named| named.parse::<RevisionId>().ok())
        else {
            continue;
        };
        // Two revisions stating one source revision are two copies that
        // projected it either side of a forgetting. Either is its shown
        // state, and every copy picks the same one.
        out.stating
            .entry(named)
            .and_modify(|held| *held = (*held).min(*id))
            .or_insert(*id);
        if document.added.is_empty() {
            continue;
        }
        // Which source file each added file shows is in its name, and read
        // back by naming every file the source revision holds.
        let Ok(tree) = source.tree(&named) else {
            continue;
        };
        for (file, _) in tree.files() {
            let shown_as = derived_file(projection, file, &named);
            if document.added.contains_key(&shown_as) {
                out.origin.insert(shown_as, *file);
            }
        }
    }
    Ok(out)
}

/// The lines the rule shows of a file, as the items a statement states, and
/// for each one which line of the source file it is.
///
/// A line whose bytes were forgotten (0014) is never shown: there is nothing
/// of it to show, and nothing for the rule to have judged.
fn selected<E>(
    revision: &RevisionId,
    file: &FileId,
    held: &State,
    shown: &Shown,
) -> Result<(Vec<Item>, Vec<usize>), ProjectError<E>> {
    let items = held.items();
    let answers: Vec<Line> = match shown {
        Shown::Whole => vec![Line::Kept; items.len()],
        Shown::Lines(answers) => answers.clone(),
        // The text, and no account of where its lines came from.
        Shown::Text(text) => {
            return Ok((State::from_text(text).items().to_vec(), Vec::new()));
        }
        // No lines to select: what it shows is the projection's already.
        Shown::Held => {
            return Err(ProjectError::Unnamed {
                revision: *revision,
                file: *file,
            });
        }
    };
    if answers.len() != items.len() {
        return Err(ProjectError::Selection {
            revision: *revision,
            file: *file,
            lines: Some(items.len()),
            answered: answers.len(),
        });
    }
    let mut out = Vec::new();
    let mut from = Vec::new();
    for (at, (item, answer)) in items.iter().zip(answers).enumerate() {
        if item.forgotten {
            continue;
        }
        match answer {
            Line::Dropped => {}
            Line::Kept => {
                out.push(item.clone());
                from.push(at);
            }
            Line::Rewritten(text) => {
                out.push(Item {
                    text,
                    terminated: item.terminated,
                    forgotten: false,
                });
                from.push(at);
            }
        }
    }
    // Only a file's last line may lack its terminator, and the last line
    // shown need not be the file's last.
    let last = out.len().saturating_sub(1);
    for (at, item) in out.iter_mut().enumerate() {
        item.terminated = item.terminated || at != last;
    }
    Ok((out, from))
}

/// What the projection holds as `shown_as` at every base that holds it, where
/// they agree; `None` where none does or two differ.
fn held_at_bases<G: Filesystem, D: Cache, E>(
    target: &Store<G, D>,
    bases: &[RevisionId],
    shown_as: &FileId,
) -> Result<Option<StatedContent>, ProjectError<E>> {
    let mut agreed: Option<StatedContent> = None;
    for base in bases {
        let tree = target.tree(base)?;
        let Some(entry) = tree.entry(shown_as) else {
            continue;
        };
        let held = match entry.kind {
            Kind::Lines => StatedContent::Lines(target.content(base, shown_as)?),
            // Decision 0107: a base whose line predates sizes is asked for
            // the bytes; one that holds neither agrees with nothing, and the
            // projection states the file again.
            Kind::Whole => match entry.payload.zip(target.entry_size(entry)?) {
                Some((payload, size)) => StatedContent::Whole { payload, size },
                None => return Ok(None),
            },
            Kind::Link => match &entry.target {
                Some(to) => StatedContent::Link(to.clone()),
                None => return Ok(None),
            },
        };
        match &agreed {
            None => agreed = Some(held),
            Some(agreed) if *agreed == held => {}
            Some(_) => return Ok(None),
        }
    }
    Ok(agreed)
}

/// Every revision the heads stand on that nothing supersedes, parents before
/// children, with each one's parents read through what superseded them.
#[allow(clippy::type_complexity)]
fn order<F: Filesystem, C: Cache, E>(
    source: &Store<F, C>,
    heads: &[RevisionId],
) -> Result<Vec<(RevisionId, BTreeSet<RevisionId>)>, ProjectError<E>> {
    let superseded = source.history().superseded();
    let mut successor: BTreeMap<RevisionId, RevisionId> = BTreeMap::new();
    for (id, document) in source.documents()? {
        for gone in &document.supersedes {
            successor
                .entry(*gone)
                .and_modify(|held| *held = (*held).min(*id))
                .or_insert(*id);
        }
    }
    let standing = |mut id: RevisionId| -> Option<RevisionId> {
        let mut steps = 0;
        while superseded.contains(&id) {
            id = *successor.get(&id)?;
            steps += 1;
            if steps > successor.len() {
                return None;
            }
        }
        Some(id)
    };
    let mut parents: BTreeMap<RevisionId, BTreeSet<RevisionId>> = BTreeMap::new();
    for (id, document) in source.reachable_from(heads)? {
        if superseded.contains(&id) {
            continue;
        }
        parents.insert(
            id,
            document
                .parents
                .iter()
                .filter_map(|parent| standing(*parent))
                .filter(|parent| *parent != id)
                .collect(),
        );
    }
    let mut out: Vec<(RevisionId, BTreeSet<RevisionId>)> = Vec::with_capacity(parents.len());
    let mut done: BTreeSet<RevisionId> = BTreeSet::new();
    let mut waiting: Vec<RevisionId> = parents.keys().copied().collect();
    while !waiting.is_empty() {
        let before = waiting.len();
        waiting.retain(|id| {
            let ready = parents[id]
                .iter()
                .all(|parent| done.contains(parent) || !parents.contains_key(parent));
            if ready {
                done.insert(*id);
                out.push((*id, parents[id].clone()));
            }
            !ready
        });
        if waiting.len() == before {
            // What superseded a parent stands on the child: nothing a writer
            // of this crate produces, and nothing to project in an order.
            break;
        }
    }
    Ok(out)
}

/// The source revisions [`project`] would ask the rule about, in the order
/// it would ask: everything the heads stand on that nothing supersedes, the
/// projection does not state, and the caller does not say was judged.
///
/// For a caller whose rule cannot be asked from inside a call (one that
/// waits, or that must be able to stop): it judges these, some or all, and
/// answers from what it has.
pub fn unjudged<F, C, G, D>(
    source: &Store<F, C>,
    target: &Store<G, D>,
    projecting: &Projecting<'_>,
) -> Result<Vec<RevisionId>, ProjectError<std::convert::Infallible>>
where
    F: Filesystem,
    C: Cache,
    G: Filesystem,
    D: Cache,
{
    let held = read(source, target, projecting.projection)?;
    Ok(order(source, projecting.heads)?
        .into_iter()
        .map(|(revision, _)| revision)
        .filter(|revision| !held.stating.contains_key(revision))
        .filter(|revision| {
            !projecting
                .known
                .get(revision)
                .is_some_and(|known| known.is_none_or(|known| target.holds(&known)))
        })
        .collect())
}

/// Project the history `projecting.heads` stand on, from `source` into
/// `target`, by `rule`.
///
/// Everything already written is read back from `target` and passed over,
/// so a run after another continues it, on the same copy or any other.
pub fn project<F, C, G, D, E>(
    source: &Store<F, C>,
    target: &mut Store<G, D>,
    projecting: &Projecting<'_>,
    mut rule: impl FnMut(&Snapshot<'_, F, C>) -> Result<Answer, E>,
) -> Result<Projected, ProjectError<E>>
where
    F: Filesystem,
    C: Cache,
    G: Filesystem,
    D: Cache,
{
    let projection = projecting.projection;
    let mut held = read(source, target, projection)?;
    let mut out = Projected::default();

    for (revision, parents) in order(source, projecting.heads)? {
        if let Some(stated) = held.stating.get(&revision) {
            out.at.insert(revision, Some(*stated));
            continue;
        }
        if let Some(known) = projecting.known.get(&revision)
            && known.is_none_or(|known| target.holds(&known))
        {
            out.at.insert(revision, *known);
            continue;
        }

        let document = source
            .get(&revision)?
            .expect("a revision the walk reached")
            .clone();
        // Where this revision stands in the projection: its parents'
        // projections, and the projections of what it supersedes, where this
        // copy made any, less each one that another already stands on.
        let mut stood: BTreeSet<RevisionId> = parents
            .iter()
            .filter_map(|parent| out.at.get(parent).copied().flatten())
            .collect();
        for gone in &document.supersedes {
            let was = held
                .stating
                .get(gone)
                .copied()
                .or_else(|| projecting.known.get(gone).copied().flatten());
            stood.extend(was.filter(|was| target.holds(was)));
        }
        let mut bases: Vec<RevisionId> = Vec::with_capacity(stood.len());
        for base in &stood {
            let mut under = false;
            for other in stood.iter().filter(|other| *other != base) {
                under = under
                    || target
                        .reachable_from(&[*other])?
                        .iter()
                        .any(|(id, _)| id == base);
            }
            if !under {
                bases.push(*base);
            }
        }

        let snapshot = Snapshot {
            store: source,
            revision,
            tree: source.tree(&revision)?,
        };
        let showing = match rule(&snapshot).map_err(ProjectError::Rule)? {
            Answer::Shown(showing) => showing,
            Answer::Unjudged => {
                out.judged += 1;
                out.unjudged.push(revision);
                out.at.insert(revision, bases.first().copied());
                continue;
            }
            Answer::Stop => {
                out.stopped = true;
                break;
            }
        };
        out.judged += 1;
        if bases.is_empty() && showing.files.is_empty() {
            out.at.insert(revision, None);
            continue;
        }

        let before = match bases.len() {
            0 => Tree::empty(),
            _ => target.merged_tree_of(&bases)?.tree,
        };
        // Which projected file each shown file is: the one a base already
        // shows it as, the lowest where two do, and otherwise a new one.
        let mut alive: BTreeMap<FileId, FileId> = BTreeMap::new();
        for (shown_as, path) in before.files() {
            let file = held.origin.get(shown_as).copied().or_else(|| {
                projecting
                    .adopt
                    .then(|| snapshot.tree.at(path))
                    .and_then(|at| (at.len() == 1).then(|| at[0]))
                    .filter(|file| showing.files.contains_key(file))
            });
            if let Some(file) = file {
                alive
                    .entry(file)
                    .and_modify(|kept| *kept = (*kept).min(*shown_as))
                    .or_insert(*shown_as);
            }
        }
        let name = |file: &FileId| {
            alive
                .get(file)
                .copied()
                .unwrap_or_else(|| derived_file(projection, file, &revision))
        };

        let mut files: BTreeMap<FileId, Stated> = BTreeMap::new();
        let mut bytes: Vec<RevisionId> = Vec::new();
        for (file, shown) in &showing.files {
            let Some(entry) = snapshot.tree.entry(file) else {
                continue;
            };
            let content = match (entry.kind, shown) {
                (_, Shown::Held) => {
                    let not_held = || ProjectError::NotHeld {
                        revision,
                        file: *file,
                    };
                    let shown_as = alive.get(file).copied().ok_or_else(not_held)?;
                    match &bases[..] {
                        [_] => StatedContent::Unchanged,
                        // Rarely: a merge, where each side may hold it.
                        _ => held_at_bases(target, &bases, &shown_as)?.ok_or_else(not_held)?,
                    }
                }
                // Stated as given: the source's lines are not read.
                (Kind::Lines, Shown::Text(text)) => StatedContent::Lines(State::from_text(text)),
                (Kind::Lines, shown) => {
                    let (items, _) = selected(&revision, file, &snapshot.lines(file)?, shown)?;
                    StatedContent::Lines(State::from_items(items))
                }
                (_, Shown::Lines(_) | Shown::Text(_)) => {
                    return Err(ProjectError::Selection {
                        revision,
                        file: *file,
                        lines: None,
                        answered: 0,
                    });
                }
                (Kind::Whole, Shown::Whole) => {
                    let payload = entry.payload.ok_or(ProjectError::Undecided {
                        revision,
                        file: *file,
                    })?;
                    let size = source.entry_size(entry)?.ok_or(ProjectError::UnknownSize {
                        revision,
                        file: *file,
                    })?;
                    bytes.push(payload);
                    StatedContent::Whole { payload, size }
                }
                (Kind::Link, Shown::Whole) => match entry.target.as_ref() {
                    // A link to a file that is not shown would name a file
                    // the projection does not hold, so it is not shown.
                    Some(LinkTarget::Reference(to)) if showing.files.contains_key(to) => {
                        StatedContent::Link(LinkTarget::Reference(name(to)))
                    }
                    Some(LinkTarget::Verbatim(spelling)) => {
                        StatedContent::Link(LinkTarget::Verbatim(spelling.clone()))
                    }
                    _ => continue,
                },
            };
            files.insert(
                name(file),
                Stated {
                    path: entry.path.clone(),
                    mode: entry.mode,
                    content,
                },
            );
        }
        if bases.is_empty() && files.is_empty() {
            out.at.insert(revision, None);
            continue;
        }

        let statement = Statement {
            parents: bases.clone(),
            author: showing
                .author
                .clone()
                .unwrap_or_else(|| document.author.clone()),
            when: document.when.clone(),
            message: showing
                .message
                .clone()
                .unwrap_or_else(|| document.message.clone()),
            change: derived_change(projection, &document.change),
            extensions: BTreeMap::from([(projection.header.clone(), revision.to_string())]),
            files,
        };
        match state(target, &statement) {
            Ok(done) => {
                for shown_as in done.plan.added.keys() {
                    if let Some((file, _)) = showing
                        .files
                        .iter()
                        .find(|(file, _)| derived_file(projection, file, &revision) == *shown_as)
                    {
                        held.origin.insert(*shown_as, *file);
                    }
                }
                if projection.bytes == Bytes::Copied {
                    for payload in &bytes {
                        if target.holds_payload(payload)? {
                            continue;
                        }
                        if let Some(from) = source.payload_file(payload)? {
                            target.insert_payload_from(
                                source.filesystem(),
                                &from,
                                payload,
                                &payload.to_string(),
                            )?;
                        }
                    }
                }
                held.stating.insert(revision, done.revision);
                out.written.push(done.revision);
                out.at.insert(revision, Some(done.revision));
            }
            Err(RecordError::NothingToRecord) if bases.len() == 1 => {
                out.at.insert(revision, Some(bases[0]));
            }
            Err(error) => return Err(error.into()),
        }
    }
    Ok(out)
}

/// What forgetting through a projection did.
#[derive(Debug, Clone, Default)]
#[non_exhaustive]
pub struct ForgottenThrough {
    /// What the source forgot.
    pub source: Forgotten,
    /// How many forgettings the projection was asked for.
    pub projected: usize,
}

/// Forget some of a source file, and what shows it in a projection.
///
/// Both at once, and the projection first, because the rule is asked which
/// lines it shows and cannot be asked about lines whose bytes are gone. At
/// every projected revision, the lines standing for the forgotten ones are
/// found from the rule's answer and forgotten there; then the source forgets.
/// The projection's stand-ins are its own documents and travel as any
/// forgetting does (0014), so a copy that only receives both stores has
/// nothing to do.
///
/// A projected line is named by the projection's own history, not the
/// source's, and two lines that read alike are one line to the diff that
/// wrote it. So a projected line may be forgotten at a revision where the
/// source line it stands for there is a different one reading the same.
/// Nothing forgotten is left legible.
pub fn forget_through<F, C, G, D, E>(
    source: &mut Store<F, C>,
    target: &mut Store<G, D>,
    projection: &Projection,
    forgetting: &Forgetting,
    mut rule: impl FnMut(&Snapshot<'_, F, C>) -> Result<Answer, E>,
) -> Result<ForgottenThrough, ProjectError<E>>
where
    F: Filesystem,
    C: Cache,
    G: Filesystem,
    D: Cache,
{
    let held = read(source, target, projection)?;
    let file = forgetting.file;
    let mut spans: BTreeSet<(RevisionId, FileId, usize, usize)> = BTreeSet::new();
    let mut whole: Option<(RevisionId, FileId)> = None;

    // The forgotten lines, named as the source names them.
    let named = |revision: &RevisionId| -> Result<Vec<(RevisionId, usize)>, ProjectError<E>> {
        let walked = source.merged_content(revision, &file)?;
        if walked.state != source.content(revision, &file)? {
            return Err(ProjectError::Unnamed {
                revision: *revision,
                file,
            });
        }
        Ok(walked.references)
    };
    let forgotten: BTreeSet<(RevisionId, usize)> = match forgetting.extent {
        Extent::Lines { first, last } => {
            let names = named(&forgetting.revision)?;
            names
                .get(first.saturating_sub(1)..last.min(names.len()))
                .unwrap_or_default()
                .iter()
                .copied()
                .collect()
        }
        Extent::Whole => BTreeSet::new(),
    };
    let payload = source
        .tree(&forgetting.revision)?
        .entry(&file)
        .and_then(|entry| entry.payload);

    for (revision, stated) in &held.stating {
        let Ok(tree) = source.tree(revision) else {
            continue;
        };
        let Some(entry) = tree.entry(&file) else {
            continue;
        };
        let projected = target.tree(stated)?;
        let Some(shown_as) = projected
            .files()
            .map(|(shown_as, _)| *shown_as)
            .find(|shown_as| held.origin.get(shown_as) == Some(&file))
        else {
            continue;
        };
        match forgetting.extent {
            Extent::Whole => {
                if whole.is_none() && payload.is_some() && entry.payload == payload {
                    whole = Some((*stated, shown_as));
                }
            }
            Extent::Lines { .. } => {
                let snapshot = Snapshot {
                    store: &*source,
                    revision: *revision,
                    tree,
                };
                let Answer::Shown(showing) = rule(&snapshot).map_err(ProjectError::Rule)? else {
                    continue;
                };
                let Some(shown) = showing.files.get(&file) else {
                    continue;
                };
                if matches!(shown, Shown::Text(_) | Shown::Held) {
                    return Err(ProjectError::Unnamed {
                        revision: *revision,
                        file,
                    });
                }
                let (_, from) = selected(revision, &file, &snapshot.lines(&file)?, shown)?;
                let names = named(revision)?;
                let mut run: Option<(usize, usize)> = None;
                for (line, index) in from.iter().enumerate() {
                    if !forgotten.contains(&names[*index]) {
                        continue;
                    }
                    run = Some(match run {
                        Some((first, last)) if last + 1 == line => (first, line),
                        Some((first, last)) => {
                            spans.insert((*stated, shown_as, first + 1, last + 1));
                            (line, line)
                        }
                        None => (line, line),
                    });
                }
                if let Some((first, last)) = run {
                    spans.insert((*stated, shown_as, first + 1, last + 1));
                }
            }
        }
    }

    let mut out = ForgottenThrough::default();
    for (revision, shown_as, first, last) in spans {
        target.forget(&Forgetting {
            revision,
            file: shown_as,
            extent: Extent::Lines { first, last },
        })?;
        out.projected += 1;
    }
    if let Some((revision, shown_as)) = whole {
        target.forget(&Forgetting {
            revision,
            file: shown_as,
            extent: Extent::Whole,
        })?;
        out.projected += 1;
    }
    out.source = source.forget(forgetting)?;
    Ok(out)
}
