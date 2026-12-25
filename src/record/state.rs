//! Stating: a revision recorded from a file set rather than from a folder.
//!
//! An experiment. `record` reads a folder, and a folder names its files by
//! path, so which file is which has to be worked out: a path nothing held is
//! a new file, a path something held is that file edited. A caller that
//! already knows which file is which — a squash reading two trees (0082), or
//! a second history written from a first — has no folder to lay out and
//! nothing to work out, and some of what it has to say a folder cannot hold:
//! that of two files a merge finds at one path, one is dropped.
//!
//! So a [`Statement`] says what the file set *is*, by identifier, and
//! [`state`] writes the one revision that takes its parents there. What it
//! states about a file's content is what `record` would: 0007's operations
//! against the one state its parents leave, 0017's lines for a file being
//! added, and 0032's resolution where the parents differ, with the walk
//! proposing and the stated text deciding.
//!
//! Nothing is minted. The change is the caller's, as every identifier is.

use std::collections::{BTreeMap, BTreeSet};

use crate::cache::Cache;
use crate::core::{ChangeId, FileId, RevisionId};
use crate::diff::{diff, resolve};
use crate::format::{LinkTarget, Mode, OperationKind, Piece, RevisionDocument, Timestamp, digest};
use crate::fs::Filesystem;
use crate::naming;
use crate::replay::State;
use crate::store::{REVISION_SUFFIX, Store};
use crate::tree::{Kind, Tree};

use super::{
    Change, Joined, Plan, RecordError, Recorded, check_extension, check_message, content_of,
    joined_content,
};

/// What one file is, in a [`Statement`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Stated {
    /// Where it sits.
    pub path: String,
    /// Whether it can be run.
    pub mode: Mode,
    /// What it holds.
    pub content: StatedContent,
}

/// What a stated file holds: one of 0017's kinds, fixed when the file is
/// added.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StatedContent {
    /// A file of lines, whole. A [`State`] and not its text, so that an
    /// item whose bytes were forgotten (0014) is known for what it is and
    /// not read as a line somebody typed.
    Lines(State),
    /// A file of bytes, named by digest. The store holds them or they are
    /// held elsewhere; which is not part of what a revision says.
    Whole {
        /// The payload's digest.
        payload: RevisionId,
        /// How many bytes it holds (0083).
        size: u64,
    },
    /// A link.
    Link(LinkTarget),
    /// What the one parent holds, whatever its kind. Nothing is read or
    /// stated about the content: a caller that knows a file did not change
    /// says so rather than handing over the text to be diffed against
    /// itself. Refused for a statement with other than one parent, and for
    /// a file that parent does not hold.
    Unchanged,
}

/// One revision, stated whole: who, when, on what, and the file set after it.
#[derive(Debug, Clone)]
pub struct Statement {
    /// The revisions it stands on. Empty for a root, two or more for a merge.
    pub parents: Vec<RevisionId>,
    /// Whose work it is.
    pub author: String,
    /// When.
    pub when: Timestamp,
    /// The message.
    pub message: String,
    /// The change it belongs to.
    pub change: ChangeId,
    /// Headers another tool states on it (0065).
    pub extensions: BTreeMap<String, String>,
    /// Every file the revision holds, by identifier. A file its parents hold
    /// that is not here is dropped.
    pub files: BTreeMap<FileId, Stated>,
}

fn refused(file: &FileId, because: &str) -> RecordError {
    RecordError::NotStated {
        file: *file,
        because: because.to_owned(),
    }
}

/// What stating would write, with nothing written.
pub fn statement_plan<F: Filesystem, C: Cache>(
    store: &Store<F, C>,
    statement: &Statement,
) -> Result<Plan, RecordError> {
    plan_onto(store, &statement.parents, &statement.files)
}

/// The facts of one revision taking `parents` to `files`.
///
/// What [`state`] writes and what a squash states (0082), which is the same
/// question asked of a tip the store already holds.
pub(super) fn plan_onto<F: Filesystem, C: Cache>(
    store: &Store<F, C>,
    parents: &[RevisionId],
    files: &BTreeMap<FileId, Stated>,
) -> Result<Plan, RecordError> {
    let before: Tree = match parents.len() {
        0 => Tree::empty(),
        _ => store.merged_tree_of(parents)?.tree,
    };
    let mut plan = Plan {
        parents: parents.to_vec(),
        ..Plan::default()
    };

    for (file, was) in before.entries() {
        if !files.contains_key(file) {
            plan.dropped.insert(*file);
            plan.paths.insert(*file, was.path.clone());
        }
    }

    // Decision 0008: a file that comes back after being dropped is a new
    // file. The tree refuses an `add` of a file it holds, and holds nothing
    // of one that was dropped, so this is asked of the history.
    let arriving: BTreeSet<&FileId> = files
        .keys()
        .filter(|file| before.entry(file).is_none())
        .collect();
    if !arriving.is_empty() {
        for (_, held) in store.reachable_from(parents)? {
            if let Some(file) = held.added.keys().find(|file| arriving.contains(file)) {
                return Err(refused(
                    file,
                    "it was added and dropped before, and a file that comes back is a new file",
                ));
            }
        }
    }

    for (file, is) in files {
        plan.paths.insert(*file, is.path.clone());
        let was = before.entry(file);
        match was {
            None => {
                plan.added.insert(*file, is.path.clone());
            }
            Some(was) if was.path != is.path => {
                plan.moved.insert(*file, is.path.clone());
            }
            Some(_) => {}
        }
        if was.map_or(Mode::Plain, |was| was.mode) != is.mode {
            plan.modes.insert(*file, is.mode);
        }
        let kind = match &is.content {
            StatedContent::Lines(_) => Kind::Lines,
            StatedContent::Whole { .. } => Kind::Whole,
            StatedContent::Link(_) => Kind::Link,
            // Whatever the parent holds, it holds still: a move or a mode
            // is stated above, and there is nothing else to say.
            StatedContent::Unchanged => {
                if parents.len() != 1 {
                    return Err(refused(
                        file,
                        "it is stated unchanged, which only one parent can say what from",
                    ));
                }
                if was.is_none() {
                    return Err(refused(
                        file,
                        "it is stated unchanged, and its parent does not hold it",
                    ));
                }
                continue;
            }
        };
        if was.is_some_and(|was| was.kind != kind) {
            return Err(refused(file, "a file's kind is fixed when it is added"));
        }
        match &is.content {
            // Said above.
            StatedContent::Unchanged => {}
            StatedContent::Link(target) => {
                if was.and_then(|was| was.target.as_ref()) != Some(target) {
                    plan.links.insert(*file, target.clone());
                }
            }
            StatedContent::Whole { payload, size } => {
                if was.and_then(|was| was.payload) != Some(*payload) {
                    plan.edited.insert(
                        *file,
                        Change::Whole {
                            payload: *payload,
                            size: *size,
                        },
                    );
                }
            }
            StatedContent::Lines(after) => {
                // A forgotten run (0014) this revision would have to state:
                // the bytes are gone, and writing the marker in their place
                // would state a line nobody typed. One the parents hold too
                // is not stated again, and is no trouble.
                let forgotten = || RecordError::StatesForgotten {
                    path: is.path.clone(),
                };
                if was.is_none() {
                    if after.items().iter().any(|item| item.forgotten) {
                        return Err(forgotten());
                    }
                    let bytes = after.text().into_bytes();
                    if !bytes.is_empty() {
                        plan.edited.insert(*file, Change::Created(bytes));
                    }
                    continue;
                }
                let joined = match parents.len() {
                    1 => Joined::Agreed(store.content(&parents[0], file)?),
                    _ => joined_content(store, parents, file)?,
                };
                match joined {
                    Joined::Agreed(then) => {
                        if let Some(document) = diff(&then, after) {
                            if document.operations.iter().any(|operation| {
                                operation.kind == OperationKind::Insert
                                    && operation.items.iter().any(|item| item.forgotten)
                            }) {
                                return Err(forgotten());
                            }
                            plan.edited.insert(*file, Change::Operations(document));
                        }
                    }
                    Joined::Proposed(merged) => {
                        let resolution = resolve(&merged.state, &merged.references, after);
                        if resolution.pieces.iter().any(|piece| match piece {
                            Piece::Insert { items } => items.iter().any(|item| item.forgotten),
                            Piece::Keep { .. } => false,
                        }) {
                            return Err(forgotten());
                        }
                        plan.edited.insert(*file, Change::Resolution(resolution));
                    }
                }
            }
        }
    }
    Ok(plan)
}

/// Whether a plan states nothing at all.
fn states_nothing(plan: &Plan) -> bool {
    plan.added.is_empty()
        && plan.moved.is_empty()
        && plan.dropped.is_empty()
        && plan.edited.is_empty()
        && plan.modes.is_empty()
        && plan.links.is_empty()
}

/// Write the one revision that takes `statement.parents` to
/// `statement.files`.
///
/// Refused with [`RecordError::NothingToRecord`] where one parent already
/// holds exactly that; a merge that states nothing is still written, as
/// `record` writes it, because joining two lines of work is something said.
pub fn state<F: Filesystem, C: Cache>(
    store: &mut Store<F, C>,
    statement: &Statement,
) -> Result<Recorded, RecordError> {
    for (key, value) in &statement.extensions {
        check_extension(key, value).map_err(|because| RecordError::UnusableHeader {
            key: key.clone(),
            because: because.to_string(),
        })?;
    }
    check_message(&statement.message)?;
    let plan = statement_plan(store, statement)?;
    if states_nothing(&plan) && statement.parents.len() < 2 {
        return Err(RecordError::NothingToRecord);
    }
    let content = content_of(&plan);
    let document = RevisionDocument {
        change: statement.change,
        parents: statement.parents.iter().copied().collect(),
        supersedes: BTreeSet::new(),
        author: statement.author.clone(),
        when: statement.when.clone(),
        revised_by: None,
        revised: None,
        added: plan.added.clone(),
        moved: plan.moved.clone(),
        modes: plan.modes.clone(),
        links: plan.links.clone(),
        dropped: plan.dropped.clone(),
        edited: content.edited.clone(),
        text: content.text.clone(),
        bytes: content.bytes.clone(),
        sizes: content.sizes.clone(),
        extensions: statement.extensions.clone(),
        message: statement.message.clone(),
    };
    let stem = naming::stem_for(
        &document.when,
        &document.message,
        &document.change,
        &document.id(),
        store.documents()?.into_iter().map(|(_, held)| held),
    );
    let filed = naming::filed(&content.filings);
    let name = |held: &RevisionId| match filed.get(held) {
        Some(name) => format!("{stem}/{name}"),
        None => held.to_string(),
    };
    for held in plan.edited.values() {
        match held {
            Change::Operations(document) => {
                store.insert_operation_at(document, &name(&digest(&document.write())))?;
            }
            Change::Resolution(document) => {
                store.insert_resolution_at(document, &name(&digest(&document.write())))?;
            }
            Change::Created(payload) => {
                store.insert_payload_at(payload, &name(&digest(payload)))?;
            }
            // Named, not carried: the store holds the bytes or they are held
            // elsewhere.
            Change::Whole { .. } => {}
        }
    }
    let revision = store.insert_at(&document, &format!("{stem}{REVISION_SUFFIX}"))?;
    Ok(Recorded {
        revision,
        change: statement.change,
        plan,
        advanced: Vec::new(),
    })
}
