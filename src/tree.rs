//! The file set at a revision, and what a revision did to it.
//!
//! Specified by `docs/decisions/0008-tree.md`. A revision records what it did
//! to the files — `add`, `move`, `drop`, `edit` — in the shape decision 0007
//! chose for content, so the tree at a revision is what you get by replaying
//! those facts from the root, exactly as a file is.
//!
//! Files are identified, and a path is a fact about a file rather than the
//! file's name. That is what keeps a rename from breaking the operation chain
//! recorded against it, and it is why [`Tree`] is a map from a file to where it
//! sits rather than the other way round.
//!
//! There are no directories here, because 0008 says there are none anywhere: a
//! directory exists exactly when some file's path names it.
//!
//! An entry also says what it points at, which is 0008's question and decision
//! 0017's answer: a file is lines, accumulated by the operation documents its
//! chain names, or it is one payload whole. Which of the two is fixed when the
//! file is added, so that no operation chain can become unreplayable
//! underneath the identity that names it.
//!
//! Like [`crate::replay`], this does the linear case. Merging concurrent tree
//! facts — where a `drop` loses to an edit, and two files may legitimately
//! claim one path — is decided in 0008 and not built.

use std::collections::BTreeMap;
use std::fmt;

use crate::ancestry::Ancestry;
use crate::core::{FileId, RevisionId};
use crate::format::{LinkTarget, Mode, RevisionDocument};

/// What a file's entry points at.
///
/// Decision 0008 asked the question and left the second answer unbuilt; 0017
/// builds it and 0040 adds a third. A file is one kind for its whole life, and
/// changing kind is `drop` and `add`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Kind {
    /// Lines, which merge: the operation chain the revisions name.
    Lines,
    /// One payload, whole, which never merges.
    Whole,
    /// A link, whose target stands where content would. Decision 0040.
    ///
    /// The target itself is [`Entry::target`], for the reason
    /// [`Entry::payload`] is not in here either: which of the three a file is
    /// never changes, and what it points at does.
    Link,
}

impl fmt::Display for Kind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Kind::Lines => write!(f, "lines"),
            Kind::Whole => write!(f, "bytes"),
            Kind::Link => write!(f, "a link"),
        }
    }
}

/// One file's entry: where it sits, and what its content is.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct Entry {
    /// Where the file sits.
    pub path: String,
    /// Lines, bytes, or a link, fixed when the file was added.
    pub kind: Kind,
    /// The payload a file of bytes holds.
    ///
    /// `Some` for every `Kind::Whole` file a linear history reaches, and
    /// `None` only where concurrent revisions each stated one: 0008 calls that
    /// a divergence to report, and refuses to pick a winner.
    pub payload: Option<RevisionId>,
    /// How many bytes that payload holds, as the line stating it says.
    ///
    /// Decision 0083. `None` wherever [`Entry::payload`] is, and also for a
    /// payload stated by a `bytes` line written before sizes were — so a
    /// reader that wants a size for such a file asks the bytes, where it
    /// holds them, and has no answer where it does not.
    pub size: Option<u64>,
    /// What a link points at, per decision 0040.
    ///
    /// `Some` for every [`Kind::Link`] file and `None` for every other, since
    /// a link is the only thing here with a target and it always has one: the
    /// revision that adds it states one, and the `file:` spelling can never
    /// name a file the tree does not hold.
    pub target: Option<LinkTarget>,
    /// Whether the file can be run, per decision 0034.
    ///
    /// Unlike [`Entry::kind`] this is not fixed when the file is added: a mode
    /// is a fact about a file that changes, and `chmod +x` is a thing people
    /// do to files they already have. A file no `mode` line has ever named is
    /// [`Mode::Plain`], which is every file in every store written before
    /// version 4.
    pub mode: Mode,
}

/// The files that exist at one revision, and where each of them sits.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Tree {
    files: BTreeMap<FileId, Entry>,
}

impl Tree {
    /// The file set a root revision starts from: no files at all.
    pub fn empty() -> Self {
        Self::default()
    }

    /// A file set from entries a host kept (decision 0100), or `None` where
    /// they could not be one this module builds: a file named twice, a link
    /// to a file that is not here, or an entry holding what its kind does
    /// not have.
    pub(crate) fn kept(entries: impl IntoIterator<Item = (FileId, Entry)>) -> Option<Self> {
        let mut files = BTreeMap::new();
        for (file, entry) in entries {
            let shaped = match entry.kind {
                Kind::Lines => entry.payload.is_none() && entry.target.is_none(),
                Kind::Whole => entry.target.is_none(),
                Kind::Link => entry.payload.is_none() && entry.target.is_some(),
            };
            if !shaped || (entry.size.is_some() && entry.payload.is_none()) {
                return None;
            }
            if crate::format::check_path(&entry.path).is_err() {
                return None;
            }
            if files.insert(file, entry).is_some() {
                return None;
            }
        }
        let held = |entry: &Entry| match &entry.target {
            Some(LinkTarget::Reference(named)) => files.contains_key(named),
            _ => true,
        };
        files.values().all(held).then_some(Self { files })
    }

    /// Where a file sits, or `None` if it does not exist here.
    pub fn path(&self, file: &FileId) -> Option<&str> {
        self.files.get(file).map(|entry| entry.path.as_str())
    }

    /// One file's whole entry: its path, its kind, and what it points at.
    pub fn entry(&self, file: &FileId) -> Option<&Entry> {
        self.files.get(file)
    }

    /// Whether a file is lines or bytes, or `None` if it does not exist here.
    pub fn kind(&self, file: &FileId) -> Option<Kind> {
        self.files.get(file).map(|entry| entry.kind)
    }

    /// Whether a file can be run, or `None` if it does not exist here.
    pub fn mode(&self, file: &FileId) -> Option<Mode> {
        self.files.get(file).map(|entry| entry.mode)
    }

    /// What a link points at, or `None` if this file is not one.
    pub fn target(&self, file: &FileId) -> Option<&LinkTarget> {
        self.files.get(file).and_then(|entry| entry.target.as_ref())
    }

    /// The files at a path.
    ///
    /// A list rather than an option, because 0008 makes two files claiming one
    /// path a legitimate state that a merge can produce and a person resolves.
    /// A tree replayed along one line of history never has more than one.
    pub fn at(&self, path: &str) -> Vec<FileId> {
        self.files
            .iter()
            .filter(|(_, held)| held.path == path)
            .map(|(file, _)| *file)
            .collect()
    }

    /// Every file and its path, in the order a revision document writes them.
    pub fn files(&self) -> impl Iterator<Item = (&FileId, &str)> {
        self.files
            .iter()
            .map(|(file, entry)| (file, entry.path.as_str()))
    }

    /// Every file and its whole entry, in the order a revision writes them.
    pub fn entries(&self) -> impl Iterator<Item = (&FileId, &Entry)> {
        self.files.iter()
    }

    /// How many files exist here.
    pub fn len(&self) -> usize {
        self.files.len()
    }

    /// Whether no file exists here.
    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }

    /// The file set after one revision, given the set at its parent.
    ///
    /// The moves are applied together rather than one at a time, so that a
    /// revision swapping two files' paths is ordinary rather than a collision
    /// with itself. The revision's content facts are read only for what the
    /// tree is responsible for: that they name a file that exists, and that
    /// they address it as the kind it was added as.
    pub fn apply(&self, revision: &RevisionDocument) -> Result<Self, TreeError> {
        let mut files = self.files.clone();

        for (file, path) in &revision.added {
            if files.contains_key(file) {
                return Err(TreeError::AddedTwice { file: *file });
            }
            // Decision 0017: the kind is decided here and never again. A file
            // added with `bytes` is bytes; anything else is lines, an empty
            // file included.
            let payload = revision.bytes.get(file).copied();
            let size = revision.sizes.get(file).copied();
            // Decision 0040: a `link` beside the `add` is the third kind, and
            // it is fixed here for the same reason the other two are — a file
            // whose kind could change would give `edit` a parent that is a
            // path to somewhere else.
            let target = revision.links.get(file).cloned();
            files.insert(
                *file,
                Entry {
                    path: path.clone(),
                    kind: match (&target, payload) {
                        (Some(_), _) => Kind::Link,
                        (None, Some(_)) => Kind::Whole,
                        (None, None) => Kind::Lines,
                    },
                    payload,
                    size,
                    target,
                    // Decision 0034: a file created executable states `add`
                    // and `mode` together, and a file that states no `mode`
                    // anywhere is plain.
                    mode: revision.modes.get(file).copied().unwrap_or_default(),
                },
            );
        }
        for (file, path) in &revision.moved {
            match files.get_mut(file) {
                Some(entry) => entry.path = path.clone(),
                None => {
                    return Err(TreeError::Unknown {
                        key: "move",
                        file: *file,
                    });
                }
            }
        }
        // Decision 0034: after the move, because a mode is a fact about the
        // file rather than about where it sits, and before the drop, because a
        // file leaving the file set has no mode to have. A `mode` on a file
        // this revision adds was applied with the `add` above.
        for (file, mode) in &revision.modes {
            if revision.added.contains_key(file) {
                continue;
            }
            match files.get_mut(file) {
                // Decision 0040: a link has no executable bit to state.
                Some(entry) if entry.kind == Kind::Link => {
                    return Err(TreeError::WrongKind {
                        key: "mode",
                        file: *file,
                        kind: entry.kind,
                    });
                }
                Some(entry) => entry.mode = *mode,
                None => {
                    return Err(TreeError::Unknown {
                        key: "mode",
                        file: *file,
                    });
                }
            }
        }
        // Decision 0040: a retarget, in the same place a restated path is
        // applied and for the same reason — the link is the same file it was,
        // pointing somewhere else. A `link` on a file this revision adds was
        // applied with the `add` above.
        for (file, target) in &revision.links {
            if revision.added.contains_key(file) {
                continue;
            }
            match files.get_mut(file) {
                Some(entry) if entry.kind != Kind::Link => {
                    return Err(TreeError::WrongKind {
                        key: "link",
                        file: *file,
                        kind: entry.kind,
                    });
                }
                Some(entry) => entry.target = Some(target.clone()),
                None => {
                    return Err(TreeError::Unknown {
                        key: "link",
                        file: *file,
                    });
                }
            }
        }
        for file in &revision.dropped {
            if files.remove(file).is_none() {
                return Err(TreeError::Unknown {
                    key: "drop",
                    file: *file,
                });
            }
        }
        // Decision 0040: a reference is the one fact here that a fact about a
        // *different* file can make false, so it gets the one rule this format
        // has for that shape. Held to the result rather than to each `drop`,
        // so that a revision which drops a link and its target together — and
        // one that swaps a reference to the file it is about to drop — are
        // ordinary rather than caught on the way past.
        for (file, entry) in &files {
            let Some(named) = entry.target.as_ref().and_then(LinkTarget::reference) else {
                continue;
            };
            if !files.contains_key(&named) {
                return Err(TreeError::Dangling {
                    link: *file,
                    target: named,
                });
            }
        }
        for file in revision.edited.keys() {
            match files.get(file) {
                Some(entry) if entry.kind != Kind::Lines => {
                    return Err(TreeError::WrongKind {
                        key: "edit",
                        file: *file,
                        kind: entry.kind,
                    });
                }
                Some(_) => {}
                None => {
                    return Err(TreeError::Unknown {
                        key: "edit",
                        file: *file,
                    });
                }
            }
        }
        for (file, payload) in &revision.bytes {
            if revision.added.contains_key(file) {
                continue;
            }
            match files.get_mut(file) {
                Some(entry) if entry.kind != Kind::Whole => {
                    return Err(TreeError::WrongKind {
                        key: "bytes",
                        file: *file,
                        kind: entry.kind,
                    });
                }
                Some(entry) => {
                    entry.payload = Some(*payload);
                    // A line without a size says nothing about the new
                    // payload's, whatever the old one's was.
                    entry.size = revision.sizes.get(file).copied();
                }
                None => {
                    return Err(TreeError::Unknown {
                        key: "bytes",
                        file: *file,
                    });
                }
            }
        }

        // Held to the result rather than to each line, so that two files
        // exchanging paths in one revision is not a collision on the way past.
        let mut held: BTreeMap<&str, FileId> = BTreeMap::new();
        for (file, entry) in &files {
            if let Some(other) = held.insert(entry.path.as_str(), *file) {
                return Err(TreeError::PathTaken {
                    path: entry.path.clone(),
                    file: *file,
                    other,
                });
            }
        }

        Ok(Self { files })
    }
}

/// Replay a linear chain of revisions into the file set they leave behind.
///
/// The revisions must be one line of ancestry, oldest first, as
/// [`crate::replay::replay`] requires of the documents inside it.
pub fn replay<'a>(
    revisions: impl IntoIterator<Item = &'a RevisionDocument>,
) -> Result<Tree, TreeError> {
    let mut tree = Tree::empty();
    for revision in revisions {
        tree = tree.apply(revision)?;
    }
    Ok(tree)
}

/// The operation documents one file accumulates along a chain, oldest first.
///
/// This is the bridge between the two halves: the tree says which document
/// belongs to which file, and [`crate::replay`] turns that list into content.
/// The digests are what a store loads; nothing here reads a store.
pub fn operations_for<'a>(
    revisions: impl IntoIterator<Item = &'a RevisionDocument>,
    file: &FileId,
) -> Vec<RevisionId> {
    revisions
        .into_iter()
        .filter_map(|revision| revision.edited.get(file).copied())
        .collect()
}

/// Whether a revision states any fact about one file.
///
/// The question "which revisions touched this file" has an answer here that no
/// heuristic could recover: a file is identified, so a rename is a `move` that
/// names the same file the edits before and after it name, and following one
/// costs no more than following any other fact. Every key a revision can state
/// a file under is read, `mode`, `link` and a payload included, because a
/// revision that only made a file executable is one that did something to it.
pub fn touches(revision: &RevisionDocument, file: &FileId) -> bool {
    revision.added.contains_key(file)
        || revision.moved.contains_key(file)
        || revision.modes.contains_key(file)
        || revision.dropped.contains(file)
        || revision.edited.contains_key(file)
        || revision.text.contains_key(file)
        || revision.bytes.contains_key(file)
        || revision.links.contains_key(file)
}

/// One revision's contribution to the file set, with its place in the graph.
///
/// The same shape [`crate::merge::Event`] has, and for the same reason: a
/// revision that said nothing about the tree still appears, because its causal
/// edges are what decide whether anything else is concurrent.
#[derive(Debug, Clone, Copy)]
#[non_exhaustive]
pub struct Event<'a> {
    /// The revision this is.
    pub revision: RevisionId,
    /// What it says about the file set.
    pub document: &'a RevisionDocument,
}

/// The file set at a set of heads, and where concurrent work met deciding it.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct MergedTree {
    /// The file set.
    pub tree: Tree,
    /// What was decided by rule rather than by agreement.
    pub contested: Vec<TreeContest>,
}

/// A tree fact two branches disagreed about.
///
/// Decision 0008 resolves each of these by rule and reports it, on the same
/// division 0007 draws: the algorithm never fails, and the tool may.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
#[non_exhaustive]
pub enum TreeContest {
    /// A `drop` lost to concurrent work, so the file survives with the edits.
    Dropped {
        /// The file that stayed.
        file: FileId,
        /// The revisions that dropped it.
        by: Vec<RevisionId>,
    },
    /// Concurrent `move`s, resolved to the lower digest's path.
    Moved {
        /// The file that moved twice.
        file: FileId,
        /// Every path claimed, with the revision claiming it, in digest order.
        paths: Vec<(RevisionId, String)>,
    },
    /// Concurrent whole content, which 0008 refuses to choose between.
    ///
    /// The one contest with no resolution: two branches each stated a file's
    /// whole bytes, there is nothing to merge, and inventing a winner would be
    /// picking one person's work over another's by digest order. The file has
    /// no content at these heads until somebody records which.
    Content {
        /// The file both stated.
        file: FileId,
        /// Every payload claimed, with the revision claiming it, in digest
        /// order.
        payloads: Vec<(RevisionId, RevisionId)>,
    },
    /// Concurrent `mode`s, resolved to the lower digest's value.
    ///
    /// Decision 0034 takes 0008's rule for two concurrent `move`s unchanged:
    /// deterministic, dependent on nothing a clock said, and reported so that
    /// a person is told what was decided by rule rather than by agreement.
    Mode {
        /// The file two revisions gave different modes.
        file: FileId,
        /// Every mode claimed, with the revision claiming it, in digest order.
        modes: Vec<(RevisionId, Mode)>,
    },
    /// Concurrent `link`s, resolved to the lower digest's target.
    ///
    /// Decision 0040 takes `move`'s rule over the stated line, whichever
    /// spelling it holds. The case every path-spelled symlink gets wrong — a
    /// rename of the *target* concurrent with anything at all — is not here at
    /// all: the reference is to the identity, so there was nothing to
    /// disagree about.
    Target {
        /// The link two revisions pointed different ways.
        file: FileId,
        /// Every target claimed, with the revision claiming it, in digest
        /// order.
        targets: Vec<(RevisionId, LinkTarget)>,
    },
    /// A `drop` that lost to a concurrent link naming the file it dropped.
    ///
    /// Decision 0040, on the rule a drop already obeys against an edit and for
    /// the same reason: destruction yields to reference, and a person is told.
    Referenced {
        /// The file that stayed.
        file: FileId,
        /// The revisions that dropped it.
        by: Vec<RevisionId>,
        /// The links still naming it.
        links: Vec<FileId>,
    },
    /// Two files claiming one path. Neither is renamed: 0008 forbids that.
    Path {
        /// The path both hold.
        path: String,
        /// The files holding it.
        files: Vec<FileId>,
    },
}

/// The file set the whole graph leaves behind.
///
/// Replaying tree facts in causal order, with decision 0008's rules where two
/// branches disagree: a `drop` concurrent with an edit or a move loses, two
/// concurrent `move`s resolve to the lower digest, two concurrent `drop`s
/// agree, and two files claiming one path both keep their identities.
///
/// Nothing here is written down. Like [`crate::merge`], the structure that
/// resolves concurrency lives for the length of this call.
pub fn merge<'a>(events: impl IntoIterator<Item = Event<'a>>) -> Result<MergedTree, TreeError> {
    let events: Vec<Event<'a>> = events.into_iter().collect();
    let ancestors = ancestry(&events)?;

    if let Some(tree) = text_tree(&events) {
        return Ok(tree);
    }

    // Every fact anybody stated about every file, gathered by file.
    let mut facts: BTreeMap<FileId, Facts> = BTreeMap::new();
    for event in &events {
        let document = event.document;
        for (file, path) in &document.added {
            let held = facts.entry(*file).or_default();
            held.placements.push((event.revision, path.clone()));
            held.touches.push(event.revision);
            held.added.push(event.revision);
            held.whole = document.bytes.contains_key(file);
            held.link = document.links.contains_key(file);
        }
        for (file, path) in &document.moved {
            let held = facts.entry(*file).or_default();
            held.placements.push((event.revision, path.clone()));
            held.touches.push(event.revision);
        }
        for file in &document.dropped {
            facts.entry(*file).or_default().drops.push(event.revision);
        }
        for (file, mode) in &document.modes {
            let held = facts.entry(*file).or_default();
            held.modes.push((event.revision, *mode));
            held.touches.push(event.revision);
        }
        for file in document.edited.keys() {
            facts.entry(*file).or_default().touches.push(event.revision);
        }
        for (file, payload) in &document.bytes {
            let held = facts.entry(*file).or_default();
            held.wholes.push((event.revision, *payload));
            if let Some(size) = document.sizes.get(file) {
                held.sizes.insert(event.revision, *size);
            }
            held.touches.push(event.revision);
        }
        for (file, target) in &document.links {
            let held = facts.entry(*file).or_default();
            held.targets.push((event.revision, target.clone()));
            held.touches.push(event.revision);
        }
    }

    let mut files = BTreeMap::new();
    let mut contested = Vec::new();
    // Files a `drop` took, kept rather than discarded: decision 0040 lets a
    // link still naming one bring it back, and that cannot be decided until
    // every file's entry is known.
    let mut buried: BTreeMap<FileId, Buried> = BTreeMap::new();

    for (file, held) in facts {
        if held.added.is_empty() {
            // Every fact about a file is recorded against its `add`, so this
            // is an ancestor nobody has delivered rather than a disagreement.
            return Err(TreeError::Unknown { key: "move", file });
        }
        // Decision 0008: a file that comes back after being dropped is a new
        // file. [`Tree::apply`] refuses an `add` of a file the tree holds,
        // and holds nothing of one that was dropped, so an `add` standing on
        // another `add` of the same file is caught here, where every fact is
        // in hand. Two that are concurrent are one revision amended on two
        // copies, each keeping the identifiers it had, and are left alone.
        let again = held.added.iter().any(|later| {
            held.added
                .iter()
                .any(|earlier| earlier != later && ancestors.is_ancestor(earlier, later))
        });
        if again {
            return Err(TreeError::AddedTwice { file });
        }

        // A `drop` wins only where nothing concurrent says the file matters.
        let mut lost = Vec::new();
        let mut gone = Vec::new();
        for drop in &held.drops {
            let concurrent: Vec<RevisionId> = held
                .touches
                .iter()
                .copied()
                .filter(|touch| touch != drop && !ancestors.is_ancestor(touch, drop))
                .collect();
            if concurrent.is_empty() {
                gone.push(*drop);
            } else {
                lost.push(*drop);
            }
        }
        gone.sort();
        // Held until this file is known to survive: a contest about a file the
        // merge does not hold is a decision nobody is making.
        let mut mine: Vec<TreeContest> = Vec::new();
        if !lost.is_empty() {
            lost.sort();
            mine.push(TreeContest::Dropped { file, by: lost });
        }

        // The path comes from the placements nothing later replaced.
        let mut latest: Vec<(RevisionId, String)> =
            held.placements
                .iter()
                .filter(|(revision, _)| {
                    !held.placements.iter().any(|(other, _)| {
                        other != revision && ancestors.is_ancestor(revision, other)
                    })
                })
                .cloned()
                .collect();
        latest.sort();
        latest.dedup();

        let (_, path) = latest
            .first()
            .expect("a file has at least its `add`")
            .clone();
        if latest.len() > 1 {
            // Decision 0008: by digest, because a timestamp is not trusted and
            // a change ID is an unverifiable claim.
            mine.push(TreeContest::Moved {
                file,
                paths: latest,
            });
        }

        // The same walk for content stated whole, and a different ending:
        // 0008 reports two concurrent `bytes` as a divergence and never picks
        // one, so a contested file holds no payload until somebody records it.
        let kind = if held.link {
            Kind::Link
        } else if held.whole {
            Kind::Whole
        } else {
            Kind::Lines
        };
        let mut current: Vec<(RevisionId, RevisionId)> =
            held.wholes
                .iter()
                .filter(|(revision, _)| {
                    !held.wholes.iter().any(|(other, _)| {
                        other != revision && ancestors.is_ancestor(revision, other)
                    })
                })
                .copied()
                .collect();
        current.sort();
        current.dedup();
        let size = match current.as_slice() {
            [(revision, _)] => held.sizes.get(revision).copied(),
            _ => None,
        };
        let payload = match current.len() {
            0 => None,
            1 => Some(current[0].1),
            _ => {
                mine.push(TreeContest::Content {
                    file,
                    payloads: current,
                });
                None
            }
        };

        // The same walk again, for the same reason and with the same ending:
        // decision 0034 resolves two concurrent modes by digest exactly as
        // 0008 resolves two concurrent moves.
        let mut stated: Vec<(RevisionId, Mode)> =
            held.modes
                .iter()
                .filter(|(revision, _)| {
                    !held.modes.iter().any(|(other, _)| {
                        other != revision && ancestors.is_ancestor(revision, other)
                    })
                })
                .copied()
                .collect();
        stated.sort();
        stated.dedup();
        let mode = stated.first().map(|(_, mode)| *mode).unwrap_or_default();
        if stated.len() > 1 {
            mine.push(TreeContest::Mode {
                file,
                modes: stated,
            });
        }

        // And once more for a link's target: decision 0040 gives it `move`'s
        // rule over the stated line, whichever of the two spellings it holds.
        let mut pointed: Vec<(RevisionId, LinkTarget)> =
            held.targets
                .iter()
                .filter(|(revision, _)| {
                    !held.targets.iter().any(|(other, _)| {
                        other != revision && ancestors.is_ancestor(revision, other)
                    })
                })
                .cloned()
                .collect();
        pointed.sort();
        pointed.dedup();
        let target = pointed.first().map(|(_, target)| target.clone());
        if pointed.len() > 1 {
            mine.push(TreeContest::Target {
                file,
                targets: pointed,
            });
        }

        let entry = Entry {
            path,
            kind,
            payload,
            size,
            target,
            mode,
        };
        if gone.is_empty() {
            contested.append(&mut mine);
            files.insert(file, entry);
        } else {
            buried.insert(
                file,
                Buried {
                    entry,
                    by: gone,
                    contested: mine,
                },
            );
        }
    }

    // Decision 0040: destruction yields to reference. A file a `drop` took,
    // that a surviving link still names, comes back — and so does whatever
    // *that* file's own target names, which is why this runs to a fixed point
    // rather than once.
    while let Some((file, links)) = raised(&files, &buried) {
        let mut raised = buried.remove(&file).expect("a file the walk just found");
        files.insert(file, raised.entry);
        contested.append(&mut raised.contested);
        contested.push(TreeContest::Referenced {
            file,
            by: raised.by,
            links,
        });
    }

    Ok(report_paths(files, contested))
}

/// Only after the caller has established that the ancestry is complete.
pub(crate) fn text_tree(events: &[Event<'_>]) -> Option<MergedTree> {
    // In a history of text additions and edits, only additions affect
    // the tree. Repeated adds and unknown files need the usual rules below.
    if events.iter().all(|event| {
        let doc = event.document;
        doc.moved.is_empty()
            && doc.dropped.is_empty()
            && doc.modes.is_empty()
            && doc.bytes.is_empty()
            && doc.links.is_empty()
    }) {
        let mut files = BTreeMap::new();
        let unique = events
            .iter()
            .flat_map(|event| &event.document.added)
            .all(|(file, path)| {
                files
                    .insert(
                        *file,
                        Entry {
                            path: path.clone(),
                            kind: Kind::Lines,
                            payload: None,
                            size: None,
                            target: None,
                            mode: Mode::default(),
                        },
                    )
                    .is_none()
            });
        if unique
            && events
                .iter()
                .flat_map(|event| event.document.edited.keys())
                .all(|id| files.contains_key(id))
        {
            return Some(report_paths(files, Vec::new()));
        }
    }

    None
}

fn report_paths(files: BTreeMap<FileId, Entry>, mut contested: Vec<TreeContest>) -> MergedTree {
    // Two files at one path is a legitimate state a person resolves, so it is
    // reported rather than refused, and neither file is renamed to fit.
    let mut first = std::collections::HashMap::with_capacity(files.len());
    let mut conflicts = BTreeMap::new();
    for (file, entry) in &files {
        let path = entry.path.as_str();
        if let Some(previous) = first.insert(path, *file) {
            conflicts
                .entry(path)
                .or_insert_with(|| vec![previous])
                .push(*file);
        }
    }
    for (path, holders) in conflicts {
        contested.push(TreeContest::Path {
            path: path.to_owned(),
            files: holders,
        });
    }

    contested.sort();
    MergedTree {
        tree: Tree { files },
        contested,
    }
}

/// What [`stating_of`] is told of one revision: its parents, and the files
/// whose content it states.
pub(crate) struct Statement<'a> {
    /// The revision this is.
    pub revision: RevisionId,
    /// What it was recorded against.
    pub parents: &'a std::collections::BTreeSet<RevisionId>,
    /// Every file an `edit` or a `text` line of it names.
    pub files: Vec<FileId>,
}

/// Who states each file's content, over every revision handed in.
///
/// Decision 0081. A file's content at a revision is what the nearest revision
/// stating it says (0031, 0032), and finding that revision one file at a time
/// was a walk from the revision asked about, per file. This is the one pass
/// that answers it for every file and every revision: each revision that
/// states a file's content, in causal order, with the ancestry that orders
/// them.
///
/// Told what each revision states rather than handed its document: the index
/// holds nothing else of one, so a caller that read only those lines can
/// have it built from them.
pub(crate) fn stating_of(statements: Vec<Statement<'_>>) -> Result<Stating, TreeError> {
    let ancestors = ancestry_of(
        statements
            .iter()
            .map(|statement| (statement.revision, statement.parents))
            .collect(),
    )?;
    let mut ids =
        vec![RevisionId::from_bytes([0; crate::core::REVISION_ID_LEN]); ancestors.index.len()];
    let mut stated: BTreeMap<FileId, Vec<usize>> = BTreeMap::new();
    for statement in statements {
        let at = ancestors.index[&statement.revision];
        ids[at] = statement.revision;
        for file in statement.files {
            stated.entry(file).or_default().push(at);
        }
    }
    for positions in stated.values_mut() {
        positions.sort_unstable_by_key(|i| ancestors.ranks[*i]);
        positions.dedup();
    }
    Ok(Stating {
        ancestors,
        ids,
        stated,
    })
}

/// A complete parent chain supplied in oldest-first order. Positions
/// already give both the causal order and the ancestry relation.
pub(crate) fn chain_statements(events: &[Event<'_>], only: Option<FileId>) -> Stating {
    let positions: Vec<_> = (0..events.len()).collect();
    let ancestors = Ancestors {
        index: events
            .iter()
            .enumerate()
            .map(|(i, e)| (e.revision, i))
            .collect(),
        ancestry: Ancestry::Chain {
            position: positions.clone(),
        },
        ranks: positions,
    };
    index_statements(events, ancestors, only)
}

fn index_statements(events: &[Event<'_>], ancestors: Ancestors, only: Option<FileId>) -> Stating {
    // Keep one digest per revision. Each file's history only stores
    // integer positions into that table, ordered by causal rank.
    let mut ids =
        vec![RevisionId::from_bytes([0; crate::core::REVISION_ID_LEN]); ancestors.index.len()];
    let mut stated: BTreeMap<FileId, Vec<usize>> = BTreeMap::new();
    for event in events {
        let at = ancestors.index[&event.revision];
        ids[at] = event.revision;
        if let Some(file) = only {
            if event.document.text.contains_key(&file) || event.document.edited.contains_key(&file)
            {
                stated.entry(file).or_default().push(at);
            }
            continue;
        }
        for file in event
            .document
            .text
            .keys()
            .chain(event.document.edited.keys())
        {
            stated.entry(*file).or_default().push(at);
        }
    }
    for positions in stated.values_mut() {
        positions.sort_unstable_by_key(|i| ancestors.ranks[*i]);
        positions.dedup();
    }
    Stating {
        ancestors,
        ids,
        stated,
    }
}

/// Which revisions state each file's content, and the ancestry that orders
/// them, over the revisions one [`stating_of`] was handed.
pub(crate) struct Stating {
    ancestors: Ancestors,
    ids: Vec<RevisionId>,
    stated: BTreeMap<FileId, Vec<usize>>,
}

impl fmt::Debug for Stating {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Stating")
            .field("files", &self.stated.len())
            .finish_non_exhaustive()
    }
}

/// Where a file's content at one revision comes from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Stater {
    /// Nothing at or before the revision states it.
    Nothing,
    /// One revision states it, and every other that does is its ancestor, so
    /// the file there is the file at this one.
    One(RevisionId),
    /// Concurrent revisions state it, and the rule that joins them is the
    /// walk's to apply.
    Several,
}

impl Stating {
    /// Where `file`'s content at `at` comes from.
    ///
    /// The statements at or before `at` that no other one at or before it
    /// replaced. One of them is the answer: every revision between it and
    /// `at` says nothing about the file, and every other statement is one
    /// it saw. Several is concurrency, which is not settled here.
    pub(crate) fn stater(&self, file: &FileId, at: &RevisionId) -> Stater {
        let Some(stated) = self.stated.get(file) else {
            return Stater::Nothing;
        };
        let Some(&at) = self.ancestors.index.get(at) else {
            return Stater::Nothing;
        };
        let ancestry = &self.ancestors.ancestry;
        if let Ancestry::Chain { position } = ancestry {
            let end = stated.partition_point(|&i| position[i] <= position[at]);
            return stated[..end]
                .last()
                .map_or(Stater::Nothing, |&i| Stater::One(self.ids[i]));
        }
        let mut reached = stated
            .iter()
            .copied()
            .rev()
            .filter(|&i| i == at || ancestry.saw(at, i));
        let Some(latest) = reached.next() else {
            return Stater::Nothing;
        };
        if reached.all(|earlier| ancestry.saw(latest, earlier)) {
            Stater::One(self.ids[latest])
        } else {
            Stater::Several
        }
    }

    /// Whether `revision` is `at` or in its past.
    pub(crate) fn sees(&self, at: &RevisionId, revision: &RevisionId) -> bool {
        revision == at || self.ancestors.is_ancestor(revision, at)
    }
}

/// A file a `drop` took, kept in case a link turns out to still name it.
struct Buried {
    entry: Entry,
    /// The drops that took it, in digest order.
    by: Vec<RevisionId>,
    /// What it would have been reported as, had it survived.
    contested: Vec<TreeContest>,
}

/// The next buried file some surviving link still names, if there is one.
///
/// Decision 0040's drop-versus-reference contest, asked once per file raised so
/// that a link brought back by another link's reference is itself consulted.
fn raised(
    files: &BTreeMap<FileId, Entry>,
    buried: &BTreeMap<FileId, Buried>,
) -> Option<(FileId, Vec<FileId>)> {
    let mut naming: BTreeMap<FileId, Vec<FileId>> = BTreeMap::new();
    for (file, entry) in files {
        if let Some(named) = entry.target.as_ref().and_then(LinkTarget::reference) {
            naming.entry(named).or_default().push(*file);
        }
    }
    naming
        .into_iter()
        .find(|(named, _)| buried.contains_key(named))
}

/// What one file's revisions said about it.
#[derive(Debug, Default)]
struct Facts {
    /// `add` and `move`, with the path each stated.
    placements: Vec<(RevisionId, String)>,
    /// Revisions that said the file matters: added, moved, or edited it.
    touches: Vec<RevisionId>,
    /// Revisions that dropped it.
    drops: Vec<RevisionId>,
    /// Revisions that added it.
    added: Vec<RevisionId>,
    /// `bytes`, with the payload each stated.
    wholes: Vec<(RevisionId, RevisionId)>,
    /// The size each of those `bytes` lines stated, by the revision stating
    /// it, where it stated one (0083).
    sizes: BTreeMap<RevisionId, u64>,
    /// `mode`, with the value each stated.
    modes: Vec<(RevisionId, Mode)>,
    /// `link`, with the target each stated.
    targets: Vec<(RevisionId, LinkTarget)>,
    /// Whether the `add` said this file is bytes rather than lines.
    whole: bool,
    /// Whether the `add` said this file is a link, which outranks both.
    link: bool,
}

/// Who had seen whom, over the revisions a caller supplied.
///
/// [`crate::ancestry`] answers by index, because that is what lets a chain
/// cost a position per revision instead of a set; this is the digests those
/// indices stand for.
struct Ancestors {
    /// Where each revision sits in the indexed graph.
    index: BTreeMap<RevisionId, usize>,
    /// What each of those had seen.
    ancestry: Ancestry,
    /// Each indexed revision's place in a causal order: an ancestor always
    /// ranks below its descendants.
    ranks: Vec<usize>,
}

impl Ancestors {
    /// Whether `earlier` is an ancestor of `later`, itself excluded.
    fn is_ancestor(&self, earlier: &RevisionId, later: &RevisionId) -> bool {
        match (self.index.get(earlier), self.index.get(later)) {
            (Some(earlier), Some(later)) => self.ancestry.saw(*later, *earlier),
            _ => false,
        }
    }
}

/// Every revision's ancestors, which is what makes concurrency decidable.
///
/// A parent outside the set is one the caller did not supply — a store hands
/// over a whole ancestry — so it is an undelivered ancestor rather than a root.
fn ancestry(events: &[Event<'_>]) -> Result<Ancestors, TreeError> {
    ancestry_of(
        events
            .iter()
            .map(|event| (event.revision, &event.document.parents))
            .collect(),
    )
}

/// [`ancestry`], from each revision's parents wherever they were read from.
fn ancestry_of(
    held: BTreeMap<RevisionId, &std::collections::BTreeSet<RevisionId>>,
) -> Result<Ancestors, TreeError> {
    let index: BTreeMap<RevisionId, usize> = held
        .keys()
        .enumerate()
        .map(|(at, revision)| (*revision, at))
        .collect();

    let mut parents: Vec<Vec<usize>> = Vec::with_capacity(held.len());
    let mut children: Vec<Vec<usize>> = vec![Vec::new(); held.len()];
    let mut waiting: Vec<usize> = Vec::with_capacity(held.len());
    for (at, (revision, stated)) in held.iter().enumerate() {
        let mut of = Vec::with_capacity(stated.len());
        for parent in stated.iter() {
            let found = index.get(parent).ok_or(TreeError::Undelivered {
                parent: *parent,
                named_by: *revision,
            })?;
            children[*found].push(at);
            of.push(*found);
        }
        waiting.push(of.len());
        parents.push(of);
    }

    let mut ready: Vec<usize> = waiting
        .iter()
        .enumerate()
        .filter(|(_, count)| **count == 0)
        .map(|(at, _)| at)
        .collect();
    let mut order = Vec::with_capacity(held.len());
    while let Some(revision) = ready.pop() {
        order.push(revision);
        for child in &children[revision] {
            waiting[*child] -= 1;
            if waiting[*child] == 0 {
                ready.push(*child);
            }
        }
    }

    if order.len() != held.len() {
        // Unreachable for digests, which cannot name a descendant.
        return Err(TreeError::Cyclic);
    }
    let mut ranks = vec![0; order.len()];
    for (rank, at) in order.iter().enumerate() {
        ranks[*at] = rank;
    }
    Ok(Ancestors {
        ancestry: Ancestry::new(&order, &parents),
        index,
        ranks,
    })
}

/// Why a revision could not be applied to the file set it names.
///
/// As in [`crate::replay`], none of these mean the model failed. They mean the
/// store contradicts itself: a revision was applied to a tree it was not
/// recorded against.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum TreeError {
    /// An `add` named a file that already exists.
    AddedTwice {
        /// The file named twice.
        file: FileId,
    },
    /// A header addressed a file as the kind it is not.
    WrongKind {
        /// The header that named it.
        key: &'static str,
        /// The file it named.
        file: FileId,
        /// What that file actually is.
        kind: Kind,
    },
    /// A header named a file that does not exist here.
    Unknown {
        /// The header that named it.
        key: &'static str,
        /// The file it named.
        file: FileId,
    },
    /// A parent nobody delivered, so concurrency cannot be decided.
    Undelivered {
        /// The parent nothing here holds.
        parent: RevisionId,
        /// The revision that names it.
        named_by: RevisionId,
    },
    /// A parent edge naming a descendant, which digests make impossible.
    Cyclic,
    /// A `file:` link would be left naming a file the tree does not hold.
    ///
    /// Decision 0040's one cross-file rule, stated rather than discovered: a
    /// revision may not drop a file while a link still points at it. The
    /// recorder satisfies it without anyone's help, by restating such a link
    /// verbatim in the same revision as the `drop`.
    Dangling {
        /// The link left pointing nowhere.
        link: FileId,
        /// The file it names, which this revision does not leave standing.
        target: FileId,
    },
    /// Two files would hold one path after this revision.
    PathTaken {
        /// The contested path.
        path: String,
        /// One file claiming it.
        file: FileId,
        /// The other.
        other: FileId,
    },
}

impl fmt::Display for TreeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TreeError::AddedTwice { file } => write!(
                f,
                "the file {file} already exists here and this revision adds it; \
                 a file that comes back after being dropped is a new file with a new ID"
            ),
            TreeError::WrongKind { key, file, kind } => write!(
                f,
                "`{key}` addresses the file {file} as the kind it is not: it holds {kind}, \
                 and a file's kind is fixed when it is added; \
                 a file whose content model changed is a `drop` and an `add`"
            ),
            TreeError::Unknown { key, file } => write!(
                f,
                "`{key}` names the file {file}, which does not exist at this revision's parent; \
                 check that the parents are the ones this revision was recorded against"
            ),
            TreeError::Undelivered { parent, named_by } => write!(
                f,
                "{named_by} names the parent {parent}, which this store does \
                 not hold yet, so what is concurrent with what cannot be decided"
            ),
            TreeError::Cyclic => write!(
                f,
                "a parent edge names a descendant, which a digest cannot do"
            ),
            TreeError::Dangling { link, target } => write!(
                f,
                "the link {link} names the file {target}, which this revision does not leave \
                 standing; a link to a file that is going away is a link to a string, \
                 so restate it as the path it holds on disk"
            ),
            TreeError::PathTaken { path, file, other } => write!(
                f,
                "the files {file} and {other} would both hold `{path}` after this revision; \
                 one line of history cannot produce that, so move one of them"
            ),
        }
    }
}

impl std::error::Error for TreeError {}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::format::{PREAMBLE, RevisionDocument};

    const CHANGE: &str = "change qpvuntsmwlrkzxonmvtplsyq";
    const AUTHOR: &str = "author Adam Harris <adam@example.com>";
    const WHEN: &str = "when 2025-08-19T00:47:11-06:00";
    const ONE: &str = "lqxstvnmpkwyzrolvtsqnkxm";
    const TWO: &str = "ptkwnrvzlmyxqsotnkwlpvzr";
    const DIGEST: &str = "1e4e224e93380a25d4cd1be85d35db37f4064be4388822eba250894c6d6daa0d";

    fn revision(tree: &[String]) -> RevisionDocument {
        let mut text = format!("{PREAMBLE}\n{CHANGE}\n{AUTHOR}\n{WHEN}\n");
        for line in tree {
            text.push_str(line);
            text.push('\n');
        }
        text.push_str("\nm");
        RevisionDocument::parse(text.as_bytes()).expect("a revision the parser accepts")
    }

    fn line(text: &str) -> String {
        text.to_owned()
    }

    fn file(id: &str) -> FileId {
        id.parse().expect("a file ID")
    }

    #[test]
    fn a_root_revision_starts_from_no_files_at_all() {
        let tree =
            replay([&revision(&[line(&format!("add {ONE} notes/one.md"))])]).expect("a root");
        assert_eq!(tree.len(), 1);
        assert_eq!(tree.path(&file(ONE)), Some("notes/one.md"));
        assert_eq!(tree.at("notes/one.md"), vec![file(ONE)]);
        assert!(Tree::empty().is_empty());
    }

    #[test]
    fn a_rename_keeps_the_file_and_moves_the_path() {
        let history = [
            revision(&[
                line(&format!("add {ONE} notes/one.md")),
                line(&format!("text {ONE} {DIGEST}")),
            ]),
            revision(&[line(&format!("edit {ONE} {DIGEST}"))]),
            revision(&[line(&format!("move {ONE} archive/one.md"))]),
        ];
        let tree = replay(&history).expect("a rename");
        assert_eq!(tree.path(&file(ONE)), Some("archive/one.md"));
        assert!(tree.at("notes/one.md").is_empty());

        // The operations recorded before the rename still belong to the file,
        // which is the whole reason a path is not an identity.
        assert_eq!(operations_for(&history, &file(ONE)).len(), 1);
    }

    #[test]
    fn two_files_may_exchange_their_paths_in_one_revision() {
        let history = [
            revision(&[
                line(&format!("add {ONE} a.md")),
                line(&format!("add {TWO} b.md")),
            ]),
            revision(&[
                line(&format!("move {ONE} b.md")),
                line(&format!("move {TWO} a.md")),
            ]),
        ];
        let tree = replay(&history).expect("a swap");
        assert_eq!(tree.path(&file(ONE)), Some("b.md"));
        assert_eq!(tree.path(&file(TWO)), Some("a.md"));
    }

    #[test]
    fn a_dropped_file_stops_existing() {
        let history = [
            revision(&[line(&format!("add {ONE} a.md"))]),
            revision(&[line(&format!("drop {ONE}"))]),
        ];
        let tree = replay(&history).expect("a drop");
        assert!(tree.is_empty());

        // And the path it held is free for a different file.
        let mut history = history.to_vec();
        history.push(revision(&[line(&format!("add {TWO} a.md"))]));
        assert_eq!(
            replay(&history).expect("reuse").path(&file(TWO)),
            Some("a.md")
        );
    }

    #[test]
    fn a_revision_applied_to_the_wrong_tree_is_refused() {
        let orphan = revision(&[line(&format!("move {ONE} b.md"))]);
        assert_eq!(
            replay([&orphan]).expect_err("no such file"),
            TreeError::Unknown {
                key: "move",
                file: file(ONE),
            }
        );

        let edited = revision(&[line(&format!("edit {ONE} {DIGEST}"))]);
        assert_eq!(
            replay([&edited]).expect_err("no such file"),
            TreeError::Unknown {
                key: "edit",
                file: file(ONE),
            }
        );

        let added = revision(&[line(&format!("add {ONE} a.md"))]);
        assert_eq!(
            replay([&added, &added]).expect_err("twice"),
            TreeError::AddedTwice { file: file(ONE) }
        );
    }

    #[test]
    fn one_line_of_history_never_puts_two_files_at_one_path() {
        // Concurrency can, and 0008 says that is a legitimate state. A chain
        // cannot, so this is the store contradicting itself.
        let history = [
            revision(&[line(&format!("add {ONE} a.md"))]),
            revision(&[line(&format!("add {TWO} a.md"))]),
        ];
        assert!(matches!(
            replay(&history).expect_err("a collision"),
            TreeError::PathTaken { .. }
        ));
    }
    /// A revision with stated parents, so a graph can be built by hand.
    fn revision_with(parents: &[RevisionId], facts: &[String]) -> RevisionDocument {
        let mut text = format!("{PREAMBLE}\n{CHANGE}\n");
        let mut sorted: Vec<String> = parents.iter().map(|p| format!("parent {p}\n")).collect();
        sorted.sort();
        for line in sorted {
            text.push_str(&line);
        }
        text.push_str(&format!("{AUTHOR}\n{WHEN}\n"));
        for line in facts {
            text.push_str(line);
            text.push('\n');
        }
        text.push_str("\nm");
        RevisionDocument::parse(text.as_bytes()).expect("a revision the parser accepts")
    }

    /// The merged tree of a hand-built graph, oldest first.
    fn merged(documents: &[RevisionDocument]) -> MergedTree {
        merge(documents.iter().map(|document| Event {
            revision: document.id(),
            document,
        }))
        .expect("a graph the merge accepts")
    }

    #[test]
    fn a_file_added_again_after_its_drop_is_refused() {
        let root = revision_with(&[], &[line(&format!("add {ONE} notes.md"))]);
        let dropped = revision_with(&[root.id()], &[line(&format!("drop {ONE}"))]);
        let again = revision_with(&[dropped.id()], &[line(&format!("add {ONE} notes.md"))]);
        let documents = [root, dropped, again];
        assert_eq!(
            merge(documents.iter().map(|document| Event {
                revision: document.id(),
                document,
            }))
            .expect_err("a resurrection is a new file"),
            TreeError::AddedTwice { file: file(ONE) }
        );
    }

    #[test]
    fn one_add_on_two_concurrent_revisions_is_one_file() {
        // A revision amended on two copies: each amendment keeps the
        // identifier the original gave the file.
        let root = revision_with(&[], &[line(&format!("add {TWO} other.md"))]);
        let one = revision_with(&[root.id()], &[line(&format!("add {ONE} notes.md"))]);
        let other = revision_with(&[root.id()], &[line(&format!("add {ONE} renamed.md"))]);
        let merged = merged(&[root, one, other]);
        assert!(merged.tree.entry(&file(ONE)).is_some());
    }

    #[test]
    fn a_drop_concurrent_with_an_edit_loses_and_is_reported() {
        let root = revision_with(&[], &[line(&format!("add {ONE} notes.md"))]);
        let dropped = revision_with(&[root.id()], &[line(&format!("drop {ONE}"))]);
        let edited = revision_with(&[root.id()], &[line(&format!("edit {ONE} {DIGEST}"))]);

        let merged = merged(&[root, dropped.clone(), edited]);
        assert_eq!(
            merged.tree.path(&file(ONE)),
            Some("notes.md"),
            "losing work is the worse failure, so the file survives"
        );
        assert_eq!(
            merged.contested,
            [TreeContest::Dropped {
                file: file(ONE),
                by: vec![dropped.id()],
            }]
        );
    }

    #[test]
    fn a_drop_nothing_contests_takes_the_file() {
        let root = revision_with(&[], &[line(&format!("add {ONE} notes.md"))]);
        let dropped = revision_with(&[root.id()], &[line(&format!("drop {ONE}"))]);

        let merged = merged(&[root, dropped]);
        assert!(merged.tree.is_empty());
        assert!(merged.contested.is_empty(), "nobody disagreed");
    }

    #[test]
    fn two_concurrent_moves_resolve_to_the_lower_digest() {
        let root = revision_with(&[], &[line(&format!("add {ONE} notes.md"))]);
        let here = revision_with(&[root.id()], &[line(&format!("move {ONE} here.md"))]);
        let there = revision_with(&[root.id()], &[line(&format!("move {ONE} there.md"))]);

        let merged = merged(&[root, here.clone(), there.clone()]);
        let (lower, path) = if here.id() < there.id() {
            (here.id(), "here.md")
        } else {
            (there.id(), "there.md")
        };
        assert_eq!(merged.tree.path(&file(ONE)), Some(path));
        assert!(matches!(
            &merged.contested[..],
            [TreeContest::Moved { file: contested, paths }]
                if *contested == file(ONE) && paths.len() == 2 && paths[0].0 == lower
        ));
    }

    #[test]
    fn a_later_move_replaces_an_earlier_one_without_contest() {
        let root = revision_with(&[], &[line(&format!("add {ONE} notes.md"))]);
        let moved = revision_with(&[root.id()], &[line(&format!("move {ONE} here.md"))]);
        let again = revision_with(&[moved.id()], &[line(&format!("move {ONE} there.md"))]);

        let merged = merged(&[root, moved, again]);
        assert_eq!(merged.tree.path(&file(ONE)), Some("there.md"));
        assert!(merged.contested.is_empty(), "causality is not disagreement");
    }

    #[test]
    fn additions_alone_still_report_path_conflicts_in_file_order() {
        let left = revision_with(&[], &[line(&format!("add {ONE} same.md"))]);
        let right = revision_with(&[], &[line(&format!("add {TWO} same.md"))]);
        let joined = merged(&[right, left]);
        assert_eq!(
            joined.contested,
            vec![TreeContest::Path {
                path: "same.md".to_owned(),
                files: vec![file(ONE), file(TWO)]
            }]
        );
    }

    #[test]
    fn two_files_claiming_one_path_both_keep_their_identities() {
        let root = revision_with(&[], &[line(&format!("add {ONE} notes.md"))]);
        let mine = revision_with(&[root.id()], &[line(&format!("add {TWO} theirs.md"))]);
        let theirs = revision_with(&[root.id()], &[line(&format!("move {ONE} theirs.md"))]);

        let merged = merged(&[root, mine, theirs]);
        assert_eq!(merged.tree.at("theirs.md").len(), 2);
        assert!(matches!(
            &merged.contested[..],
            [TreeContest::Path { path, files }] if path == "theirs.md" && files.len() == 2
        ));
    }

    #[test]
    fn an_undelivered_parent_stops_the_merge_rather_than_guessing() {
        let root = revision_with(&[], &[line(&format!("add {ONE} notes.md"))]);
        let child = revision_with(&[root.id()], &[line(&format!("move {ONE} here.md"))]);

        let refused = merge([Event {
            revision: child.id(),
            document: &child,
        }])
        .expect_err("a parent nobody delivered");
        assert!(matches!(refused, TreeError::Undelivered { .. }));
    }
}
