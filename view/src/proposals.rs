//! Proposals: work offered to a repository and not yet taken into it.
//!
//! Two kinds are listed as one:
//!
//! - **A change set** (historica's decision 0091): the shared bookmarks under
//!   `change-sets/<id>`, read by the library. Its title and description are
//!   its opening revision's message, its revisions are its steps, and it is
//!   open or submitted. One accepted or declined is no longer a proposal.
//! - **A bookmark under `changes/`**, `changes/<id>`, from before change sets
//!   and from tools that still write one, whose tip the accepted line does
//!   not reach. Its revisions are the ones its tip reaches and the accepted
//!   line does not.
//!
//! The accepted line is what the repository's other shared bookmarks reach —
//! `main`, or whatever it keeps — and where it has none, what its heads
//! reach, leaving out a head only a proposal, or the tombstone that declined
//! one, reaches. A proposal of either kind the accepted line has merged stops
//! being one without anyone deleting its bookmark. A private bookmark is
//! nobody's proposal, and stays out of both.
//!
//! The title of a `changes/` proposal is read from a convention rather than
//! from historica, which interprets no header it does not define (its
//! decision 0065): where the proposal's first revision carries a
//! `diaryx.change-set` header, that header's value is the title, unless it
//! only repeats the bookmark's `<id>`; otherwise the title is the first line
//! of that revision's message.
//!
//! Whoever approves it says so with a historica-minisign claim over the tip.
//! The claims are checked here, signature and all, so the page says which
//! key signed what in which role and whether the signature holds. Whose key
//! that is comes only from the trust the reader's own copy keeps in
//! `history/trust/`, which no copy carries to another; a key that trust does
//! not hold is shown as a key and nothing more.

use std::collections::{BTreeMap, BTreeSet};

use historica::change_set::{ChangeSet, Part};
use historica_minisign::verify::Report;
use serde::{Deserialize, Serialize};

use crate::view::{Failure, Graph, View};

/// The prefix a proposal's bookmark is named under, where it is not a change
/// set's.
pub const PREFIX: &str = "changes/";

/// The revision header a proposal's title is read from.
pub const TITLE_HEADER: &str = "diaryx.change-set";

/// One proposal, as the History view lists it.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Proposal {
    /// The bookmark, `change-sets/<id>` or `changes/<id>`.
    pub name: String,
    pub title: String,
    /// What a change set says after its title; empty for a `changes/`
    /// bookmark, which has nowhere of its own to say it.
    pub description: String,
    /// Where a change set stands: `open`, or `submitted` once its proposer
    /// says it is finished. `None` for a `changes/` bookmark, which does not
    /// say.
    pub state: Option<String>,
    /// Whether steps were added since a change set was submitted, so that
    /// what was submitted is not the tip.
    pub stale: bool,
    /// What it is proposed against: the revision its first one stands on.
    pub base: Option<String>,
    /// The revision the bookmark points at now.
    pub tip: String,
    /// The revisions it proposes, newest first. A change set's opening
    /// records nothing and is not among them.
    pub revisions: Vec<String>,
    /// The claims over the tip.
    pub approvals: Vec<Approval>,
}

/// One claim over a proposal's tip.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Approval {
    /// The minisign public key that made the claim.
    pub key: String,
    /// In what capacity: `reviewer`, `author`, or whatever its signer said.
    pub role: String,
    pub when: String,
    /// The one file the claim covers, by its path at the tip, for a claim
    /// over one file rather than the whole revision.
    pub file: Option<String>,
    /// Whether the signature verifies under the key the claim names.
    pub verified: bool,
    /// Who the reader's own trust takes that key to speak for, if it holds
    /// it.
    pub who: Option<String>,
}

/// What the repository's bookmarks say is proposed, and what is accepted.
struct Lines<'a> {
    /// `changes/` bookmarks and their tips.
    offered: Vec<(&'a str, &'a str)>,
    /// Shared change sets, whatever has been decided of them.
    change_sets: Vec<ChangeSet>,
    /// Every revision of the accepted line.
    accepted: BTreeSet<&'a str>,
}

impl View {
    /// Every open proposal, the one with the newest tip first.
    pub fn proposals(&self) -> Result<Vec<Proposal>, Failure> {
        self.proposals_in(&self.graph())
    }

    pub(crate) fn proposals_in(&self, graph: &Graph) -> Result<Vec<Proposal>, Failure> {
        let parents = parents(graph);
        let lines = self.lines_of(graph, &parents)?;
        let undecided = |set: &&ChangeSet| set.state().is_undecided();
        if lines.offered.is_empty() && !lines.change_sets.iter().any(|set| undecided(&set)) {
            return Ok(Vec::new());
        }

        let report = historica_minisign::verify::verify(self.store())
            .map_err(|error| Failure(format!("the claims in this copy cannot be read: {error}")))?;
        let position: BTreeMap<&str, usize> = graph
            .revisions
            .iter()
            .enumerate()
            .map(|(at, revision)| (revision.id.as_str(), at))
            .collect();

        let mut proposals = Vec::new();
        for set in lines.change_sets.iter().filter(undecided) {
            let tip = set.tip.to_string();
            if lines.accepted.contains(tip.as_str()) {
                continue;
            }
            proposals.push(Proposal {
                name: set.name(),
                title: set.title.clone(),
                description: set.description.clone(),
                state: Some(set.state().as_str().to_owned()),
                stale: set.submitted.is_some_and(|submitted| submitted != set.tip),
                base: set.base.iter().next().map(ToString::to_string),
                approvals: approvals(&report, &tip),
                tip,
                revisions: set.steps.iter().rev().map(ToString::to_string).collect(),
            });
        }
        for (name, tip) in lines.offered {
            if lines.accepted.contains(tip) {
                continue;
            }
            let mut revisions: Vec<&str> = reach(&parents, [tip])
                .difference(&lines.accepted)
                .copied()
                .collect();
            revisions.sort_by_key(|id| position.get(id).copied().unwrap_or(usize::MAX));
            let id = &name[PREFIX.len()..];
            let first = revisions.last().copied().unwrap_or(tip);
            proposals.push(Proposal {
                name: name.to_owned(),
                title: self.title(first, id),
                description: String::new(),
                state: None,
                stale: false,
                base: parents.get(first).and_then(|above| above.first()).cloned(),
                tip: tip.to_owned(),
                revisions: revisions.into_iter().map(str::to_owned).collect(),
                approvals: approvals(&report, tip),
            });
        }
        proposals.sort_by_key(|proposal| position.get(proposal.tip.as_str()).copied());
        Ok(proposals)
    }

    /// The revision the repository is read at when nobody names one: its
    /// newest head, leaving out one only a proposal or a declined change set
    /// put there. A proposal is a head like any other to the store, and the
    /// front page of a repository is not whatever was last proposed to it.
    pub fn front(&self) -> Result<Option<String>, Failure> {
        self.front_of(&self.graph())
    }

    pub(crate) fn front_of(&self, graph: &Graph) -> Result<Option<String>, Failure> {
        let parents = parents(graph);
        let lines = self.lines_of(graph, &parents)?;
        let aside = lines.aside(&parents);
        let revisions = &graph.revisions;
        Ok(revisions
            .iter()
            .find(|each| {
                each.head
                    && (lines.accepted.contains(each.id.as_str())
                        || !aside.contains(each.id.as_str()))
            })
            .or_else(|| {
                revisions
                    .iter()
                    .find(|each| lines.accepted.contains(each.id.as_str()))
            })
            .or(revisions.first())
            .map(|revision| revision.id.clone()))
    }

    /// The bookmarks, sorted into what is proposed and what is accepted.
    fn lines_of<'a>(
        &self,
        graph: &'a Graph,
        parents: &BTreeMap<&'a str, &'a [String]>,
    ) -> Result<Lines<'a>, Failure> {
        let shared = || graph.names.iter().filter(|name| !name.private);
        let offered: Vec<(&str, &str)> = shared()
            .filter(|name| name.name.starts_with(PREFIX))
            .filter_map(|name| Some((name.name.as_str(), name.revision.as_deref()?)))
            .collect();
        let names: BTreeSet<&str> = shared().map(|name| name.name.as_str()).collect();
        let change_sets: Vec<ChangeSet> = self
            .store()
            .change_sets()
            .map_err(|error| Failure(error.to_string()))?
            .into_iter()
            .filter(|set| names.contains(set.name().as_str()))
            .collect();
        let mut lines = Lines {
            offered,
            change_sets,
            accepted: BTreeSet::new(),
        };

        // A change set's names say what was proposed and what was decided of
        // it. None of them is a line the repository keeps, its tombstone
        // least of all.
        let kept: Vec<&str> = shared()
            .filter(|name| !name.name.starts_with(PREFIX) && Part::of(&name.name).is_none())
            .filter_map(|name| name.revision.as_deref())
            .collect();
        lines.accepted = if kept.is_empty() {
            let aside = lines.aside(parents);
            let heads = graph
                .revisions
                .iter()
                .filter(|revision| revision.head && !aside.contains(revision.id.as_str()))
                .map(|revision| revision.id.as_str());
            // What a change set stands on was there before it, and with
            // nothing recorded beside the change set it is no head to find.
            let bases = lines
                .change_sets
                .iter()
                .flat_map(|set| &set.base)
                .filter_map(|base| parents.get_key_value(base.to_string().as_str()))
                .map(|(id, _)| *id)
                .filter(|id| !lines.proposes(id));
            reach(parents, heads.chain(bases).collect::<Vec<_>>())
        } else {
            reach(parents, kept)
        };
        Ok(lines)
    }

    /// A proposal's title, from its first revision.
    fn title(&self, first: &str, id: &str) -> String {
        let document = first
            .parse()
            .ok()
            .and_then(|revision| self.store().get(&revision).ok().flatten());
        let Some(document) = document else {
            return id.to_owned();
        };
        let named = document
            .extensions
            .get(TITLE_HEADER)
            .map(|title| title.trim())
            .filter(|title| !title.is_empty() && *title != id);
        let subject = document
            .message
            .lines()
            .map(str::trim)
            .find(|line| !line.is_empty());
        named.or(subject).unwrap_or(id).to_owned()
    }
}

impl<'a> Lines<'a> {
    /// Whether `id` is a change set's own revision.
    fn proposes(&self, id: &str) -> bool {
        self.change_sets
            .iter()
            .any(|set| set.revisions().any(|own| own.to_string() == id))
    }

    /// Every revision a proposal or a declined change set's tombstone
    /// reaches, which no head is accepted for being.
    fn aside(&self, parents: &BTreeMap<&'a str, &'a [String]>) -> BTreeSet<&'a str> {
        let mut from: Vec<&str> = self.offered.iter().map(|(_, tip)| *tip).collect();
        for set in &self.change_sets {
            let ends = [Some(set.tip), set.declined].into_iter().flatten();
            for end in ends.chain(set.after.iter().copied()) {
                if let Some((id, _)) = parents.get_key_value(end.to_string().as_str()) {
                    from.push(id);
                }
            }
        }
        reach(parents, from)
    }
}

/// The claims over the revision `tip`.
fn approvals(report: &Report, tip: &str) -> Vec<Approval> {
    report
        .held()
        .iter()
        .filter(|held| held.claim.revision.to_string() == tip)
        .map(|held| Approval {
            key: held.claim.key.as_str().to_owned(),
            role: held.claim.role.as_str().to_owned(),
            when: held.claim.when.as_str().to_owned(),
            file: match &held.file {
                historica_minisign::FileCheck::Whole => None,
                historica_minisign::FileCheck::Found { path } => Some(path.clone()),
                _ => held.claim.file().map(|(file, _)| file.to_string()),
            },
            verified: held.verified,
            who: held.who.clone(),
        })
        .collect()
}

/// Each revision's parents.
fn parents(graph: &Graph) -> BTreeMap<&str, &[String]> {
    graph
        .revisions
        .iter()
        .map(|revision| (revision.id.as_str(), revision.parents.as_slice()))
        .collect()
}

/// Every revision `from` reaches through parents, `from` included.
fn reach<'a>(
    parents: &BTreeMap<&'a str, &'a [String]>,
    from: impl IntoIterator<Item = &'a str>,
) -> BTreeSet<&'a str> {
    let mut seen = BTreeSet::new();
    let mut stack: Vec<&str> = from.into_iter().collect();
    while let Some(id) = stack.pop() {
        let Some((&id, above)) = parents.get_key_value(id) else {
            continue;
        };
        if seen.insert(id) {
            stack.extend(above.iter().map(String::as_str));
        }
    }
    seen
}
