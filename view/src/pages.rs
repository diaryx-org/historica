//! The pages of a repository, each as the data it is drawn from.
//!
//! The static page asks [`View`] one question at a time and assembles what it
//! draws. A host that renders pages itself — the hub — wants one answer per
//! page, small enough to send beside the markup, so these gather the
//! questions a page asks and bound what comes back: a listing in parts, a
//! long file or a long comparison cut short and said to be.
//!
//! What a document renders to is unsanitised here, as it is in
//! [`crate::document`]: the host sanitises it before it is shown.

use std::collections::{BTreeMap, BTreeSet};

use historica::core::{FileId, RevisionId};
use historica::tree::Kind;
use serde::{Deserialize, Serialize};

use crate::document::Document;
use crate::lanes::Lanes;
use crate::proposals::Proposal;
use crate::view::{
    Failure, FileAt, FileChange, Graph, Hunk, MergeDetail, RevisionSummary, TreeFile, View, Word,
};
use crate::workspace::is_markdown;

/// How many revisions one part of the history lists.
pub const LISTED: usize = 100;
/// How many of a file's or a folder's versions its page lists.
pub const VERSIONS: usize = 50;
/// The most lines of one file a page shows.
pub const FILE_LINES: usize = 5_000;
/// The most bytes of one file's text a page shows: a minified file is one
/// line of a megabyte.
pub const FILE_BYTES: usize = 512 * 1024;
/// The most lines of comparison one page shows, over all its files.
pub const DIFF_LINES: usize = 4_000;

/// A revision, as a list or a link shows it.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Entry {
    pub id: String,
    /// The first line of its message.
    pub title: String,
    /// Its author's name, without the address.
    pub author: String,
    pub when: String,
    /// The bookmarks on it.
    pub names: Vec<String>,
    pub head: bool,
    pub superseded: bool,
    pub divergent: bool,
}

/// One part of the revision graph.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct HistoryPage {
    /// Newest first.
    pub revisions: Vec<Entry>,
    pub lanes: Lanes,
    /// Which part this is, from 1, and of how many.
    pub part: usize,
    pub parts: usize,
    /// How many revisions there are in all.
    pub total: usize,
}

/// One revision, and what it did.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct RevisionPage {
    pub entry: Entry,
    pub change: String,
    /// The author in full.
    pub author: String,
    /// The message after its first line.
    pub body: String,
    pub parents: Vec<Entry>,
    pub supersedes: Vec<String>,
    /// The open proposals it is part of: each one's bookmark and title.
    pub proposals: Vec<(String, String)>,
    pub did: Did,
}

/// What a revision did, by one of the two ways to ask.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Did {
    /// Against one other revision.
    Changes(Changes),
    /// How a merge's sides met.
    Merge(Merge),
}

/// A comparison of two revisions.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Changes {
    /// `None` for a root, which is compared with nothing.
    pub against: Option<Entry>,
    pub files: Vec<FileChange>,
    /// The files whose lines were left out for length, by identifier.
    pub cut: BTreeSet<String>,
}

/// A merge's files, with what each line's writer is called.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Merge {
    pub detail: MergeDetail,
    /// The title of each revision a line came from.
    pub titles: BTreeMap<String, String>,
    pub cut: BTreeSet<String>,
}

/// One proposal: what it says, its revisions, and all it would change.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ProposalPage {
    pub proposal: Proposal,
    pub revisions: Vec<Entry>,
    /// The tip against what it is proposed on.
    pub changes: Changes,
}

/// A revision that wrote what a page shows.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Written {
    pub entry: Entry,
    /// What it did to a file, or `None` for a folder.
    pub kind: Option<Word>,
    /// Where it left a file it moved.
    pub moved_to: Option<String>,
    /// How many files of a folder it wrote.
    pub files: usize,
    /// The moment that shows it: itself, but for a drop, which leaves
    /// nothing to look at, the moment before.
    pub at: String,
    /// Whether it is the version in force at the page's moment.
    pub current: bool,
    /// Whether the page's moment does not descend from it: it is later, or
    /// on another branch.
    pub elsewhere: bool,
}

/// Every revision that wrote a file or a folder, newest first.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Timeline {
    /// At most [`VERSIONS`] of them.
    pub versions: Vec<Written>,
    pub total: usize,
}

/// One folder at one moment.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FolderPage {
    pub at: Entry,
    /// Whether that moment is the one a reader gets without asking.
    pub latest: bool,
    /// The folder's path; `""` is the whole of it.
    pub path: String,
    /// The folders directly in it, by name.
    pub folders: Vec<String>,
    /// The files directly in it.
    pub files: Vec<TreeFile>,
    pub timeline: Timeline,
}

/// One file at one moment.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FilePage {
    pub at: Entry,
    pub latest: bool,
    /// Its identifier, which it keeps through every move.
    pub file: String,
    /// Where it is, or for a moment it is not in the folder, where it was.
    pub path: String,
    /// What it is at this moment, its text aside, which [`Body`] has.
    pub shown: Option<FileAt>,
    pub timeline: Timeline,
    /// The versions either side of the one in force.
    pub older: Option<String>,
    pub newer: Option<String>,
    /// Which of its faces this is, and which it has.
    pub face: Face,
    pub faces: Vec<Face>,
    pub body: Body,
}

/// A way to look at a file.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Face {
    /// A document, rendered.
    Rendered,
    /// What the file holds.
    Content,
    /// What its version did to it.
    Changes,
    /// Who wrote each line.
    Blame,
}

/// What a file's page shows of it.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Body {
    /// The file is not in the folder at this moment.
    Absent,
    /// A document's body as HTML, unsanitised until its host says otherwise.
    Document(String),
    Lines {
        lines: Vec<String>,
        /// How many lines the file has, where not all are here.
        cut: Option<usize>,
    },
    /// Lines, each with the revision that wrote it.
    Blame {
        lines: Vec<(String, String)>,
        cut: Option<usize>,
        /// Those revisions, by digest.
        by: BTreeMap<String, Entry>,
    },
    /// What the version in force did, against the one before it.
    Changes {
        by: String,
        against: Option<String>,
        /// `None` where either side is not lines.
        hunks: Option<Vec<Hunk>>,
        /// Whether the lines were left out for length.
        cut: bool,
    },
    /// Bytes that are a picture.
    Image,
    /// Bytes, or a link: there are no lines to show.
    Opaque,
}

/// What a page of the folder is asked for by.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Place {
    /// A path, of a file or a folder.
    Path(String),
    /// A file by its identifier, wherever it is.
    File(String),
}

/// A page of the folder: whichever the place named.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
#[allow(clippy::large_enum_variant, reason = "one page is held at a time")]
pub enum FilesPage {
    Folder(FolderPage),
    File(FilePage),
}

/// The graph, indexed the ways a page asks it.
struct Index {
    graph: Graph,
    at: BTreeMap<String, usize>,
    names: BTreeMap<String, Vec<String>>,
}

impl Index {
    fn of(view: &View) -> Self {
        let graph = view.graph();
        let at = graph
            .revisions
            .iter()
            .enumerate()
            .map(|(at, revision)| (revision.id.clone(), at))
            .collect();
        let mut names: BTreeMap<String, Vec<String>> = BTreeMap::new();
        // A private bookmark's name is its owner's; a published copy has
        // none, and a host shows what it holds to other people.
        for name in graph.names.iter().filter(|name| !name.private) {
            if let Some(revision) = &name.revision {
                names
                    .entry(revision.clone())
                    .or_default()
                    .push(name.name.clone());
            }
        }
        Self { graph, at, names }
    }

    fn summary(&self, id: &str) -> Result<&RevisionSummary, Failure> {
        self.at
            .get(id)
            .map(|at| &self.graph.revisions[*at])
            .ok_or_else(|| Failure(format!("there is no revision {id} here")))
    }

    fn entry(&self, id: &str) -> Result<Entry, Failure> {
        Ok(self.entry_of(self.summary(id)?))
    }

    fn entry_of(&self, revision: &RevisionSummary) -> Entry {
        Entry {
            id: revision.id.clone(),
            title: title(&revision.message),
            author: person(&revision.author),
            when: revision.when.clone(),
            names: self.names.get(&revision.id).cloned().unwrap_or_default(),
            head: revision.head,
            superseded: revision.superseded,
            divergent: revision.divergent,
        }
    }

    /// `id` and every revision it descends from.
    fn behind(&self, id: &str) -> BTreeSet<&str> {
        let mut seen = BTreeSet::new();
        let mut stack = vec![id];
        while let Some(next) = stack.pop() {
            let Some(at) = self.at.get(next) else {
                continue;
            };
            let revision = &self.graph.revisions[*at];
            if seen.insert(revision.id.as_str()) {
                stack.extend(revision.parents.iter().map(String::as_str));
            }
        }
        seen
    }
}

/// The first line of a message.
fn title(message: &str) -> String {
    match message.trim().lines().next() {
        Some(line) => line.to_owned(),
        None => "(no message)".to_owned(),
    }
}

/// An author without their address.
fn person(author: &str) -> String {
    author.split(" <").next().unwrap_or(author).to_owned()
}

impl View {
    /// The revision a repository is read at when nobody names one.
    pub fn front_entry(&self) -> Result<Entry, Failure> {
        let index = Index::of(self);
        let front = self.front_or_none(&index)?;
        index.entry(&front)
    }

    fn front_or_none(&self, index: &Index) -> Result<String, Failure> {
        self.front_of(&index.graph)?
            .ok_or_else(|| Failure("this copy has no revisions".to_owned()))
    }

    /// How many revisions this copy holds.
    pub fn revisions(&self) -> usize {
        self.store().len()
    }

    /// Part `part` of the history, from 1. One past the end is the last.
    pub fn history_page(&self, part: usize) -> Result<HistoryPage, Failure> {
        let index = Index::of(self);
        let revisions = &index.graph.revisions;
        let rows: Vec<(&str, &[String])> = revisions
            .iter()
            .map(|revision| (revision.id.as_str(), revision.parents.as_slice()))
            .collect();
        let total = revisions.len();
        let parts = total.div_ceil(LISTED).max(1);
        let part = part.clamp(1, parts);
        let from = (part - 1) * LISTED;
        let to = (from + LISTED).min(total);
        Ok(HistoryPage {
            revisions: revisions[from..to]
                .iter()
                .map(|revision| index.entry_of(revision))
                .collect(),
            lanes: Lanes::of(&rows).part(from..to),
            part,
            parts,
            total,
        })
    }

    /// The revision `id`, against `against` where one is named. A merge
    /// nobody compares shows how its sides met, and anything else is
    /// compared with its first parent.
    pub fn revision_page(&self, id: &str, against: Option<&str>) -> Result<RevisionPage, Failure> {
        let index = Index::of(self);
        let summary = index.summary(id)?;
        let did = match against {
            None if summary.parents.len() > 1 => Did::Merge(self.merge_of(&index, id)?),
            _ => Did::Changes(self.changes(&index, id, against)?),
        };
        let proposals = self
            .proposals_in(&index.graph)?
            .into_iter()
            .filter(|proposal| proposal.revisions.iter().any(|own| own == id))
            .map(|proposal| (proposal.name, proposal.title))
            .collect();
        let message = summary.message.trim();
        Ok(RevisionPage {
            entry: index.entry_of(summary),
            change: summary.change.clone(),
            author: summary.author.clone(),
            body: message
                .split_once('\n')
                .map(|(_, body)| body.trim().to_owned())
                .unwrap_or_default(),
            parents: summary
                .parents
                .iter()
                .filter_map(|parent| index.entry(parent).ok())
                .collect(),
            supersedes: summary.supersedes.clone(),
            proposals,
            did,
        })
    }

    fn changes(&self, index: &Index, id: &str, against: Option<&str>) -> Result<Changes, Failure> {
        if let Some(against) = against {
            index.summary(against)?;
        }
        let detail = self.revision(id, against)?;
        let mut files = detail.files;
        let mut left = DIFF_LINES;
        let mut cut = BTreeSet::new();
        for file in &mut files {
            if !fits(&mut left, lines_of(file.hunks.as_deref())) {
                file.hunks = Some(Vec::new());
                cut.insert(file.file.clone());
            }
        }
        Ok(Changes {
            against: match &detail.against {
                Some(against) => Some(index.entry(against)?),
                None => None,
            },
            files,
            cut,
        })
    }

    fn merge_of(&self, index: &Index, id: &str) -> Result<Merge, Failure> {
        let mut detail = self.merge(id)?;
        let mut left = DIFF_LINES;
        let mut cut = BTreeSet::new();
        let mut titles = BTreeMap::new();
        for file in &mut detail.files {
            if !fits(&mut left, file.lines.len() + lines_of(file.hand.as_deref())) {
                file.lines.clear();
                file.contests.clear();
                file.hand = None;
                cut.insert(file.file.clone());
            }
            for line in &file.lines {
                if !titles.contains_key(&line.origin)
                    && let Ok(origin) = index.summary(&line.origin)
                {
                    titles.insert(line.origin.clone(), title(&origin.message));
                }
            }
        }
        Ok(Merge {
            detail,
            titles,
            cut,
        })
    }

    /// The open proposal under the bookmark `name`, or `None`: it was never
    /// one, or it has been decided.
    pub fn proposal_page(&self, name: &str) -> Result<Option<ProposalPage>, Failure> {
        let index = Index::of(self);
        let Some(proposal) = self
            .proposals_in(&index.graph)?
            .into_iter()
            .find(|proposal| proposal.name == name)
        else {
            return Ok(None);
        };
        Ok(Some(ProposalPage {
            revisions: proposal
                .revisions
                .iter()
                .map(|id| index.entry(id))
                .collect::<Result<_, _>>()?,
            changes: self.changes(&index, &proposal.tip, proposal.base.as_deref())?,
            proposal,
        }))
    }

    /// The folder or the file at `place`, as `at` has it, or as the front of
    /// the repository does. `None` where that moment has nothing there.
    pub fn files_page(
        &self,
        at: Option<&str>,
        place: &Place,
        face: Option<Face>,
    ) -> Result<Option<FilesPage>, Failure> {
        let index = Index::of(self);
        let front = self.front_or_none(&index)?;
        let at = index.entry(at.unwrap_or(&front))?;
        let latest = at.id == front;
        let files = self.files(&at.id)?;
        let path = match place {
            Place::File(file) => {
                return self.file_page(&index, at, latest, file, face).map(Some);
            }
            Place::Path(path) => path.trim_matches('/'),
        };
        if let Some(found) = files.iter().find(|file| file.path == path) {
            return self
                .file_page(&index, at, latest, &found.file, face)
                .map(Some);
        }
        self.folder_page(&index, at, latest, path, files)
    }

    /// The bytes of the file at `place` as `at` has it, and its path there.
    /// `None` where that moment has no file there, or this copy has the
    /// file's history and not its bytes.
    pub fn bytes_at(&self, at: &str, place: &Place) -> Result<Option<(String, Vec<u8>)>, Failure> {
        let found = self.files(at)?.into_iter().find(|file| match place {
            Place::Path(path) => file.path == *path,
            Place::File(id) => file.file == *id,
        });
        // A link's own content is a target, which is nobody's bytes.
        let Some(found) = found.filter(|file| file.kind != "link") else {
            return Ok(None);
        };
        let bytes = self.file_bytes(at, &found.file)?;
        Ok(bytes.map(|bytes| (found.path, bytes)))
    }

    fn folder_page(
        &self,
        index: &Index,
        at: Entry,
        latest: bool,
        path: &str,
        files: Vec<TreeFile>,
    ) -> Result<Option<FilesPage>, Failure> {
        let prefix = match path {
            "" => String::new(),
            path => format!("{path}/"),
        };
        let mut folders = BTreeSet::new();
        let mut direct = Vec::new();
        for file in files {
            let Some(rest) = file.path.strip_prefix(&prefix) else {
                continue;
            };
            match rest.split_once('/') {
                Some((folder, _)) => {
                    folders.insert(folder.to_owned());
                }
                None => direct.push(file),
            }
        }
        // The top of a folder that holds nothing is still the top.
        if folders.is_empty() && direct.is_empty() && !path.is_empty() {
            return Ok(None);
        }
        let behind = index.behind(&at.id);
        let all = self.folder_history(&at.id, path)?;
        let current = all
            .iter()
            .position(|version| behind.contains(version.revision.as_str()));
        let mut versions = Vec::new();
        for (position, version) in all.iter().enumerate().take(VERSIONS) {
            versions.push(Written {
                entry: index.entry(&version.revision)?,
                kind: None,
                moved_to: None,
                files: version.files,
                at: version.revision.clone(),
                current: current == Some(position),
                elsewhere: !behind.contains(version.revision.as_str()),
            });
        }
        Ok(Some(FilesPage::Folder(FolderPage {
            latest,
            path: path.to_owned(),
            folders: folders.into_iter().collect(),
            files: direct,
            timeline: Timeline {
                versions,
                total: all.len(),
            },
            at,
        })))
    }

    fn file_page(
        &self,
        index: &Index,
        at: Entry,
        latest: bool,
        file: &str,
        face: Option<Face>,
    ) -> Result<FilesPage, Failure> {
        let all = self.file_history(file)?;
        if all.is_empty() {
            return Err(Failure(format!("no revision here names the file {file}")));
        }
        let behind = index.behind(&at.id);
        let current = all
            .iter()
            .position(|version| behind.contains(version.revision.as_str()));
        let mut versions = Vec::new();
        for (position, version) in all.iter().enumerate().take(VERSIONS) {
            let parent = || index.summary(&version.revision).ok()?.parents.first();
            versions.push(Written {
                entry: index.entry(&version.revision)?,
                kind: Some(version.kind.clone()),
                moved_to: (version.kind == "moved")
                    .then(|| version.path.clone())
                    .flatten(),
                files: 1,
                at: match &*version.kind {
                    "dropped" => parent().unwrap_or(&version.revision).clone(),
                    _ => version.revision.clone(),
                },
                current: current == Some(position),
                elsewhere: !behind.contains(version.revision.as_str()),
            });
        }
        let revision_at = |position: Option<usize>| {
            position
                .and_then(|position| all.get(position))
                .map(|version| version.revision.clone())
        };
        let older = revision_at(current.map(|position| position + 1));
        let newer = revision_at(match current {
            Some(position) => position.checked_sub(1),
            None => Some(all.len() - 1),
        });

        let mut shown = self.file_at(&at.id, file)?;
        let text = shown.as_mut().and_then(|shown| shown.text.take());
        let path = shown
            .as_ref()
            .map(|shown| shown.path.clone())
            .or_else(|| all[current.unwrap_or(0)].path.clone())
            .unwrap_or_else(|| file.to_owned());

        let mut faces = Vec::new();
        if text.is_some() && is_markdown(&path) {
            faces.push(Face::Rendered);
        }
        if shown.is_some() {
            faces.push(Face::Content);
        }
        if current.is_some() {
            faces.push(Face::Changes);
        }
        if text.is_some() {
            faces.push(Face::Blame);
        }
        // One it does not have is answered with the first it does.
        let face = face
            .filter(|face| faces.contains(face))
            .or(faces.first().copied())
            .unwrap_or(Face::Content);
        let body = match (face, current) {
            (Face::Changes, Some(position)) => {
                let by = all[position].revision.clone();
                let hunks = self.file_diff(older.as_deref(), &by, file)?;
                let cut = lines_of(hunks.as_deref()) > DIFF_LINES;
                Body::Changes {
                    by,
                    against: older.clone(),
                    hunks: if cut { Some(Vec::new()) } else { hunks },
                    cut,
                }
            }
            (Face::Blame, _) => self.blame(index, &at.id, file)?,
            (Face::Rendered, _) if text.as_ref().is_some_and(|text| text.len() <= FILE_BYTES) => {
                Body::Document(Document::read(text.as_deref().unwrap_or_default()).html())
            }
            _ => match (&shown, text) {
                (_, Some(text)) => {
                    let (lines, cut) = bounded(text.lines(), |line| line.len());
                    Body::Lines {
                        lines: lines.into_iter().map(str::to_owned).collect(),
                        cut,
                    }
                }
                (Some(shown), None) if shown.held && image_type(&shown.path).is_some() => {
                    Body::Image
                }
                (Some(_), None) => Body::Opaque,
                (None, None) => Body::Absent,
            },
        };
        Ok(FilesPage::File(FilePage {
            at,
            latest,
            file: file.to_owned(),
            path,
            shown,
            timeline: Timeline {
                versions,
                total: all.len(),
            },
            older,
            newer,
            face,
            faces,
            body,
        }))
    }

    /// Who wrote each line of `file` as `at` has it: read from the
    /// operations rather than guessed at, as `historica blame` reads it.
    fn blame(&self, index: &Index, at: &str, file: &str) -> Result<Body, Failure> {
        let failed = |error: &dyn std::fmt::Display| Failure(error.to_string());
        let at: RevisionId = at.parse().map_err(|error| failed(&error))?;
        let file: FileId = file.parse().map_err(|error| failed(&error))?;
        let tree = self.store().tree(&at).map_err(|error| failed(&error))?;
        if tree.kind(&file) != Some(Kind::Lines) {
            return Ok(Body::Opaque);
        }
        let merged = self
            .store()
            .merged_content(&at, &file)
            .map_err(|error| failed(&error))?;
        let written = merged.state.items().iter().zip(&merged.origins);
        let (lines, cut) = bounded(written, |(item, _)| item.shown().len());
        let mut by = BTreeMap::new();
        let mut shown = Vec::with_capacity(lines.len());
        for (item, origin) in lines {
            let origin = origin.to_string();
            if !by.contains_key(&origin)
                && let Ok(entry) = index.entry(&origin)
            {
                by.insert(origin.clone(), entry);
            }
            shown.push((origin, item.shown().to_owned()));
        }
        Ok(Body::Blame {
            lines: shown,
            cut,
            by,
        })
    }
}

/// The type a picture is served as, by its path's extension.
pub fn image_type(path: &str) -> Option<&'static str> {
    let (_, extension) = path.rsplit_once('.')?;
    Some(match extension.to_ascii_lowercase().as_str() {
        "png" => "image/png",
        "jpg" | "jpeg" => "image/jpeg",
        "gif" => "image/gif",
        "webp" => "image/webp",
        "avif" => "image/avif",
        "svg" => "image/svg+xml",
        _ => return None,
    })
}

fn lines_of(hunks: Option<&[Hunk]>) -> usize {
    hunks
        .unwrap_or_default()
        .iter()
        .map(|hunk| hunk.lines.len())
        .sum()
}

/// Take `lines` from what is `left` to show, if there is room.
fn fits(left: &mut usize, lines: usize) -> bool {
    match left.checked_sub(lines) {
        Some(rest) => {
            *left = rest;
            true
        }
        None => false,
    }
}

/// The first [`FILE_LINES`] of `lines`, or as many as come to
/// [`FILE_BYTES`], and how many there were where that is not all of them.
fn bounded<T>(
    lines: impl Iterator<Item = T>,
    size: impl Fn(&T) -> usize,
) -> (Vec<T>, Option<usize>) {
    let mut kept = Vec::new();
    let (mut total, mut bytes, mut full) = (0, 0, false);
    for line in lines {
        total += 1;
        bytes += size(&line);
        full |= kept.len() == FILE_LINES || bytes > FILE_BYTES;
        if !full {
            kept.push(line);
        }
    }
    let cut = (kept.len() < total).then_some(total);
    (kept, cut)
}
