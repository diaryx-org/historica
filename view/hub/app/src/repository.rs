//! A repository's pages: its history, its files, what is proposed to it, and
//! its settings.
//!
//! Each is drawn from the data `historica_view::pages` gathers, which the
//! repository's Durable Object answers with.

use dioxus::prelude::*;
use historica_view::lanes::Lanes;
use historica_view::pages::{
    Body, Changes, Did, Entry, Face, FilePage, FilesPage, FolderPage, HistoryPage, Merge, Place,
    ProposalPage, RevisionPage, Timeline, Written,
};
use historica_view::proposals::{Approval, Proposal};
use historica_view::view::{ContestSummary, FileChange, Hunk, MergeFile};
use serde_json::json;
use unit::prelude::*;

use crate::account::{Said, Told};
use crate::address::{Ask, bytes_href};
use crate::{Link, Repo, Shown, client, day, short};

/// How tall a row of the graph is, and how wide a lane, in CSS pixels.
const ROW: usize = 32;
const LANE: usize = 16;

/// The colours lanes and a merge's sides take, in turn.
const PALETTE: [&str; 7] = [
    "#4f7cff", "#e5732e", "#2ea36b", "#b44fd8", "#d64545", "#1f9fb0", "#b58a1b",
];

/// Shared lines kept either side of a merge side's own.
const CONTEXT: usize = 3;

fn colour(lane: usize) -> &'static str {
    PALETTE[lane % PALETTE.len()]
}

fn count(n: usize, one: &str) -> String {
    match n {
        1 => format!("1 {one}"),
        n => format!("{n} {one}s"),
    }
}

/// The revision graph, one part of it.
#[component]
pub(crate) fn History(base: String, page: HistoryPage) -> Element {
    let HistoryPage {
        revisions,
        lanes,
        part,
        parts,
        total,
    } = page;
    let indent = lanes.width.max(1) * LANE + 12;
    rsx! {
        Heading { level: 1, "History" }
        Text { dim: true, {count(total, "revision")} ", newest first." }
        if client::cells() {
            CellGraph { base: base.clone(), lanes, revisions }
        } else {
            div { class: "hub-graph",
                Graph { lanes, revisions: revisions.clone() }
                ol { class: "hub-rows", style: "padding-left: {indent}px",
                    for entry in revisions {
                        RevisionRow { key: "{entry.id}", base: base.clone(), entry }
                    }
                }
            }
        }
        if parts > 1 {
            nav { class: "hub-parts", "aria-label": "Parts of the history",
                if part > 1 {
                    Link { to: Ask::History { part: part - 1 }.href(&base), "Newer" }
                }
                span { "{part} of {parts}" }
                if part < parts {
                    Link { to: Ask::History { part: part + 1 }.href(&base), "Older" }
                }
            }
        }
    }
}

/// The graph and its rows in a terminal, each row's lanes in characters
/// before it.
#[component]
fn CellGraph(base: String, lanes: Lanes, revisions: Vec<Entry>) -> Element {
    let drawn = crate::cells::rows(&lanes, |row| revisions[row].superseded);
    rsx! {
        ol { class: "hub-rows",
            for (entry, (node, corners)) in revisions.into_iter().zip(drawn) {
                RevisionRow {
                    key: "{entry.id}",
                    base: base.clone(),
                    entry,
                    before: rsx! { Runs { runs: node } },
                }
                if let Some(runs) = corners {
                    li { class: "hub-row", Runs { runs } }
                }
            }
        }
    }
}

#[component]
fn Runs(runs: Vec<(String, usize)>) -> Element {
    rsx! {
        span { class: "hub-runs", "aria-hidden": "true",
            for (at, (text, lane)) in runs.into_iter().enumerate() {
                span { key: "{at}", style: "color: {colour(lane)}", "{text}" }
            }
        }
    }
}

/// The lines and nodes beside the rows.
#[component]
fn Graph(lanes: Lanes, revisions: Vec<Entry>) -> Element {
    let x = |lane: usize| lane * LANE + LANE / 2 + 4;
    let y = |row: usize| row * ROW + ROW / 2;
    let width = lanes.width.max(1) * LANE + LANE / 2;
    let height = revisions.len() * ROW;
    let mut lines = Vec::new();
    for (row, edges) in lanes.edges.iter().enumerate() {
        for edge in edges {
            let (x1, y1, x2, y2) = (x(edge.from), y(row), x(edge.to), y(row + 1));
            let bend = ROW * 6 / 10;
            let d = match x1 == x2 {
                true => format!("M{x1},{y1} L{x2},{y2}"),
                false => format!(
                    "M{x1},{y1} C{x1},{} {x2},{} {x2},{y2}",
                    y1 + bend,
                    y2 - bend
                ),
            };
            lines.push((d, colour(edge.lane)));
        }
    }
    rsx! {
        svg {
            class: "hub-lanes",
            width: "{width}",
            height: "{height}",
            "aria-hidden": "true",
            for (at, (d, stroke)) in lines.into_iter().enumerate() {
                path { key: "{at}", d, stroke, fill: "none", stroke_width: "2" }
            }
            for (row, entry) in revisions.iter().enumerate() {
                circle {
                    key: "{entry.id}",
                    cx: "{x(lanes.columns[row])}",
                    cy: "{y(row)}",
                    r: "5",
                    fill: if entry.superseded { "var(--unit-bg)" } else { colour(lanes.columns[row]) },
                    stroke: colour(lanes.columns[row]),
                    stroke_width: "2",
                }
            }
        }
    }
}

/// A revision as a row of a list, leading to its page.
#[component]
fn RevisionRow(base: String, entry: Entry, before: Option<Element>) -> Element {
    rsx! {
        li { class: "hub-row",
            {before}
            Link { to: Ask::revision(&entry.id).href(&base), class: "hub-row-title", "{entry.title}" }
            Marks { entry: entry.clone() }
            span { class: "hub-row-who", "{entry.author}" }
            time { datetime: "{entry.when}", title: "{entry.when}", "{day(&entry.when)}" }
            code { "{short(&entry.id)}" }
        }
    }
}

/// The bookmarks on a revision, and what else is to be known of it.
#[component]
fn Marks(entry: Entry) -> Element {
    rsx! {
        for name in entry.names {
            Badge { key: "{name}", "{name}" }
        }
        if entry.divergent {
            Badge { tone: Tone::Warning, "divergent" }
        }
        if entry.superseded {
            Badge { "superseded" }
        }
    }
}

/// A revision named in passing: its digest, leading to it, and its title.
#[component]
fn Named(base: String, entry: Entry) -> Element {
    rsx! {
        Link { to: Ask::revision(&entry.id).href(&base), code { "{short(&entry.id)}" } }
        " {entry.title}"
    }
}

/// One revision, and what it did.
#[component]
pub(crate) fn Revision(base: String, page: RevisionPage) -> Element {
    let id = page.entry.id.clone();
    let against = match &page.did {
        Did::Changes(changes) => changes.against.as_ref().map(|against| against.id.clone()),
        Did::Merge(_) => None,
    };
    let merge = page.parents.len() > 1;
    rsx! {
        Heading { level: 1, "{page.entry.title}" }
        div { class: "hub-facts",
            Marks { entry: page.entry.clone() }
            span { "{page.author}, {page.entry.when}" }
        }
        if !page.body.is_empty() {
            pre { class: "hub-message", "{page.body}" }
        }
        dl { class: "hub-about",
            dt { "Revision" }
            dd { code { "{id}" } }
            dt { "Change" }
            dd { code { "{page.change}" } }
            if !page.parents.is_empty() {
                dt { if merge { "Parents" } else { "Parent" } }
                dd {
                    for parent in page.parents.clone() {
                        div { key: "{parent.id}", Named { base: base.clone(), entry: parent } }
                    }
                }
            }
            if !page.supersedes.is_empty() {
                dt { "Supersedes" }
                dd {
                    for old in page.supersedes.clone() {
                        span { key: "{old}",
                            Link { to: Ask::revision(&old).href(&base), code { "{short(&old)}" } }
                            " "
                        }
                    }
                }
            }
            for (name, title) in page.proposals.clone() {
                dt { key: "{name}-term", "Proposal" }
                dd {
                    Link { to: Ask::Proposal { name: name.clone() }.href(&base), "{title}" }
                }
            }
            dt { "Files" }
            dd {
                Link { to: Ask::path(Some(&id), "").href(&base), "Browse the folder as it was" }
            }
        }
        if merge {
            nav { class: "hub-tabs", "aria-label": "Compare the merge",
                Tab {
                    to: Ask::revision(&id).href(&base),
                    on: against.is_none(),
                    "How the sides met"
                }
                for (at, parent) in page.parents.iter().enumerate() {
                    Tab {
                        key: "{parent.id}",
                        to: Ask::Revision { id: id.clone(), against: Some(parent.id.clone()) }.href(&base),
                        on: against.as_ref() == Some(&parent.id),
                        "Against parent {at + 1}"
                    }
                }
            }
        }
        match page.did {
            Did::Changes(changes) => rsx! { Compared { base, at: id, changes } },
            Did::Merge(merge) => rsx! { Merged { base, merge, parents: page.parents } },
        }
    }
}

/// One of a few faces of a page, as a link to it.
#[component]
fn Tab(to: String, on: bool, children: Element) -> Element {
    rsx! {
        Link { to, class: if on { "hub-tab on" } else { "hub-tab" }, current: on, {children} }
    }
}

/// Every file that differs between two revisions.
#[component]
fn Compared(base: String, at: String, changes: Changes) -> Element {
    let against = changes.against.as_ref().map(|against| against.id.clone());
    rsx! {
        p { class: "hub-dim",
            match changes.against {
                Some(entry) => rsx! {
                    "{count(changes.files.len(), \"file\")} changed, compared with "
                    Named { base: base.clone(), entry }
                },
                None => rsx! { "The first revision of its line: everything here is new." },
            }
        }
        if changes.files.is_empty() {
            Text { dim: true, "No file changed." }
        }
        for file in changes.files {
            FileCompared {
                key: "{file.file}",
                base: base.clone(),
                // A dropped file is not in the folder this revision leaves,
                // so it is looked at in the one before.
                at: match (&*file.kind, &against) {
                    ("dropped", Some(against)) => against.clone(),
                    _ => at.clone(),
                },
                cut: changes.cut.contains(&file.file),
                file,
            }
        }
    }
}

#[component]
fn FileCompared(base: String, at: String, cut: bool, file: FileChange) -> Element {
    let path = match (&file.from, &file.to) {
        (Some(from), Some(to)) if from != to => format!("{from} → {to}"),
        (_, Some(path)) | (Some(path), None) => path.clone(),
        (None, None) => file.file.clone(),
    };
    let whole = Ask::Files {
        at: Some(at),
        place: Place::File(file.file.clone()),
        face: None,
    };
    rsx! {
        details { class: "hub-file", open: true,
            summary {
                DidWhat { kind: file.kind.to_string() }
                span { class: "hub-file-path", "{path}" }
                if let Some((was, now)) = &file.mode {
                    span { class: "hub-dim", "{was} → {now}" }
                }
            }
            div { class: "hub-file-more",
                Link { to: whole.href(&base), "Open the file" }
            }
            match file.hunks {
                _ if cut => rsx! { TooLong {} },
                Some(hunks) => rsx! { Hunks { hunks } },
                None if file.kind == "moved" || file.kind == "mode" => rsx! {
                    p { class: "hub-dim hub-inset", "Its content is unchanged." }
                },
                None => rsx! { p { class: "hub-dim hub-inset", "Bytes or a link: there are no lines to compare." } },
            }
        }
    }
}

#[component]
fn TooLong() -> Element {
    rsx! { p { class: "hub-dim hub-inset", "Too long to show here. `historica diff` shows it whole." } }
}

/// What was done to a file, in a word.
#[component]
fn DidWhat(kind: String) -> Element {
    let tone = match kind.as_str() {
        "added" => Tone::Success,
        "dropped" => Tone::Danger,
        _ => Tone::Neutral,
    };
    rsx! { Badge { tone, "{kind}" } }
}

/// A unified comparison, with both sides' line numbers.
#[component]
fn Hunks(hunks: Vec<Hunk>) -> Element {
    let mut rows = Vec::new();
    for hunk in hunks {
        let (mut old, mut new) = (hunk.old_start, hunk.new_start);
        rows.push((
            "hub-hunk",
            String::new(),
            String::new(),
            format!("@@ −{old} +{new} @@"),
        ));
        for line in hunk.lines {
            let (class, left, right) = match line.sign {
                '+' => ("hub-insert", String::new(), new.to_string()),
                '-' => ("hub-delete", old.to_string(), String::new()),
                _ => ("", old.to_string(), new.to_string()),
            };
            old += usize::from(line.sign != '+');
            new += usize::from(line.sign != '-');
            rows.push((class, left, right, format!("{} {}", line.sign, line.text)));
        }
    }
    rsx! {
        table { class: "hub-code",
            tbody {
                for (at, (class, left, right, text)) in rows.into_iter().enumerate() {
                    tr { key: "{at}", class,
                        td { class: "hub-number", "{left}" }
                        td { class: "hub-number", "{right}" }
                        td { class: "hub-text", "{text}" }
                    }
                }
            }
        }
    }
}

/// How a merge's sides came together: each line of the automatic merge,
/// marked with the parent whose side wrote it, and the places they met.
#[component]
fn Merged(base: String, merge: Merge, parents: Vec<Entry>) -> Element {
    rsx! {
        ul { class: "hub-sides",
            for (at, parent) in parents.into_iter().enumerate() {
                li { key: "{parent.id}",
                    span { class: "hub-swatch", style: "background: {colour(at)}" }
                    "Parent {at + 1} "
                    Named { base: base.clone(), entry: parent }
                }
            }
        }
        p { class: "hub-dim",
            if merge.detail.files.is_empty() {
                "No file was changed on more than one side: the merge took each side's files whole. Compare it with a parent to see what came in."
            } else {
                "Every file both sides changed, each line marked with the side that wrote it."
            }
        }
        for file in merge.detail.files.clone() {
            MergedFile {
                key: "{file.file}",
                base: base.clone(),
                at: merge.detail.id.clone(),
                cut: merge.cut.contains(&file.file),
                titles: merge.titles.clone(),
                file,
            }
        }
    }
}

/// One row of a merged file.
enum MergeRow {
    /// Shared lines passed over.
    Folded(usize),
    /// Where the sides met, in a sentence.
    Met(&'static str),
    /// A line, by its index.
    Line(usize),
}

fn met(contest: &ContestSummary) -> &'static str {
    match &*contest.kind {
        "insertion" => {
            "Both sides wrote here at once; the order between them was chosen by digest."
        }
        "deletion" => "One side removed lines that another wrote beside.",
        _ => "The sides disagree about the last line's newline.",
    }
}

/// A merged file's rows: each side's own lines and each contested one, with
/// [`CONTEXT`] shared lines around them, and the rest folded away.
fn merge_rows(file: &MergeFile) -> Vec<MergeRow> {
    let lines = file.lines.len();
    let contested = |at: usize| {
        file.contests
            .iter()
            .any(|contest| (contest.at..contest.at + contest.len).contains(&at))
    };
    let mut near: Vec<bool> = (0..lines)
        .map(|at| file.lines[at].side.is_some() || contested(at))
        .collect();
    for contest in file.contests.iter().filter(|contest| contest.len == 0) {
        if let Some(beside) = near.get_mut(contest.at.min(lines.saturating_sub(1))) {
            *beside = true;
        }
    }
    let mut rows = Vec::new();
    let mut folded = 0;
    for at in 0..=lines {
        let around = at.saturating_sub(CONTEXT)..(at + CONTEXT + 1).min(lines);
        let shown = at < lines && near[around].contains(&true);
        if at < lines && !shown {
            folded += 1;
            continue;
        }
        if folded > 0 {
            rows.push(MergeRow::Folded(folded));
            folded = 0;
        }
        let here = file.contests.iter().filter(|contest| contest.at == at);
        rows.extend(here.map(|contest| MergeRow::Met(met(contest))));
        if at < lines {
            rows.push(MergeRow::Line(at));
        }
    }
    rows
}

#[component]
fn MergedFile(
    base: String,
    at: String,
    cut: bool,
    titles: std::collections::BTreeMap<String, String>,
    file: MergeFile,
) -> Element {
    let places = file
        .contests
        .iter()
        .filter(|contest| contest.kind != "terminator")
        .count();
    let whole = Ask::Files {
        at: Some(at),
        place: Place::File(file.file.clone()),
        face: None,
    };
    let rows = merge_rows(&file);
    rsx! {
        details { class: "hub-file", open: true,
            summary {
                if cut {
                } else if places > 0 {
                    Badge { tone: Tone::Danger, "met in {count(places, \"place\")}" }
                } else {
                    Badge { tone: Tone::Success, "merged cleanly" }
                }
                if file.hand.is_some() {
                    Badge { "settled by hand" }
                }
                span { class: "hub-file-path", "{file.path}" }
            }
            div { class: "hub-file-more",
                Link { to: whole.href(&base), "Open the file" }
            }
            if cut {
                TooLong {}
            } else {
                table { class: "hub-code",
                    tbody {
                        for (key, row) in rows.into_iter().enumerate() {
                            match row {
                                MergeRow::Folded(lines) => rsx! {
                                    tr { key: "{key}", class: "hub-hunk",
                                        td { colspan: "3", "⋯ {count(lines, \"shared line\")}" }
                                    }
                                },
                                MergeRow::Met(why) => rsx! {
                                    tr { key: "{key}", class: "hub-met", td { colspan: "3", "{why}" } }
                                },
                                MergeRow::Line(at) => {
                                    let line = &file.lines[at];
                                    let edge = line
                                        .side
                                        .map(|side| format!("box-shadow: inset 4px 0 {}", colour(side)))
                                        .unwrap_or_default();
                                    let title = titles.get(&line.origin).cloned().unwrap_or_default();
                                    rsx! {
                                        tr { key: "{key}",
                                            td { class: "hub-number", style: "{edge}", "{at + 1}" }
                                            td { class: "hub-by", title: "{title}",
                                                Link { to: Ask::revision(&line.origin).href(&base), "{short(&line.origin)}" }
                                            }
                                            td { class: "hub-text", "{line.text}" }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                if let Some(hand) = file.hand.clone() {
                    p { class: "hub-dim hub-inset", "What the merge recorded in place of the automatic merge:" }
                    Hunks { hunks: hand }
                }
            }
        }
    }
}

/// Where a proposal stands, in words.
fn standing(proposal: &Proposal) -> Option<String> {
    let state = proposal.state.as_ref()?;
    Some(match proposal.stale {
        true => "submitted, and added to since".to_owned(),
        false => state.clone(),
    })
}

/// How many claims over a proposal hold. One whose signature does not
/// approves nothing.
fn approved(proposal: &Proposal) -> usize {
    let holding = proposal.approvals.iter();
    holding.filter(|approval| approval.verified).count()
}

/// The open proposals.
#[component]
pub(crate) fn Proposals(base: String, proposals: Vec<Proposal>) -> Element {
    rsx! {
        Heading { level: 1, "Proposals" }
        if proposals.is_empty() {
            Text { dim: true,
                "Nothing is proposed. "
                code { "historica change-set propose" }
                " begins a change set, and the next push shows it here."
            }
        } else {
            Section { class: "hub-listing",
                for proposal in proposals {
                    Link {
                        key: "{proposal.name}",
                        to: Ask::Proposal { name: proposal.name.clone() }.href(&base),
                        class: "hub-proposal",
                        strong { "{proposal.title}" }
                        span { class: "hub-dim",
                            if let Some(standing) = standing(&proposal) {
                                "{standing} · "
                            }
                            "{count(proposal.revisions.len(), \"revision\")} · {count(approved(&proposal), \"signed claim\")}"
                        }
                    }
                }
            }
        }
    }
}

/// One proposal: what it says, who has signed it, and all it would change.
#[component]
pub(crate) fn ProposalShown(base: String, page: ProposalPage) -> Element {
    let ProposalPage {
        proposal,
        revisions,
        changes,
    } = page;
    rsx! {
        Heading { level: 1, "{proposal.title}" }
        div { class: "hub-facts",
            if let Some(standing) = standing(&proposal) {
                Badge { "{standing}" }
            }
            code { "{proposal.name}" }
        }
        if !proposal.description.is_empty() {
            pre { class: "hub-message", "{proposal.description}" }
        }
        Heading { level: 2, "Signed claims" }
        if proposal.approvals.is_empty() {
            Text { dim: true, "Nobody has signed a claim over the tip." }
        } else {
            Section { class: "hub-claims",
                for (at, approval) in proposal.approvals.clone().into_iter().enumerate() {
                    Claim { key: "{at}", approval }
                }
            }
        }
        Heading { level: 2, {count(revisions.len(), "revision")} }
        ol { class: "hub-rows",
            for entry in revisions {
                RevisionRow { key: "{entry.id}", base: base.clone(), entry }
            }
        }
        Heading { level: 2, "Changes" }
        Compared { base, at: proposal.tip, changes }
    }
}

/// One claim over a proposal's tip: which key, in what role, and whether its
/// signature holds. Whose key it is, the hub does not say: that is each
/// reader's own trust, and no copy carries it.
#[component]
fn Claim(approval: Approval) -> Element {
    rsx! {
        div { class: "hub-claim",
            if approval.verified {
                Badge { tone: Tone::Success, "signature verifies" }
            } else {
                Badge { tone: Tone::Danger, "signature does not verify" }
            }
            span {
                "{approval.role}, "
                if let Some(file) = &approval.file {
                    "over {file} alone, "
                }
                "{day(&approval.when)}"
            }
            code { "{approval.key}" }
        }
    }
}

/// A folder or a file.
#[component]
pub(crate) fn Files(base: String, page: FilesPage) -> Element {
    match page {
        FilesPage::Folder(page) => rsx! { FolderShown { base, page } },
        FilesPage::File(page) => rsx! { FileShown { base, page } },
    }
}

/// The path, each folder of it a link, at `at` where that is not the front.
#[component]
fn Crumbs(base: String, slug: String, at: Option<String>, path: String) -> Element {
    let at = at.as_deref();
    let parts: Vec<&str> = path.split('/').filter(|part| !part.is_empty()).collect();
    let last = parts.len();
    rsx! {
        h1 { class: "hub-crumbs",
            Link { to: Ask::path(at, "").href(&base), "{slug}" }
            for (index, part) in parts.iter().enumerate() {
                span { key: "{index}",
                    " / "
                    if index + 1 == last {
                        "{part}"
                    } else {
                        Link { to: Ask::path(at, &parts[..=index].join("/")).href(&base), "{part}" }
                    }
                }
            }
        }
    }
}

/// The moment a page of the folder shows, and the way back to the front.
#[component]
fn AsOf(base: String, at: Entry, latest: bool, front: String) -> Element {
    rsx! {
        div { class: "hub-as-of",
            span {
                if latest { "Latest: " } else { "As of " }
                Named { base, entry: at.clone() }
                ", {day(&at.when)}"
            }
            if !latest {
                Link { to: front, "Go to the latest" }
            }
        }
    }
}

fn slug_of(base: &str) -> String {
    if let Some(name) = client::name() {
        return name;
    }
    base.rsplit('/').next().unwrap_or(base).to_owned()
}

#[component]
fn FolderShown(base: String, page: FolderPage) -> Element {
    // An address with no moment in it follows the repository, so one is
    // named only where the reader chose it.
    let at = (!page.latest).then(|| page.at.id.clone());
    let within = |name: &str| match page.path.as_str() {
        "" => name.to_owned(),
        path => format!("{path}/{name}"),
    };
    let empty = page.folders.is_empty() && page.files.is_empty();
    rsx! {
        Crumbs { base: base.clone(), slug: slug_of(&base), at: at.clone(), path: page.path.clone() }
        AsOf {
            base: base.clone(),
            at: page.at.clone(),
            latest: page.latest,
            front: Ask::path(None, &page.path).href(&base),
        }
        if empty {
            Text { dim: true, "This folder holds nothing at this moment." }
        } else {
            Section { class: "hub-listing",
                for name in page.folders.clone() {
                    Link {
                        key: "{name}/",
                        to: Ask::path(at.as_deref(), &within(&name)).href(&base),
                        class: "hub-listed hub-folder",
                        "{name}/"
                    }
                }
                for file in page.files.clone() {
                    Link {
                        key: "{file.file}",
                        to: Ask::path(at.as_deref(), &file.path).href(&base),
                        class: "hub-listed",
                        span { "{name_of(&file.path)}" }
                        span { class: "hub-dim",
                            if file.kind == "link" {
                                "link"
                            } else if let Some(size) = file.size {
                                {bytes(size)}
                            }
                        }
                    }
                }
            }
        }
        Heading { level: 2, {count(page.timeline.total, "revision")} " wrote what is here" }
        Versions { base, place: Place::Path(page.path), face: None, timeline: page.timeline }
    }
}

fn name_of(path: &str) -> &str {
    path.rsplit('/').next().unwrap_or(path)
}

/// A size, in the largest unit it fills.
fn bytes(size: u64) -> String {
    if size < 1024 {
        return format!("{size} bytes");
    }
    let mut value = size as f64 / 1024.0;
    let mut units = ["KB", "MB", "GB"].into_iter();
    let mut unit = units.next().unwrap_or_default();
    for larger in units {
        if value < 1024.0 {
            break;
        }
        value /= 1024.0;
        unit = larger;
    }
    match value < 10.0 {
        true => format!("{value:.1} {unit}"),
        false => format!("{value:.0} {unit}"),
    }
}

#[component]
fn FileShown(base: String, page: FilePage) -> Element {
    let at = (!page.latest).then(|| page.at.id.clone());
    let place = Place::File(page.file.clone());
    // While the file is where its path says, the path is the address a
    // reader can read; its identifier finds it anywhere else.
    let here = match &page.shown {
        Some(shown) => Place::Path(shown.path.clone()),
        None => place.clone(),
    };
    let asking = |at: Option<String>, place: &Place, face: Option<Face>| {
        Ask::Files {
            at,
            place: place.clone(),
            face,
        }
        .href(&base)
    };
    let kept = (page.faces.first() != Some(&page.face)).then_some(page.face);
    rsx! {
        Crumbs { base: base.clone(), slug: slug_of(&base), at: at.clone(), path: page.path.clone() }
        AsOf {
            base: base.clone(),
            at: page.at.clone(),
            latest: page.latest,
            front: asking(None, &place, None),
        }
        div { class: "hub-file-bar",
            nav { class: "hub-tabs", "aria-label": "Ways to see the file",
                for face in page.faces.clone() {
                    Tab {
                        key: "{face:?}",
                        to: asking(at.clone(), &here, (page.faces.first() != Some(&face)).then_some(face)),
                        on: face == page.face,
                        match face {
                            Face::Rendered => "Rendered",
                            Face::Content => "Content",
                            Face::Changes => "Changes",
                            Face::Blame => "Blame",
                        }
                    }
                }
            }
            Spacer {}
            if let Some(older) = page.older.clone() {
                Link { to: asking(Some(older), &place, kept), "Older" }
            }
            if let Some(newer) = page.newer.clone() {
                Link { to: asking(Some(newer), &place, kept), "Newer" }
            }
            if !client::local() && page.shown.as_ref().is_some_and(|shown| shown.kind != "link" && shown.held) {
                a { href: bytes_href(&base, &page.at.id, &here), "Raw" }
            }
        }
        FileBody { base: base.clone(), page: page.clone(), place: here }
        Heading { level: 2, {count(page.timeline.total, "version")} }
        Versions { base: base.clone(), place, face: kept, timeline: page.timeline }
    }
}

/// How many lines of a cut file are shown, of how many.
#[component]
fn Cut(shown: usize, of: usize) -> Element {
    rsx! { p { class: "hub-dim hub-inset", "The first {shown} of {of} lines. Raw has the rest." } }
}

#[component]
fn FileBody(base: String, page: FilePage, place: Place) -> Element {
    match page.body {
        Body::Absent => rsx! {
            Text { dim: true, "The file is not in the folder at this moment. Its versions are below." }
        },
        Body::Document(html) => rsx! {
            Card { class: "hub-readme",
                article { class: "hub-markdown", dangerous_inner_html: "{html}" }
            }
        },
        Body::Lines { lines, cut } => rsx! {
            div { class: "hub-file",
                if let Some(of) = cut {
                    Cut { shown: lines.len(), of }
                }
                table { class: "hub-code",
                    tbody {
                        for (at, line) in lines.into_iter().enumerate() {
                            tr { key: "{at}", id: "L{at + 1}",
                                td { class: "hub-number", "{at + 1}" }
                                td { class: "hub-text", "{line}" }
                            }
                        }
                    }
                }
            }
        },
        Body::Blame { lines, cut, by } => {
            // A run of one revision's lines names it once.
            let starts: Vec<bool> = (0..lines.len())
                .map(|at| at == 0 || lines[at - 1].0 != lines[at].0)
                .collect();
            rsx! {
                div { class: "hub-file",
                    if let Some(of) = cut {
                        Cut { shown: lines.len(), of }
                    }
                    table { class: "hub-code hub-blame",
                        tbody {
                            for (at, (origin, line)) in lines.into_iter().enumerate() {
                                tr { key: "{at}", id: "L{at + 1}", class: if starts[at] { "hub-run" },
                                    td { class: "hub-by",
                                        if starts[at] {
                                            Link { to: Ask::revision(&origin).href(&base),
                                                match by.get(&origin) {
                                                    Some(entry) => rsx! { "{entry.title}" },
                                                    None => rsx! { "{short(&origin)}" },
                                                }
                                            }
                                        }
                                    }
                                    // The day here and the author on hover: the
                                    // width is the code's.
                                    td {
                                        class: "hub-by",
                                        title: by.get(&origin).map(|entry| entry.author.clone()),
                                        if starts[at] && let Some(entry) = by.get(&origin) {
                                            "{day(&entry.when)}"
                                        }
                                    }
                                    td { class: "hub-number", "{at + 1}" }
                                    td { class: "hub-text", "{line}" }
                                }
                            }
                        }
                    }
                }
            }
        }
        Body::Changes {
            by,
            against,
            hunks,
            cut,
        } => rsx! {
            p { class: "hub-dim",
                "What "
                Link { to: Ask::revision(&by).href(&base), code { "{short(&by)}" } }
                match &against {
                    Some(against) => rsx! {
                        " did, against "
                        Link { to: Ask::revision(against).href(&base), code { "{short(against)}" } }
                        "."
                    },
                    None => rsx! { " did: it is the file's first version." },
                }
            }
            div { class: "hub-file",
                match hunks {
                    _ if cut => rsx! { TooLong {} },
                    Some(hunks) if hunks.is_empty() => rsx! {
                        p { class: "hub-dim hub-inset", "No line changed." }
                    },
                    Some(hunks) => rsx! { Hunks { hunks } },
                    None => rsx! {
                        p { class: "hub-dim hub-inset", "Bytes or a link: there are no lines to compare." }
                    },
                }
            }
        },
        Body::Image => rsx! {
            figure { class: "hub-image",
                img { src: client::picture(&base, &page.at.id, &place), alt: "{page.path}" }
            }
        },
        Body::Opaque => {
            let shown = page.shown;
            let size = shown.as_ref().and_then(|shown| shown.size).map(bytes);
            rsx! {
                p { class: "hub-dim",
                    match shown {
                        Some(shown) if shown.kind == "link" => rsx! {
                            "A link to "
                            code { {shown.target.unwrap_or_else(|| "nothing".to_owned())} }
                        },
                        Some(shown) if !shown.held => rsx! {
                            "This copy has the file's history and not its bytes."
                        },
                        _ => rsx! { {size.unwrap_or_else(|| "Bytes".to_owned())} ", not lines." },
                    }
                }
            }
        }
    }
}

/// The revisions that wrote a file or a folder, each leading to it as that
/// revision left it.
#[component]
fn Versions(base: String, place: Place, face: Option<Face>, timeline: Timeline) -> Element {
    let more = timeline.total - timeline.versions.len();
    let to = |written: &Written| {
        Ask::Files {
            at: Some(written.at.clone()),
            place: place.clone(),
            face,
        }
        .href(&base)
    };
    rsx! {
        ol { class: "hub-rows",
            for written in timeline.versions {
                li {
                    key: "{written.entry.id}",
                    class: match (written.current, written.elsewhere) {
                        (true, _) => "hub-row on",
                        (_, true) => "hub-row hub-elsewhere",
                        _ => "hub-row",
                    },
                    Link { to: to(&written), class: "hub-row-title", current: written.current, "{written.entry.title}" }
                    if let Some(kind) = &written.kind {
                        DidWhat { kind: kind.to_string() }
                    } else {
                        span { class: "hub-dim", {count(written.files, "file")} }
                    }
                    span { class: "hub-row-who", "{written.entry.author}" }
                    time { datetime: "{written.entry.when}", title: "{written.entry.when}",
                        "{day(&written.entry.when)}"
                    }
                    code { "{short(&written.entry.id)}" }
                }
            }
        }
        if more > 0 {
            Text { dim: true, "And {more} older." }
        }
    }
}

/// The Fork button: a copy under the reader's own handle, or the way to sign
/// in first.
#[component]
pub(crate) fn Fork(repo: Repo) -> Element {
    let Shown(shown) = use_context::<Shown>();
    let mut said = use_signal(|| None::<Said>);
    let mut busy = use_signal(|| false);
    if repo.mine {
        return rsx! {};
    }
    if !repo.signed_in {
        return rsx! { Link { to: "/account/", "Sign in to fork it" } };
    }
    let path = format!("/api/repos{}/fork", repo.path());
    rsx! {
        Button {
            disabled: busy(),
            onpress: move |_| {
                let path = path.clone();
                busy.set(true);
                said.set(None);
                spawn(async move {
                    match client::call("POST", &path, json!({})).await {
                        Ok(made) => {
                            let part = |key: &str| made[key].as_str().unwrap_or_default().to_owned();
                            client::go(shown, format!("/{}/{}", part("owner"), part("slug")), true);
                        }
                        Err(problem) => said.set(Some(Said::Problem(problem))),
                    }
                    busy.set(false);
                });
            },
            "Fork"
        }
        Told { said }
    }
}

/// Who may read the repository: its owner's page alone.
#[component]
pub(crate) fn Settings(repo: Repo, members: Vec<String>, may_be_public: bool) -> Element {
    let Shown(shown) = use_context::<Shown>();
    let mut said = use_signal(|| None::<Said>);
    let mut handle = use_signal(String::new);
    let unit = use_unit();
    let api = format!("/api/repos{}", repo.path());

    // Each change is the API a push tool calls, and then the page again from
    // what the hub now holds.
    let change = move |method: &'static str, path: String, body: serde_json::Value| {
        said.set(None);
        spawn(async move {
            match client::call(method, &path, body).await {
                Ok(_) => {
                    client::refresh(shown).await;
                    handle.set(String::new());
                }
                Err(problem) => said.set(Some(Said::Problem(problem))),
            }
        });
    };
    let set_private = {
        let api = api.clone();
        let spelled = format!("{}/{}", repo.owner, repo.slug);
        move |private: bool| {
            let api = api.clone();
            let mut change = change;
            if private {
                change("PUT", api, json!({ "private": true }));
                return;
            }
            // What is made public cannot be taken back from who fetched it.
            unit.open_dialog(
                Dialog::new(format!("Make {spelled} public?"))
                    .message("Anyone can read it, all of its history included, and keep a copy.")
                    .buttons("Make it public", "Cancel")
                    .destructive(),
                move |answer| {
                    if let Answer::Ok(_) = answer {
                        change("PUT", api.clone(), json!({ "private": false }));
                    }
                },
            );
        }
    };
    let add = {
        let api = api.clone();
        move || {
            let mut change = change;
            let member = handle().trim().to_lowercase();
            change("PUT", format!("{api}/members/{member}"), json!({}));
        }
    };
    rsx! {
        Heading { level: 1, "Settings" }
        Told { said }
        Heading { level: 2, "Who may read it" }
        Switch {
            on: repo.private,
            disabled: repo.private && !may_be_public,
            onchange: set_private,
            "Private"
        }
        Text { dim: true,
            if repo.private && !may_be_public {
                "It is a fork of a private repository, and stays private while that one is."
            } else if repo.private {
                "Only you and the members below can read it."
            } else {
                "Anyone can read it. Members matter once it is private."
            }
        }
        Heading { level: 2, "Members" }
        Text { dim: true, "A member can read the repository while it is private. Only you push to it." }
        if !members.is_empty() {
            Section { class: "hub-members",
                for member in members {
                    Row {
                        key: "{member}",
                        title: member.clone(),
                        trailing: rsx! {
                            Button {
                                variant: Variant::Danger,
                                label: "Remove {member}",
                                onpress: {
                                    let path = format!("{api}/members/{member}");
                                    let mut change = change;
                                    move |_| change("DELETE", path.clone(), json!({}))
                                },
                                "Remove"
                            }
                        },
                    }
                }
            }
        }
        Stack { class: "hub-form",
            TextField {
                value: handle(),
                oninput: move |v| handle.set(v),
                label: "Add a member",
                placeholder: "their handle",
                name: "member",
                maxlength: 39,
                action: "Add",
                action_disabled: handle().trim().is_empty(),
                onaction: move |_| add(),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::ROW;

    /// The lanes are drawn [`ROW`] to a row, beside rows the stylesheet sizes.
    #[test]
    fn a_row_is_as_tall_as_its_lanes() {
        let rule = crate::HUB_CSS
            .lines()
            .find(|line| line.starts_with(".hub-row {"))
            .expect("the rule for a row");
        assert!(rule.contains(&format!(" height: {ROW}px;")), "{rule}");
    }
}
