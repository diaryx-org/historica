//! Proposals: `changes/*` bookmarks the accepted line does not reach, their
//! titles, and the claims over their tips, recorded on disk and read back
//! through the in-memory folder the page uses.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use historica::change_set::{self, Declining, Proposing};
use historica::core::RevisionId;
use historica::record::{Clock as _, Platform, Recording, Restriction, record};
use historica::store::{Bookmark, Name, Store};
use historica::working::Working;
use historica_minisign::trust::{self, Entry};
use historica_minisign::{Role, key, sign};
use historica_view::memory::Memory;
use historica_view::view::{ROOT, View};

const AUTHOR: &str = "Ada Lovelace <ada@example.com>";

fn scratch(test: &str) -> PathBuf {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("proposals-{test}"));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(&root).expect("a folder");
    root
}

/// The folder recorded with `parents`, carrying `headers`.
fn record_on(
    base: &Path,
    store: &mut Store,
    parents: &[RevisionId],
    message: &str,
    headers: &[(&str, &str)],
) -> RevisionId {
    let working = Working::read(base, store.skipped()).expect("the folder");
    let recording = Recording {
        parents: parents.to_vec(),
        author: AUTHOR.to_owned(),
        when: Platform.now().expect("a clock"),
        message: message.to_owned(),
        moves: Vec::new(),
        at: Vec::new(),
        accepted: BTreeSet::new(),
        taking: std::collections::BTreeMap::new(),
        only: Restriction::Everything,
        kinds: Default::default(),
        extensions: headers
            .iter()
            .map(|(key, value)| ((*key).to_owned(), (*value).to_owned()))
            .collect::<BTreeMap<_, _>>(),
    };
    record(store, &working, &recording, &mut Platform)
        .expect("recording")
        .revision
}

fn write(base: &Path, path: &str, text: &str) {
    let path = base.join(path);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

fn bookmark(store: &mut Store, name: &str, at: RevisionId, private: bool) {
    store
        .set_bookmark(
            name,
            Bookmark {
                target: Name::Revision(at),
                private,
            },
        )
        .expect("a bookmark");
}

fn into_memory(directory: &Path) -> Memory {
    fn walk(memory: &mut Memory, root: &Path, at: &Path) {
        for entry in fs::read_dir(at).expect("a directory") {
            let path = entry.expect("an entry").path();
            if path.is_dir() {
                walk(memory, root, &path);
            } else {
                let relative = path.strip_prefix(root).expect("beneath the root");
                memory.insert(Path::new(ROOT).join(relative), fs::read(&path).unwrap());
            }
        }
    }
    let mut memory = Memory::new();
    walk(&mut memory, directory, directory);
    memory
}

/// A claim by `secret` over `revision`, written beside the history. A macro
/// because the secret key's type is minisign's, which nothing here names.
macro_rules! vouch {
    ($store:expr, $revision:expr, $role:expr, $secret:expr, $stem:expr) => {{
        let claim = sign::claim_for(
            $revision,
            $role.parse::<Role>().unwrap(),
            $secret,
            &Platform,
        )
        .expect("a claim");
        sign::write($store.filesystem(), $store.root(), &claim, $stem, $secret).expect("written");
    }};
}

#[test]
fn a_proposal_is_a_shared_change_bookmark_the_accepted_line_does_not_reach() {
    let base = scratch("open").join("repo");
    let mut store = Store::init(base.join("history")).expect("a store");

    write(&base, "README.md", "# Example\n");
    let begin = record_on(&base, &mut store, &[], "Begin", &[]);

    // An open proposal of two revisions, titled by its first one's header.
    write(&base, "docs/tracker.md", "# The tracker\n");
    let explain = record_on(
        &base,
        &mut store,
        &[begin],
        "Explain the tracker\n\nA page for it.",
        &[("diaryx.change-set", "Explain how tasks are kept")],
    );
    write(&base, "docs/tracker.md", "# The tracker\n\nIt is prov's.\n");
    let tip = record_on(&base, &mut store, &[explain], "Say whose it is", &[]);
    bookmark(&mut store, "changes/explain", tip, false);

    // A proposal whose header only repeats its id is titled by its message.
    write(&base, "README.md", "# Example\n\nRead me.\n");
    let quiet = record_on(
        &base,
        &mut store,
        &[begin],
        "Say what to read",
        &[("diaryx.change-set", "quiet")],
    );
    bookmark(&mut store, "changes/quiet", quiet, false);

    // A proposal the accepted line has merged is not open any more.
    write(&base, "NOTES.md", "# Notes\n");
    let taken = record_on(&base, &mut store, &[begin], "Add notes", &[]);
    bookmark(&mut store, "changes/taken", taken, false);
    let merged = record_on(&base, &mut store, &[begin, taken], "Take the notes", &[]);
    bookmark(&mut store, "main", merged, false);

    // A private bookmark is nobody's proposal.
    write(&base, "SECRET.md", "# Mine\n");
    let mine = record_on(&base, &mut store, &[merged], "Mine", &[]);
    bookmark(&mut store, "changes/mine", mine, true);

    // Three claims over the tip: one by a key this copy trusts, one by a key
    // it does not, and one whose signature has been tampered with.
    let trusted = key::mint().expect("a key");
    let stranger = key::mint().expect("a key");
    let forger = key::mint().expect("a key");
    vouch!(store, tip, "reviewer", &trusted, "trusted");
    vouch!(store, tip, "author", &stranger, "stranger");
    vouch!(store, tip, "reviewer", &forger, "forged");
    let signature = base.join("history/claims/forged.claim.txt.minisig");
    let text = fs::read_to_string(&signature).unwrap();
    let mut lines: Vec<String> = text.lines().map(str::to_owned).collect();
    let line = &mut lines[1];
    let flipped = if line.ends_with('A') { 'B' } else { 'A' };
    line.pop();
    line.push(flipped);
    fs::write(&signature, lines.join("\n") + "\n").unwrap();
    let trusted_key = key::public_of(&trusted).unwrap();
    trust::add(
        store.filesystem(),
        store.root(),
        "grace",
        &Entry::new(trusted_key.clone(), "Grace Hopper <grace@example.com>"),
    )
    .expect("trusted");

    let view = View::open(into_memory(&base.join("history"))).expect("the store opens");
    let proposals = view.proposals().expect("the proposals");
    let mut names: Vec<&str> = proposals.iter().map(|p| p.name.as_str()).collect();
    names.sort();
    assert_eq!(names, ["changes/explain", "changes/quiet"]);
    let named = |name: &str| proposals.iter().find(|p| p.name == name).unwrap();

    let quiet_one = named("changes/quiet");
    assert_eq!(quiet_one.title, "Say what to read");
    assert_eq!(quiet_one.revisions, [quiet.to_string()]);
    assert!(quiet_one.approvals.is_empty());

    let open = named("changes/explain");
    assert_eq!(open.title, "Explain how tasks are kept");
    assert_eq!(open.tip, tip.to_string());
    assert_eq!(open.revisions, [tip.to_string(), explain.to_string()]);
    let mut approvals: Vec<(&str, bool, Option<&str>)> = open
        .approvals
        .iter()
        .map(|a| (a.role.as_str(), a.verified, a.who.as_deref()))
        .collect();
    approvals.sort();
    assert_eq!(
        approvals,
        [
            ("author", true, None),
            ("reviewer", false, None),
            ("reviewer", true, Some("Grace Hopper <grace@example.com>")),
        ]
    );
    let by_grace = open
        .approvals
        .iter()
        .find(|a| a.who.is_some())
        .expect("Grace's");
    assert_eq!(by_grace.key, trusted_key.as_str());
    assert_eq!(by_grace.file, None);
}

#[test]
fn without_another_bookmark_the_heads_are_the_accepted_line() {
    let base = scratch("heads").join("repo");
    let mut store = Store::init(base.join("history")).expect("a store");
    write(&base, "README.md", "# Example\n");
    let begin = record_on(&base, &mut store, &[], "Begin", &[]);
    write(&base, "README.md", "# Example\n\nMore.\n");
    let onward = record_on(&base, &mut store, &[begin], "Go on", &[]);
    write(&base, "IDEA.md", "# An idea\n");
    let idea = record_on(&base, &mut store, &[begin], "Have an idea", &[]);
    bookmark(&mut store, "changes/idea", idea, false);

    let view = View::open(into_memory(&base.join("history"))).expect("the store opens");
    let proposals = view.proposals().expect("the proposals");
    assert_eq!(proposals.len(), 1);
    assert_eq!(proposals[0].title, "Have an idea");
    assert_eq!(proposals[0].revisions, [idea.to_string()]);
    let _ = onward;
}

/// What `historica change-set` writes: an opening, its steps, and the names.
fn propose(store: &mut Store, on: RevisionId, message: &str) -> historica::core::ChangeId {
    change_set::propose(
        store,
        &Proposing {
            on: vec![on],
            author: AUTHOR.to_owned(),
            when: Platform.now().expect("a clock"),
            message: message.to_owned(),
            extensions: Default::default(),
        },
        &mut Platform,
    )
    .expect("proposed")
    .id
}

#[test]
fn a_change_set_is_a_proposal_until_it_is_decided() {
    let base = scratch("change-sets").join("repo");
    let mut store = Store::init(base.join("history")).expect("a store");
    write(&base, "README.md", "# Example\n");
    let begin = record_on(&base, &mut store, &[], "Begin", &[]);
    bookmark(&mut store, "main", begin, false);

    let id = propose(
        &mut store,
        begin,
        "Tidy the reading list\n\nIt has grown.\n",
    );
    let opening = store.change_set(&id).unwrap().opening;
    write(&base, "LIST.md", "# One\n");
    let one = record_on(&base, &mut store, &[opening], "One list", &[]);
    write(&base, "LIST.md", "# One\n\n- a\n");
    let two = record_on(&base, &mut store, &[one], "With a book", &[]);

    let open = |step: &str| View::open(into_memory(&base.join("history"))).expect(step);
    let view = open("open");
    let proposals = view.proposals().expect("the proposals");
    assert_eq!(proposals.len(), 1);
    let only = &proposals[0];
    assert_eq!(only.name, format!("change-sets/{id}"));
    assert_eq!(only.title, "Tidy the reading list");
    assert_eq!(only.description, "It has grown.");
    assert_eq!(only.state.as_deref(), Some("open"));
    assert_eq!(only.base, Some(begin.to_string()));
    assert_eq!(only.tip, two.to_string());
    assert_eq!(only.revisions, [two.to_string(), one.to_string()]);
    assert!(!only.stale);
    // Its page is everything it would change, against what it stands on.
    let page = view.proposal_page(&only.name).unwrap().expect("its page");
    assert_eq!(page.changes.against.unwrap().id, begin.to_string());
    assert_eq!(page.changes.files.len(), 1);
    assert_eq!(page.changes.files[0].to.as_deref(), Some("LIST.md"));
    assert!(view.proposal_page("change-sets/none").unwrap().is_none());
    // The tip is a head, and the repository is still read at `main`.
    assert_eq!(view.front().unwrap(), Some(begin.to_string()));

    change_set::submit(&mut store, &id).expect("submitted");
    write(&base, "LIST.md", "# One\n\n- a\n- b\n");
    let three = record_on(&base, &mut store, &[two], "And another", &[]);
    let proposals = open("submitted").proposals().unwrap();
    assert_eq!(proposals[0].state.as_deref(), Some("submitted"));
    assert!(proposals[0].stale, "a step was added after submitting");

    let merge = record_on(&base, &mut store, &[begin, three], "Take it", &[]);
    change_set::accept(&mut store, &id, merge, three).expect("accepted");
    bookmark(&mut store, "main", merge, false);
    let view = open("accepted");
    assert!(view.proposals().unwrap().is_empty());
    assert_eq!(view.front().unwrap(), Some(merge.to_string()));
}

#[test]
fn a_change_set_s_own_names_are_not_the_accepted_line() {
    // With no bookmark but the change sets', the accepted line is the heads,
    // and neither a proposal nor a tombstone is one of them.
    let base = scratch("own-names").join("repo");
    let mut store = Store::init(base.join("history")).expect("a store");
    write(&base, "README.md", "# Example\n");
    let begin = record_on(&base, &mut store, &[], "Begin", &[]);

    let declined = propose(&mut store, begin, "Not this");
    change_set::decline(
        &mut store,
        &declined,
        &Declining {
            author: AUTHOR.to_owned(),
            when: Platform.now().expect("a clock"),
            message: "No thank you".to_owned(),
        },
        &mut Platform,
    )
    .expect("declined");
    let kept = propose(&mut store, begin, "Perhaps this");
    let opening = store.change_set(&kept).unwrap().opening;
    write(&base, "IDEA.md", "# An idea\n");
    let step = record_on(&base, &mut store, &[opening], "An idea", &[]);

    let view = View::open(into_memory(&base.join("history"))).expect("the store opens");
    let proposals = view.proposals().unwrap();
    assert_eq!(proposals.len(), 1, "{proposals:?}");
    assert_eq!(proposals[0].name, format!("change-sets/{kept}"));
    assert_eq!(proposals[0].revisions, [step.to_string()]);
    assert_eq!(view.front().unwrap(), Some(begin.to_string()));
}
