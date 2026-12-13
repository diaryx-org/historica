//! A merge whose parents agree because they did the same thing.
//!
//! Decision 0032 lets such a merge state nothing: its file is the state both
//! parents hold. Two devices that apply one edit each record the same
//! operation document, and to the walk those are two concurrent inserts of the
//! same lines. Every revision after the merge counts its positions in the
//! agreed state, so the walk has to read the merge as that state too, or it
//! reads later edits one copy out of place.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use historica::core::{FileId, RevisionId};
use historica::record::{Clock as _, Platform, Recording, Restriction, record};
use historica::store::Store;
use historica::working::Working;

fn scratch(test: &str) -> PathBuf {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(test);
    let _ = fs::remove_dir_all(&path);
    fs::create_dir_all(&path).expect("a scratch directory");
    path
}

/// One revision recorded from the folder as it stands.
fn recorded(store: &mut Store, folder: &Path, parents: Vec<RevisionId>) -> RevisionId {
    let mut platform = Platform;
    let working = Working::read(folder, store.skipped()).expect("the folder");
    record(
        store,
        &working,
        &Recording {
            parents,
            author: "Adam Harris <adam@example.com>".to_owned(),
            when: platform.now().expect("a clock"),
            message: String::new(),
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

fn notes(store: &Store, at: &RevisionId) -> FileId {
    let tree = store.tree(at).expect("a tree");
    let found = tree.at("notes.md");
    *found.first().expect("notes.md")
}

#[test]
fn the_walk_reads_a_merge_of_the_same_edit_as_the_state_both_sides_hold() {
    let folder = scratch("same-edit-on-two-branches");
    let mut store = Store::init(folder.join("history")).expect("a new store");
    let write = |text: &str| fs::write(folder.join("notes.md"), text).expect("a file");

    write("one\ntwo\nthree\n");
    let root = recorded(&mut store, &folder, Vec::new());
    let file = notes(&store, &root);

    // Two devices, one edit: the same operation document on each side.
    write("one\nsame\nsame again\ntwo\nthree\n");
    let left = recorded(&mut store, &folder, vec![root]);
    let right = recorded(&mut store, &folder, vec![root]);
    assert_ne!(left, right, "two revisions, recorded apart");
    let (left_edit, right_edit) = (
        store.get(&left).expect("readable").expect("left").edited[&file],
        store.get(&right).expect("readable").expect("right").edited[&file],
    );
    assert_eq!(
        left_edit, right_edit,
        "one operation document on both sides"
    );

    // The parents agree, so the merge states nothing about the file.
    let merged = recorded(&mut store, &folder, vec![left, right]);
    assert!(
        !store
            .get(&merged)
            .expect("readable")
            .expect("the merge")
            .edited
            .contains_key(&file),
        "a merge whose parents agree states no resolution"
    );

    // An edit counted in the agreed state: `two` is its fourth line.
    write("one\nsame\nsame again\nthree\n");
    let after = recorded(&mut store, &folder, vec![merged]);
    // And one concurrent with it, from the merge.
    write("one\nsame\nsame again\ntwo\nthree\nfour\n");
    let beside = recorded(&mut store, &folder, vec![merged]);

    let store = Store::open(store.root()).expect("reopened");
    for (name, at) in [("the merge", merged), ("after it", after)] {
        assert_eq!(
            store.merged_content(&at, &file).expect("a walk").state,
            store.content(&at, &file).expect("the rule"),
            "{name}: the walk reads what the rule reads"
        );
    }
    assert_eq!(
        store
            .merged_content_of(&[after, beside], &file)
            .expect("a walk across both")
            .state
            .text(),
        "one\nsame\nsame again\nthree\nfour\n",
    );
}

/// `check` reads such a merge as the reader does: a merge that states no
/// resolution has said its parents agree, so its walk keeps one copy of each
/// line, and a revision after the merge that edits the lines both sides wrote
/// is not read as quoting the wrong copy.
#[test]
fn check_reads_a_merge_of_the_same_edit_as_the_state_both_sides_hold() {
    let folder = scratch("same-edit-checked");
    let mut store = Store::init(folder.join("history")).expect("a new store");
    let write = |text: &str| fs::write(folder.join("notes.md"), text).expect("a file");

    write("a\nb\n");
    let root = recorded(&mut store, &folder, Vec::new());
    write("x\na\nb\n");
    let left = recorded(&mut store, &folder, vec![root]);
    let right = recorded(&mut store, &folder, vec![root]);
    let merged = recorded(&mut store, &folder, vec![left, right]);
    // The child deletes `a`, the second line of the agreed state.
    write("x\nb\n");
    recorded(&mut store, &folder, vec![merged]);

    let report = Store::check(store.root());
    let errors: Vec<String> = report.errors().map(ToString::to_string).collect();
    assert!(
        errors.is_empty(),
        "check calls the store corrupt: {errors:#?}"
    );
}

/// `merge` proposes what `record --merge` will read. Two heads that made the
/// same edit agree, so the file is laid down as that state with nothing
/// contested: a marker drawn there would be recorded as content, since a file
/// the parents agree on is never asked for markers.
#[test]
fn heads_that_made_the_same_edit_propose_nothing_contested() {
    let folder = scratch("same-edit-proposed");
    let mut store = Store::init(folder.join("history")).expect("a new store");
    let write = |text: &str| fs::write(folder.join("notes.md"), text).expect("a file");

    write("a\n");
    let root = recorded(&mut store, &folder, Vec::new());
    let file = notes(&store, &root);
    write("x\na\n");
    let left = recorded(&mut store, &folder, vec![root]);
    let right = recorded(&mut store, &folder, vec![root]);

    let proposed = store
        .proposed_content_of(&[left, right], &file)
        .expect("a proposal");
    assert_eq!(proposed.state.text(), "x\na\n", "the state both heads hold");
    assert!(
        proposed.contested.is_empty(),
        "nothing is left to settle: {:?}",
        proposed.contested
    );
}

/// A contest a recorded merge settled is not proposed again by a later merge
/// that neither side of it touches, while the one the later merge has to
/// settle still is.
#[test]
fn a_contest_an_earlier_merge_settled_is_not_proposed_again() {
    let folder = scratch("settled-not-proposed");
    let mut store = Store::init(folder.join("history")).expect("a new store");
    let write = |name: &str, text: &str| fs::write(folder.join(name), text).expect("a file");

    write("notes.md", "a\n");
    write("other.md", "o\n");
    let root = recorded(&mut store, &folder, Vec::new());
    let file = notes(&store, &root);
    write("notes.md", "x\na\n");
    let left = recorded(&mut store, &folder, vec![root]);
    write("notes.md", "y\na\n");
    let right = recorded(&mut store, &folder, vec![root]);
    write("notes.md", "x\ny\na\n");
    let merged = recorded(&mut store, &folder, vec![left, right]);
    assert!(
        !store
            .merged_content(&merged, &file)
            .expect("a walk")
            .contested
            .is_empty(),
        "the walk still reports where the work met"
    );

    // Two heads that touch only the other file.
    write("other.md", "one\n");
    let one = recorded(&mut store, &folder, vec![merged]);
    write("other.md", "two\n");
    let two = recorded(&mut store, &folder, vec![merged]);
    let other = *store
        .tree(&one)
        .expect("a tree")
        .at("other.md")
        .first()
        .expect("other.md");

    let proposed = store
        .proposed_content_of(&[one, two], &file)
        .expect("a proposal");
    assert!(
        proposed.contested.is_empty(),
        "the earlier merge settled it: {:?}",
        proposed.contested
    );
    assert!(
        !store
            .proposed_content_of(&[one, two], &other)
            .expect("a proposal")
            .contested
            .is_empty(),
        "the file the heads disagree about is still contested"
    );
}

/// The same, where one head has moved the file on since: the heads disagree,
/// so the merge proposes the walk, and still not the contest both heads'
/// pasts already joined.
#[test]
fn a_settled_contest_stays_settled_where_the_heads_disagree() {
    let folder = scratch("settled-heads-disagree");
    let mut store = Store::init(folder.join("history")).expect("a new store");
    let write = |text: &str| fs::write(folder.join("notes.md"), text).expect("a file");

    write("a\n");
    let root = recorded(&mut store, &folder, Vec::new());
    let file = notes(&store, &root);
    write("x\na\n");
    let left = recorded(&mut store, &folder, vec![root]);
    write("y\na\n");
    let right = recorded(&mut store, &folder, vec![root]);
    write("x\ny\na\n");
    let merged = recorded(&mut store, &folder, vec![left, right]);
    write("x\ny\na\nend\n");
    let moved = recorded(&mut store, &folder, vec![merged]);
    // A sibling of `moved` that edits elsewhere in the file.
    write("start\nx\ny\na\n");
    let beside = recorded(&mut store, &folder, vec![merged]);

    let proposed = store
        .proposed_content_of(&[moved, beside], &file)
        .expect("a proposal");
    assert_eq!(proposed.state.text(), "start\nx\ny\na\nend\n");
    assert!(
        proposed.contested.is_empty(),
        "edits in different places, and an old contest settled: {:?}",
        proposed.contested
    );
}

fn errors(store: &Store) -> Vec<String> {
    Store::check(store.root())
        .errors()
        .map(ToString::to_string)
        .collect()
}

/// Two sides that reach the same lines by different documents hold one text
/// under two names: one records the edit in a step, the other in two. They
/// hold the same lines and not the same items, so the merge states a
/// resolution saying which copy of each stands, and a revision after it is
/// read where it was written. Nothing is contested on the way: `merge`
/// proposes the lines both sides hold.
#[test]
fn a_merge_of_one_text_under_two_names_states_which_copy_stands() {
    let folder = scratch("one-text-two-names");
    let mut store = Store::init(folder.join("history")).expect("a new store");
    let write = |text: &str| fs::write(folder.join("notes.md"), text).expect("a file");

    write("a\n");
    let root = recorded(&mut store, &folder, Vec::new());
    let file = notes(&store, &root);
    write("x\ny\na\n");
    let left = recorded(&mut store, &folder, vec![root]);
    write("x\na\nz\n");
    let first = recorded(&mut store, &folder, vec![root]);
    write("x\ny\na\n");
    let right = recorded(&mut store, &folder, vec![first]);
    let edit = |store: &Store, at: &RevisionId| {
        store.get(at).expect("readable").expect("held").edited[&file]
    };
    assert_ne!(
        edit(&store, &left),
        edit(&store, &right),
        "two documents wrote these lines"
    );

    let merged = recorded(&mut store, &folder, vec![left, right]);
    let resolution = store
        .effective_resolution(&edit(&store, &merged))
        .expect("readable")
        .expect("the same lines under two names: the merge states a resolution");
    assert!(
        resolution
            .pieces
            .iter()
            .all(|piece| matches!(piece, historica::format::Piece::Keep { .. })),
        "which only keeps: {resolution}"
    );
    write("x\na\n");
    let after = recorded(&mut store, &folder, vec![merged]);

    let store = Store::open(store.root()).expect("reopened");
    for at in [merged, after] {
        assert_eq!(
            store.merged_content(&at, &file).expect("a walk").state,
            store.content(&at, &file).expect("the rule"),
        );
    }
    assert_eq!(errors(&store), Vec::<String>::new());
    // Nothing is contested between heads that hold the same lines.
    let proposed = store
        .proposed_content_of(&[left, right], &file)
        .expect("a proposal");
    assert_eq!(proposed.state.text(), "x\ny\na\n");
    assert!(proposed.contested.is_empty());
}

/// Two sides can hold the same lines and leave the walk nothing to read them
/// from: of two lines alike, each side deleted the one the other kept, and a
/// deleted item stays deleted. A merge that stated nothing there would be
/// read as `a` by the rule and as an empty file by the walk. So `merge`
/// proposes what both sides hold, and `record` states it as a resolution.
#[test]
fn a_merge_whose_sides_each_deleted_the_others_copy_states_what_both_hold() {
    let folder = scratch("each-deleted-the-others-copy");
    let mut store = Store::init(folder.join("history")).expect("a new store");
    let write = |text: &str| fs::write(folder.join("notes.md"), text).expect("a file");

    write("a\na\n");
    let root = recorded(&mut store, &folder, Vec::new());
    let file = notes(&store, &root);
    // The left side ends holding the second `a`, the right side the first.
    write("b\na\n");
    let left = recorded(&mut store, &folder, vec![root]);
    write("a\n");
    let left = recorded(&mut store, &folder, vec![left]);
    write("a\nb\n");
    let right = recorded(&mut store, &folder, vec![root]);
    write("a\n");
    let right = recorded(&mut store, &folder, vec![right]);
    assert_eq!(
        store.content(&left, &file).expect("left"),
        store.content(&right, &file).expect("right"),
    );

    let proposed = store
        .proposed_content_of(&[left, right], &file)
        .expect("a proposal");
    assert_eq!(proposed.state.text(), "a\n", "what both heads hold");
    assert!(proposed.contested.is_empty());

    let merged = recorded(&mut store, &folder, vec![left, right]);
    assert!(
        store
            .get(&merged)
            .expect("readable")
            .expect("the merge")
            .edited
            .contains_key(&file),
        "the walk cannot read what the sides hold, so the merge states it"
    );
    write("a\nc\n");
    let after = recorded(&mut store, &folder, vec![merged]);

    let store = Store::open(store.root()).expect("reopened");
    for at in [merged, after] {
        assert_eq!(
            store.merged_content(&at, &file).expect("a walk").state,
            store.content(&at, &file).expect("the rule"),
        );
    }
    assert_eq!(
        store.content(&after, &file).expect("content").text(),
        "a\nc\n"
    );
    assert_eq!(errors(&store), Vec::<String>::new());
}

/// A forgotten item has no text to compare, so two parents that differed
/// read alike once each has had its own line forgotten. The resolution the
/// merge had to state is still one it was right to state (0014: a forgotten
/// store passes `check`).
#[test]
fn a_forgetting_on_each_side_leaves_the_resolution_standing() {
    use historica::store::{Extent, Forgetting};

    let folder = scratch("forgotten-on-each-side");
    let mut store = Store::init(folder.join("history")).expect("a new store");
    let write = |text: &str| fs::write(folder.join("notes.md"), text).expect("a file");

    write("a\n");
    let root = recorded(&mut store, &folder, Vec::new());
    let file = notes(&store, &root);
    write("a\nx\n");
    let left = recorded(&mut store, &folder, vec![root]);
    write("a\ny\n");
    let right = recorded(&mut store, &folder, vec![root]);
    write("a\nx\ny\n");
    let merged = recorded(&mut store, &folder, vec![left, right]);
    assert_eq!(errors(&store), Vec::<String>::new());

    for side in [left, right] {
        let mut store = Store::open(store.root()).expect("reopened");
        store
            .forget(&Forgetting {
                revision: side,
                file,
                extent: Extent::Lines { first: 2, last: 2 },
            })
            .expect("a forgetting");
    }
    let store = Store::open(store.root()).expect("reopened");
    assert_eq!(errors(&store), Vec::<String>::new());
    assert_eq!(
        store.merged_content(&merged, &file).expect("a walk").state,
        store.content(&merged, &file).expect("the rule"),
    );
}

/// A merge that keeps what each side wrote at one place keeps it in the
/// order its author's view held it, and that order is a tie broken by the
/// names of the revisions that wrote the lines (0007). Rewording one side
/// carries the merge onto a revision with another name, where the tie may
/// break the other way: the resolution would then keep its lines in an order
/// the walk does not read. So the merge carries only where the walk still
/// reads what it stated, and whichever way the tie falls, what is left is a
/// store `check` accepts.
#[test]
fn a_merge_carries_only_where_the_walk_still_reads_what_it_stated() {
    use historica::record::{Amendment, amend};

    let (mut carried, mut refused) = (0, 0);
    for round in 0..24 {
        let folder = scratch(&format!("carried-merge-{round}"));
        let mut store = Store::init(folder.join("history")).expect("a new store");
        let write = |text: &str| fs::write(folder.join("notes.md"), text).expect("a file");

        write("a\n");
        let root = recorded(&mut store, &folder, Vec::new());
        let file = notes(&store, &root);
        write("a\nleft\n");
        let left = recorded(&mut store, &folder, vec![root]);
        write("a\nright\n");
        let right = recorded(&mut store, &folder, vec![root]);
        let proposed = store
            .proposed_content_of(&[left, right], &file)
            .expect("a proposal");
        write(&proposed.state.text());
        let merged = recorded(&mut store, &folder, vec![left, right]);
        let stated = store.content(&merged, &file).expect("the merge");

        let mut platform = Platform;
        let outcome = amend(
            &mut store,
            &Working::unread(&folder),
            &Amendment {
                revision: left,
                message: Some(format!("reworded {round}")),
                reviser: "Adam Harris <adam@example.com>".to_owned(),
                revised: platform.now().expect("a clock"),
                moves: Vec::new(),
            },
            &mut platform,
        );

        let store = Store::open(store.root()).expect("reopened");
        assert_eq!(errors(&store), Vec::<String>::new(), "round {round}");
        match outcome {
            Err(_) => refused += 1,
            Ok(_) => {
                carried += 1;
                for head in store.history().childless() {
                    assert_eq!(
                        store.merged_content(&head, &file).expect("a walk").state,
                        stated,
                        "round {round}: the carried merge reads as it did"
                    );
                }
            }
        }
    }
    assert!(
        carried > 0 && refused > 0,
        "the tie fell one way every time: {carried} carried, {refused} refused"
    );
}

/// A merge written before `record` asked for names, or by hand: its sides
/// hold one text under two names and it states nothing, which 0032 always
/// let it. The rule reads it as the state both hold, and the walk keeps one
/// copy of each line, so what stands on it is read where it was written.
#[test]
fn a_merge_stating_nothing_over_one_text_under_two_names_is_still_read() {
    let folder = scratch("one-text-two-names-unstated");
    let mut store = Store::init(folder.join("history")).expect("a new store");
    let write = |text: &str| fs::write(folder.join("notes.md"), text).expect("a file");

    write("a\n");
    let root = recorded(&mut store, &folder, Vec::new());
    let file = notes(&store, &root);
    write("x\ny\na\n");
    let left = recorded(&mut store, &folder, vec![root]);
    write("x\na\nz\n");
    let first = recorded(&mut store, &folder, vec![root]);
    write("x\ny\na\n");
    let right = recorded(&mut store, &folder, vec![first]);

    // The merge as it used to be written: the one `record` writes, without
    // its resolution.
    let stated = recorded(&mut store, &folder, vec![left, right]);
    let mut document = store
        .get(&stated)
        .expect("readable")
        .expect("the merge")
        .clone();
    document.edited.remove(&file);
    document.message = "as it used to be written".to_owned();
    let merged = store.insert(&document).expect("a merge stating nothing");

    write("x\na\n");
    let after = recorded(&mut store, &folder, vec![merged]);

    let store = Store::open(store.root()).expect("reopened");
    for at in [merged, after] {
        assert_eq!(
            store.merged_content(&at, &file).expect("a walk").state,
            store.content(&at, &file).expect("the rule"),
        );
    }
    assert_eq!(
        store.content(&after, &file).expect("content").text(),
        "x\na\n"
    );
    assert_eq!(errors(&store), Vec::<String>::new());
}
