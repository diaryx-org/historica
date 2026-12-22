//! A history recorded on disk by the library, read back through the
//! in-memory folder the page uses.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use historica::core::RevisionId;
use historica::format::digest;
use historica::record::{Clock as _, Platform, Recording, Restriction, record};
use historica::store::{Extent, Forgetting, Store};
use historica::working::Working;
use historica_view::memory::Memory;
use historica_view::pages::{Body, Did, FILE_LINES, Face, FilesPage, LISTED, Place};
use historica_view::view::{Bytes, ROOT, View};

const AUTHOR: &str = "Ada Lovelace <ada@example.com>";

fn repository(test: &str) -> (PathBuf, Store) {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join(test);
    let _ = fs::remove_dir_all(&root);
    let base = root.join("repo");
    fs::create_dir_all(&base).expect("a folder");
    let store = Store::init(base.join("history")).expect("a store");
    (base, store)
}

fn record_folder(
    base: &Path,
    store: &mut Store,
    parents: Vec<RevisionId>,
    message: &str,
) -> RevisionId {
    record_moving(base, store, parents, message, Vec::new())
}

fn record_moving(
    base: &Path,
    store: &mut Store,
    parents: Vec<RevisionId>,
    message: &str,
    moves: Vec<(String, String)>,
) -> RevisionId {
    let working = Working::read(base, store.skipped()).expect("the folder");
    let recording = Recording {
        parents,
        author: AUTHOR.to_owned(),
        when: Platform.now().expect("a clock"),
        message: message.to_owned(),
        moves,
        at: Vec::new(),
        accepted: BTreeSet::new(),
        taking: std::collections::BTreeMap::new(),
        only: Restriction::Everything,
        kinds: Default::default(),
        extensions: Default::default(),
    };
    record(store, &working, &recording, &mut Platform)
        .expect("recording")
        .revision
}

/// Every file under `directory`, placed under [`ROOT`] as the page places them.
fn into_memory(directory: &Path) -> Memory {
    fn walk(memory: &mut Memory, root: &Path, at: &Path) {
        for entry in fs::read_dir(at).expect("a directory") {
            let path = entry.expect("an entry").path();
            if path.is_dir() {
                walk(memory, root, &path);
            } else {
                let relative = path.strip_prefix(root).expect("beneath the root");
                memory.insert(
                    Path::new(ROOT).join(relative),
                    fs::read(&path).expect("a file"),
                );
            }
        }
    }
    let mut memory = Memory::new();
    walk(&mut memory, directory, directory);
    memory
}

/// A root, two branches from it, and the merge of both.
fn diamond(test: &str) -> (PathBuf, [RevisionId; 4]) {
    let (base, mut store) = repository(test);
    fs::write(base.join("poem.txt"), "one\ntwo\nthree\n").unwrap();
    let root = record_folder(&base, &mut store, vec![], "Begin the poem");

    fs::write(base.join("poem.txt"), "one\n2\nthree\n").unwrap();
    let left = record_folder(&base, &mut store, vec![root], "Spell two as a digit");

    fs::write(base.join("poem.txt"), "one\ntwo\nthree\n").unwrap();
    fs::write(base.join("notes.txt"), "a note\n").unwrap();
    let right = record_folder(&base, &mut store, vec![root], "Add notes");

    fs::write(base.join("poem.txt"), "one\n2\nthree\n").unwrap();
    let merge = record_folder(&base, &mut store, vec![left, right], "Merge the notes");
    (base, [root, left, right, merge])
}

#[test]
fn the_graph_puts_every_child_above_its_parents() {
    let (base, [root, left, right, merge]) = diamond("graph");
    let view = View::open(into_memory(&base.join("history"))).expect("the store opens");
    let graph = view.graph();

    let order: Vec<&str> = graph.revisions.iter().map(|r| r.id.as_str()).collect();
    assert_eq!(order.len(), 4);
    assert_eq!(order[0], merge.to_string());
    assert_eq!(order[3], root.to_string());
    assert!(order[1..3].contains(&left.to_string().as_str()));
    assert!(order[1..3].contains(&right.to_string().as_str()));

    let heads: Vec<&str> = graph
        .revisions
        .iter()
        .filter(|r| r.head)
        .map(|r| r.id.as_str())
        .collect();
    assert_eq!(heads, [merge.to_string()]);
    assert_eq!(graph.revisions[0].parents.len(), 2);
    assert_eq!(graph.revisions[0].message.trim(), "Merge the notes");
}

#[test]
fn a_revision_shows_the_lines_it_changed() {
    let (base, [root, left, right, _]) = diamond("detail");
    let view = View::open(into_memory(&base.join("history"))).expect("the store opens");

    let detail = view
        .revision(&left.to_string(), None)
        .expect("the revision");
    assert_eq!(detail.against, Some(root.to_string()));
    assert_eq!(detail.files.len(), 1);
    let poem = &detail.files[0];
    assert_eq!(poem.kind, "edited");
    let signed: Vec<(char, &str)> = poem.hunks.as_ref().unwrap()[0]
        .lines
        .iter()
        .map(|line| (line.sign, line.text.as_str()))
        .collect();
    assert_eq!(
        signed,
        [(' ', "one"), ('-', "two"), ('+', "2"), (' ', "three")]
    );

    let added = view
        .revision(&right.to_string(), None)
        .expect("the revision");
    assert_eq!(added.files.len(), 1);
    assert_eq!(added.files[0].kind, "added");
    assert_eq!(added.files[0].to.as_deref(), Some("notes.txt"));

    let first = view.revision(&root.to_string(), None).expect("the root");
    assert_eq!(first.against, None);
    assert_eq!(first.files[0].kind, "added");
}

/// A file that is edited, moved into a folder, edited again, and a second
/// file beside it.
fn travelling(test: &str) -> (PathBuf, [RevisionId; 4]) {
    let (base, mut store) = repository(test);
    fs::write(base.join("notes.txt"), "first\n").unwrap();
    fs::write(base.join("other.txt"), "other\n").unwrap();
    let added = record_folder(&base, &mut store, vec![], "Add notes");

    fs::write(base.join("notes.txt"), "first\nsecond\n").unwrap();
    let edited = record_folder(&base, &mut store, vec![added], "Add a line");

    fs::create_dir(base.join("docs")).unwrap();
    fs::rename(base.join("notes.txt"), base.join("docs/notes.txt")).unwrap();
    let moved = record_moving(
        &base,
        &mut store,
        vec![edited],
        "File the notes",
        vec![("notes.txt".into(), "docs/notes.txt".into())],
    );

    fs::write(base.join("docs/notes.txt"), "first\nsecond\nthird\n").unwrap();
    let again = record_folder(&base, &mut store, vec![moved], "Add another line");
    (base, [added, edited, moved, again])
}

#[test]
fn a_file_keeps_its_history_through_a_move() {
    let (base, [added, edited, moved, again]) = travelling("history");
    let view = View::open(into_memory(&base.join("history"))).expect("the store opens");

    let files = view.files(&again.to_string()).unwrap();
    let paths: Vec<&str> = files.iter().map(|file| file.path.as_str()).collect();
    assert_eq!(paths, ["docs/notes.txt", "other.txt"]);
    let notes = &files[0].file;

    let history = view.file_history(notes).unwrap();
    let seen: Vec<(String, &str, Option<&str>)> = history
        .iter()
        .map(|v| (v.revision.clone(), &*v.kind, v.path.as_deref()))
        .collect();
    assert_eq!(
        seen,
        [
            (again.to_string(), "edited", Some("docs/notes.txt")),
            (moved.to_string(), "moved", Some("docs/notes.txt")),
            (edited.to_string(), "edited", Some("notes.txt")),
            (added.to_string(), "added", Some("notes.txt")),
        ]
    );

    // Back in time, the same file is at its old path with its old content.
    let then = view.file_at(&added.to_string(), notes).unwrap().unwrap();
    assert_eq!(then.path, "notes.txt");
    assert_eq!(then.text.as_deref(), Some("first\n"));

    let hunks = view
        .file_diff(Some(&moved.to_string()), &again.to_string(), notes)
        .unwrap()
        .unwrap();
    let inserted: Vec<&str> = hunks[0]
        .lines
        .iter()
        .filter(|line| line.sign == '+')
        .map(|line| line.text.as_str())
        .collect();
    assert_eq!(inserted, ["third"]);
}

#[test]
fn a_folder_history_counts_the_files_it_holds_now() {
    let (base, [added, edited, moved, again]) = travelling("folder");
    let view = View::open(into_memory(&base.join("history"))).expect("the store opens");

    let docs = view.folder_history(&again.to_string(), "docs").unwrap();
    let revisions: Vec<String> = docs.iter().map(|v| v.revision.clone()).collect();
    assert_eq!(
        revisions,
        [again, moved, edited, added].map(|id| id.to_string())
    );

    let whole = view.folder_history(&again.to_string(), "").unwrap();
    assert_eq!(whole.last().unwrap().files, 2);
    // `doc` is a prefix of `docs` and not a folder that holds anything.
    assert!(
        view.folder_history(&again.to_string(), "doc")
            .unwrap()
            .is_empty()
    );
}

/// Two branches that both edit one poem, and the merge of them as `merged`.
fn meeting(test: &str, left: &str, right: &str, merged: &str) -> (PathBuf, [RevisionId; 4]) {
    let (base, mut store) = repository(test);
    fs::write(base.join("poem.txt"), "one\ntwo\nthree\nfour\nfive\n").unwrap();
    fs::write(base.join("other.txt"), "other\n").unwrap();
    let root = record_folder(&base, &mut store, vec![], "Begin the poem");

    fs::write(base.join("poem.txt"), left).unwrap();
    let ours = record_folder(&base, &mut store, vec![root], "Left");

    fs::write(base.join("poem.txt"), right).unwrap();
    fs::write(base.join("other.txt"), "other, changed on one side\n").unwrap();
    let theirs = record_folder(&base, &mut store, vec![root], "Right");

    fs::write(base.join("poem.txt"), merged).unwrap();
    let merge = record_folder(&base, &mut store, vec![ours, theirs], "Merge");
    (base, [root, ours, theirs, merge])
}

#[test]
fn a_merge_labels_each_line_with_the_side_that_wrote_it() {
    let (base, [root, ours, theirs, merge]) = meeting(
        "merge-clean",
        "ONE\ntwo\nthree\nfour\nfive\n",
        "one\ntwo\nthree\nfour\nFIVE\n",
        "ONE\ntwo\nthree\nfour\nFIVE\n",
    );
    let view = View::open(into_memory(&base.join("history"))).expect("the store opens");
    let detail = view.merge(&merge.to_string()).unwrap();
    // Parents are held in digest order, whatever order they were given in.
    let side = |id: RevisionId| detail.parents.iter().position(|p| *p == id.to_string());
    assert_eq!(detail.parents.len(), 2);

    // `other.txt` changed on one side only, so the merge took it whole.
    assert_eq!(detail.files.len(), 1);
    let poem = &detail.files[0];
    assert_eq!(poem.path, "poem.txt");
    let sides: Vec<(&str, Option<usize>, String)> = poem
        .lines
        .iter()
        .map(|line| (line.text.as_str(), line.side, line.origin.clone()))
        .collect();
    assert_eq!(
        sides,
        [
            ("ONE", side(ours), ours.to_string()),
            ("two", None, root.to_string()),
            ("three", None, root.to_string()),
            ("four", None, root.to_string()),
            ("FIVE", side(theirs), theirs.to_string()),
        ]
    );
    assert!(poem.contests.is_empty());
    assert!(poem.hand.is_none());

    // Against each parent, the merge is what it brought in from the other.
    let against = |parent: RevisionId| {
        let detail = view
            .revision(&merge.to_string(), Some(&parent.to_string()))
            .unwrap();
        assert_eq!(detail.against, Some(parent.to_string()));
        detail
            .files
            .into_iter()
            .map(|file| file.to)
            .collect::<Vec<_>>()
    };
    assert_eq!(
        against(ours),
        [Some("other.txt".into()), Some("poem.txt".into())]
    );
    assert_eq!(against(theirs), [Some("poem.txt".to_string())]);
}

#[test]
fn a_merge_shows_where_the_sides_met_and_what_was_settled_by_hand() {
    let (base, [_, ours, theirs, merge]) = meeting(
        "merge-contested",
        "one\ntwo\nthree, said the left\nfour\nfive\n",
        "one\ntwo\nthree, said the right\nfour\nfive\n",
        "one\ntwo\nthree, said both\nfour\nfive\n",
    );
    let view = View::open(into_memory(&base.join("history"))).expect("the store opens");
    let poem = &view.merge(&merge.to_string()).unwrap().files[0];

    assert!(!poem.contests.is_empty());
    let met: BTreeSet<Option<usize>> = poem
        .contests
        .iter()
        .flat_map(|contest| &poem.lines[contest.at..contest.at + contest.len])
        .map(|line| line.side)
        .collect();
    assert_eq!(met, BTreeSet::from([Some(0), Some(1)]));
    let written: BTreeSet<(&str, String)> = poem
        .lines
        .iter()
        .map(|line| (line.text.as_str(), line.origin.clone()))
        .collect();
    assert!(written.contains(&("three, said the left", ours.to_string())));
    assert!(written.contains(&("three, said the right", theirs.to_string())));

    let hand: Vec<(char, &str)> = poem
        .hand
        .as_ref()
        .expect("settled by hand")
        .iter()
        .flat_map(|hunk| &hunk.lines)
        .filter(|line| line.sign == '+')
        .map(|line| (line.sign, line.text.as_str()))
        .collect();
    assert_eq!(hand, [('+', "three, said both")]);
}

#[cfg(unix)]
#[test]
fn a_retargeted_link_is_a_change_of_its_revision() {
    let (base, mut store) = repository("retargeted-link");
    fs::write(base.join("a.txt"), "a\n").unwrap();
    fs::write(base.join("b.txt"), "b\n").unwrap();
    std::os::unix::fs::symlink("a.txt", base.join("current")).unwrap();
    let root = record_folder(&base, &mut store, vec![], "Point at a");
    fs::remove_file(base.join("current")).unwrap();
    std::os::unix::fs::symlink("b.txt", base.join("current")).unwrap();
    let next = record_folder(&base, &mut store, vec![root], "Point at b");

    let view = View::open(into_memory(&base.join("history"))).expect("the store opens");
    let detail = view.revision(&next.to_string(), None).unwrap();
    let files: Vec<_> = detail
        .files
        .iter()
        .map(|change| (change.to.as_deref(), &*change.kind, change.hunks.is_none()))
        .collect();
    assert_eq!(files, [(Some("current"), "edited", true)]);

    // The first revision adds the link, with nothing to compare it against.
    let added: Vec<_> = view
        .revision(&root.to_string(), None)
        .unwrap()
        .files
        .into_iter()
        .map(|change| (change.to, change.kind.into_owned(), change.hunks.is_none()))
        .filter(|(to, ..)| to.as_deref() == Some("current"))
        .collect();
    assert_eq!(
        added,
        [(Some("current".to_owned()), "added".to_owned(), true)]
    );
}

fn file_page(
    view: &View,
    at: Option<&str>,
    path: &str,
    face: Option<Face>,
) -> historica_view::pages::FilePage {
    match view
        .files_page(at, &Place::Path(path.into()), face)
        .unwrap()
    {
        Some(FilesPage::File(page)) => page,
        other => panic!("{path} is a file: {other:?}"),
    }
}

#[test]
fn a_file_s_page_says_who_wrote_each_line_through_a_move() {
    let (base, [added, edited, moved, again]) = travelling("file-page");
    let view = View::open(into_memory(&base.join("history"))).expect("the store opens");

    let page = file_page(&view, None, "docs/notes.txt", Some(Face::Blame));
    assert!(page.latest);
    assert_eq!(page.faces, [Face::Content, Face::Changes, Face::Blame]);
    let Body::Blame { lines, by, cut } = page.body else {
        panic!("blame was asked for");
    };
    assert_eq!(
        lines,
        [
            (added.to_string(), "first".to_owned()),
            (edited.to_string(), "second".to_owned()),
            (again.to_string(), "third".to_owned()),
        ]
    );
    assert_eq!(by[&edited.to_string()].title, "Add a line");
    assert_eq!(by[&edited.to_string()].author, "Ada Lovelace");
    assert_eq!(cut, None);

    // The same file by its identifier, at a moment before it moved.
    let place = Place::File(page.file.clone());
    let Some(FilesPage::File(before)) = view
        .files_page(Some(&edited.to_string()), &place, None)
        .unwrap()
    else {
        panic!("a file");
    };
    assert_eq!(before.path, "notes.txt");
    assert!(!before.latest);
    assert_eq!(before.older, Some(added.to_string()));
    assert_eq!(before.newer, Some(moved.to_string()));
    let current: Vec<_> = before
        .timeline
        .versions
        .iter()
        .map(|v| (v.current, v.elsewhere))
        .collect();
    assert_eq!(
        current,
        [(false, true), (false, true), (true, false), (false, false)]
    );

    // A path names what is at it, so the old one is nothing now.
    let gone = view.files_page(None, &Place::Path("notes.txt".into()), None);
    assert!(gone.unwrap().is_none());
}

#[test]
fn a_folder_s_page_lists_only_what_is_directly_in_it() {
    let (base, _) = travelling("folder-page");
    let view = View::open(into_memory(&base.join("history"))).expect("the store opens");
    let folder = |path: &str| match view
        .files_page(None, &Place::Path(path.into()), None)
        .unwrap()
    {
        Some(FilesPage::Folder(page)) => page,
        other => panic!("{path} is a folder: {other:?}"),
    };
    let top = folder("");
    assert_eq!(top.folders, ["docs"]);
    assert_eq!(top.files.len(), 1);
    assert_eq!(top.files[0].path, "other.txt");
    assert_eq!(top.timeline.total, 4);
    let docs = folder("docs/");
    assert_eq!(docs.path, "docs");
    assert_eq!(docs.files[0].path, "docs/notes.txt");
}

#[test]
fn a_document_is_rendered_first_and_a_long_file_is_cut() {
    let (base, mut store) = repository("bodies");
    fs::write(base.join("GUIDE.md"), "---\ntitle: x\n---\n# Guide\n").unwrap();
    let long: String = (0..FILE_LINES + 7).map(|n| format!("{n}\n")).collect();
    fs::write(base.join("long.txt"), long).unwrap();
    fs::write(base.join("dot.png"), [0x89, b'P', 0, 1]).unwrap();
    fs::write(base.join("data.bin"), [0, 1, 2]).unwrap();
    record_folder(&base, &mut store, vec![], "Begin");
    let view = View::open(into_memory(&base.join("history"))).expect("the store opens");

    let guide = file_page(&view, None, "GUIDE.md", None);
    assert_eq!(guide.face, Face::Rendered);
    assert_eq!(guide.body, Body::Document("<h1>Guide</h1>\n".into()));

    let Body::Lines { lines, cut } = file_page(&view, None, "long.txt", None).body else {
        panic!("lines");
    };
    assert_eq!((lines.len(), cut), (FILE_LINES, Some(FILE_LINES + 7)));

    assert_eq!(file_page(&view, None, "dot.png", None).body, Body::Image);
    // A face a file does not have is answered with one it does.
    let data = file_page(&view, None, "data.bin", Some(Face::Blame));
    assert_eq!((data.face, data.body), (Face::Content, Body::Opaque));
}

#[test]
fn a_revision_s_page_compares_with_whatever_is_named() {
    let (base, [added, _, _, again]) = travelling("compare");
    let view = View::open(into_memory(&base.join("history"))).expect("the store opens");
    let page = view
        .revision_page(&again.to_string(), Some(&added.to_string()))
        .unwrap();
    let Did::Changes(changes) = page.did else {
        panic!("a comparison");
    };
    assert_eq!(changes.against.unwrap().id, added.to_string());
    assert_eq!(changes.files.len(), 1);
    assert_eq!(changes.files[0].from.as_deref(), Some("notes.txt"));
    assert_eq!(changes.files[0].to.as_deref(), Some("docs/notes.txt"));
    assert_eq!(page.entry.title, "Add another line");

    let nowhere = "0".repeat(64);
    assert!(view.revision_page(&nowhere, None).is_err());
    assert!(
        view.revision_page(&again.to_string(), Some(&nowhere))
            .is_err()
    );
}

#[test]
fn the_history_comes_in_parts() {
    let (base, _) = travelling("parts");
    let view = View::open(into_memory(&base.join("history"))).expect("the store opens");
    let page = view.history_page(9).unwrap();
    assert_eq!((page.part, page.parts, page.total), (1, 1, 4));
    assert!(page.total < LISTED);
    assert_eq!(page.lanes.columns, [0, 0, 0, 0]);
    assert!(page.revisions[0].head);
}

/// The same files as [`into_memory`], as the hub holds them: text packed, and
/// everything else left where it is.
fn into_little_memory(directory: &Path) -> Memory {
    fn walk(memory: &mut Memory, root: &Path, at: &Path) {
        for entry in fs::read_dir(at).expect("a directory") {
            let path = entry.expect("an entry").path();
            if path.is_dir() {
                walk(memory, root, &path);
                continue;
            }
            let place = Path::new(ROOT).join(path.strip_prefix(root).expect("beneath the root"));
            let bytes = fs::read(&path).expect("a file");
            match std::str::from_utf8(&bytes) {
                Ok(_) => memory.pack(place, &bytes, digest(&bytes)),
                Err(_) => memory.leave(place, digest(&bytes), bytes.len() as u64),
            }
        }
    }
    let mut memory = Memory::new();
    walk(&mut memory, directory, directory);
    memory
}

/// Everything the pages show of every revision and every file there, as JSON.
fn everything(view: &View) -> Vec<String> {
    let mut shown = Vec::new();
    let mut show = |what: Result<serde_json::Value, String>| {
        shown.push(what.map_or_else(|why| format!("refused: {why}"), |json| json.to_string()));
    };
    macro_rules! ask {
        ($answer:expr) => {
            show(
                $answer
                    .map(|answer| serde_json::to_value(answer).expect("JSON"))
                    .map_err(|failure| failure.0),
            )
        };
    }
    ask!(view.history_page(1));
    for revision in view.graph().revisions {
        ask!(view.revision_page(&revision.id, None));
        ask!(view.files_page(Some(&revision.id), &Place::Path(String::new()), None));
        for file in view.files(&revision.id).expect("the files") {
            for face in [Face::Rendered, Face::Content, Face::Changes, Face::Blame] {
                let place = Place::File(file.file.clone());
                ask!(view.files_page(Some(&revision.id), &place, Some(face)));
            }
        }
    }
    shown
}

#[test]
fn a_view_that_holds_little_shows_the_same_pages() {
    let (base, mut store) = repository("little");
    let photo = [0x89, b'P', b'N', b'G', 0xff, 0xfe, 0x00, 0x01];
    let spoiled = [0xff, 0xd8, 0xff, 0x00, 0x02];
    fs::write(base.join("poem.txt"), "one\ntwo\nthree\n").unwrap();
    fs::write(base.join("secret.txt"), "a name\na password\n").unwrap();
    fs::write(base.join("photo.png"), photo).unwrap();
    fs::write(base.join("spoiled.jpg"), spoiled).unwrap();
    let root = record_folder(&base, &mut store, vec![], "Begin");
    fs::write(base.join("poem.txt"), "one\n2\nthree\n").unwrap();
    fs::write(base.join("secret.txt"), "a name\na password\nmore\n").unwrap();
    let left = record_folder(&base, &mut store, vec![root], "Left");
    fs::write(base.join("poem.txt"), "one\ntwo\nthree\nfour\n").unwrap();
    fs::write(base.join("secret.txt"), "a name\na password\n").unwrap();
    let right = record_folder(&base, &mut store, vec![root], "Right");
    fs::write(base.join("poem.txt"), "one\n2\nthree\nfour\n").unwrap();
    fs::write(base.join("secret.txt"), "a name\na password\nmore\n").unwrap();
    record_folder(&base, &mut store, vec![left, right], "Both");

    let history = base.join("history");
    let compare = |when: &str| {
        let whole = View::open(into_memory(&history)).expect("the store opens");
        let expected = everything(&whole);
        for holding in [0, 64, 1 << 20] {
            let little =
                View::open_holding(into_little_memory(&history), holding).expect("the store opens");
            assert_eq!(everything(&little), expected, "{when}, holding {holding}");
            // Asked again, in case what the first asking left matters.
            assert_eq!(everything(&little), expected, "{when}, again");
        }
        whole
    };

    let whole = compare("before");
    let at = root.to_string();
    let named = |path: &str| Place::Path(path.to_owned());
    let little = View::open_holding(into_little_memory(&history), 0).unwrap();
    assert_eq!(
        whole.bytes_at(&at, &named("photo.png")).unwrap(),
        Some(("photo.png".to_owned(), Bytes::Here(photo.to_vec())))
    );
    assert_eq!(
        little.bytes_at(&at, &named("photo.png")).unwrap(),
        Some((
            "photo.png".to_owned(),
            Bytes::Left(digest(&photo).to_string())
        ))
    );
    assert_eq!(
        little.bytes_at(&at, &named("poem.txt")).unwrap(),
        whole.bytes_at(&at, &named("poem.txt")).unwrap()
    );

    // Some of a file of lines destroyed, and all of a file of bytes.
    let files = store.tree(&root).expect("a tree");
    for (path, extent) in [
        ("secret.txt", Extent::Lines { first: 2, last: 2 }),
        ("spoiled.jpg", Extent::Whole),
    ] {
        let file = *files
            .entries()
            .find(|(_, entry)| entry.path == path)
            .expect("the file")
            .0;
        store
            .forget(&Forgetting {
                revision: root,
                file,
                extent,
            })
            .expect("forgotten");
    }
    compare("after forgetting");
    let little = View::open_holding(into_little_memory(&history), 0).unwrap();
    assert_eq!(little.bytes_at(&at, &named("spoiled.jpg")).unwrap(), None);
}
