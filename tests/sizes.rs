//! A file of bytes says how big it is: decision 0083 executed.
//!
//! A copy that holds the history of a photograph without the photograph —
//! fetched with `--no-bytes`, or evicted since — knows which payload a file
//! holds, and the payload is not here to be asked about. The `bytes` line's
//! third word is the one fact such a copy most often needs next, and the claim
//! under test is that it is always the size of the bytes the digest beside it
//! names: counted by `record` in the read that took the digest, kept by the
//! tree, restated by a squash, read without one where a line was written
//! before it (decision 0107), and held to by `check` wherever the bytes are here to count.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use historica::core::{FileId, RevisionId};
use historica::format::{ParseErrorKind, RevisionDocument};
use historica::record::squash::{Squashing, squash};
use historica::record::{Clock as _, Platform, Recording, Restriction, record};
use historica::store::{Finding, Store};
use historica::tree::Kind;
use historica::working::Working;

const AUTHOR: &str = "Adam Harris <adam@example.com>";

/// A fresh folder for one test, with a store inside it.
fn repository(test: &str) -> (PathBuf, Store) {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join(test);
    let _ = fs::remove_dir_all(&root);
    let base = root.join("repo");
    fs::create_dir_all(&base).expect("a folder");
    let store = Store::init(base.join("history")).expect("a store");
    (base, store)
}

/// Bytes no sniff could take for text, `len` of them.
fn photograph(len: usize) -> Vec<u8> {
    let mut bytes = b"\x89PNG\r\n\x1a\n\0".to_vec();
    while bytes.len() < len {
        bytes.push((bytes.len() % 251) as u8);
    }
    bytes.truncate(len);
    bytes
}

fn recording(parents: Vec<RevisionId>, message: &str) -> Recording {
    Recording {
        parents,
        author: AUTHOR.to_owned(),
        when: Platform.now().expect("a clock"),
        message: message.to_owned(),
        moves: Vec::new(),
        at: Vec::new(),
        accepted: BTreeSet::new(),
        taking: std::collections::BTreeMap::new(),
        only: Restriction::Everything,
        kinds: Default::default(),
        extensions: Default::default(),
    }
}

fn record_folder(
    base: &Path,
    store: &mut Store,
    parents: Vec<RevisionId>,
    message: &str,
) -> RevisionId {
    let working = Working::read(base, store.skipped()).expect("the folder");
    record(store, &working, &recording(parents, message), &mut Platform)
        .expect("recording")
        .revision
}

/// The one file of bytes a revision's tree holds.
fn the_photo(store: &Store, head: &RevisionId) -> FileId {
    let tree = store.tree(head).expect("the tree");
    let mut wholes = tree
        .entries()
        .filter(|(_, entry)| entry.kind == Kind::Whole)
        .map(|(file, _)| *file);
    let file = wholes.next().expect("a file of bytes");
    assert!(wholes.next().is_none(), "one file of bytes");
    file
}

#[test]
fn a_recorded_photograph_states_its_size_beside_its_digest() {
    let (base, mut store) = repository("sizes-recorded");
    fs::write(base.join("photo.png"), photograph(300_003)).expect("the photograph");
    fs::write(base.join("entry.md"), "# A day\n").expect("the entry");
    let first = record_folder(&base, &mut store, Vec::new(), "Start");

    let document = store.get(&first).expect("readable").expect("held").clone();
    let photo = the_photo(&store, &first);
    assert_eq!(document.sizes.get(&photo), Some(&300_003));
    assert_eq!(
        document.sizes.len(),
        1,
        "a file of lines has no `bytes` line to say a size on"
    );
    let written = String::from_utf8(document.write()).expect("a document is UTF-8");
    let payload = document.bytes.get(&photo).expect("the payload");
    assert!(
        written.contains(&format!("bytes {photo} {payload} 300003\n")),
        "the size is the line's third word: {written}"
    );

    let tree = store.tree(&first).expect("the tree");
    assert_eq!(tree.entry(&photo).expect("the photo").size, Some(300_003));

    // A crop is a new payload, and the line stating it states its size; the
    // tree follows the line rather than keeping the old one.
    fs::write(base.join("photo.png"), photograph(120_000)).expect("the crop");
    let second = record_folder(&base, &mut store, vec![first], "Crop");
    let tree = store.tree(&second).expect("the tree");
    assert_eq!(tree.entry(&photo).expect("the photo").size, Some(120_000));

    assert!(
        Store::check(store.root()).errors().next().is_none(),
        "a store whose sizes are true checks"
    );
}

/// The corpus's two revisions as they were written before decision 0083,
/// with the payloads they name, in a store of their own.
fn store_written_before_sizes(test: &str) -> (PathBuf, RevisionId, RevisionId) {
    let corpus = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/corpus/whole");
    let root = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(test)
        .join("history");
    let _ = fs::remove_dir_all(root.parent().expect("a scratch directory"));
    Store::init(&root).expect("a new store");
    let mut revisions = Vec::new();
    for name in ["01-start.rev.txt", "02-crop.rev.txt"] {
        let bytes = fs::read(corpus.join("before-sizes").join(name)).expect("a revision");
        revisions.push(historica::format::digest(&bytes));
        fs::write(root.join("revisions").join(name), bytes).expect("filing it");
    }
    for entry in fs::read_dir(corpus.join("operations")).expect("the corpus") {
        let entry = entry.expect("an entry");
        fs::copy(
            entry.path(),
            root.join("operations").join(entry.file_name()),
        )
        .expect("a payload");
    }
    (root, revisions[0], revisions[1])
}

/// Take every copy of `payload` out of the store at `root`, as a copy that
/// fetched without its bytes never had them.
fn let_go_of(root: &Path, payload: &RevisionId) {
    let mut removed = 0;
    let mut stack = vec![root.join("operations")];
    while let Some(directory) = stack.pop() {
        for entry in fs::read_dir(&directory).expect("a listing") {
            let path = entry.expect("an entry").path();
            if path.is_dir() {
                stack.push(path);
            } else if historica::format::digest(&fs::read(&path).expect("a file")) == *payload {
                fs::remove_file(&path).expect("let go of");
                removed += 1;
            }
        }
    }
    assert!(removed > 0, "the store held the bytes to begin with");
}

#[test]
fn a_line_written_before_sizes_is_read_as_it_was_written() {
    // Decision 0107: a `bytes` line two words long is what releases before
    // 0083 wrote. It parses, states no size, and writes back byte for byte,
    // so the revision keeps the digest it has always had.
    let corpus = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/corpus/whole");
    for name in ["01-start.rev.txt", "02-crop.rev.txt"] {
        let bytes = fs::read(corpus.join("before-sizes").join(name)).expect("the revision");
        let document = RevisionDocument::parse(&bytes).expect("a two-word `bytes` line reads");
        assert!(!document.bytes.is_empty());
        assert!(document.sizes.is_empty());
        assert_eq!(document.write(), bytes, "{name} writes back byte for byte");
    }

    // The same two revisions restated with sizes are other revisions.
    let sized = fs::read(corpus.join("revisions/02-crop.rev.txt")).expect("the revision");
    let parsed = RevisionDocument::parse(&sized).expect("the corpus reads");
    assert_eq!(
        parsed.sizes.keys().collect::<Vec<_>>(),
        parsed.bytes.keys().collect::<Vec<_>>()
    );
    assert_eq!(parsed.write(), sized);
}

#[test]
fn a_store_written_before_sizes_opens_checks_and_counts_what_it_holds() {
    let (root, start, crop) = store_written_before_sizes("sizes-before");
    let before: Vec<_> = {
        let mut names: Vec<_> = fs::read_dir(root.join("revisions"))
            .expect("a listing")
            .map(|entry| entry.expect("an entry").file_name())
            .collect();
        names.sort();
        names
    };

    let report = Store::check(&root);
    assert!(
        report.errors().next().is_none(),
        "a store written before sizes checks: {:?}",
        report.errors().collect::<Vec<_>>()
    );

    let store = Store::open(&root).expect("it opens");
    assert!(store.get(&start).expect("readable").is_some());
    let tree = store.tree(&crop).expect("the tree");
    let photo = the_photo(&store, &crop);
    let entry = tree.entry(&photo).expect("the photo");
    assert_eq!(
        entry.size, None,
        "the line states none, and none is invented"
    );
    assert_eq!(
        store.entry_size(entry).expect("counted"),
        Some(69),
        "the bytes are here, and are counted"
    );

    // Reading renamed nothing and wrote no revision.
    let mut after: Vec<_> = fs::read_dir(root.join("revisions"))
        .expect("a listing")
        .map(|entry| entry.expect("an entry").file_name())
        .collect();
    after.sort();
    assert_eq!(before, after);

    // Without the bytes the size is unknown, and said to be.
    let payload = entry.payload.expect("a payload");
    drop(store);
    let_go_of(&root, &payload);
    let store = Store::open(&root).expect("it opens");
    let tree = store.tree(&crop).expect("the tree");
    let entry = tree.entry(&photo).expect("the photo");
    assert_eq!(store.entry_size(entry).expect("asked"), None);
}

#[test]
fn a_squash_over_lines_written_before_sizes_counts_the_bytes_it_holds() {
    // A run recorded here and restated as releases before 0083 wrote it:
    // the `bytes` lines stop at the digest, which renames both revisions.
    let (base, mut store) = repository("sizes-before-squashed");
    fs::write(base.join("entry.md"), "# A day\n").expect("the entry");
    let start = record_folder(&base, &mut store, Vec::new(), "Start");
    fs::create_dir_all(base.join("notes")).expect("a directory");
    fs::write(base.join("notes/photo.png"), photograph(4_000)).expect("a photograph");
    let added = record_folder(&base, &mut store, vec![start], "Add the photo");
    fs::write(base.join("notes/photo.png"), photograph(69)).expect("the crop");
    let tip = record_folder(&base, &mut store, vec![added], "Crop it");
    let mut restate = |revision: &RevisionId, parent: RevisionId| {
        let mut document = store
            .get(revision)
            .expect("readable")
            .expect("held")
            .clone();
        assert!(!document.sizes.is_empty());
        document.sizes.clear();
        document.parents = BTreeSet::from([parent]);
        store.insert(&document).expect("filing it")
    };
    let added = restate(&added, start);
    let crop = restate(&tip, added);
    let root = store.root().to_path_buf();
    drop(store);
    let squashing = Squashing {
        base: start,
        tip: crop,
        message: None,
        reviser: AUTHOR.to_owned(),
        revised: Platform.now().expect("a clock"),
    };

    // A copy without the bytes cannot say how big they are, and a squash
    // there states nothing rather than a line with no size or a guess.
    let lacking = root
        .parent()
        .expect("a folder")
        .with_file_name("sizes-before-lacking");
    let _ = fs::remove_dir_all(&lacking);
    copy_tree(root.parent().expect("a folder"), &lacking);
    let mut store = Store::open(&root).expect("it opens");
    let photo = the_photo(&store, &crop);
    let payload = store
        .tree(&crop)
        .expect("the tree")
        .entry(&photo)
        .expect("the photo")
        .payload
        .expect("a payload");
    let_go_of(&lacking.join("history"), &payload);
    let mut without = Store::open(lacking.join("history")).expect("it opens");
    let refused = squash(&mut without, &squashing, &mut Platform).expect_err("no size to state");
    assert!(
        matches!(&refused, historica::record::RecordError::UnknownSize { path } if path == "notes/photo.png"),
        "{refused}"
    );
    assert!(refused.to_string().contains("held elsewhere"), "{refused}");

    let squashed = squash(&mut store, &squashing, &mut Platform).expect("squashing");
    let document = store
        .get(&squashed.revision)
        .expect("readable")
        .expect("held");
    assert_eq!(
        document.sizes.get(&photo),
        Some(&69),
        "the new revision states the size the bytes have"
    );
    assert!(
        Store::check(store.root()).errors().next().is_none(),
        "and the store still checks"
    );
}

fn copy_tree(from: &Path, to: &Path) {
    fs::create_dir_all(to).expect("a directory");
    for entry in fs::read_dir(from).expect("a listing") {
        let entry = entry.expect("an entry");
        let target = to.join(entry.file_name());
        if entry.file_type().expect("a type").is_dir() {
            copy_tree(&entry.path(), &target);
        } else {
            fs::copy(entry.path(), &target).expect("a copy");
        }
    }
}

#[test]
fn a_squash_restates_the_size_the_tip_states() {
    let (base, mut store) = repository("sizes-squashed");
    fs::write(base.join("entry.md"), "# A day\n").expect("the entry");
    let root = record_folder(&base, &mut store, Vec::new(), "Start");
    fs::write(base.join("photo.png"), photograph(4_000)).expect("a photograph");
    let added = record_folder(&base, &mut store, vec![root], "Add the photo");
    fs::write(base.join("photo.png"), photograph(2_500)).expect("the crop");
    let tip = record_folder(&base, &mut store, vec![added], "Crop it");

    let squashed = squash(
        &mut store,
        &Squashing {
            base: root,
            tip,
            message: None,
            reviser: AUTHOR.to_owned(),
            revised: Platform.now().expect("a clock"),
        },
        &mut Platform,
    )
    .expect("squashing");

    let photo = the_photo(&store, &squashed.revision);
    let document = store
        .get(&squashed.revision)
        .expect("readable")
        .expect("held");
    assert_eq!(document.sizes.get(&photo), Some(&2_500));
    let tree = store.tree(&squashed.revision).expect("the tree");
    assert_eq!(tree.entry(&photo).expect("the photo").size, Some(2_500));
}

#[test]
fn check_refuses_a_size_the_bytes_do_not_have() {
    let (base, mut store) = repository("sizes-lying");
    fs::write(base.join("photo.png"), photograph(5_000)).expect("the photograph");
    let first = record_folder(&base, &mut store, Vec::new(), "Start");
    let photo = the_photo(&store, &first);

    // The same revision with its photograph's size misstated: a document
    // somebody edited by hand, or a writer with a bug.
    let mut lying = store.get(&first).expect("readable").expect("held").clone();
    lying.sizes.insert(photo, 5_001);
    lying.message = "Start, misremembered".to_owned();
    let lying = store.insert(&lying).expect("filing it");

    let report = Store::check(store.root());
    let errors: Vec<&Finding> = report.errors().collect();
    assert!(
        errors.iter().any(|finding| matches!(
            finding,
            Finding::SizeLies { named_by, stated: 5_001, actual: 5_000, .. } if *named_by == lying
        )),
        "the misstated size is an error: {errors:?}"
    );
    assert!(
        !errors.iter().any(|finding| matches!(
            finding,
            Finding::SizeLies { named_by, .. } if *named_by == first
        )),
        "and the true one is not"
    );
}

#[test]
fn a_size_is_spelled_one_way() {
    let photo = "swtlmnkqvzyrxopwstlnmkqv";
    let payload = "1e4e224e93380a25d4cd1be85d35db37f4064be4388822eba250894c6d6daa0d";
    let document = |line: &str| {
        format!(
            "historica\nchange qpvuntsmwlrkzxonmvtplsyq\n\
             author {AUTHOR}\nwhen 2025-08-19T00:47:11-06:00\n\
             move {photo} photo.png\n{line}\n\nm"
        )
    };

    for size in ["0", "7", "18446744073709551615"] {
        let bytes = document(&format!("bytes {photo} {payload} {size}"));
        let parsed = RevisionDocument::parse(bytes.as_bytes()).expect("a size");
        assert_eq!(
            parsed.sizes.values().next().map(u64::to_string).as_deref(),
            Some(size)
        );
        assert_eq!(parsed.write(), bytes.as_bytes(), "{size} writes as it read");
    }

    // Anything `write` would spell differently is not a size, since a reader
    // and a writer disagreeing about a line's bytes disagree about the
    // revision's identity.
    for size in [
        "007",
        "+7",
        "-7",
        "7.0",
        "7 7",
        "seven",
        "18446744073709551616",
    ] {
        let bytes = document(&format!("bytes {photo} {payload} {size}"));
        let refused = RevisionDocument::parse(bytes.as_bytes()).expect_err(size);
        assert!(
            matches!(
                &refused.kind,
                ParseErrorKind::MalformedSize { .. } | ParseErrorKind::MalformedDigest { .. }
            ),
            "`{size}`: {refused}"
        );
    }

    // Only `bytes` has a size: on `edit` a third word is a malformed digest.
    let edit = document(&format!("edit {photo} {payload} 7"));
    let refused = RevisionDocument::parse(edit.as_bytes()).expect_err("an edit has no size");
    assert!(
        matches!(&refused.kind, ParseErrorKind::MalformedDigest { .. }),
        "{refused}"
    );
}
