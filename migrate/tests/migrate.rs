//! Stores old releases wrote, brought forward or refused.
//!
//! `before-sizes/` holds the two revisions of the library's `whole` corpus as
//! they were first written, with `bytes` lines that stop at the digest. The
//! corpus beside the library holds the same two as 1.0 writes them, so what a
//! migration must produce is already on disk, byte for byte.
//!
//! `stores/rc.7/` is a store v1.0.0-rc.7 wrote, by its own `historica`
//! command: three files recorded, a photograph cropped, a line added and
//! amended, a bookmark pinning a revision and one following a change, and the
//! logo's bytes forgotten. `stores/v0.2.0/` is one v0.2.0 wrote, one revision
//! long. Neither folder is called `history`, so that a store recording this
//! repository takes them as files rather than as stores of their own
//! (decision 0084).

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use historica::format::digest;
use historica::store::Store;
use historica_migrate::{Error, Form, Outcome, migrate, survey};

const START_WAS: &str = "e8369bbb32c44face7b8e335ece05927ef9a5c37e2fe157bf328f299d748cf14";
const CROP_WAS: &str = "5da89a1b7d22";
const START_IS: &str = "8343bdb3fd9e933882343d4887f887b84cfd885a998180c5c437175baf51f599";
const CROP_IS: &str = "b21544b53c8f6f8a954475caf8807e1a69237de85d9c24c3eaa7fb2f32fe54da";

fn here() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

fn corpus() -> PathBuf {
    here().join("../tests/corpus/whole")
}

fn stores() -> PathBuf {
    here().join("tests/stores")
}

/// An empty folder for one test.
fn folder(test: &str) -> PathBuf {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join(test);
    let _ = fs::remove_dir_all(&folder);
    fs::create_dir_all(&folder).unwrap();
    folder
}

/// The old store of the `whole` corpus, written in a folder of its own.
fn old_store(test: &str) -> (PathBuf, PathBuf) {
    let folder = folder(test);
    let old = folder.join("old");
    drop(Store::init(&old).unwrap());
    let mine = here().join("tests/before-sizes");
    for name in ["01-start.rev.txt", "02-crop.rev.txt"] {
        fs::copy(mine.join(name), old.join("revisions").join(name)).unwrap();
    }
    for entry in fs::read_dir(corpus().join("operations")).unwrap() {
        let entry = entry.unwrap();
        fs::copy(entry.path(), old.join("operations").join(entry.file_name())).unwrap();
    }
    (old, folder.join("new"))
}

/// Every file below `root`, by its path below it.
fn tree(root: &Path) -> BTreeMap<PathBuf, Vec<u8>> {
    let mut found = BTreeMap::new();
    let mut directories = vec![root.to_owned()];
    while let Some(directory) = directories.pop() {
        for entry in fs::read_dir(directory).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                directories.push(path);
            } else {
                found.insert(
                    path.strip_prefix(root).unwrap().to_owned(),
                    fs::read(&path).unwrap(),
                );
            }
        }
    }
    found
}

/// A copy of one of `stores/`, to change before migrating.
fn copy_of(store: &str, test: &str) -> (PathBuf, PathBuf) {
    let folder = folder(test);
    let old = folder.join("old");
    for (path, bytes) in tree(&stores().join(store)) {
        let target = old.join(path);
        fs::create_dir_all(target.parent().unwrap()).unwrap();
        fs::write(target, bytes).unwrap();
    }
    (old, folder.join("new"))
}

fn count(outcome: &Outcome, what: &str) -> usize {
    outcome
        .steps
        .iter()
        .flat_map(|step| &step.restated)
        .filter(|restated| restated.what == what)
        .map(|restated| restated.count)
        .sum()
}

fn crop_was(old: &Path) -> String {
    let id = digest(&fs::read(old.join("revisions/02-crop.rev.txt")).unwrap()).to_string();
    assert!(id.starts_with(CROP_WAS));
    id
}

#[test]
fn a_store_written_before_sizes_becomes_the_one_written_now() {
    let (old, new) = old_store("becomes");
    let crop_was = crop_was(&old);
    fs::write(
        old.join("names/pinned.txt"),
        format!("revision {crop_was}\n"),
    )
    .unwrap();
    fs::write(
        old.join("names/work.txt"),
        "change kxryzmorlvtwqspnzkymrxvo\n",
    )
    .unwrap();
    fs::create_dir_all(old.join("claims")).unwrap();
    fs::write(old.join(format!("claims/{crop_was}.sig.txt")), "signed\n").unwrap();
    fs::write(old.join("claims/unrelated.txt"), "kept\n").unwrap();
    let before = fs::read(old.join("revisions/02-crop.rev.txt")).unwrap();

    let outcome = migrate(&old, &new).unwrap();

    assert_eq!((outcome.from, outcome.to), (Form::Rc1, Form::V1));
    assert!(outcome.checked);
    assert_eq!(outcome.revisions, 2);
    assert_eq!(count(&outcome, "`bytes` lines given their size"), 2);
    assert_eq!(outcome.renamed[START_WAS], START_IS);
    assert_eq!(outcome.renamed[&crop_was], CROP_IS);
    assert_eq!(outcome.names, [PathBuf::from("names/pinned.txt")]);
    assert_eq!(
        outcome.claims_left,
        [PathBuf::from(format!("claims/{crop_was}.sig.txt"))]
    );

    // Byte for byte what the library's corpus holds, parent line included.
    for name in ["01-start.rev.txt", "02-crop.rev.txt"] {
        assert_eq!(
            fs::read(new.join("revisions").join(name)).unwrap(),
            fs::read(corpus().join("revisions").join(name)).unwrap(),
            "{name}"
        );
    }
    assert_eq!(
        fs::read_to_string(new.join("names/pinned.txt")).unwrap(),
        format!("revision {CROP_IS}\n")
    );
    assert_eq!(
        fs::read_to_string(new.join("names/work.txt")).unwrap(),
        "change kxryzmorlvtwqspnzkymrxvo\n"
    );
    assert!(new.join("claims/unrelated.txt").exists());
    assert!(!new.join(format!("claims/{crop_was}.sig.txt")).exists());

    // The library reads the result, and the store it was made from is as it was.
    let store = Store::open(&new).unwrap();
    assert_eq!(store.len(), 2);
    assert_eq!(
        fs::read(old.join("revisions/02-crop.rev.txt")).unwrap(),
        before
    );
    assert!(
        !Store::check(&old).is_ok(),
        "1.0 does not read the old store"
    );
}

#[test]
fn a_size_nothing_here_can_state_is_said_to_be_unknown() {
    let (old, new) = old_store("unknown");
    fs::remove_file(old.join("operations/02-photo.png")).unwrap();

    match migrate(&old, &new) {
        Err(Error::UnknownSize { revision, payload }) => {
            assert_eq!(revision, PathBuf::from("revisions/02-crop.rev.txt"));
            assert!(payload.starts_with("779674f0"));
        }
        other => panic!("{other:?}"),
    }
    assert!(!new.exists());
}

#[test]
fn a_migration_writes_only_where_nothing_is() {
    let (old, new) = old_store("exists");
    fs::create_dir_all(&new).unwrap();
    assert!(matches!(migrate(&old, &new), Err(Error::Exists(_))));
    assert!(matches!(migrate(&new, &old), Err(Error::NotAStore(_))));
}

/// What the rc.7 store's four revisions are named once migrated, by the
/// digests rc.7 gave them. Pinned, so that a change to what the step writes
/// is seen here before it is seen in somebody's store.
const RC7: [(&str, &str); 4] = [
    (
        "aebfde0a112174f6bb13a7db082250d75a251ed40c25a1a3b38b365c52f9242c",
        "3366dda4bd833cfe87a7a2744708e54bb172c74677be4d5853b6d599658a2218",
    ),
    (
        "de6148fade6e613ad4f0accad0def53fd7e78ab4c861c0c7bdc83ce5f17563f7",
        "265210ff88c5e4123dddbdcf63d2b1a353e47379a817c28c1fc57a78b9a9804d",
    ),
    (
        "e0d51ccb3410e6e3b17c50d5c9b42deff179e7097c83140b1c7ad426c370825f",
        "2b8fa766805ffdfa9a0f90fb6780295723ff19954ffb16b4d4bd0db048a28aeb",
    ),
    (
        "e39583b24cff20fa43dfa37dbbb04d8211eaa08446be3ea7014fc857619cb399",
        "ae530011be9f2a2ce39401db6a1215ed828b7f926abb2d5fae4d08af665356ac",
    ),
];

#[test]
fn a_store_rc7_wrote_is_brought_forward() {
    let old = stores().join("rc.7");
    let before = tree(&old);
    let found = survey(&old).unwrap();
    assert_eq!(found.form, Form::Rc1);
    assert!(found.supported && found.needs_migration());
    assert_eq!(found.revisions, 4);
    let new = folder("rc7").join("new");

    let outcome = migrate(&old, &new).unwrap();

    assert_eq!(tree(&old), before, "the store read is not written");
    assert!(outcome.checked);
    assert_eq!(outcome.revisions, 4);
    assert_eq!(count(&outcome, "`bytes` lines given their size"), 3);
    let renamed: Vec<(&str, &str)> = outcome
        .renamed
        .iter()
        .map(|(was, is)| (was.as_str(), is.as_str()))
        .collect();
    assert_eq!(renamed, RC7);
    assert_eq!(outcome.names, [PathBuf::from("names/pinned.txt")]);
    assert!(outcome.claims_left.is_empty() && outcome.cited_elsewhere.is_empty());

    // Each payload's size is its length, and the forgotten logo's is the
    // `length` its stand-in kept.
    let revisions = new.join("revisions/2026-12");
    let first = fs::read_to_string(
        revisions.join("2026-12-24 File the notes, the photograph and the logo.rev.txt"),
    )
    .unwrap();
    let photo = fs::read(old.join(
        "operations/2026-12/2026-12-24 File the notes, the photograph and the logo/photo.png",
    ))
    .unwrap();
    assert!(first.contains(&format!(
        "bytes zsuoqznxqzttxxzrmvyvwxzy {} {}\n",
        digest(&photo),
        photo.len()
    )));
    assert!(first.contains(
        "bytes kxlzlzzxvpkzvvvtlnlpnsqr \
         ef7e35386e9ab84e925c8fd865b3b40ed34ea5a52c62f346c2683093ef5e43e7 14\n"
    ));
    assert_eq!(
        fs::read_to_string(new.join("names/pinned.txt")).unwrap(),
        format!("revision {}\n", RC7[3].1)
    );
    assert_eq!(
        fs::read(new.join("format.txt")).unwrap(),
        historica::store::FORMAT_NOTE.as_bytes()
    );

    // The library reads all of it, amendment and all, and the same store in
    // gives the same store out.
    let store = Store::open(&new).unwrap();
    assert_eq!(store.len(), 4);
    let again = folder("rc7-again").join("new");
    assert_eq!(migrate(&old, &again).unwrap(), outcome);
    assert_eq!(tree(&again), tree(&new));
}

#[test]
fn a_cache_inside_the_store_is_left_out() {
    let (old, new) = copy_of("rc.7", "cache");
    fs::create_dir_all(old.join("cache/states")).unwrap();
    fs::write(old.join("cache/README.txt"), "derived\n").unwrap();
    fs::write(old.join("cache/states/one.txt"), "a state\n").unwrap();
    assert_eq!(
        survey(&old).unwrap().evidence,
        Some(PathBuf::from("cache/README.txt"))
    );

    let outcome = migrate(&old, &new).unwrap();

    assert_eq!(count(&outcome, "files of `cache/` left out"), 2);
    assert!(!new.join("cache").exists());
}

#[test]
fn a_store_v0_2_0_wrote_is_refused_by_name() {
    let old = stores().join("v0.2.0");
    let found = survey(&old).unwrap();
    assert_eq!(found.form, Form::V0_2);
    assert!(!found.supported);
    assert_eq!(found.evidence, Some(PathBuf::from("historica.txt")));
    let new = folder("v0.2.0").join("new");

    match migrate(&old, &new) {
        Err(Error::Unsupported { form, evidence }) => {
            assert_eq!(form, Form::V0_2);
            assert_eq!(evidence, PathBuf::from("historica.txt"));
        }
        other => panic!("{other:?}"),
    }
    assert!(!new.exists(), "nothing is written for a form no step reads");
}

#[test]
fn a_numbered_document_in_a_later_store_is_refused_by_name() {
    let (old, new) = copy_of("rc.7", "numbered");
    let document = "revisions/2026-12-24 Start the notes.rev.txt";
    fs::copy(stores().join("v0.2.0").join(document), old.join(document)).unwrap();

    match migrate(&old, &new) {
        Err(Error::Unsupported { form, evidence }) => {
            assert_eq!(form, Form::V0_2);
            assert_eq!(evidence, PathBuf::from(document));
        }
        other => panic!("{other:?}"),
    }
}

#[test]
fn a_store_in_the_latest_form_needs_nothing() {
    let old = folder("latest").join("old");
    drop(Store::init(&old).unwrap());
    let found = survey(&old).unwrap();
    assert_eq!(found.form, Form::LATEST);
    assert_eq!(found.evidence, None);
    assert!(!found.needs_migration());
}
