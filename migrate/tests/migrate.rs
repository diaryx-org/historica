//! A store written before sizes, brought forward.
//!
//! `before-sizes/` holds the two revisions of the library's `whole` corpus as
//! they were first written, with `bytes` lines that stop at the digest. The
//! corpus beside the library holds the same two as 1.0 writes them, so what a
//! migration must produce is already on disk, byte for byte.

use std::fs;
use std::path::{Path, PathBuf};

use historica::format::digest;
use historica::store::Store;
use historica_migrate::{Error, migrate};

const START_WAS: &str = "e8369bbb32c44face7b8e335ece05927ef9a5c37e2fe157bf328f299d748cf14";
const CROP_WAS: &str = "5da89a1b7d22";
const START_IS: &str = "8343bdb3fd9e933882343d4887f887b84cfd885a998180c5c437175baf51f599";
const CROP_IS: &str = "b21544b53c8f6f8a954475caf8807e1a69237de85d9c24c3eaa7fb2f32fe54da";

fn corpus() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/corpus/whole")
}

/// An empty folder for one test, and the old store written in it.
fn old_store(test: &str) -> (PathBuf, PathBuf) {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join(test);
    let _ = fs::remove_dir_all(&folder);
    let old = folder.join("old");
    drop(Store::init(&old).unwrap());
    let mine = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/before-sizes");
    for name in ["01-start.rev.txt", "02-crop.rev.txt"] {
        fs::copy(mine.join(name), old.join("revisions").join(name)).unwrap();
    }
    for entry in fs::read_dir(corpus().join("operations")).unwrap() {
        let entry = entry.unwrap();
        fs::copy(entry.path(), old.join("operations").join(entry.file_name())).unwrap();
    }
    (old, folder.join("new"))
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

    assert_eq!(outcome.revisions, 2);
    assert_eq!(outcome.sized, 2);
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
}

#[test]
fn a_migration_writes_only_where_nothing_is() {
    let (old, new) = old_store("exists");
    fs::create_dir_all(&new).unwrap();
    assert!(matches!(migrate(&old, &new), Err(Error::Exists(_))));
    assert!(matches!(migrate(&new, &old), Err(Error::NotAStore(_))));
}
