//! What may be recorded, from the writing end: decision 0106.
//!
//! A store holding a revision nothing can read does not open, so a message
//! the format refuses has to be refused before it is filed. And a commit
//! another tool made that changed no file is still a revision to a caller
//! that says so.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use historica::core::RevisionId;
use historica::record::{
    Abandoning, Amendment, Clock as _, Platform, RecordError, Recording, Restriction, abandon,
    amend, record, record_even_unchanged,
};
use historica::store::{Store, StoreError};
use historica::working::Working;

const AUTHOR: &str = "Adam Harris <adam@example.com>";

/// A folder with one file in it, and a store beside it.
fn repository(test: &str) -> (PathBuf, Store) {
    let base = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("messages-{test}"));
    let _ = fs::remove_dir_all(&base);
    fs::create_dir_all(&base).expect("the folder");
    fs::write(base.join("notes.md"), "First thought.\n").expect("a file");
    let store = Store::init(base.join("history")).expect("a new store");
    (base, store)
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
        taking: BTreeMap::new(),
        only: Restriction::Everything,
        kinds: Default::default(),
        extensions: BTreeMap::new(),
    }
}

/// Every file under the store, so that a refusal can be held to having
/// written nothing.
fn files(at: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    for entry in fs::read_dir(at).expect("a folder") {
        let path = entry.expect("an entry").path();
        match path.is_dir() {
            true => found.extend(files(&path)),
            false => found.push(path),
        }
    }
    found.sort();
    found
}

#[test]
fn a_message_with_a_carriage_return_is_refused_before_anything_is_written() {
    let (base, mut store) = repository("refused");
    let working = Working::read(&base, store.skipped()).expect("the folder");
    let empty = files(&base);
    for message in ["one\r\ntwo\n", "one\rtwo", "\r"] {
        let refused = record(
            &mut store,
            &working,
            &recording(Vec::new(), message),
            &mut Platform,
        );
        assert!(
            matches!(refused, Err(RecordError::UnusableMessage { .. })),
            "{message:?}: {refused:?}"
        );
    }
    assert_eq!(files(&base), empty);

    let recorded = record(
        &mut store,
        &working,
        &recording(Vec::new(), "Start"),
        &mut Platform,
    )
    .expect("recording");
    let before = files(&base);
    let refused = amend(
        &mut store,
        &working,
        &Amendment {
            revision: recorded.revision,
            message: Some("one\r\ntwo".to_owned()),
            reviser: AUTHOR.to_owned(),
            revised: Platform.now().expect("a clock"),
            moves: Vec::new(),
        },
        &mut Platform,
    );
    assert!(
        matches!(refused, Err(RecordError::UnusableMessage { .. })),
        "{refused:?}"
    );
    let refused = abandon(
        &mut store,
        &Abandoning {
            revision: recorded.revision,
            only: false,
            author: AUTHOR.to_owned(),
            when: Platform.now().expect("a clock"),
            message: "no\r\n".to_owned(),
        },
        &mut Platform,
    );
    assert!(
        matches!(refused, Err(RecordError::UnusableMessage { .. })),
        "{refused:?}"
    );

    // And a caller that files the document itself.
    let mut document = store
        .get(&recorded.revision)
        .expect("a readable store")
        .expect("the revision")
        .clone();
    document.message = "one\r\ntwo".to_owned();
    let refused = store.insert(&document);
    assert!(
        matches!(refused, Err(StoreError::Unwritable { .. })),
        "{refused:?}"
    );
    assert_eq!(files(&base), before);
    Store::open(base.join("history")).expect("the store still opens");
}

#[test]
fn a_revision_that_changed_nothing_is_written_only_where_that_is_asked_for() {
    let (base, mut store) = repository("unchanged");
    fs::remove_file(base.join("notes.md")).expect("an empty folder");
    let working = Working::read(&base, store.skipped()).expect("the folder");

    // The first revision of a history, and one that stands on it.
    let mut parents = Vec::new();
    for message in ["Nothing yet", "Still nothing"] {
        let stated = recording(parents.clone(), message);
        let refused = record(&mut store, &working, &stated, &mut Platform);
        assert!(
            matches!(refused, Err(RecordError::NothingToRecord)),
            "{refused:?}"
        );
        let recorded = record_even_unchanged(&mut store, &working, &stated, &mut Platform)
            .expect("recording nothing");
        parents = vec![recorded.revision];
    }

    let store = Store::open(base.join("history")).expect("the store opens");
    assert_eq!(store.history().childless().len(), 1);
    let document = store
        .get(&parents[0])
        .expect("a readable store")
        .expect("the revision");
    assert_eq!(document.message, "Still nothing");
    let errors = Store::check(base.join("history")).errors().count();
    assert_eq!(errors, 0);
}
