//! A document forgotten more than once.
//!
//! Decision 0014 has a reader take the intersection of what a document's
//! stand-ins still reveal, so a line forgotten by any of them is shown by
//! none. That is a statement about readers. This file is about the bytes: a
//! stand-in spells every line it does not forget, so a store that forgets
//! one line and then another must not be left holding the first stand-in,
//! which spells the second line.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use historica::core::{FileId, RevisionId};
use historica::format::Timestamp;
use historica::record::{Entropy, Recording, Restriction, SourceError, record};
use historica::store::{Extent, Finding, Forgetting, Store};
use historica::working::Working;

struct Seeded(u64);

impl Entropy for Seeded {
    fn fill(&mut self, bytes: &mut [u8]) -> Result<(), SourceError> {
        for byte in bytes {
            self.0 = self
                .0
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1);
            *byte = (self.0 >> 33) as u8;
        }
        Ok(())
    }
}

fn scratch(name: &str) -> PathBuf {
    let directory = PathBuf::from(env!("CARGO_TARGET_TMPDIR"))
        .join("forgetting_twice")
        .join(name);
    let _ = fs::remove_dir_all(&directory);
    fs::create_dir_all(&directory).expect("a scratch directory");
    directory
}

fn recorded(root: &Path, parents: Vec<RevisionId>, message: &str) -> RevisionId {
    let mut store = Store::open(root.join("history")).expect("the store");
    let working = Working::read(root, store.skipped()).expect("the folder");
    let recording = Recording {
        parents,
        author: "Adam Harris <adam@example.com>".to_owned(),
        when: "2026-12-09T10:00:00-07:00"
            .parse::<Timestamp>()
            .expect("a moment"),
        message: message.to_owned(),
        moves: Vec::new(),
        at: Vec::new(),
        accepted: BTreeSet::new(),
        taking: BTreeMap::new(),
        only: Restriction::Everything,
        kinds: Default::default(),
        extensions: Default::default(),
    };
    record(&mut store, &working, &recording, &mut Seeded(7))
        .expect("a record")
        .revision
}

/// A folder holding one file of three lines, recorded, then edited and
/// recorded again, so the file has a creation and an operation document.
fn history(name: &str) -> (PathBuf, RevisionId, FileId) {
    let root = scratch(name);
    Store::init(root.join("history")).expect("a store");
    fs::write(root.join("a.md"), "one\ntwo\nthree\n").expect("a file");
    let first = recorded(&root, Vec::new(), "write");
    fs::write(root.join("a.md"), "one\ntwo\nthree\nfour\nfive\n").expect("a file");
    let second = recorded(&root, vec![first], "more");
    let store = Store::open(root.join("history")).expect("the store");
    let tree = store.tree(&second).expect("a tree");
    let file = *tree.files().next().expect("a file").0;
    (root, second, file)
}

fn lines(first: usize, last: usize) -> Extent {
    Extent::Lines { first, last }
}

/// Every file under the store spelling `line` as a line of content.
fn spelling(root: &Path, line: &str) -> Vec<PathBuf> {
    fn walk(under: &Path, line: &str, out: &mut Vec<PathBuf>) {
        for entry in fs::read_dir(under).expect("a listing") {
            let path = entry.expect("an entry").path();
            if path.is_dir() {
                walk(&path, line, out);
            } else if String::from_utf8_lossy(&fs::read(&path).expect("a file"))
                .lines()
                .any(|held| held.trim_start_matches(['+', '-']) == line)
            {
                out.push(path);
            }
        }
    }
    let mut out = Vec::new();
    walk(&root.join("history/operations"), line, &mut out);
    out
}

fn errors(root: &Path) -> Vec<String> {
    Store::check(root.join("history"))
        .errors()
        .map(ToString::to_string)
        .collect()
}

#[test]
fn a_second_forgetting_destroys_the_stand_in_that_spells_what_it_forgets() {
    let (root, at, file) = history("second");
    for line in [1, 2] {
        let mut store = Store::open(root.join("history")).expect("the store");
        store
            .forget(&Forgetting {
                revision: at,
                file,
                extent: lines(line, line),
            })
            .expect("a forgetting");
    }
    assert_eq!(spelling(&root, "two"), Vec::<PathBuf>::new());
    assert_eq!(errors(&root), Vec::<String>::new());
    let store = Store::open(root.join("history")).expect("the store");
    assert_eq!(
        store.content(&at, &file).expect("content").text(),
        "\\ forgotten\n\\ forgotten\nthree\nfour\nfive\n"
    );
}

#[test]
fn one_store_forgets_twice_without_being_opened_again() {
    let (root, at, file) = history("one-handle");
    let mut store = Store::open(root.join("history")).expect("the store");
    for line in [1, 4, 2] {
        store
            .forget(&Forgetting {
                revision: at,
                file,
                extent: lines(line, line),
            })
            .expect("a forgetting");
    }
    assert_eq!(
        store.content(&at, &file).expect("content").text(),
        "\\ forgotten\n\\ forgotten\nthree\n\\ forgotten\nfive\n"
    );
    assert_eq!(spelling(&root, "two"), Vec::<PathBuf>::new());
    assert_eq!(spelling(&root, "four"), Vec::<PathBuf>::new());
    assert_eq!(errors(&root), Vec::<String>::new());
}

/// Two copies forget different lines of one document, and a sync that only
/// copies files brings each the other's stand-in. Neither stand-in says more
/// than the other, and between them they spell both lines.
#[test]
fn stand_ins_that_each_spell_what_the_other_forgets_are_reported_and_joined() {
    let (root, at, file) = history("each");
    let other = scratch("each-other");
    copy(&root, &other);
    for (copy, line) in [(&root, 1), (&other, 2)] {
        let mut store = Store::open(copy.join("history")).expect("the store");
        store
            .forget(&Forgetting {
                revision: at,
                file,
                extent: lines(line, line),
            })
            .expect("a forgetting");
    }
    copy(
        &other.join("history/operations"),
        &root.join("history/operations"),
    );
    assert_eq!(spelling(&root, "two").len(), 1, "the sync brought it back");

    let report = Store::check(root.join("history"));
    assert!(
        report
            .findings()
            .iter()
            .any(|finding| matches!(finding, Finding::LesserStandIn { .. })),
        "check says a stand-in spells a forgotten line: {:?}",
        report.findings()
    );

    // Forgetting again, anything of that document, joins them.
    let mut store = Store::open(root.join("history")).expect("the store");
    store
        .forget(&Forgetting {
            revision: at,
            file,
            extent: lines(1, 1),
        })
        .expect("a forgetting");
    assert_eq!(spelling(&root, "one"), Vec::<PathBuf>::new());
    assert_eq!(spelling(&root, "two"), Vec::<PathBuf>::new());
    assert_eq!(errors(&root), Vec::<String>::new());
    let report = Store::check(root.join("history"));
    assert!(
        !report
            .findings()
            .iter()
            .any(|finding| matches!(finding, Finding::LesserStandIn { .. }))
    );
}

fn copy(from: &Path, to: &Path) {
    fs::create_dir_all(to).expect("a directory");
    for entry in fs::read_dir(from).expect("a listing") {
        let entry = entry.expect("an entry");
        let target = to.join(entry.file_name());
        if entry.file_type().expect("a type").is_dir() {
            copy(&entry.path(), &target);
        } else if !target.exists() {
            fs::copy(entry.path(), &target).expect("a copy");
        }
    }
}
