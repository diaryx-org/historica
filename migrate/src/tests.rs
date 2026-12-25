//! Steps run in sequence, with a step of the test's own before the real one.
//!
//! There is one real step today, so a series of two is made by putting an
//! invented step in front of it, from [`Form::V0_2`] to [`Form::Rc1`]: it
//! rewrites every revision's `author`, which renames every revision, and the
//! real step then gives each `bytes` line its size, which renames them all
//! again. What must come out is one mapping from the digests the store read
//! held to the ones the store written holds, with nothing in between.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use historica::fs::Disk;
use historica::store::Store;

use crate::digest::digest;
use crate::stage::Stage;
use crate::steps::{STEPS, Step, revision};
use crate::{Error, Form, Restated, StepOutcome, run};

const START_WAS: &str = "e8369bbb32c44face7b8e335ece05927ef9a5c37e2fe157bf328f299d748cf14";

fn holds_always(_: &Stage<'_>) -> Result<Option<PathBuf>, Error> {
    Ok(Some(PathBuf::from("historica.txt")))
}

fn rename_the_author(stage: &mut Stage<'_>) -> Result<StepOutcome, Error> {
    let renamed = revision::restate(stage, &mut |_, _, line| {
        Ok(line
            .strip_prefix("author Adam Harris ")
            .map(|rest| format!("author A. Harris {rest}")))
    })?;
    Ok(StepOutcome {
        from: Form::V0_2,
        to: Form::Rc1,
        renamed: renamed.len(),
        restated: vec![Restated {
            what: "authors renamed",
            count: renamed.len(),
        }],
    })
}

/// The invented step, then the real one.
fn series() -> [Step; 2] {
    [
        Step {
            from: Form::V0_2,
            to: Form::Rc1,
            holds: holds_always,
            restate: rename_the_author,
        },
        Step {
            from: STEPS[0].from,
            to: STEPS[0].to,
            holds: STEPS[0].holds,
            restate: STEPS[0].restate,
        },
    ]
}

/// A folder of the test's own, empty.
fn folder(test: &str) -> PathBuf {
    let folder = std::env::temp_dir()
        .join(format!("historica-migrate-{}", std::process::id()))
        .join(test);
    let _ = fs::remove_dir_all(&folder);
    fs::create_dir_all(&folder).unwrap();
    folder
}

/// The `whole` corpus as first written, before sizes, with a bookmark pinning
/// its second revision and a claim naming it.
fn old_store(folder: &Path) -> (PathBuf, String) {
    let old = folder.join("old");
    drop(Store::init(&old).unwrap());
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    for name in ["01-start.rev.txt", "02-crop.rev.txt"] {
        fs::copy(
            here.join("tests/before-sizes").join(name),
            old.join("revisions").join(name),
        )
        .unwrap();
    }
    let operations = here.join("../tests/corpus/whole/operations");
    for entry in fs::read_dir(operations).unwrap() {
        let entry = entry.unwrap();
        fs::copy(entry.path(), old.join("operations").join(entry.file_name())).unwrap();
    }
    let crop = digest(&fs::read(old.join("revisions/02-crop.rev.txt")).unwrap());
    fs::write(old.join("names/pinned.txt"), format!("revision {crop}\n")).unwrap();
    fs::create_dir_all(old.join("claims")).unwrap();
    fs::write(old.join(format!("claims/{crop}.sig.txt")), "signed\n").unwrap();
    (old, crop)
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

#[test]
fn two_steps_give_one_mapping_from_what_was_read_to_what_was_written() {
    let folder = folder("series");
    let (old, crop_was) = old_store(&folder);
    let new = folder.join("new");

    let outcome = run(&Disk, &old, &new, Form::LATEST, &[], &series()).unwrap();

    assert_eq!(outcome.from, Form::V0_2);
    assert_eq!(outcome.to, Form::V1);
    assert!(outcome.checked);
    assert_eq!(outcome.steps.len(), 2);
    assert!(outcome.steps.iter().all(|step| step.renamed == 2));
    let mut read = vec![crop_was.clone(), START_WAS.to_owned()];
    read.sort();
    assert_eq!(outcome.renamed.keys().cloned().collect::<Vec<_>>(), read);

    let start = fs::read_to_string(new.join("revisions/01-start.rev.txt")).unwrap();
    let crop = fs::read_to_string(new.join("revisions/02-crop.rev.txt")).unwrap();
    // Each mapping lands on the bytes written, both steps' work in them.
    assert_eq!(outcome.renamed[START_WAS], digest(start.as_bytes()));
    assert_eq!(outcome.renamed[&crop_was], digest(crop.as_bytes()));
    assert!(start.contains("author A. Harris <adam@example.com>"));
    assert!(start.contains("bytes swtlmnkqvzyrxopwstlnmkqv 8aea125239f85ba50f847a76880a4de4ac5c60326270c6f7a2c019b789f6e6ff "));
    assert!(crop.contains(&format!("parent {}\n", outcome.renamed[START_WAS])));
    assert_eq!(
        fs::read_to_string(new.join("names/pinned.txt")).unwrap(),
        format!("revision {}\n", outcome.renamed[&crop_was])
    );
    assert_eq!(
        outcome.claims_left,
        [PathBuf::from(format!("claims/{crop_was}.sig.txt"))]
    );

    // What the first step named a revision was never on disk, and nothing in
    // the store written names it.
    let written = tree(&new);
    let between: Vec<String> = {
        let stepped = folder.join("stepped");
        run(&Disk, &old, &stepped, Form::Rc1, &[], &series()).unwrap();
        ["01-start.rev.txt", "02-crop.rev.txt"]
            .iter()
            .map(|name| digest(&fs::read(stepped.join("revisions").join(name)).unwrap()))
            .collect()
    };
    for id in &between {
        assert!(!outcome.renamed.values().any(|is| is == id));
        for bytes in written.values() {
            assert!(!String::from_utf8_lossy(bytes).contains(id.as_str()));
        }
    }

    // The same store in gives the same store out.
    let again = folder.join("again");
    assert_eq!(
        run(&Disk, &old, &again, Form::LATEST, &[], &series()).unwrap(),
        outcome
    );
    assert_eq!(tree(&again), written);
}

#[test]
fn a_target_short_of_the_latest_runs_the_steps_before_it_and_is_not_checked() {
    let folder = folder("short");
    let (old, _) = old_store(&folder);
    let new = folder.join("new");

    let outcome = run(&Disk, &old, &new, Form::Rc1, &[], &series()).unwrap();

    assert_eq!(outcome.steps.len(), 1);
    assert_eq!(outcome.to, Form::Rc1);
    assert!(!outcome.checked);
    let start = fs::read_to_string(new.join("revisions/01-start.rev.txt")).unwrap();
    assert!(start.contains("author A. Harris"));
    assert!(start.contains("8aea125239f85ba50f847a76880a4de4ac5c60326270c6f7a2c019b789f6e6ff\n\n"));

    assert!(matches!(
        run(&Disk, &new, &folder.join("back"), Form::V0_2, &[], STEPS),
        Err(Error::Behind {
            store: Form::Rc1,
            target: Form::V0_2
        })
    ));
}

#[test]
fn a_store_already_in_the_latest_form_is_copied_as_it_is() {
    let folder = folder("latest");
    let old = folder.join("old");
    drop(Store::init(&old).unwrap());
    let new = folder.join("new");

    let outcome = run(&Disk, &old, &new, Form::LATEST, &[], STEPS).unwrap();

    assert_eq!(outcome.from, Form::LATEST);
    assert!(outcome.steps.is_empty());
    assert!(outcome.renamed.is_empty());
    assert!(outcome.checked);
    assert_eq!(tree(&new), tree(&old));
    for empty in ["revisions", "operations", "names"] {
        assert!(new.join(empty).is_dir(), "{empty}, empty, is made too");
    }
}
