//! Forgetting, exercised end to end: decision 0014's named tests.
//!
//! The claim under test throughout is the decision's central one: forgetting
//! destroys payload and preserves shape, so a redacted history materialises
//! and merges exactly as it did outside the forgotten runs — and the
//! destroyed text is recoverable from nothing the store still holds.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use historica::core::RevisionId;
use historica::format::{OperationDocument, stand_in};
use historica::record::{Clock as _, Platform, Recording, Restriction, record};
use historica::store::{Extent, Finding, Forgetting, Store};
use historica::working::Working;

fn scratch(test: &str) -> PathBuf {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("forget-{test}"));
    let _ = fs::remove_dir_all(&path);
    fs::create_dir_all(&path).expect("a scratch directory");
    path
}

/// Where the command line keeps the caches of the store in `directory`: one
/// directory per store below the base these tests name, called by the digest
/// of the path the store was found at (decision 0078).
fn cache_of(directory: &Path) -> PathBuf {
    let store = directory
        .canonicalize()
        .expect("the folder")
        .join("history");
    let named = historica::format::digest(store.as_os_str().as_encoded_bytes()).to_string();
    Path::new(concat!(env!("CARGO_TARGET_TMPDIR"), "/caches")).join(&named[..16])
}

/// A folder of its own for one store, with nothing kept for it by an earlier
/// run of the same test.
fn folder(path: PathBuf) -> PathBuf {
    fs::create_dir_all(&path).expect("a folder");
    let _ = fs::remove_dir_all(cache_of(&path));
    path
}

fn run(directory: &Path, arguments: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_historica"))
        .env(
            "HISTORICA_CACHE_DIR",
            concat!(env!("CARGO_TARGET_TMPDIR"), "/caches"),
        )
        .arg("-C")
        .arg(directory)
        .args(arguments)
        .env("HISTORICA_AUTHOR", "Adam Harris <adam@example.com>")
        .output()
        .expect("the binary this test crate builds")
}

fn out(directory: &Path, arguments: &[&str]) -> String {
    let output = run(directory, arguments);
    assert!(
        output.status.success(),
        "`{}` failed: {}",
        arguments.join(" "),
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).expect("printed text")
}

fn write(directory: &Path, path: &str, text: &str) {
    fs::write(directory.join(path), text).expect("writing a file");
}

/// The revision digest a `record` line printed after ` as `.
fn digest_in(said: &str) -> String {
    said.lines()
        .find_map(|line| line.split(" as ").nth(1))
        .expect("a `... as <digest>` line")
        .trim()
        .to_owned()
}

/// Every byte of every file under the store, for asserting what is gone.
fn store_bytes(directory: &Path) -> Vec<u8> {
    let mut bytes = Vec::new();
    let mut pending = vec![directory.join("history")];
    while let Some(next) = pending.pop() {
        for entry in fs::read_dir(&next)
            .expect("a directory")
            .filter_map(Result::ok)
        {
            let path = entry.path();
            if path.is_dir() {
                pending.push(path);
            } else {
                bytes.extend(fs::read(&path).expect("a store file"));
            }
        }
    }
    bytes
}

fn contains(haystack: &[u8], needle: &str) -> bool {
    haystack
        .windows(needle.len())
        .any(|window| window == needle.as_bytes())
}

#[test]
fn forgetting_destroys_every_quote_and_the_history_still_materialises() {
    let directory = scratch("quotes");
    assert!(run(&directory, &["init"]).status.success());
    write(
        &directory,
        "notes.md",
        "keep this line\nthe secret paragraph\n",
    );
    let first = out(&directory, &["record", "-m", "Start a journal"]);
    write(&directory, "notes.md", "keep this line\n");
    out(&directory, &["record", "-m", "Second thoughts"]);

    let said = out(
        &directory,
        &["forget", &digest_in(&first), "notes.md", "--lines", "2"],
    );
    assert!(said.contains("wrote a forgetting document"), "{said}");
    assert!(said.contains("destroyed history/"), "{said}");
    assert!(said.contains("only the text is destroyed"), "{said}");

    // The decision's named test: the text of an item forgotten at its insert
    // is not recoverable from the delete that quoted it — or from anything
    // else the store still holds.
    assert!(!contains(&store_bytes(&directory), "the secret paragraph"));

    // Every revision after the forgotten one still materialises, and the
    // file at the redacted revision shows the marker where the run was.
    assert_eq!(
        out(&directory, &["cat", "head", "notes.md"]),
        "keep this line\n"
    );
    assert_eq!(
        out(&directory, &["cat", &digest_in(&first), "notes.md"]),
        "keep this line\n\\ forgotten\n"
    );

    // A forgotten store passes `check`; the redaction is a note, not a fault.
    let checked = run(&directory, &["check"]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stdout)
    );
    let report = String::from_utf8(checked.stdout).expect("printed text");
    assert!(report.contains("whose bytes were destroyed"), "{report}");

    // Forgetting twice is a no-op.
    let again = out(
        &directory,
        &["forget", &digest_in(&first), "notes.md", "--lines", "2"],
    );
    assert!(again.contains("already forgotten"), "{again}");

    // And the folder still records: nothing about the working copy changed.
    write(&directory, "notes.md", "keep this line\nnew work\n");
    let recorded = out(&directory, &["record", "-m", "Carrying on"]);
    assert!(recorded.contains("recorded "), "{recorded}");
}

#[test]
fn a_dry_run_prints_the_loss_and_destroys_nothing() {
    let directory = scratch("dry-run");
    assert!(run(&directory, &["init"]).status.success());
    write(&directory, "notes.md", "one\ntwo\n");
    let first = out(&directory, &["record", "-m", "Start"]);

    let said = out(
        &directory,
        &[
            "forget",
            &digest_in(&first),
            "notes.md",
            "--lines",
            "2",
            "--dry-run",
        ],
    );
    assert!(said.contains("would write"), "{said}");
    assert!(said.contains("would destroy"), "{said}");
    assert!(contains(&store_bytes(&directory), "two"));
    assert_eq!(out(&directory, &["cat", "head", "notes.md"]), "one\ntwo\n");
}

/// One revision recorded from the folder as it stands.
fn record_folder(
    store: &mut Store,
    base: &Path,
    parents: Vec<RevisionId>,
    message: &str,
) -> historica::record::Recorded {
    let mut platform = Platform;
    let working = Working::read(base, store.skipped()).expect("the folder");
    record(
        store,
        &working,
        &Recording {
            parents,
            author: "Adam Harris <adam@example.com>".to_owned(),
            when: platform.now().expect("a clock"),
            message: message.to_owned(),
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
}

#[test]
fn a_redaction_changes_no_merge_result_except_at_the_forgotten_items() {
    // The claim decision 0014 says is worth holding the implementation to:
    // same bytes outside the forgotten runs, same attribution of every
    // surviving item to the revision that wrote it.
    let base = scratch("merge");
    let mut store = Store::init(base.join("history")).expect("a new store");

    fs::write(base.join("notes.md"), "a\nb\nc\n").expect("a file");
    let root = record_folder(&mut store, &base, Vec::new(), "Root");
    fs::write(base.join("notes.md"), "a\nb\nleft one\nleft two\nc\n").expect("a file");
    let left = record_folder(&mut store, &base, vec![root.revision], "Left");
    fs::write(base.join("notes.md"), "a\nright\nb\nc\n").expect("a file");
    let right = record_folder(&mut store, &base, vec![root.revision], "Right");

    let file = *root.plan.added.keys().next().expect("the file");
    let heads = [left.revision, right.revision];
    let before = store
        .merged_content_of(&heads, &file)
        .expect("a merge before forgetting");

    // Forget `left one`, which sits at line 4 of the file at `left`.
    assert_eq!(
        store
            .content(&left.revision, &file)
            .expect("content at left")
            .text(),
        "a\nb\nleft one\nleft two\nc\n"
    );
    let plan = store
        .forget(&Forgetting {
            revision: left.revision,
            file,
            extent: Extent::Lines { first: 3, last: 3 },
        })
        .expect("forgetting");
    assert!(!plan.is_empty());

    let store = Store::open(store.root()).expect("reopening the redacted store");
    let after = store
        .merged_content_of(&heads, &file)
        .expect("a merge after forgetting");

    // Attribution is untouched, and so is every item outside the span.
    assert_eq!(before.origins, after.origins);
    assert_eq!(before.contested, after.contested);
    assert_eq!(before.state.len(), after.state.len());
    let mut differing = Vec::new();
    for (position, (was, is)) in before
        .state
        .items()
        .iter()
        .zip(after.state.items())
        .enumerate()
    {
        if was == is {
            continue;
        }
        assert!(
            is.forgotten,
            "item {position} changed without being forgotten"
        );
        assert_eq!(was.terminated, is.terminated, "shape moved at {position}");
        differing.push(was.text.clone());
    }
    assert_eq!(differing, vec!["left one".to_owned()]);

    // `check` accepts the redacted store, with the redaction as a note.
    let report = Store::check(store.root());
    assert!(report.is_ok());
    assert!(
        report
            .notes()
            .any(|finding| matches!(finding, Finding::Forgotten { .. }))
    );
}

#[test]
fn two_forgetting_documents_union_to_the_more_forgotten_result_either_way() {
    // Decision 0014: an item is forgotten if any held forgetting document
    // forgets it. Order-independent, and never less thorough than the most
    // thorough redaction that has arrived.
    let original = OperationDocument::parse(b"historica\n\ninsert 0\n+one\n+two\n+three\n")
        .expect("a document");
    let target = original.id();

    let mut narrow = original.clone();
    narrow.forgets = Some(target);
    narrow.operations[0].items[1] = narrow.operations[0].items[1].forgetting();
    let mut wide = original.clone();
    wide.forgets = Some(target);
    wide.operations[0].items[1] = wide.operations[0].items[1].forgetting();
    wide.operations[0].items[2] = wide.operations[0].items[2].forgetting();

    let one_way = stand_in(None, &[&narrow, &wide]).expect("a stand-in");
    let other_way = stand_in(None, &[&wide, &narrow]).expect("a stand-in");
    assert_eq!(one_way.operations, other_way.operations);
    assert!(one_way.operations[0].items[1].forgotten);
    assert!(one_way.operations[0].items[2].forgotten);
    assert!(!one_way.operations[0].items[0].forgotten);

    // With the original resurrected by sync, the redaction still wins.
    let over_original = stand_in(Some(&original), &[&wide]).expect("a stand-in");
    assert!(over_original.operations[0].items[2].forgotten);
    assert_eq!(over_original.operations[0].items[0].text, "one");
}

#[test]
fn a_forgetting_document_round_trips() {
    let bytes = b"historica\nforgets 6397b3a4b3b8abd444da81f2f731dd67c4f5bcea5dc03c4e8141783d1f1b4c53\n\ndelete 3 1\n-Nothing here chooses a document syntax yet.\ninsert 4\n\\ forgotten\n\\ forgotten\n";
    let document = OperationDocument::parse(bytes).expect("decision 0014's own example");
    assert!(document.forgets.is_some());
    assert!(
        document.operations[1]
            .items
            .iter()
            .all(|item| item.forgotten)
    );
    assert!(!document.operations[0].items[0].forgotten);
    assert_eq!(document.write(), bytes.to_vec());
}

#[test]
fn the_header_states_the_format_and_forgetting_never_moves_it() {
    let directory = scratch("version");
    assert!(run(&directory, &["init"]).status.success());
    let header = || {
        fs::read_to_string(directory.join("history/historica.txt"))
            .expect("the header")
            .lines()
            .next()
            .expect("a format line")
            .to_owned()
    };
    assert_eq!(header(), "historica");

    write(&directory, "notes.md", "one\ntwo\n");
    let first = out(&directory, &["record", "-m", "Start"]);
    write(&directory, "notes.md", "one\ntwo\nthree\n");
    out(&directory, &["record", "-m", "More"]);
    out(
        &directory,
        &["forget", &digest_in(&first), "notes.md", "--lines", "2"],
    );
    assert_eq!(header(), "historica", "one spelling, before and after");
}

/// The binary file `write` cannot make: decision 0017 sniffs a file's kind
/// once, at `add`, and NUL is the byte that decides it.
fn write_bytes(directory: &Path, path: &str, bytes: &[u8]) {
    fs::write(directory.join(path), bytes).expect("writing a file");
}

/// Where one file in `operations/` sits, found by walking for its name.
fn filed(directory: &Path, name: &str) -> PathBuf {
    let operations = directory.join("history/operations");
    let mut pending = vec![operations.clone()];
    while let Some(next) = pending.pop() {
        for entry in fs::read_dir(&next)
            .expect("a directory")
            .filter_map(Result::ok)
        {
            let path = entry.path();
            if path.is_dir() {
                pending.push(path);
            } else if path.file_name().and_then(|found| found.to_str()) == Some(name) {
                return path;
            }
        }
    }
    panic!("no file called {name} under `operations/`");
}

#[test]
fn forgetting_a_payload_destroys_it_whole_and_says_how_much_there_was() {
    let directory = scratch("payload");
    assert!(run(&directory, &["init"]).status.success());
    write_bytes(
        &directory,
        "photo.png",
        b"\x89PNG\x00the secret picture\x00",
    );
    write(&directory, "notes.md", "the entry it belongs to\n");
    let first = out(&directory, &["record", "-m", "Start a journal"]);

    let said = out(&directory, &["forget", &digest_in(&first), "photo.png"]);
    assert!(said.contains("wrote a forgetting document"), "{said}");
    assert!(said.contains("destroyed history/"), "{said}");
    assert!(said.contains("only the content is destroyed"), "{said}");

    // The bytes are gone from the store, and the entry beside them is not.
    assert!(!contains(&store_bytes(&directory), "the secret picture"));
    assert!(contains(
        &store_bytes(&directory),
        "the entry it belongs to"
    ));

    // What stands where the payload was: a document at the payload's own
    // name, so a person opening the revision's folder finds an answer rather
    // than an absence.
    let stood = fs::read_to_string(filed(&directory, "photo.png.ops.txt"))
        .expect("the stand-in, filed where the payload was");
    assert!(stood.starts_with("historica\nforgets "), "{stood}");
    assert!(stood.ends_with("\nlength 24\n"), "{stood}");

    // A person asking for the file is told what became of it, and how much of
    // it there was — never that it has not arrived yet.
    let refused = run(&directory, &["cat", &digest_in(&first), "photo.png"]);
    assert!(!refused.status.success());
    let why = String::from_utf8(refused.stderr).expect("printed text");
    assert!(why.contains("was forgotten"), "{why}");
    assert!(why.contains("24 bytes destroyed"), "{why}");

    // A forgotten store passes `check`, and the note says destroyed rather
    // than not yet delivered — decision 0044's `bytes` branch, which said in
    // as many words that it was waiting for this.
    let checked = run(&directory, &["check"]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stdout)
    );
    let report = String::from_utf8(checked.stdout).expect("printed text");
    assert!(report.contains("whose bytes were destroyed"), "{report}");
    assert!(!report.contains("may not have arrived"), "{report}");

    // Forgetting twice is a no-op, here as for lines: every quote of a
    // payload is its digest, so one destruction covered all of them.
    let again = out(&directory, &["forget", &digest_in(&first), "photo.png"]);
    assert!(again.contains("already forgotten"), "{again}");
}

#[test]
fn the_two_extents_are_refused_of_the_wrong_kind_of_file() {
    let directory = scratch("extents");
    assert!(run(&directory, &["init"]).status.success());
    write_bytes(&directory, "photo.png", b"\x89PNG\x00picture\x00");
    write(&directory, "notes.md", "one\ntwo\nthree\n");
    let first = out(&directory, &["record", "-m", "Start"]);
    let at = digest_in(&first);

    // Decision 0017 fixed each file's kind when it was added, so neither
    // refusal is a guess about content — and each names the spelling that
    // would have worked.
    let span_of_bytes = run(&directory, &["forget", &at, "photo.png", "--lines", "1"]);
    assert!(!span_of_bytes.status.success());
    let why = String::from_utf8(span_of_bytes.stderr).expect("printed text");
    assert!(why.contains("bytes rather than lines"), "{why}");

    let whole_of_lines = run(&directory, &["forget", &at, "notes.md"]);
    assert!(!whole_of_lines.status.success());
    let why = String::from_utf8(whole_of_lines.stderr).expect("printed text");
    assert!(why.contains("lines rather than bytes"), "{why}");
    assert!(why.contains("--lines 1..3"), "{why}");
}

#[test]
fn each_version_of_a_file_of_bytes_is_forgotten_on_its_own() {
    let directory = scratch("versions");
    assert!(run(&directory, &["init"]).status.success());
    write_bytes(&directory, "photo.png", b"\x89PNG\x00first picture\x00");
    let first = out(&directory, &["record", "-m", "Start"]);
    write_bytes(&directory, "photo.png", b"\x89PNG\x00second picture\x00");
    out(&directory, &["record", "-m", "Crop"]);

    // A file of bytes is replaced whole, so each version is its own payload
    // under its own digest. Forgetting one is not forgetting the file, and
    // the command that leaves the rest legible says so.
    let said = out(&directory, &["forget", &digest_in(&first), "photo.png"]);
    assert!(
        said.contains("1 other version elsewhere in its history"),
        "{said}"
    );
    assert!(!contains(&store_bytes(&directory), "first picture"));
    assert!(contains(&store_bytes(&directory), "second picture"));

    let said = out(&directory, &["forget", "head", "photo.png"]);
    assert!(!said.contains("other version"), "{said}");
    assert!(!contains(&store_bytes(&directory), "second picture"));
    assert!(run(&directory, &["check"]).status.success());
}

/// Decision 0023 has an amendment mint its own items for what its
/// predecessor's folder said, so forgetting lines at the amendment leaves the
/// superseded revision's copy of the same text legible until `prune`. That
/// is the per-item rule as written, and `forget` says so rather than leaving
/// a person to assume the text is gone.
#[test]
fn forgetting_at_an_amendment_names_the_predecessor_still_holding_the_text() {
    let directory = scratch("amended");
    assert!(run(&directory, &["init"]).status.success());
    write(&directory, "f.txt", "a\nsecret\n");
    let first = digest_in(&out(&directory, &["record", "-m", "x"]));
    write(&directory, "f.txt", "a\nsecret\nmore\n");
    out(&directory, &["amend"]);

    let planned = out(
        &directory,
        &["forget", "head", "f.txt", "--lines", "2", "--dry-run"],
    );
    let said = out(&directory, &["forget", "head", "f.txt", "--lines", "2"]);
    for said in [&planned, &said] {
        assert!(
            said.contains(&format!("{} still holds", &first[..12])),
            "{said}"
        );
        assert!(said.contains("supersedes"), "{said}");
    }

    // What the note describes: the predecessor still prints the text.
    let cat = out(&directory, &["cat", &first, "f.txt"]);
    assert_eq!(cat, "a\nsecret\n");

    // Forgetting it there too, as the note says, takes it, and a forget at
    // the head again has nothing left to name.
    out(&directory, &["forget", &first, "f.txt", "--lines", "2"]);
    assert!(!contains(&store_bytes(&directory), "secret"));
    let again = out(&directory, &["forget", "head", "f.txt", "--lines", "2"]);
    assert!(!again.contains("still holds"), "{again}");
    assert!(run(&directory, &["check"]).status.success());
}

/// An amendment that left a file alone shares its items with its
/// predecessor, so one forget destroys both copies and there is nothing to
/// name.
#[test]
fn forgetting_where_the_amendment_left_the_file_alone_names_nothing() {
    let directory = scratch("amended-elsewhere");
    assert!(run(&directory, &["init"]).status.success());
    write(&directory, "f.txt", "a\nsecret\n");
    write(&directory, "g.txt", "one\n");
    out(&directory, &["record", "-m", "x"]);
    write(&directory, "g.txt", "one\ntwo\n");
    out(&directory, &["amend"]);

    let said = out(&directory, &["forget", "head", "f.txt", "--lines", "2"]);
    assert!(!said.contains("still holds"), "{said}");
    assert!(!contains(&store_bytes(&directory), "secret"));
}

/// Every file under `from`, copied to the same place under `to`.
fn copy_tree(from: &Path, to: &Path) {
    fs::create_dir_all(to).expect("a directory to copy into");
    for entry in fs::read_dir(from)
        .expect("a directory")
        .filter_map(Result::ok)
    {
        let path = entry.path();
        let target = to.join(entry.file_name());
        if path.is_dir() {
            copy_tree(&path, &target);
        } else {
            fs::copy(&path, &target).expect("copying a file");
        }
    }
}

/// Every file under `from` that `to` does not hold, copied across as a sync
/// that copies files would bring it.
fn copy_new(from: &Path, to: &Path) {
    for entry in fs::read_dir(from)
        .expect("a directory")
        .filter_map(Result::ok)
    {
        let path = entry.path();
        let target = to.join(entry.file_name());
        if path.is_dir() {
            fs::create_dir_all(&target).expect("a directory to copy into");
            copy_new(&path, &target);
        } else if !target.exists() {
            fs::copy(&path, &target).expect("copying a file");
        }
    }
}

/// Everything the command line keeps for the store in `directory`.
fn empty_cache(directory: &Path) {
    let _ = fs::remove_dir_all(cache_of(directory));
}

/// Decisions 0014 and 0050: a stand-in a sync brings in beside the
/// resolution it forgets is applied on every reading, as an operation
/// document's is. Cataloguing read every resolution as forgetting nothing,
/// so only a scan found the stand-in, and `diff head` read the merge once
/// before its scan and once after it.
#[test]
fn a_stand_in_beside_a_held_resolution_is_read_on_every_reading() {
    let base = scratch("resolution-beside");
    let here = folder(base.join("here"));
    fs::create_dir_all(&here).expect("a repository");
    assert!(run(&here, &["init"]).status.success());
    write(&here, "f.md", "a\nb\n");
    write(&here, "notes.md", "one\n");
    let first = digest_in(&out(&here, &["record", "-m", "first"]));
    write(&here, "f.md", "a\nb\nL\n");
    let left = digest_in(&out(&here, &["record", "-m", "left"]));
    write(&here, "f.md", "R\na\nb\n");
    let right = digest_in(&out(&here, &["record", "--onto", &first, "-m", "right"]));
    // The merge's resolution inserts `L` itself, which is what gives it a
    // stand-in of its own when `L` is forgotten.
    write(&here, "f.md", "L\nR\na\nb\n");
    let merged = digest_in(&out(
        &here,
        &[
            "record", "--merge", &left, "--merge", &right, "-m", "merged",
        ],
    ));
    write(&here, "notes.md", "two\n");
    let after = digest_in(&out(&here, &["record", "-m", "after"]));

    // Forgotten in a copy, and the copy's new files brought back beside the
    // originals they forget.
    let elsewhere = folder(base.join("elsewhere"));
    copy_tree(&here, &elsewhere);
    out(&elsewhere, &["forget", &left, "f.md", "--lines", "3"]);
    copy_new(
        &elsewhere.join("history/operations"),
        &here.join("history/operations"),
    );
    empty_cache(&here);

    let redacted = "\\ forgotten\nR\na\nb\n";
    let diffed = out(&here, &["diff", "head"]);
    assert!(!diffed.contains("f.md"), "{diffed}");
    assert!(diffed.contains("notes.md"), "{diffed}");
    assert_eq!(out(&here, &["cat", &merged, "f.md"]), redacted);
    assert_eq!(out(&here, &["cat", &after, "f.md"]), redacted);
    assert_eq!(out(&here, &["diff", &after, "f.md"]), "nothing differs\n");

    // An offer is the same pass, and its fourth field is how a fetcher
    // learns what to destroy: both stand-ins say what they forget.
    let offered = out(&here, &["offer", "."]);
    let forgetting = offered
        .lines()
        .filter(|line| line.starts_with("operation "))
        .filter(|line| line.split(' ').nth(2) != Some("-"))
        .count();
    assert_eq!(forgetting, 2, "{offered}");

    // A catalogue in `cache/` that says the resolution's stand-in forgets
    // nothing, as one a pass wrote before this was fixed does, is not
    // believed about it.
    let catalogue = cache_of(&here).join("operations.txt");
    let held = fs::read_to_string(&catalogue).expect("the catalogue the reads kept");
    let mut old = String::from("historica-catalogue-1\n");
    for line in held.lines().skip(1) {
        let mut fields = line.splitn(3, ' ');
        let (id, forgets, path) = (
            fields.next().expect("a digest"),
            fields.next().expect("what it forgets"),
            fields.next().expect("a path"),
        );
        let bytes = fs::read(here.join("history").join(path)).expect("a catalogued file");
        let forgets = if historica::format::is_resolution(&bytes) {
            "-"
        } else {
            forgets
        };
        old.push_str(&format!("{id} {forgets} {path}\n"));
    }
    fs::write(&catalogue, old).expect("an older catalogue");
    assert_eq!(out(&here, &["cat", &merged, "f.md"]), redacted);
    let diffed = out(&here, &["diff", "head"]);
    assert!(!diffed.contains("f.md"), "{diffed}");
}

/// A store with twenty revisions of `f.md` after the one that wrote
/// `secret`, and the file read at the last, which is long enough a walk for
/// the reader to keep the state it found in `cache/`. The first revision and
/// the last.
fn a_long_history_read_once(directory: &Path) -> (String, String) {
    fs::create_dir_all(directory).expect("a repository");
    assert!(run(directory, &["init"]).status.success());
    write(directory, "f.md", "secret\nv0\n");
    let first = digest_in(&out(directory, &["record", "-m", "first"]));
    let mut last = first.clone();
    for edit in 1..=20 {
        write(directory, "f.md", &format!("secret\nv{edit}\n"));
        last = digest_in(&out(directory, &["record", "-m", &format!("edit {edit}")]));
    }
    assert_eq!(out(directory, &["cat", &last, "f.md"]), "secret\nv20\n");
    let states = fs::read_dir(cache_of(directory))
        .expect("the cache")
        .filter_map(Result::ok)
        .filter(|entry| {
            entry
                .file_name()
                .to_string_lossy()
                .parse::<RevisionId>()
                .is_ok()
        })
        .count();
    assert_ne!(
        states, 0,
        "the reading kept no state, so this tests nothing"
    );
    (first, last)
}

/// Decision 0014: `receive` destroys an original a forgetting document it
/// brings forgets, and what `cache/` derived from those bytes goes with
/// them. A state is found by the digest the unredacted document states, so
/// one kept from before was read in place of the redaction.
#[test]
fn receiving_a_forget_takes_no_state_kept_from_before_it() {
    let base = scratch("receive-states");
    let here = folder(base.join("here"));
    let (first, last) = a_long_history_read_once(&here);
    let elsewhere = folder(base.join("elsewhere"));
    copy_tree(&here, &elsewhere);
    out(&elsewhere, &["forget", &first, "f.md", "--lines", "1"]);

    let received = out(&here, &["receive", &elsewhere.to_string_lossy()]);
    assert!(
        received.contains("destroyed 1 forgotten originals"),
        "{received}"
    );
    assert_eq!(out(&here, &["cat", &last, "f.md"]), "\\ forgotten\nv20\n");
    assert!(!contains(&store_bytes(&here), "secret"));
}

/// Decisions 0003 and 0014: a sync that copies files and deletes nothing
/// brings a forgetting document in beside the original it forgets. The pass
/// that first catalogues it clears the states `cache/` kept before it came,
/// or the reader goes on taking one of them in place of the redaction — and
/// the catalogue it writes back would stop any later pass seeing it arrive.
#[test]
fn a_forget_a_sync_brings_takes_no_state_kept_from_before_it() {
    let base = scratch("sync-states");
    let here = folder(base.join("here"));
    let (first, last) = a_long_history_read_once(&here);
    copy_tree(&cache_of(&here), &base.join("states"));
    let elsewhere = folder(base.join("elsewhere"));
    copy_tree(&here, &elsewhere);
    out(&elsewhere, &["forget", &first, "f.md", "--lines", "1"]);
    copy_new(
        &elsewhere.join("history/operations"),
        &here.join("history/operations"),
    );

    // `offer` lists the directory by the pass, taking `cache/`'s catalogue
    // for what it already accounts for.
    out(&here, &["offer", "."]);
    assert_eq!(out(&here, &["cat", &last, "f.md"]), "\\ forgotten\nv20\n");

    // A pass with no catalogue held cannot tell which forgetting documents
    // are new, so it takes every one as new: the state from before the sync,
    // put back, goes again.
    let catalogue = cache_of(&here).join("operations.txt");
    let held = fs::read_to_string(&catalogue).expect("the catalogue");
    copy_new(&base.join("states"), &cache_of(&here));
    fs::write(&catalogue, "historica-catalogue-1\n").expect("a catalogue from another version");
    out(&here, &["offer", "."]);
    assert_eq!(out(&here, &["cat", &last, "f.md"]), "\\ forgotten\nv20\n");
    assert_eq!(fs::read_to_string(&catalogue).expect("the catalogue"), held);
}

/// Decision 0079: a forgetting document a sync brings in beside the original
/// it forgets is read by the first reader after it arrives — a reader that
/// takes its held catalogue as it stands, with no `offer`, no miss, and the
/// cache exactly as the last command left it. `forget` files an operation
/// document's stand-in at the top of `operations/` under its digest, and a
/// payload's beside the payload, and a sync puts each where `forget` did.
#[test]
fn a_forget_a_sync_brings_is_read_by_the_first_reader_after_it() {
    let base = scratch("sync-reader");
    let here = folder(base.join("here"));
    assert!(run(&here, &["init"]).status.success());
    write(&here, "f.md", "secret\nv0\n");
    write_bytes(&here, "photo.png", b"\x89PNG\x00the secret picture\x00");
    let first = digest_in(&out(&here, &["record", "-m", "first"]));
    write(&here, "f.md", "secret\nv1\n");
    out(&here, &["record", "-m", "second"]);
    assert_eq!(out(&here, &["cat", "head", "f.md"]), "secret\nv1\n");
    assert!(run(&here, &["cat", &first, "photo.png"]).status.success());
    assert!(
        cache_of(&here).join("operations.txt").exists(),
        "no catalogue was kept, so this tests nothing"
    );

    let elsewhere = folder(base.join("elsewhere"));
    copy_tree(&here, &elsewhere);
    out(&elsewhere, &["forget", &first, "f.md", "--lines", "1"]);
    out(&elsewhere, &["forget", &first, "photo.png"]);
    copy_new(
        &elsewhere.join("history/operations"),
        &here.join("history/operations"),
    );
    // The originals are still here, beside what forgets them.
    assert!(contains(&store_bytes(&here), "the secret picture"));

    assert_eq!(out(&here, &["cat", "head", "f.md"]), "\\ forgotten\nv1\n");
    let refused = run(&here, &["cat", &first, "photo.png"]);
    assert!(!refused.status.success());
    let why = String::from_utf8(refused.stderr).expect("printed text");
    assert!(why.contains("was forgotten"), "{why}");

    // Caught up by the look rather than the pass: the kept catalogue now
    // names the stand-in, so the next reader need not read it again.
    let catalogue =
        fs::read_to_string(cache_of(&here).join("operations.txt")).expect("the catalogue");
    let stood = catalogue
        .lines()
        .skip(1)
        .filter(|line| line.split(' ').nth(1) != Some("-"))
        .count();
    assert_eq!(stood, 1, "{catalogue}");
    assert_eq!(out(&here, &["cat", "head", "f.md"]), "\\ forgotten\nv1\n");

    // `check` still reports the originals, which the store has not complied
    // with: a reader shows the redaction, and `forget` run again destroys them.
    let report = out(&here, &["check"]);
    assert_eq!(report.matches("here again").count(), 2, "{report}");
}

/// Decision 0079's look at the top of `operations/`, over a stand-in `forget`
/// filed there under the digest of the payload it forgets — which is where it
/// files one for bytes a `receive` brought, since those sit under their own
/// digest. Catalogued once, it is left alone: a reader that took it for
/// something newly arrived would clear the cache and rewrite the catalogue on
/// every command after.
#[test]
fn a_stand_in_filed_under_what_it_forgets_is_read_at_the_top_once() {
    let base = scratch("top-stand-in");
    let origin = folder(base.join("origin"));
    assert!(run(&origin, &["init"]).status.success());
    write(&origin, "f.md", "one\ntwo\n");
    write_bytes(&origin, "photo.png", b"\x89PNG\x00the secret picture\x00");
    out(&origin, &["record", "-m", "first"]);

    let here = folder(base.join("here"));
    assert!(run(&here, &["init"]).status.success());
    out(&here, &["receive", &origin.to_string_lossy()]);
    out(&here, &["forget", "head", "photo.png"]);
    let top = fs::read_dir(here.join("history/operations"))
        .expect("operations/")
        .filter_map(Result::ok)
        .filter(|entry| entry.path().is_file())
        .count();
    assert!(top > 0, "nothing sits at the top, so this tests nothing");

    out(&here, &["cat", "head", "f.md"]);
    let planted =
        cache_of(&here).join(historica::format::digest(b"a state kept earlier").to_string());
    fs::write(&planted, "kept").expect("a cache entry");
    out(&here, &["cat", "head", "f.md"]);
    out(&here, &["cat", "head", "f.md"]);
    assert!(
        planted.exists(),
        "a reader cleared the cache for nothing new"
    );
}

/// A payload a receive or a fetch filed under its digest is forgotten into a
/// store `check` still passes: the stand-in's name cannot be the payload's
/// digest with a suffix, because that name claims a digest the stand-in's
/// bytes are not.
#[test]
fn a_payload_filed_under_its_digest_is_forgotten_under_a_name_that_is_true() {
    let base = scratch("digest-filed");
    let origin = folder(base.join("origin"));
    assert!(run(&origin, &["init"]).status.success());
    write(&origin, "f.md", "one\n");
    write_bytes(&origin, "photo.png", b"\x89PNG\x00the secret picture\x00");
    out(&origin, &["record", "-m", "first"]);

    let here = folder(base.join("here"));
    assert!(run(&here, &["init"]).status.success());
    out(&here, &["receive", &origin.to_string_lossy()]);
    let picture = historica::format::digest(b"\x89PNG\x00the secret picture\x00");
    assert!(
        here.join(format!("history/operations/{picture}")).is_file(),
        "the payload is not filed under its digest, so this tests nothing"
    );
    out(&here, &["forget", "head", "photo.png"]);

    let lying = here.join(format!("history/operations/{picture}.ops.txt"));
    assert!(!lying.exists(), "the stand-in claims the payload's digest");
    let checked = run(&here, &["check"]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stdout)
    );

    // A store an earlier version left that way: `check` names the lie and
    // `arrange` gives the stand-in its own digest.
    let stand_in = filed(&here, &format!("{}.ops.txt", stand_in_digest(&here)));
    fs::rename(&stand_in, &lying).expect("the name an earlier forget gave it");
    let checked = run(&here, &["check"]);
    assert!(!checked.status.success(), "a false name passed `check`");
    let said = String::from_utf8_lossy(&checked.stdout);
    assert!(
        said.contains("`arrange` gives the file a true one"),
        "{said}"
    );
    out(&here, &["arrange"]);
    let checked = run(&here, &["check"]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stdout)
    );
    assert!(stand_in.exists(), "the stand-in went somewhere else");
}

/// The digest of the one forgetting document in a store.
fn stand_in_digest(directory: &Path) -> RevisionId {
    let operations = directory.join("history/operations");
    fs::read_dir(&operations)
        .expect("operations/")
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| path.is_file())
        .find_map(|path| {
            let bytes = fs::read(&path).ok()?;
            bytes
                .starts_with(b"historica\nforgets ")
                .then(|| historica::format::digest(&bytes))
        })
        .expect("a forgetting document at the top of `operations/`")
}
