//! Decision 0081's promise: the statement index changes the time a content
//! question takes and never its answer.
//!
//! Every hand-written corpus store holding files, and a generated history
//! with branches and merges in it, asked for every file at every revision
//! twice — once as a reader asks, taking the index, and once as `check`
//! asks, walking every step — with nothing kept between, so the only
//! difference is the index.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use crate::core::{FileId, RevisionId};
use crate::fs::{Disk, Filesystem as _};
use crate::record::{Clock as _, Platform, Recording, Restriction, record};
use crate::working::Working;

use super::{Caching, Store};

/// A directory of its own for one store, made through the library's own
/// filesystem: decision 0025 keeps `std::fs` out of this crate, its tests
/// included. It is removed when the test lets it go.
struct Scratch(PathBuf);

impl Scratch {
    fn new(name: &str) -> Scratch {
        let moment = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |since| since.as_nanos());
        let path = std::env::temp_dir().join(format!(
            "historica-stating-{name}-{}-{moment}",
            std::process::id()
        ));
        Disk.create_directory(&path).expect("a scratch directory");
        Scratch(path)
    }
}

impl std::ops::Deref for Scratch {
    type Target = Path;
    fn deref(&self) -> &Path {
        &self.0
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        fn remove(path: &Path) {
            for entry in Disk.entries(path).unwrap_or_default() {
                if entry.kind.is_directory() {
                    remove(&entry.path);
                } else {
                    let _ = Disk.remove_file(&entry.path);
                }
            }
            let _ = Disk.remove_directory(path);
        }
        remove(&self.0);
    }
}

/// A corpus directory's files, copied into a store under the names they have.
///
/// `prefix` is where a MANIFEST's names sit inside the store: nothing for a
/// corpus whose MANIFEST names `revisions/…` and `operations/…`.
fn from_corpus(name: &str, parts: &[(&str, &str)]) -> (Scratch, Store) {
    let scratch = Scratch::new(name);
    let root = scratch.join("history");
    Store::init(&root).expect("a new store");
    let corpus = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/corpus");
    for (directory, prefix) in parts {
        let manifest = String::from_utf8(
            Disk.read(&corpus.join(directory).join("MANIFEST"))
                .expect("a MANIFEST"),
        )
        .expect("text");
        for line in manifest.lines().filter(|line| !line.trim().is_empty()) {
            let (_, file) = line.split_once("  ").expect("`<digest>  <name>`");
            if ["invalid/", "states/", "forgotten/"]
                .iter()
                .any(|skipped| file.starts_with(skipped))
            {
                continue;
            }
            let to = root.join(prefix).join(file);
            Disk.create_directory(to.parent().expect("a directory"))
                .expect("a directory");
            let bytes = Disk
                .read(&corpus.join(directory).join(file))
                .expect("a corpus file");
            Disk.write(&to, &bytes).expect("copying a corpus file");
        }
    }
    (scratch, Store::open(&root).expect("the corpus as a store"))
}

/// Every file any revision mentions.
fn files(store: &Store) -> BTreeSet<FileId> {
    let mut files = BTreeSet::new();
    for (_, document) in store.documents().expect("every document") {
        files.extend(document.added.keys());
        files.extend(document.edited.keys());
        files.extend(document.text.keys());
    }
    files
}

/// Every file at every revision, asked both ways.
fn answers_alike(name: &str, store: &Store) {
    let revisions: Vec<RevisionId> = store.revisions().map(|(id, _)| *id).collect();
    let files = files(store);
    let mut stated_digests = 0;
    assert!(
        !files.is_empty() && !revisions.is_empty(),
        "{name}: nothing to ask of {} revisions and {} files",
        revisions.len(),
        files.len()
    );
    for revision in &revisions {
        for file in &files {
            let taken = store.content_of_with(revision, file, Caching::Take);
            let walked = store.content_of_with(revision, file, Caching::Replay);
            match (&taken, &walked) {
                (Ok(taken), Ok(walked)) => {
                    assert_eq!(
                        taken.as_ref().map(|state| state.text()),
                        walked.as_ref().map(|state| state.text()),
                        "{file} at {revision}"
                    );
                    // Where the survey's comparison is one lookup, it is the
                    // digest of what materialising gives.
                    if let Ok(Some(stated)) = store.stated_digest(revision, file) {
                        assert_eq!(
                            Some(stated),
                            walked.as_ref().map(|state| state.digest()),
                            "the digest stated for {file} at {revision}"
                        );
                        stated_digests += 1;
                    }
                }
                (Err(taken), Err(walked)) => assert_eq!(
                    taken.to_string(),
                    walked.to_string(),
                    "{file} at {revision}"
                ),
                _ => panic!("{file} at {revision}: {taken:?} against {walked:?}"),
            }
        }
    }
    assert_ne!(
        stated_digests, 0,
        "{name}: no digest was stated, so none was checked"
    );
}

#[test]
fn the_corpus_answers_alike_with_the_index_and_without() {
    for (name, parts) in [
        ("merged", &[("merged", "")][..]),
        ("tree", &[("tree", "")][..]),
        ("links", &[("links", "")][..]),
        ("modes", &[("modes", "")][..]),
        ("whole", &[("whole", "")][..]),
    ] {
        let (_scratch, store) = from_corpus(name, parts);
        answers_alike(name, &store);
    }
}

/// Every file at every revision, asked of a store that may hold next to
/// nothing between one question and the next, against one that holds all it
/// reads. What a bound lets go of is read again, and never missed.
fn bounded_alike(name: &str, root: &Path) {
    let whole = Store::open(root).expect("a store");
    let revisions: Vec<RevisionId> = whole.revisions().map(|(id, _)| *id).collect();
    for most in [0, 200, 4096] {
        let bounded = Store::open(root).expect("a store").holding(most);
        for revision in &revisions {
            for file in &files(&whole) {
                let told = |store: &Store| {
                    store
                        .content_of_with(revision, file, Caching::Take)
                        .map(|state| state.map(|state| state.text()))
                        .map_err(|error| error.to_string())
                };
                assert_eq!(
                    told(&bounded),
                    told(&whole),
                    "{name}: {file} at {revision}, holding {most}"
                );
                assert!(bounded.states.borrow().width <= most);
            }
        }
        let read = bounded.read.borrow();
        assert!(
            read.operations.len() + read.resolutions.len() <= 1 || read.width <= most,
            "{name}: {} bytes of documents held, of {most}",
            read.width
        );
    }
}

#[test]
fn the_corpus_answers_alike_however_little_is_held() {
    for name in ["merged", "tree", "links", "modes", "whole"] {
        let (_scratch, store) = from_corpus(name, &[(name, "")]);
        bounded_alike(name, store.root());
    }
}

/// One revision recorded from the folder as it stands.
fn recorded(
    store: &mut Store,
    folder: &Path,
    parents: Vec<RevisionId>,
    message: &str,
) -> RevisionId {
    let mut platform = Platform;
    let working = Working::read(folder, store.skipped()).expect("the folder");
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
    .revision
}

/// Branches that each edit some files and leave others, merges that join
/// them — resolving where they differ and not where they agree — and files
/// nothing touches after the root, which is where the index goes furthest.
#[test]
fn a_history_with_branches_and_merges_answers_alike() {
    let folder = Scratch::new("branches");
    let mut store = Store::init(folder.join("history")).expect("a new store");
    let write = |name: &str, text: &str| {
        Disk.write(&folder.join(name), text.as_bytes())
            .expect("a file");
    };
    for file in ["a", "b", "c", "d"] {
        write(&format!("{file}.md"), &format!("{file} one\n{file} two\n"));
    }
    let root = recorded(&mut store, &folder, Vec::new(), "root");

    write("a.md", "a one\na two\na left\n");
    let left = recorded(&mut store, &folder, vec![root], "left");
    write("b.md", "b one\nb two\nb left\n");
    let left = recorded(&mut store, &folder, vec![left], "left again");

    // The folder as the right branch leaves it, from the root.
    write("a.md", "a one\na two\n");
    write("b.md", "b one\nb two\n");
    write("a.md", "a right\na one\na two\n");
    let right = recorded(&mut store, &folder, vec![root], "right");
    write("c.md", "c one\nc two\nc right\n");
    let right = recorded(&mut store, &folder, vec![right], "right again");

    // Both sides of `a`, the left's `b`, the right's `c`, and `d` untouched.
    write("a.md", "a right\na one\na two\na left\n");
    write("b.md", "b one\nb two\nb left\n");
    let merged = recorded(&mut store, &folder, vec![left, right], "merged");
    write("d.md", "d one\nd two\nd after\n");
    let after = recorded(&mut store, &folder, vec![merged], "after");
    write("b.md", "b one\nb after\n");
    recorded(&mut store, &folder, vec![after], "b again");

    let store = Store::open(store.root()).expect("reopened");
    answers_alike("branches", &store);
    bounded_alike("branches", store.root());
}

/// A `keep` counts into a payload's lines as readily as into a document's,
/// and the catalogue says which of the two a digest is. So a merge that kept
/// lines of a file as it arrived is read from the documents it names, and
/// not by reading every document in `operations/` to learn that the payload
/// is not one of them.
#[test]
fn a_keep_into_a_payload_does_not_read_every_document() {
    let (_scratch, store) = from_corpus("keep-into-a-payload", &[("merged", "")]);
    let payload = crate::format::digest(
        &Disk
            .read(
                &Path::new(env!("CARGO_MANIFEST_DIR"))
                    .join("tests/corpus/merged/operations/01-notes.txt"),
            )
            .expect("the payload"),
    );
    let minted = store.minted(&payload).expect("a payload that reads");
    assert_eq!(
        minted.map(|items| items.len()),
        Some(3),
        "the payload's lines are what a `keep` counts into"
    );
    assert!(
        !store.scanned.get(),
        "the catalogue files this digest as a payload, and that is an answer"
    );
}

#[test]
fn a_single_head_reuses_its_tree_and_a_new_revision_invalidates_it() {
    let folder = Scratch::new("resolved");
    let mut store = Store::init(folder.join("history")).unwrap();
    Disk.write(&folder.join("one"), b"first\n").unwrap();
    Disk.write(&folder.join("two"), b"second\n").unwrap();
    let root = recorded(&mut store, &folder, vec![], "root");
    let first = store.resolved_tree(&[root]).unwrap();
    assert!(std::sync::Arc::ptr_eq(
        &first,
        &store.resolved_tree(&[root]).unwrap()
    ));
    Disk.write(&folder.join("one"), b"changed\n").unwrap();
    let next = recorded(&mut store, &folder, vec![root], "edit");
    assert!(store.resolved.borrow().is_none());
    assert_eq!(
        store.local_text_at_path(&next, "one").unwrap().text(),
        "changed\n"
    );
    assert_eq!(
        store.local_text_at_path(&next, "two").unwrap().text(),
        "second\n"
    );
    assert!(store.local_text_at_path(&next, "absent").is_none());
    assert_eq!(
        *store.resolved_tree(&[next]).unwrap(),
        store.merged_tree(&next).unwrap()
    );
    answers_alike("linear", &store);
}

#[test]
fn batch_hashing_preserves_order_and_reports_errors_in_place() {
    let folder = Scratch::new("digest-batch");
    let small = folder.join("small");
    let large = folder.join("large");
    let missing = folder.join("absent");
    Disk.write(&small, b"small").unwrap();
    Disk.write(&large, &[42; 131073]).unwrap();
    let mut paths = vec![small.as_path(); 260];
    paths[67] = &large;
    paths[140] = &missing;
    let results = Disk.digest_batch(&paths).unwrap();
    assert_eq!(results.len(), paths.len());
    for (path, result) in paths.iter().zip(results) {
        assert_eq!(
            result.map_err(|e| e.kind()),
            crate::fs::digest_of(&Disk, path).map_err(|e| e.kind())
        );
    }
}

/// The file under `operations/` whose bytes are `content`, found by reading.
fn filed_holding(root: &Path, content: &[u8]) -> PathBuf {
    super::payload_files(&Disk, root)
        .expect("a walk")
        .into_iter()
        .find(|path| Disk.read(path).expect("a payload") == content)
        .expect("a payload holding those bytes")
}

/// With nothing kept, a payload is looked for where its writer filed it and
/// believed by the hash of what is read there, so a hint that is wrong costs
/// the search and never the answer.
#[test]
fn a_payload_is_placed_where_its_writer_filed_it() {
    let folder = Scratch::new("hinted");
    let mut store = Store::init(folder.join("history")).unwrap();
    Disk.write(&folder.join("one.md"), b"one\n").unwrap();
    Disk.write(&folder.join("two.md"), b"two\n").unwrap();
    Disk.create_directory(&folder.join("deep")).unwrap();
    Disk.write(&folder.join("deep/three.md"), b"three\n")
        .unwrap();
    recorded(&mut store, &folder, vec![], "root");
    let head = *store.history().tips().iter().next().expect("a head");
    let file_one = store
        .tree(&head)
        .unwrap()
        .entries()
        .find(|(_, entry)| entry.path == "one.md")
        .map(|(file, _)| *file)
        .expect("one.md");
    let root = store.root().to_path_buf();
    let [one, two, three] = [&b"one\n"[..], b"two\n", b"three\n"].map(crate::format::digest);
    let at_one = filed_holding(&root, b"one\n");
    let at_two = filed_holding(&root, b"two\n");

    // Every payload has a hint, at the path it is at.
    let store = Store::open(&root).unwrap();
    let hints = store.payload_hints();
    assert_eq!(hints.len(), 3);
    for (id, content) in [(one, &b"one\n"[..]), (two, b"two\n"), (three, b"three\n")] {
        let filed = store.catalogue().unwrap().at(&id).expect("placed");
        assert_eq!(hints.get(filed.path.as_os_str()), Some(&id));
        assert_eq!(store.payload(&id).unwrap().as_deref(), Some(content));
    }
    assert_eq!(store.stated_digest(&head, &file_one).unwrap(), Some(one));

    // Other bytes at a hinted path are placed by the name and refused by the
    // hash. `check`'s store reads the file and never places them.
    Disk.write(&at_one, b"not one\n").unwrap();
    let store = Store::open(&root).unwrap();
    assert!(store.catalogue().unwrap().at(&one).is_some());
    assert_eq!(store.payload(&one).unwrap(), None);
    // And the comparison `status` makes does not stand on the name.
    assert_eq!(store.stated_digest(&head, &file_one).unwrap(), None);
    assert_eq!(store.payload(&two).unwrap().as_deref(), Some(&b"two\n"[..]));
    let reading = Store::open(&root).unwrap().reading_everything();
    assert!(reading.catalogue().unwrap().at(&one).is_none());

    // The bytes filed somewhere no hint names are found by hashing, and take
    // the entry from the path that only claimed them.
    let moved = root.join(super::OPERATIONS_DIR).join("zz elsewhere");
    Disk.write(&moved, b"one\n").unwrap();
    let store = Store::open(&root).unwrap();
    assert_eq!(
        root.join(store.catalogue().unwrap().at(&one).unwrap().path),
        moved
    );
    assert_eq!(store.payload(&one).unwrap().as_deref(), Some(&b"one\n"[..]));

    // A payload renamed has no hint and is found as it always was.
    let renamed = at_two.with_file_name("renamed");
    Disk.rename(&at_two, &renamed).unwrap();
    let store = Store::open(&root).unwrap();
    assert_eq!(
        root.join(store.catalogue().unwrap().at(&two).unwrap().path),
        renamed
    );
    assert_eq!(store.payload(&two).unwrap().as_deref(), Some(&b"two\n"[..]));
}

/// A stand-in beside a payload is found whether the directory was asked for
/// one name or listed whole, and a listing does not outlive a stand-in this
/// store writes.
#[test]
fn a_stand_in_beside_a_payload_is_found_in_a_listed_directory() {
    let folder = Scratch::new("listed");
    let mut store = Store::init(folder.join("history")).unwrap();
    let names: Vec<String> = (0..8).map(|at| format!("f{at}.md")).collect();
    for name in &names {
        Disk.write(&folder.join(name), format!("{name}\n").as_bytes())
            .unwrap();
    }
    recorded(&mut store, &folder, vec![], "root");
    let root = store.root().to_path_buf();
    let digest_of = |name: &str| crate::format::digest(format!("{name}\n").as_bytes());
    let stand_in = |name: &str| {
        let forgotten = crate::format::ForgottenPayload {
            forgets: digest_of(name),
            length: name.len() + 1,
        };
        let mut beside = filed_holding(&root, format!("{name}\n").as_bytes()).into_os_string();
        beside.push(super::OPERATION_SUFFIX);
        (forgotten, PathBuf::from(beside))
    };
    // One a sync brought, beside the last payload asked about.
    let (forgotten, beside) = stand_in("f7.md");
    Disk.write(&beside, &forgotten.write()).unwrap();

    let mut store = Store::open(&root).unwrap();
    for name in &names[..7] {
        assert!(store.payload(&digest_of(name)).unwrap().is_some(), "{name}");
    }
    assert!(
        store
            .read
            .borrow()
            .looked
            .values()
            .any(|looked| matches!(looked, super::Looked::Listed(_))),
        "seven lookups in one directory list it"
    );
    assert_eq!(store.payload(&digest_of("f7.md")).unwrap(), None);

    // One this store writes after the listing was taken.
    let (forgotten, beside) = stand_in("f0.md");
    let name = beside
        .strip_prefix(root.join(super::OPERATIONS_DIR))
        .unwrap()
        .to_str()
        .unwrap()
        .to_owned();
    store
        .insert_forgotten_payload_at(&forgotten, &name)
        .unwrap();
    assert_eq!(store.payload(&digest_of("f0.md")).unwrap(), None);
}
