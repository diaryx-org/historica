//! Decision 0097: a merge takes a contested file of bytes from one of its
//! parents, whether or not the folder holds the bytes, and writes the
//! revision a recorder holding them would write.
//!
//! Two devices hold one history in which two lines of work each replaced a
//! photograph. One has the version it means to keep in its folder; the other
//! has neither the file nor, in its store, the bytes. Recording the same
//! merge, with the same choice, at the same moment and from the same minted
//! identifiers, has to make one revision on both — or the two devices have
//! made two joins of the same heads, which is a divergence of its own.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use historica::core::{FileId, RevisionId};
use historica::format::{Timestamp, digest};
use historica::record::{
    Entropy, NotTaken, RecordError, Recording, Restriction, SourceError, record, survey,
};
use historica::store::Store;
use historica::working::Working;

const MINE: [u8; 4] = [0x89, b'P', 0x00, 0x02];
const THEIRS: [u8; 5] = [0x89, b'P', 0x00, 0x03, 0x03];

/// Identifiers from a seed, so that two devices recording the same merge mint
/// the same change, as decision 0010 makes possible.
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
        .join("taking")
        .join(name);
    let _ = fs::remove_dir_all(&directory);
    fs::create_dir_all(&directory).expect("a scratch directory");
    directory
}

fn copy(from: &Path, to: &Path) {
    fs::create_dir_all(to).expect("a directory");
    for entry in fs::read_dir(from).expect("a listing") {
        let entry = entry.expect("an entry");
        let target = to.join(entry.file_name());
        if entry.file_type().expect("a type").is_dir() {
            copy(&entry.path(), &target);
        } else {
            fs::copy(entry.path(), &target).expect("a copy");
        }
    }
}

fn recording(
    parents: Vec<RevisionId>,
    message: &str,
    accepted: &[&str],
    taking: &[(&str, RevisionId)],
) -> Recording {
    Recording {
        parents,
        author: "Adam Harris <adam@example.com>".to_owned(),
        when: "2026-12-03T10:00:00-07:00"
            .parse::<Timestamp>()
            .expect("a moment"),
        message: message.to_owned(),
        moves: Vec::new(),
        at: Vec::new(),
        accepted: accepted.iter().map(|path| (*path).to_owned()).collect(),
        taking: taking
            .iter()
            .map(|(path, parent)| ((*path).to_owned(), *parent))
            .collect(),
        only: Restriction::Everything,
        kinds: Default::default(),
        extensions: Default::default(),
    }
}

fn recorded(root: &Path, recording: &Recording, seed: u64) -> Result<RevisionId, RecordError> {
    let mut store = Store::open(root.join("history")).expect("the store");
    let working = Working::read(root, store.skipped()).expect("the folder");
    record(&mut store, &working, recording, &mut Seeded(seed)).map(|done| done.revision)
}

/// A history whose two heads each replaced `photo.bin`, and what it is.
struct Forked {
    origin: PathBuf,
    root: RevisionId,
    mine: RevisionId,
    theirs: RevisionId,
    photo: FileId,
}

fn forked(name: &str) -> Forked {
    let origin = scratch(name).join("origin");
    fs::create_dir_all(&origin).expect("the folder");
    Store::init(origin.join("history")).expect("a store");
    fs::write(origin.join("photo.bin"), [0x89, b'P', 0x00, 0x01]).expect("a photo");
    fs::write(origin.join("notes.md"), "About the photo.\n").expect("notes");
    let root = recorded(&origin, &recording(Vec::new(), "root", &[], &[]), 1).expect("root");

    fs::write(origin.join("photo.bin"), MINE).expect("my photo");
    let mine = recorded(&origin, &recording(vec![root], "mine", &[], &[]), 2).expect("mine");
    fs::write(origin.join("photo.bin"), THEIRS).expect("their photo");
    let theirs = recorded(&origin, &recording(vec![root], "theirs", &[], &[]), 3).expect("theirs");

    let store = Store::open(origin.join("history")).expect("the store");
    let photo = *store
        .tree(&root)
        .expect("a tree")
        .files()
        .find(|(_, path)| *path == "photo.bin")
        .expect("the photo")
        .0;
    Forked {
        origin,
        root,
        mine,
        theirs,
        photo,
    }
}

/// A device that holds the history and not `bytes`: not in its folder, and
/// not in its store.
fn without(forked: &Forked, name: &str, bytes: &[u8]) -> PathBuf {
    let device = forked.origin.with_file_name(name);
    copy(&forked.origin, &device);
    let _ = fs::remove_file(device.join("photo.bin"));
    let wanted = digest(bytes);
    let mut removed = 0;
    let mut stack = vec![device.join("history/operations")];
    while let Some(directory) = stack.pop() {
        for entry in fs::read_dir(&directory).expect("a listing") {
            let path = entry.expect("an entry").path();
            if path.is_dir() {
                stack.push(path);
            } else if digest(&fs::read(&path).expect("a file")) == wanted {
                fs::remove_file(&path).expect("let go of");
                removed += 1;
            }
        }
    }
    assert!(removed > 0, "the store held the bytes to begin with");
    device
}

fn document(root: &Path, revision: &RevisionId) -> Vec<u8> {
    let mut stack = vec![root.join("history/revisions")];
    while let Some(directory) = stack.pop() {
        for entry in fs::read_dir(&directory).expect("a listing") {
            let path = entry.expect("an entry").path();
            if path.is_dir() {
                stack.push(path);
                continue;
            }
            let bytes = fs::read(&path).expect("a file");
            if digest(&bytes) == *revision {
                return bytes;
            }
        }
    }
    panic!("no file holds {revision}");
}

#[test]
fn a_device_without_the_bytes_writes_the_revision_a_device_with_them_writes() {
    let forked = forked("same-revision");

    // The device that has their photograph in its folder accepts it.
    let holder = forked.origin.with_file_name("holder");
    copy(&forked.origin, &holder);
    let parents = vec![forked.mine, forked.theirs];
    let accepted = recorded(
        &holder,
        &recording(parents.clone(), "Join", &["photo.bin"], &[]),
        9,
    )
    .expect("the merge, from the folder");

    // The device that never had those bytes takes them by digest.
    let lacker = without(&forked, "lacker", &THEIRS);
    {
        let store = Store::open(lacker.join("history")).expect("the store");
        assert!(
            store.held_elsewhere(&digest(&THEIRS)).expect("asked"),
            "the bytes are held elsewhere on this device"
        );
    }
    let taken = recorded(
        &lacker,
        &recording(
            parents.clone(),
            "Join",
            &[],
            &[("photo.bin", forked.theirs)],
        ),
        9,
    )
    .expect("the merge, taken from a parent");

    assert_eq!(taken, accepted, "two devices made two joins of one choice");
    assert_eq!(document(&lacker, &taken), document(&holder, &accepted));

    // And a holder that names the parent rather than accepting the folder
    // writes it too.
    let naming = forked.origin.with_file_name("naming");
    copy(&forked.origin, &naming);
    let named = recorded(
        &naming,
        &recording(parents, "Join", &[], &[("photo.bin", forked.theirs)]),
        9,
    )
    .expect("the merge, taken with the bytes present");
    assert_eq!(named, accepted);
}

#[test]
fn what_was_taken_without_its_bytes_stays_held_elsewhere() {
    let forked = forked("held-elsewhere");
    let lacker = without(&forked, "lacker", &THEIRS);
    let merge = recorded(
        &lacker,
        &recording(
            vec![forked.mine, forked.theirs],
            "Join",
            &[],
            &[("photo.bin", forked.theirs)],
        ),
        9,
    )
    .expect("the merge");

    let store = Store::open(lacker.join("history")).expect("the store");
    let entry = store
        .tree(&merge)
        .expect("the tree")
        .entry(&forked.photo)
        .cloned()
        .expect("the photo, kept");
    assert_eq!(entry.payload, Some(digest(&THEIRS)));
    assert_eq!(entry.size, Some(THEIRS.len() as u64));

    // The next survey reads the folder's silence as the bytes being
    // elsewhere, not as a person deleting the photo.
    let working = Working::read(&lacker, store.skipped()).expect("the folder");
    let surveyed = survey(
        &store,
        &working,
        &[merge],
        &[],
        &[],
        &Restriction::Everything,
        &Default::default(),
    )
    .expect("a survey");
    assert!(surveyed.dropped.is_empty(), "{:?}", surveyed.dropped);
    assert_eq!(
        surveyed.elsewhere.get(&forked.photo).map(String::as_str),
        Some("photo.bin")
    );
    assert!(Store::check(lacker.join("history")).is_ok());
}

#[test]
fn what_cannot_be_taken_is_refused_by_name() {
    let forked = forked("refusals");
    let parents = vec![forked.mine, forked.theirs];
    let refused = |root: &Path, taking: &[(&str, RevisionId)]| match recorded(
        root,
        &recording(parents.clone(), "Join", &[], taking),
        9,
    ) {
        Err(RecordError::NotTaken { path, reason }) => (path, reason),
        other => panic!("expected a refusal, got {other:?}"),
    };

    let lacker = without(&forked, "lacker", &THEIRS);
    assert_eq!(
        refused(&lacker, &[("photo.bin", forked.root)]),
        ("photo.bin".to_owned(), NotTaken::NotAParent(forked.root))
    );
    assert_eq!(
        refused(
            &lacker,
            &[("photo.bin", forked.theirs), ("notes.md", forked.mine)]
        ),
        ("notes.md".to_owned(), NotTaken::NotContested)
    );

    // A folder holding the other version is not the version to be taken.
    let mixed = forked.origin.with_file_name("mixed");
    copy(&forked.origin, &mixed);
    fs::write(mixed.join("photo.bin"), MINE).expect("my photo");
    assert_eq!(
        refused(&mixed, &[("photo.bin", forked.theirs)]),
        ("photo.bin".to_owned(), NotTaken::FolderDisagrees)
    );

    // Without either, the merge still wants a choice.
    let unchosen = recorded(&lacker, &recording(parents, "Join", &[], &[]), 9);
    assert!(
        matches!(unchosen, Err(RecordError::UnacceptedAttachments { .. })),
        "{unchosen:?}"
    );
}

#[test]
fn stated_by_names_the_revision_a_file_was_last_changed_in() {
    let forked = forked("stated-by");
    // A later edit to something else on my side, which must not make my
    // photograph look more recent than it is.
    fs::write(forked.origin.join("photo.bin"), MINE).expect("my photo");
    fs::write(forked.origin.join("notes.md"), "About the photo, later.\n").expect("notes");
    let later = recorded(
        &forked.origin,
        &recording(vec![forked.mine], "notes", &[], &[]),
        4,
    )
    .expect("a later edit");

    let store = Store::open(forked.origin.join("history")).expect("the store");
    let stated = |at: &RevisionId| {
        store
            .stated_by(at, &forked.photo)
            .expect("asked")
            .into_iter()
            .collect::<BTreeSet<_>>()
    };
    assert_eq!(stated(&forked.root), BTreeSet::from([forked.root]));
    assert_eq!(stated(&forked.mine), BTreeSet::from([forked.mine]));
    assert_eq!(stated(&later), BTreeSet::from([forked.mine]));
    assert_eq!(stated(&forked.theirs), BTreeSet::from([forked.theirs]));

    let unstated: BTreeMap<_, _> = BTreeMap::from([(
        "nothing",
        store
            .stated_by(&forked.root, &FileId::from_bytes([7; 12]))
            .expect("asked"),
    )]);
    assert!(unstated["nothing"].is_empty());
}

/// The same fork as releases before decision 0083 would have written it: the
/// three revisions restated with `bytes` lines that stop at the digest, which
/// renames each, so the two heads returned are other revisions than
/// `forked`'s.
fn before_sizes(forked: &Forked) -> (RevisionId, RevisionId) {
    let mut store = Store::open(forked.origin.join("history")).expect("the store");
    let mut restate = |revision: &RevisionId, parents: &[RevisionId]| {
        let mut document = store
            .get(revision)
            .expect("readable")
            .expect("held")
            .clone();
        assert!(!document.bytes.is_empty(), "it states the photo");
        document.sizes.clear();
        document.parents = parents.iter().copied().collect();
        store.insert(&document).expect("filing it")
    };
    let root = restate(&forked.root, &[]);
    let mine = restate(&forked.mine, &[root]);
    let theirs = restate(&forked.theirs, &[root]);
    for revision in [&root, &mine, &theirs] {
        let written = String::from_utf8(document(&forked.origin, revision)).expect("text");
        let line = written
            .lines()
            .find(|line| line.starts_with("bytes "))
            .expect("a `bytes` line");
        assert_eq!(line.split(' ').count(), 3, "no size on it: {line}");
    }
    (mine, theirs)
}

/// Decision 0107. Parents written before sizes state none, and a merge
/// taking one parent's version of a contested file states one: counted from
/// the bytes where the store holds them. Before that decision this was
/// refused as `Unsized` wherever the folder did not hold the file.
#[test]
fn a_version_recorded_before_sizes_is_taken_with_the_size_its_bytes_have() {
    let forked = forked("before-sizes");
    let (mine, theirs) = before_sizes(&forked);
    assert!(Store::check(forked.origin.join("history")).is_ok());

    // The folder holds neither version; the store holds both.
    let device = forked.origin.with_file_name("no-folder-copy");
    copy(&forked.origin, &device);
    fs::remove_file(device.join("photo.bin")).expect("out of the folder");
    let merge = recorded(
        &device,
        &recording(vec![mine, theirs], "Join", &[], &[("photo.bin", theirs)]),
        9,
    )
    .expect("taken");
    let written = String::from_utf8(document(&device, &merge)).expect("text");
    assert!(
        written.contains(&format!(
            "bytes {} {} {}\n",
            forked.photo,
            digest(&THEIRS),
            THEIRS.len()
        )),
        "the merge states the size the bytes have: {written}"
    );
    assert!(Store::check(device.join("history")).is_ok());

    // A device holding neither the file nor the bytes cannot count them, and
    // is told so rather than given a line with a guess on it.
    let lacker = without(&forked, "lacker-before-sizes", &THEIRS);
    let refused = recorded(
        &lacker,
        &recording(vec![mine, theirs], "Join", &[], &[("photo.bin", theirs)]),
        9,
    );
    match refused {
        Err(RecordError::NotTaken { path, reason }) => {
            assert_eq!((path.as_str(), &reason), ("photo.bin", &NotTaken::Unsized));
        }
        other => panic!("expected a refusal, got {other:?}"),
    }
}
