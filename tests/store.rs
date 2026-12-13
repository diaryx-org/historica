//! The store, exercised against real directories.
//!
//! The claim under test throughout is decision 0003's: identity comes from
//! content and filenames are presentation. The corpus is the best evidence
//! available, because it was hand-arranged before any of this code existed —
//! "the corpus is not a stand-in for a store, it *is* one".

/// The command line's [`historica::cache::Cache`], used here as the host a
/// test opens a caching store with: the library keeps no cache of its own.
#[path = "../cli/src/cli/cache/directory.rs"]
#[allow(dead_code)]
mod directory;
use directory::Directory;
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use historica::core::{ChangeState, FileId, RevisionId};
use historica::format::{OperationDocument, RevisionDocument, digest};
use historica::replay::ReplayError;
use historica::store::{Bookmark, Finding, MaterialiseError, Name, Placement, Severity, Store};

/// A fresh directory for one test, inside the target directory.
fn scratch(test: &str) -> PathBuf {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(test);
    let _ = fs::remove_dir_all(&path);
    fs::create_dir_all(&path).expect("a scratch directory");
    path
}

/// The digest one corpus revision has, which is the digest of its own bytes.
fn corpus_revision(name: &str) -> RevisionId {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/corpus/revisions")
        .join(name);
    digest(&fs::read(path).expect("a corpus file"))
}

fn corpus_files() -> Vec<PathBuf> {
    let corpus = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/corpus/revisions");
    let mut files: Vec<PathBuf> = fs::read_dir(corpus)
        .expect("the corpus")
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| {
            path.file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| name.ends_with(".rev.txt"))
        })
        .collect();
    files.sort();
    files
}

/// A store holding the seven canonical corpus files, under the names they
/// already have — which is to say, an arranged store.
fn corpus_store(test: &str) -> (PathBuf, Store) {
    let root = scratch(test).join("history");
    let store = Store::init(&root).expect("a new store");
    for file in corpus_files() {
        let name = file.file_name().expect("a filename");
        fs::copy(&file, root.join("revisions").join(name)).expect("copying a revision");
    }
    let store = Store::open(store.root()).expect("reopening");
    (root, store)
}

#[test]
fn init_creates_the_layout_and_open_finds_it() {
    let root = scratch("init").join("history");
    let store = Store::init(&root).expect("a new store");
    assert!(store.is_empty());

    for directory in ["revisions", "operations", "names", "skipped"] {
        assert!(root.join(directory).is_dir(), "{directory} should exist");
    }
    // Decision 0078: a cache is the host's, and kept outside the store.
    assert!(
        !root.join("cache").exists(),
        "init made a cache in the store"
    );
    let header = fs::read_to_string(root.join("historica.txt")).expect("the header");
    assert_eq!(header.lines().next(), Some("historica"));
    assert!(header.contains("Identity comes from content"), "{header}");
    assert!(Store::init(&root).is_err(), "twice is an error");
}

/// Decision 0078: the library keeps nothing, and a store hands what is worth
/// keeping to the host it was given. One opened with no host keeps nothing at
/// all, anywhere.
#[test]
fn a_store_keeps_its_caches_where_the_host_says_and_nowhere_else() {
    let (root, _) = corpus_store("caching-where-told");
    let cache = root.parent().expect("the folder").join("elsewhere/cache");

    let store =
        Store::open_caching(&root, Some(Directory::new(&cache))).expect("a store that caches");
    assert_eq!(store.cache().map(Directory::path), Some(cache.as_path()));
    assert!(
        cache.join("revisions.txt").is_file(),
        "opening read the revisions and handed the host nothing to keep"
    );
    let again = Store::open_caching(&root, Some(Directory::new(&cache))).expect("the store again");
    assert_eq!(again.len(), store.len());

    let plain = Store::open(&root).expect("a store that caches nothing");
    assert!(plain.cache().is_none());
    assert_eq!(plain.len(), store.len());
    assert!(
        !root.join("cache").exists(),
        "a cache was kept in the store"
    );
}

/// A store written before decision 0078 kept its caches in `cache/`, where a
/// sync carries them to devices they were never true for — and where one may
/// hold a file as it read before something here was forgotten. Opening such a
/// store deletes it; `check`, which writes nothing, leaves it.
#[test]
fn a_cache_a_store_kept_in_itself_is_deleted_when_it_opens() {
    let (root, _) = corpus_store("legacy-cache");
    let legacy = root.join("cache");
    fs::create_dir_all(&legacy).expect("a cache of the old kind");
    let state = b"secret\n";
    fs::write(legacy.join(digest(state).to_string()), state).expect("a state");
    fs::write(legacy.join("operations.txt"), "historica-catalogue-2\n").expect("a catalogue");
    fs::write(legacy.join("README.txt"), "derived\n").expect("its note");

    let report = Store::check(&root);
    assert!(report.is_ok(), "{report:?}");
    assert!(legacy.is_dir(), "`check` deleted something");

    Store::open(&root).expect("the store");
    assert!(!legacy.exists(), "opening left the old cache in the store");
}

#[test]
fn discovery_walks_up_and_wants_the_header_not_the_name() {
    let base = scratch("discover");
    let root = base.join("history");
    Store::init(&root).expect("a new store");

    let deep = base.join("a/b/c");
    fs::create_dir_all(&deep).expect("nested directories");
    let found = Store::discover(&deep).expect("discovery from below");
    assert_eq!(found.root().canonicalize().ok(), root.canonicalize().ok());

    // A directory merely called `history` is not a store.
    //
    // Deliberately outside the repository rather than under
    // `CARGO_TARGET_TMPDIR`: discovery walks up to the filesystem root, and
    // `target/` sits inside a checkout that may itself hold a real
    // `history/` — as this one does, being a tool people record their own
    // work with. A lookalike there would be walked straight past and the
    // store above it found, and this assertion would be about the wrong
    // directory entirely.
    let impostor = std::env::temp_dir().join("historica-store-discover-impostor");
    let _ = fs::remove_dir_all(&impostor);
    fs::create_dir_all(impostor.join("history/revisions")).expect("a lookalike");
    assert!(Store::discover(&impostor).is_err());
}

#[test]
fn the_corpus_loads_as_the_history_it_claims_to_be() {
    let (_root, store) = corpus_store("corpus-store");
    assert_eq!(store.len(), 7);

    let history = store.history();
    assert_eq!(history.changes().len(), 5);
    assert!(history.missing_parents().is_empty());
    assert!(Store::check(store.root()).is_ok());
}

#[test]
fn renaming_every_file_changes_no_identity_and_breaks_no_reference() {
    // The headline claim of decision 0003, tested the only way that means
    // anything: rename everything to names that carry no information at all.
    let (root, before) = corpus_store("rename");
    let revisions = root.join("revisions");

    let mut renamed = 0;
    let mut files: Vec<PathBuf> = fs::read_dir(&revisions)
        .expect("revisions")
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .collect();
    files.sort();
    for (index, path) in files.iter().enumerate() {
        fs::rename(path, revisions.join(format!("{index}-anything.rev.txt"))).expect("renaming");
        renamed += 1;
    }
    assert_eq!(renamed, 7);

    let after = Store::open(&root).expect("reopening a renamed store");
    assert_eq!(before.len(), after.len());
    assert_eq!(
        before
            .revisions()
            .map(|(id, _)| *id)
            .collect::<BTreeSet<_>>(),
        after
            .revisions()
            .map(|(id, _)| *id)
            .collect::<BTreeSet<_>>()
    );
    assert_eq!(before.history(), after.history());
    assert!(after.history().missing_parents().is_empty());
}

#[test]
fn a_store_filed_into_directories_is_the_same_store() {
    // Decision 0016: the walk recurses, so a person may arrange the store
    // into whatever directories narrate their history. This is 0003's claim
    // one level up — a filename means nothing, and now neither does a
    // directory.
    let (root, before) = corpus_store("nested");
    let revisions = root.join("revisions");

    let mut files: Vec<PathBuf> = fs::read_dir(&revisions)
        .expect("revisions")
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .collect();
    files.sort();
    assert_eq!(files.len(), 7);

    // Buried at a different depth each, because "arbitrary" is the claim.
    for (index, path) in files.iter().enumerate() {
        let mut directory = revisions.clone();
        for level in 0..=index {
            directory = directory.join(format!("{level}"));
        }
        fs::create_dir_all(&directory).expect("directories");
        let name = path.file_name().expect("a filename");
        fs::rename(path, directory.join(name)).expect("filing it away");
    }
    assert!(
        fs::read_dir(&revisions)
            .expect("revisions")
            .filter_map(Result::ok)
            .all(|entry| entry.path().is_dir()),
        "every revision should now be inside a directory"
    );

    let after = Store::open(&root).expect("reopening a filed store");
    assert_eq!(before.len(), after.len());
    assert_eq!(before.history(), after.history());
    assert!(after.history().missing_parents().is_empty());
    assert!(Store::check(&root).is_ok());
}

#[test]
#[cfg(unix)]
fn a_symbolic_link_is_found_and_never_followed() {
    // 0011 refused a symlink in the working copy because following one reads
    // somebody else's file under this name, and a store is not the place to
    // change that answer. It is also what makes an unbounded walk safe: a
    // tree of real directories cannot contain itself.
    let (root, store) = corpus_store("links");
    let revisions = root.join("revisions");
    let held = store.len();

    // A link that would be a document if it were followed.
    std::os::unix::fs::symlink(
        revisions.join("01-root.rev.txt"),
        revisions.join("copy.rev.txt"),
    )
    .expect("a link to a document");
    // And a directory link pointing at its own parent, which is the loop an
    // unbounded walk would hang on if it followed one.
    std::os::unix::fs::symlink(&revisions, revisions.join("loop")).expect("a link to a directory");

    let after = Store::open(&root).expect("reopening");
    assert_eq!(after.len(), held, "a link is not a document");

    // Reported rather than passed over: a person who made one meant something
    // by it, and nothing here read it.
    let report = Store::check(&root);
    let unfollowed = report
        .findings()
        .iter()
        .filter(|finding| matches!(finding, Finding::Unfollowed { .. }))
        .count();
    assert_eq!(unfollowed, 2, "{report:?}");
    // Notes never fail, which is what 0006 decided a note is.
    assert!(report.is_ok(), "{report:?}");
}

#[test]
fn one_revision_stored_twice_is_one_revision() {
    let (root, store) = corpus_store("duplicate");
    let original = root.join("revisions/01-root.rev.txt");
    fs::copy(&original, root.join("revisions/a-second-copy.rev.txt")).expect("copying");

    let reopened = Store::open(&root).expect("reopening");
    assert_eq!(reopened.len(), store.len(), "still one revision");

    // Harmless, so it is a note and `check` still passes.
    let report = Store::check(&root);
    assert!(report.is_ok());
    assert!(
        report
            .notes()
            .any(|finding| matches!(finding, Finding::DuplicateContent { .. }))
    );
}

#[test]
fn only_rev_files_are_read_and_the_rest_are_merely_mentioned() {
    let (root, store) = corpus_store("foreign");
    fs::write(root.join("revisions/.DS_Store"), b"junk").expect("a file browser's droppings");
    fs::write(root.join("revisions/notes.txt"), b"not a revision").expect("a stray file");

    let reopened = Store::open(&root).expect("reopening");
    assert_eq!(reopened.len(), store.len(), "junk is not history");

    let report = Store::check(&root);
    assert!(report.is_ok(), "junk never claimed to be a revision");
    // One, not two: decision 0022 leaves what the platform wrote alone, since
    // a note on every machine whose file browser has been near the store is a
    // note that means nothing.
    let foreign: Vec<String> = report
        .notes()
        .filter(|finding| matches!(finding, Finding::ForeignFile { .. }))
        .map(ToString::to_string)
        .collect();
    assert_eq!(foreign.len(), 1, "{foreign:?}");
    assert!(foreign[0].contains("notes.txt"), "{foreign:?}");
}

/// Decision 0046: a root directory this format does not name belongs to
/// whichever tool wrote it.
///
/// The trust layer is that decision's case — `claims/` holds documents
/// vouching for a revision's digest and `trust/` holds the policy that weighs
/// them, both written and read by a separate tool with no Historica in it —
/// and tolerance is the whole of what Historica contributes to it. So the
/// promise is threefold and pinned here rather than left to the fact that
/// nothing currently walks the root: such a directory is not loaded as
/// history, not reported by `check` in any severity, and not moved by
/// `arrange`, which is the one command that rewrites the store's own
/// filenames. `Placement::Refiled` is the invasive spelling of it — the
/// migration that lifts every revision document into decision 0041's month —
/// and even that has no business here.
#[test]
fn a_root_directory_this_format_does_not_name_is_left_alone() {
    let (root, store) = corpus_store("foreign-directory");
    let held = store.len();

    for directory in ["claims", "trust"] {
        fs::create_dir(root.join(directory)).expect("a directory another tool owns");
    }
    let claim = root.join("claims").join("33f863f1.claim.txt");
    fs::write(&claim, "claim-0\nrevision 33f863f1\nrole reviewer\n").expect("a claim");
    let policy = root.join("trust").join("policy.txt");
    fs::write(
        &policy,
        "key RWTd8LRCGA9i53mlYecO4IzT51TGPpvWucNSCh1CBM0QTaLn73Y7GFO3\n",
    )
    .expect("a policy");

    let reopened = Store::open(&root).expect("reopening");
    assert_eq!(reopened.len(), held, "a foreign directory is not history");

    // Not an error, and not a note either. A tool that filed its own documents
    // beside this store did nothing wrong, and a note saying so on every
    // machine the trust layer has touched is a note that means nothing.
    let report = Store::check(&root);
    assert!(
        report.is_ok(),
        "a directory this format does not name is not a fault"
    );
    let mentions: Vec<String> = report
        .findings()
        .iter()
        .map(ToString::to_string)
        .filter(|finding| finding.contains("claims") || finding.contains("trust"))
        .collect();
    assert!(
        mentions.is_empty(),
        "check should say nothing about it: {mentions:?}"
    );

    let mut store = Store::open(&root).expect("reopening to arrange");
    store
        .arrange(Placement::Refiled)
        .expect("arranging a store with a stranger's directory in it");

    assert!(claim.is_file(), "the claim is where its own tool put it");
    assert!(policy.is_file(), "and so is the policy");
    assert!(Store::check(&root).is_ok(), "arranging broke nothing");
}

/// Decision 0023, amended: a rewrite reaches what it rewrote and nothing
/// standing on it, because supersession is a statement about one change's
/// revisions and parenthood is a different graph.
///
/// The corpus is a finished rewrite and the shape the half-delivered one
/// arrives in. 05 amends 02, and 06 is the rebase that carried the merge
/// standing on 02 across to the amendment — so every revision on the old side
/// is itself superseded, and there is no gap to report. Take 06 away, which is
/// the state a receive leaves when one replica rewrote a revision and the
/// other built on it, and the merge is live again on a revision that has been
/// withdrawn. That is a note: every document here still parses, hashes and
/// replays, and what the store lacks is the rest of the rewrite.
#[test]
fn work_left_standing_on_a_rewritten_revision_is_a_note() {
    let (root, _) = corpus_store("unreached-rewrite");

    let finished = Store::check(&root);
    assert!(
        !finished
            .findings()
            .iter()
            .any(|finding| matches!(finding, Finding::StandsOnSuperseded { .. })),
        "a rewrite that reached its descendants leaves no gap"
    );

    let concurrent = corpus_revision("02-concurrent.rev.txt");
    let merge = corpus_revision("04-merge.rev.txt");
    let amended = corpus_revision("05-amended.rev.txt");
    fs::remove_file(root.join("revisions/06-rebased.rev.txt")).expect("the undelivered rebase");

    let report = Store::check(&root);
    assert!(report.is_ok(), "the store contradicts nothing");
    let unreached: Vec<&Finding> = report
        .findings()
        .iter()
        .filter(|finding| matches!(finding, Finding::StandsOnSuperseded { .. }))
        .collect();
    assert_eq!(unreached.len(), 1, "{unreached:?}");

    let Finding::StandsOnSuperseded {
        revision,
        superseded,
        successors,
    } = unreached[0]
    else {
        unreachable!("filtered above")
    };
    assert_eq!(*revision, merge, "the merge is what was left behind");
    assert_eq!(
        *superseded, concurrent,
        "standing on the withdrawn revision"
    );
    assert!(
        successors.contains(&amended),
        "and the amendment is where that work belongs instead"
    );
    assert_eq!(unreached[0].severity(), Severity::Note);
}

#[test]
fn a_file_that_does_not_parse_is_an_error_naming_the_file() {
    let (root, _) = corpus_store("unparsable");
    fs::write(
        root.join("revisions/broken.rev.txt"),
        b"historica\nnonsense\n",
    )
    .expect("a broken file");

    let error = Store::open(&root).expect_err("a store that cannot be trusted");
    let rendered = error.to_string();
    assert!(rendered.contains("broken.rev.txt"), "{rendered}");

    let report = Store::check(&root);
    assert!(!report.is_ok());
    assert!(
        report
            .errors()
            .any(|finding| matches!(finding, Finding::Unparsable { .. }))
    );
}

/// Decision 0098: opening reads the lines that state the graph. A fault
/// further down a document is found by whoever asks what that revision did,
/// and by `check`, and the store opens for everything else.
#[test]
fn a_fault_past_the_graph_is_found_when_the_revision_is_read_whole() {
    let (root, _) = corpus_store("fault-past-the-graph");
    let bytes = b"historica\n\
        change qpvuntsmwlrkzxonmvtplsyq\n\
        author Adam Harris <adam@example.com>\n\
        nonsense\n\
        \n\
        A revision with a line no reader knows\n";
    fs::write(root.join("revisions/odd.rev.txt"), bytes).expect("a faulty file");
    let odd = digest(bytes);

    let store = Store::open(&root).expect("a store whose graph reads");
    assert!(store.holds(&odd), "the revision is part of the graph");
    let error = store
        .tree(&odd)
        .expect_err("a revision that does not read whole");
    let rendered = error.to_string();
    assert!(rendered.contains("odd.rev.txt"), "{rendered}");

    let report = Store::check(&root);
    assert!(!report.is_ok());
    assert!(
        report
            .errors()
            .any(|finding| matches!(finding, Finding::Unparsable { .. }))
    );
}

#[test]
fn the_writer_names_files_by_digest_and_never_overwrites() {
    let root = scratch("writer").join("history");
    let mut store = Store::init(&root).expect("a new store");

    let bytes = fs::read(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/corpus/revisions/01-root.rev.txt"),
    )
    .expect("a revision");
    let document = RevisionDocument::parse(&bytes).expect("a canonical file");

    let id = store.insert(&document).expect("writing");
    assert_eq!(id, digest(&bytes));
    let written = root.join(format!("revisions/{id}.rev.txt"));
    assert!(written.is_file(), "named by its digest");
    assert_eq!(fs::read(&written).expect("reading back"), bytes);

    // Append-only: writing the same revision again is a no-op, not an error,
    // which is what lets two replicas produce one file.
    assert_eq!(store.insert(&document).expect("again"), id);
    assert_eq!(store.len(), 1);
    assert!(Store::check(&root).is_ok());
}

#[test]
fn a_filename_that_claims_a_digest_must_not_lie() {
    let (root, _) = corpus_store("lying-name");
    let source = root.join("revisions/01-root.rev.txt");
    // A name that claims to be a digest, and is the wrong one.
    let liar = root
        .join("revisions/0000000000000000000000000000000000000000000000000000000000000000.rev.txt");
    fs::rename(&source, &liar).expect("renaming");

    // The loader ignores names entirely, so the store still reads correctly.
    let store = Store::open(&root).expect("names participate in nothing");
    assert_eq!(store.len(), 7);

    // `check` is where a name that made a claim is held to it.
    let report = Store::check(&root);
    assert!(!report.is_ok());
    assert!(
        report
            .errors()
            .any(|finding| matches!(finding, Finding::FilenameLies { .. }))
    );
}

#[test]
fn a_bookmark_follows_its_change_through_an_amendment() {
    // The question decision 0001 deferred, answered by 0006: `change` is the
    // default because the bookmark then follows amend and rebase by itself.
    let (root, mut store) = corpus_store("bookmark");
    let documents: Vec<_> = store
        .documents()
        .expect("readable")
        .into_iter()
        .map(|(id, doc)| (*id, doc.clone()))
        .collect();

    let amended = documents
        .iter()
        .find(|(_, doc)| !doc.supersedes.is_empty() && doc.revised_by.is_some())
        .map(|(id, doc)| (*id, doc.clone()))
        .expect("the corpus contains an amendment");

    store
        .set_name("main", Name::Change(amended.1.change))
        .expect("setting a bookmark");
    assert_eq!(
        fs::read_to_string(root.join("names/main.txt")).expect("the bookmark file"),
        format!("change {}\n", amended.1.change)
    );

    let reopened = Store::open(&root).expect("reopening");
    let Some(Name::Change(change)) = reopened.name("main") else {
        panic!("a bookmark on a change");
    };
    match reopened.history().change_state(&change) {
        // It resolves to the amendment, not to what it superseded.
        ChangeState::Resolved(current) => assert_eq!(current.id, amended.0),
        other => panic!("expected the successor, got {other:?}"),
    }
    assert!(Store::check(&root).is_ok());
}

#[test]
fn a_pinned_bookmark_names_one_revision() {
    let (root, mut store) = corpus_store("pin");
    let (id, _) = store
        .documents()
        .expect("readable")
        .into_iter()
        .next()
        .map(|(id, d)| (*id, d.clone()))
        .expect("a revision");
    store
        .set_name("v0.1.0", Name::Revision(id))
        .expect("pinning");
    assert_eq!(
        fs::read_to_string(root.join("names/v0.1.0.txt")).expect("the file"),
        format!("revision {id}\n")
    );
    assert_eq!(
        Store::open(&root).expect("reopening").name("v0.1.0"),
        Some(Name::Revision(id))
    );
}

#[test]
fn a_file_bookmark_is_one_line_and_a_name_that_is_an_identifier_is_refused() {
    let (root, mut store) = corpus_store("file-bookmark");
    let file: FileId = "kmnpqrstvwxyzklmnpqrstvw".parse().expect("an identifier");

    // Decision 0024: a third key, and no second choice to make about it.
    store
        .set_name("entry", Name::File(file))
        .expect("naming a file");
    assert_eq!(
        fs::read_to_string(root.join("names/entry.txt")).expect("the file"),
        format!("file {file}\n")
    );
    assert_eq!(
        Store::open(&root).expect("reopening").name("entry"),
        Some(Name::File(file))
    );

    // A bookmark spelled as a full identifier would shadow the identifier it
    // spells, everywhere a bookmark is looked up first.
    assert!(store.set_name(&file.to_string(), Name::File(file)).is_err());
    assert!(
        store.set_name("kmnp", Name::File(file)).is_ok(),
        "an abbreviation is not an identifier"
    );
}

/// Decision 0071: a bookmark's name may have structure in it, and the name is
/// the path rather than the filename. The pair that has to work is `feature`
/// and `feature/x` at once — a file beside a directory of the same name, which
/// is two bookmarks and not a collision.
#[test]
fn a_bookmark_name_may_have_directories_in_it() {
    let (root, mut store) = corpus_store("nested-names");
    let (id, _) = store
        .documents()
        .expect("readable")
        .into_iter()
        .next()
        .map(|(id, d)| (*id, d.clone()))
        .expect("a revision");
    let change = store.revision(&id).expect("the revision").change;

    store
        .set_name("feature", Name::Change(change))
        .expect("a flat name");
    store
        .set_name("feature/x", Name::Change(change))
        .expect("a nested name");
    store
        .set_name("claude/loving-wiles-12e833", Name::Revision(id))
        .expect("a name a tool wrote");

    // The path below `names/` is the name, so the file is where the name says.
    assert_eq!(
        fs::read_to_string(root.join("names/feature/x.txt")).expect("the file"),
        format!("change {change}\n")
    );
    assert!(
        root.join("names/feature.txt").is_file(),
        "a bookmark and a directory of the same name are two names, not a clash"
    );

    // And the walk reads it back as the name it is, rather than as the
    // filename at the bottom of it.
    let store = Store::open(&root).expect("reopening");
    assert_eq!(store.name("feature/x"), Some(Name::Change(change)));
    assert_eq!(store.name("feature"), Some(Name::Change(change)));
    assert_eq!(
        store.name("claude/loving-wiles-12e833"),
        Some(Name::Revision(id))
    );
    assert_eq!(store.name("x"), None, "the leaf is not a name of its own");

    // A store this reader calls healthy: the directory is the layout rather
    // than a foreign file in it.
    let report = Store::check(&root);
    assert!(
        !report
            .findings()
            .iter()
            .any(|finding| matches!(finding, Finding::ForeignFile { .. })),
        "a nested bookmark is not a file nothing reads"
    );
}

/// The grammar is 0018's, and the refusals that matter are the two that would
/// let a name choose where in the store its own file goes.
#[test]
fn a_name_that_is_not_a_path_this_store_could_hold_is_refused() {
    let (root, mut store) = corpus_store("refused-names");
    let (id, _) = store
        .documents()
        .expect("readable")
        .into_iter()
        .next()
        .map(|(id, d)| (*id, d.clone()))
        .expect("a revision");

    for name in [
        "",
        "/absolute",
        "trailing/",
        "two//empty",
        "../escape",
        "up/../../out",
        ".",
        "back\\slash",
        " padded",
        // Decision 0033's rule, arriving through 0018: one spelling per name.
        // `café` with a combining acute is the same name and different bytes,
        // and a store that held both would hold two bookmarks a person cannot
        // tell apart. Written as an escape rather than as source text, so that
        // what this test states does not depend on how an editor saved it.
        "cafe\u{301}",
        "feature/cafe\u{301}",
    ] {
        assert!(
            store.set_name(name, Name::Revision(id)).is_err(),
            "`{name}` is not a name this store can hold"
        );
    }

    // Nothing was written on the way to any of those refusals.
    let names: Vec<PathBuf> = fs::read_dir(root.join("names"))
        .expect("the directory")
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .collect();
    assert!(names.is_empty(), "a refusal wrote nothing: {names:?}");
}

#[test]
fn a_malformed_bookmark_is_an_error_and_a_dangling_one_is_not() {
    let (root, _) = corpus_store("bookmarks-checked");
    fs::write(
        root.join("names/broken.txt"),
        "pointing vaguely somewhere\n",
    )
    .expect("a bad bookmark");
    fs::write(
        root.join("names/ahead.txt"),
        "change kkkkkkkkkkkkkkkkkkkkkkkk\n",
    )
    .expect("a bookmark ahead of the sync");

    let report = Store::check(&root);
    assert!(!report.is_ok());
    assert!(
        report
            .errors()
            .any(|finding| matches!(finding, Finding::MalformedBookmark { .. }))
    );
    // Ahead of the sync is not broken: the name may simply be newer.
    assert!(
        report
            .notes()
            .any(|finding| matches!(finding, Finding::DanglingBookmark { .. }))
    );
    assert!(Store::open(&root).is_err(), "loading is strict");
}

#[test]
fn a_bookmark_is_one_line_and_at_most_one_more() {
    let (root, mut store) = corpus_store("bookmark-grammar");
    let id = corpus_revision("01-root.rev.txt");

    // Decision 0062: the axis is a second line, and `private` is the whole of
    // what a second line may say. 0006 refused a second line that could
    // *disagree* with the first; this one makes no claim about the target.
    store
        .set_bookmark("secret", Bookmark::private(Name::Revision(id)))
        .expect("a private bookmark");
    assert_eq!(
        fs::read_to_string(root.join("names/secret.txt")).expect("the file"),
        format!("revision {id}\nprivate\n")
    );
    assert_eq!(
        Store::open(&root).expect("reopening").bookmark("secret"),
        Some(Bookmark::private(Name::Revision(id)))
    );

    // A file with no second line is shared, which is every bookmark file
    // written before 0062.
    fs::write(root.join("names/old.txt"), format!("revision {id}\n")).expect("a bookmark");
    assert_eq!(
        Store::open(&root).expect("reopening").bookmark("old"),
        Some(Bookmark::shared(Name::Revision(id)))
    );

    for (label, text) in [
        ("second", format!("revision {id}\nsomething else\n")),
        ("third", format!("revision {id}\nprivate\nprivate\n")),
        ("alone", "private\n".to_owned()),
    ] {
        let path = root.join(format!("names/{label}.txt"));
        fs::write(&path, text).expect("a bookmark");
        assert!(
            Store::open(&root).is_err(),
            "`{label}` loaded, and loading is strict"
        );
        fs::remove_file(&path).expect("removing it again");
    }
}

#[test]
fn moving_a_bookmark_keeps_the_axis_and_stating_it_replaces_it() {
    let (root, mut store) = corpus_store("bookmark-axis");
    let first = corpus_revision("01-root.rev.txt");
    let second = corpus_revision("02-concurrent.rev.txt");

    store
        .set_bookmark("secret", Bookmark::private(Name::Revision(first)))
        .expect("a private bookmark");
    // Decision 0062: moving a bookmark is what `record` does on every commit,
    // and one that un-privatised itself on the way would be the leak the axis
    // exists to prevent, arriving from the command nobody reads as a
    // disclosure.
    store
        .set_name("secret", Name::Revision(second))
        .expect("moving it");
    assert_eq!(
        store.bookmark("secret"),
        Some(Bookmark::private(Name::Revision(second)))
    );

    // Stating it is what changes it, in either direction.
    store
        .set_bookmark("secret", Bookmark::shared(Name::Revision(second)))
        .expect("sharing it");
    assert_eq!(
        fs::read_to_string(root.join("names/secret.txt")).expect("the file"),
        format!("revision {second}\n")
    );
}

/// Decision 0073: the other direction of `set_bookmark`, and what it takes is
/// the label alone. One removal for both axes, the directories 0071's names
/// made are tidied behind it, and a name already gone says so rather than
/// failing.
#[test]
fn deleting_a_bookmark_takes_the_label_and_nothing_recorded() {
    let (root, mut store) = corpus_store("bookmark-deletion");
    let id = corpus_revision("01-root.rev.txt");
    let held = store.documents().expect("readable").len();

    store
        .set_bookmark("feature/x", Bookmark::private(Name::Revision(id)))
        .expect("a nested private bookmark");
    store
        .set_name("main", Name::Revision(id))
        .expect("a flat name");

    assert!(store.remove_name("feature/x").expect("removing it"));
    assert!(!root.join("names/feature/x.txt").exists());
    assert_eq!(store.bookmark("feature/x"), None);
    // Decision 0071: a `names/feature/` holding nothing says a `feature/`
    // bookmark is here when none is, and `names/` itself is the boundary.
    assert!(!root.join("names/feature").exists());
    assert!(root.join("names").is_dir());

    // The work is where it was. A bookmark is a label, and `prune` takes only
    // superseded revisions, so deleting one collects nothing.
    assert!(store.revision(&id).is_some());
    assert_eq!(store.documents().expect("readable").len(), held);

    // A name already gone is not an error, and the answer says which happened.
    assert!(!store.remove_name("feature/x").expect("removing it again"));

    let reopened = Store::open(&root).expect("reopening");
    assert_eq!(reopened.bookmark("feature/x"), None);
    assert_eq!(
        reopened.bookmark("main"),
        Some(Bookmark::shared(Name::Revision(id))),
        "a deletion takes the name it was given and no other"
    );
}

#[test]
fn an_undelivered_parent_is_a_note_and_an_absent_predecessor_is_silent() {
    let (root, _) = corpus_store("incomplete");
    // Drop the root, orphaning the revisions that name it as a parent, and
    // drop the revision that 05 supersedes.
    fs::remove_file(root.join("revisions/01-root.rev.txt")).expect("removing the root");
    fs::remove_file(root.join("revisions/02-concurrent.rev.txt")).expect("removing a predecessor");

    let report = Store::check(&root);
    assert!(report.is_ok(), "an incomplete store is not a broken one");
    assert!(
        report
            .notes()
            .any(|finding| matches!(finding, Finding::MissingParent { .. }))
    );
    // Nothing reports the absent superseded revision: the successor carries
    // the evidence precisely so that it may be gone.
    let store = Store::open(&root).expect("still loads");
    assert!(!store.history().superseded().is_empty());
}

#[test]
fn a_conflicted_copy_is_only_a_legitimate_duplicate() {
    let (root, _) = corpus_store("conflicted");
    let source = root.join("revisions/03-other.rev.txt");
    fs::copy(
        &source,
        root.join("revisions/03-other (conflicted copy 2025-08-19).rev.txt"),
    )
    .expect("what a sync tool does");

    let report = Store::check(&root);
    assert!(report.is_ok(), "both files are legitimate revisions");
    assert!(
        report
            .notes()
            .any(|finding| matches!(finding, Finding::DuplicateContent { .. }))
    );
}

#[test]
fn a_store_of_an_unknown_version_refuses_rather_than_guesses() {
    let root = scratch("version").join("history");
    Store::init(&root).expect("a new store");
    fs::write(root.join("historica.txt"), "historica-v6\n").expect("a newer store");

    assert!(Store::open(&root).is_err());
    let report = Store::check(&root);
    assert!(!report.is_ok());
    assert!(
        report
            .errors()
            .any(|finding| matches!(finding, Finding::UnreadableStore { .. }))
    );
}

/// Decision 0069: the block between the format line and the blank line under
/// it is reserved and empty, and a reader that meets a line there says the
/// store was written by a newer Historica rather than reading past it.
#[test]
fn a_store_stating_a_layout_this_reader_lacks_refuses_rather_than_reads_on() {
    let root = scratch("layout").join("history");
    Store::init(&root).expect("a new store");
    fs::write(
        root.join("historica.txt"),
        "historica\nlayout something-later\n\nthe note\n",
    )
    .expect("a store a newer Historica wrote");

    let error = Store::open(&root).expect_err("a layout this reader lacks");
    let said = error.to_string();
    assert!(said.contains("layout something-later"), "{said}");
    assert!(said.contains("newer Historica"), "{said}");

    let report = Store::check(&root);
    assert!(!report.is_ok());
    assert!(
        report
            .errors()
            .any(|finding| matches!(finding, Finding::UnknownLayout { .. }))
    );
}

/// The gate is only useful if it is open by default, and `init` is what has to
/// leave it that way: the store this release writes states nothing under its
/// format line, so a later reader that grows the vocabulary still reads it.
#[test]
fn the_store_init_writes_states_nothing_under_its_format_line() {
    let root = scratch("layout-empty").join("history");
    Store::init(&root).expect("a new store");

    let header = fs::read_to_string(root.join("historica.txt")).expect("the header");
    let mut lines = header.lines();
    assert_eq!(lines.next(), Some("historica"));
    assert_eq!(lines.next(), Some(""), "the block is empty");
    assert!(Store::open(&root).is_ok());
    assert!(Store::check(&root).is_ok());
}

/// A note is decision 0021's courtesy and not a requirement, so a header that
/// is the format line and nothing else is a store. The block is empty there
/// too — the file simply ends before it could hold anything.
#[test]
fn a_header_of_nothing_but_the_format_line_is_a_store() {
    let root = scratch("layout-bare").join("history");
    Store::init(&root).expect("a new store");
    fs::write(root.join("historica.txt"), "historica\n").expect("a header with no note");

    assert!(Store::open(&root).is_ok());
    assert!(Store::check(&root).is_ok());
}

/// Decision 0004's rule that an error carries its correction, applied to the
/// one person the gate can inconvenience: someone who hand-wrote a note where
/// the block is and whose store this release stops opening.
#[test]
fn a_note_written_without_its_blank_line_is_told_what_to_do() {
    let root = scratch("layout-note").join("history");
    Store::init(&root).expect("a new store");
    fs::write(
        root.join("historica.txt"),
        "historica\nMy own notes about this folder.\n",
    )
    .expect("a hand-written header");

    let said = Store::open(&root)
        .expect_err("a note in the block")
        .to_string();
    assert!(said.contains("blank line"), "{said}");

    let report = Store::check(&root);
    let told = report
        .errors()
        .find(|finding| matches!(finding, Finding::UnknownLayout { .. }))
        .expect("a finding")
        .to_string();
    assert!(told.contains("blank line"), "{told}");
}

#[test]
fn every_finding_says_where_and_sorts_errors_first() {
    let (root, _) = corpus_store("report-shape");
    fs::write(root.join("revisions/broken.rev.txt"), b"nope\n").expect("a broken file");
    fs::write(root.join("revisions/stray.txt"), b"junk").expect("a stray file");

    let report = Store::check(&root);
    let severities: Vec<Severity> = report.findings().iter().map(Finding::severity).collect();
    let mut sorted = severities.clone();
    sorted.sort();
    assert_eq!(severities, sorted, "errors come first");

    for finding in report.findings() {
        assert!(!finding.to_string().is_empty());
    }
}

/// The tree corpus copied into a store: two files, a rename, and the operation
/// documents the revisions name.
fn tree_corpus_store(test: &str) -> (PathBuf, Store) {
    let corpus = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/corpus/tree");
    let root = scratch(test).join("history");
    let store = Store::init(&root).expect("a new store");
    for (directory, suffix) in [("revisions", ".rev.txt"), ("operations", "")] {
        for entry in fs::read_dir(corpus.join(directory)).expect("the corpus") {
            let path = entry.expect("an entry").path();
            let found = path.file_name().and_then(|name| name.to_str());
            // `operations/` takes everything: documents by their suffix, and
            // payloads — a file's own content — under any name at all.
            if let Some(name) = found.filter(|name| name.ends_with(suffix)) {
                fs::copy(&path, root.join(directory).join(name)).expect("copying");
            }
        }
    }
    let store = Store::open(store.root()).expect("reopening");
    (root, store)
}

/// The head of that corpus: the revision nothing names as a parent.
fn head_of(store: &Store) -> RevisionId {
    let parents: BTreeSet<RevisionId> = store
        .revisions()
        .flat_map(|(_, revision)| revision.parents.iter().copied())
        .collect();
    let heads: Vec<RevisionId> = store
        .revisions()
        .map(|(id, _)| *id)
        .filter(|id| !parents.contains(id))
        .collect();
    assert_eq!(heads.len(), 1, "the tree corpus is one chain");
    heads[0]
}

#[test]
fn a_store_materialises_the_tree_and_the_files_it_describes() {
    let (root, store) = tree_corpus_store("materialise");
    let head = head_of(&store);

    let tree = store.tree(&head).expect("the file set at the head");
    assert_eq!(tree.len(), 1);
    let (file, path) = tree.files().next().expect("the surviving file");
    assert_eq!(path, "docs/README.md");

    // Content comes from the operation documents the revisions name, which the
    // store loads by digest and never by filename.
    assert_eq!(
        store.content(&head, file).expect("the README").text(),
        "# Notes\n\nA journal kept in Historica, and the notes that came with it.\n"
    );
    assert_eq!(store.operations().unwrap().len(), 2);
    assert!(Store::check(&root).is_ok());
}

#[test]
fn a_broken_operation_document_stops_the_question_that_needs_it_and_nothing_else() {
    // Opening reads `revisions/` and not `operations/`, so a graph question is
    // answerable in a store whose content documents are unreadable, and the
    // strictness lands on whatever first asks what a revision did. `check` is
    // the command that reads everything deliberately, and it says so either
    // way.
    let (root, store) = tree_corpus_store("broken-operations");
    let head = head_of(&store);
    let before = store.tree(&head).expect("the file set at the head");
    // The corpus drops the entry at its head, so the README is the file that
    // survives and the entry's documents are on nothing this asks about.
    let file = *before.files().next().expect("the surviving file").0;
    let readable = store.content(&head, &file).expect("the README").text();

    let directory = root.join("operations");
    let break_it = |name: &str| {
        fs::write(
            directory.join(name),
            b"historica
nonsense
",
        )
        .expect("breaking it");
    };

    // The document belonging to the file this head dropped.
    break_it("02-entry.ops.txt");
    let store = Store::open(&root).expect("a store whose revisions still parse");
    assert_eq!(store.len(), 4);
    assert_eq!(store.tree(&head).expect("the file set"), before);

    // Asking what the directory holds is asking about every file in it, so
    // that is where the parse failure lands, named.
    let Err(error) = store.operations() else {
        panic!("the directory does not parse");
    };
    let rendered = error.to_string();
    assert!(rendered.contains("02-entry.ops.txt"), "{rendered}");

    // And nothing else: the README's own history is untouched by a broken
    // document that belongs to another file, which decision 0036 is what
    // makes true — a reader fetches the digests it needs rather than parsing
    // the directory before it will answer anything.
    assert_eq!(
        store
            .content(&head, &file)
            .expect("still the README")
            .text(),
        readable
    );

    // The document that file *does* need is the other half of the claim.
    // Decision 0036 makes the refusal about a digest rather than a filename:
    // identity is content, so bytes a person overwrote are a document this
    // store no longer holds, whatever the file is still called.
    break_it("03-readme.ops.txt");
    let store = Store::open(&root).expect("a store whose revisions still parse");
    store
        .content(&head, &file)
        .expect_err("the content that needed it");

    // `check` reads everything deliberately, and is where a file that will
    // not parse is named as the fault it is.
    let report = Store::check(&root);
    assert!(!report.is_ok());
    assert!(
        report
            .errors()
            .any(|finding| matches!(finding, Finding::Unparsable { .. }))
    );
    assert!(
        report
            .errors()
            .any(|finding| finding.to_string().contains("03-readme.ops.txt")),
        "check names the file: {:?}",
        report.errors().map(ToString::to_string).collect::<Vec<_>>()
    );
}

#[test]
fn renaming_every_operation_document_changes_nothing() {
    // Decision 0003's rule, applied to the second kind of document: identity
    // is content, and a filename is presentation.
    let (root, store) = tree_corpus_store("rename-operations");
    let head = head_of(&store);
    let before = store.tree(&head).expect("a tree");

    let directory = root.join("operations");
    for (index, entry) in fs::read_dir(&directory).expect("operations").enumerate() {
        let path = entry.expect("an entry").path();
        // A document keeps a document suffix — the suffix is the claim to be
        // one — and a payload keeps having none, for the same reason.
        let name = if path.to_string_lossy().ends_with(".ops.txt") {
            format!("{index}-renamed.ops.txt")
        } else {
            format!("{index}-renamed")
        };
        fs::rename(&path, directory.join(name)).expect("renaming");
    }

    let store = Store::open(&root).expect("reopening a renamed store");
    assert_eq!(store.tree(&head).expect("a tree"), before);
    assert_eq!(store.operations().unwrap().len(), 2);
    assert!(Store::check(&root).is_ok());
}

#[test]
fn a_document_that_disagrees_with_its_file_is_an_error() {
    // The error decision 0007 asked for by name, which needed 0008's tree to
    // know which document belongs to which file.
    let (root, mut store) = tree_corpus_store("disagreeing-content");
    let head = head_of(&store);
    let (file, _) = {
        let tree = store.tree(&head).expect("a tree");
        let (file, path) = tree.files().next().expect("the README");
        (*file, path.to_owned())
    };

    let wrong = OperationDocument::parse(b"historica\n\ndelete 0 1\n-not what is there\n")
        .expect("a document that parses");
    let wrong = store.insert_operation(&wrong).expect("writing it");

    let mut revision = store
        .get(&head)
        .expect("readable")
        .expect("the head")
        .clone();
    revision.change = "ztkwnrvzlmyxqsotnkwlpvzr".parse().expect("a change ID");
    revision.parents = BTreeSet::from([head]);
    revision.added.clear();
    revision.moved.clear();
    revision.dropped.clear();
    revision.edited = [(file, wrong)].into_iter().collect();
    store.insert(&revision).expect("writing the revision");

    let report = Store::check(&root);
    assert!(!report.is_ok(), "a store that contradicts itself fails");
    let disagreements: Vec<&Finding> = report
        .errors()
        .filter(|finding| matches!(finding, Finding::ContentDisagrees { .. }))
        .collect();
    assert_eq!(disagreements.len(), 1, "{:?}", report.findings());
    let rendered = disagreements[0].to_string();
    assert!(rendered.contains("not what is there"), "{rendered}");

    // And the store says the same thing when asked for the file directly.
    let error = store
        .content(&revision.id(), &file)
        .expect_err("a document applied to the wrong file");
    assert!(error.to_string().contains("corrupt"), "{error}");
}

/// Decision 0092: a reader holds the state it was asked for to the digest
/// stated about it, and leaves the steps on the way to `check`.
///
/// A digest stated wrongly partway down a history changes no state a walk
/// computes, since no state is computed from a stated digest. So a later
/// revision that edits the file again reads; the revision that states it, and
/// one that holds what it holds, do not; and a refusal names the first
/// document that is wrong, as every step being hashed named it.
#[test]
fn a_wrong_digest_on_the_way_is_checks_and_the_one_asked_for_is_the_readers() {
    let (root, mut store) = tree_corpus_store("a-wrong-digest-on-the-way");
    let head = head_of(&store);
    let readme = *store
        .tree(&head)
        .expect("a tree")
        .files()
        .next()
        .expect("the README")
        .0;
    let base = store
        .get(&head)
        .expect("readable")
        .expect("the head")
        .clone();
    let mut changes = ["ztkwnrvzlmyxqsotnkwlpvzr", "ztkwnrvzlmyxqsotnkwlpvzs"]
        .into_iter()
        .chain(["ztkwnrvzlmyxqsotnkwlpvzt", "ztkwnrvzlmyxqsotnkwlpvzu"]);
    let mut on = |store: &mut Store, parent: RevisionId, document: Option<&str>| {
        let mut revision = base.clone();
        revision.change = changes
            .next()
            .expect("a change")
            .parse()
            .expect("a change ID");
        revision.parents = BTreeSet::from([parent]);
        revision.added.clear();
        revision.moved.clear();
        revision.dropped.clear();
        revision.edited.clear();
        if let Some(document) = document {
            let document = OperationDocument::parse(document.as_bytes()).expect("it parses");
            let written = store.insert_operation(&document).expect("writing it");
            revision.edited = [(readme, written)].into_iter().collect();
        }
        store.insert(&revision).expect("writing the revision");
        revision.id()
    };
    let rest = "\nA journal kept in Historica, and the notes that came with it.\n";
    let nobody = digest(b"no file holds these bytes");
    let retitled = |from: &str, to: &str, result: RevisionId| {
        format!("historica\nresult {result}\n\ndelete 0 1\n-{from}\ninsert 0\n+{to}\n")
    };

    // A digest no file has, stated where the title is changed.
    let lying = on(
        &mut store,
        head,
        Some(&retitled("# Notes", "# Journal", nobody)),
    );
    // Changed again, stating the digest of what it produces.
    let again = format!("# Notes again\n{rest}");
    let honest = on(
        &mut store,
        lying,
        Some(&retitled(
            "# Journal",
            "# Notes again",
            digest(again.as_bytes()),
        )),
    );
    // One that says nothing of the README holds what the lying one holds.
    let quiet = on(&mut store, lying, None);
    // And one that is wrong too, after the first.
    let worse = on(
        &mut store,
        lying,
        Some(&retitled("# Journal", "# Log", nobody)),
    );
    let store = Store::open(&root).expect("reopening");

    assert_eq!(
        store.content(&honest, &readme).expect("the README").text(),
        again
    );
    for asked in [lying, quiet, worse] {
        match store.content(&asked, &readme) {
            Err(MaterialiseError::Content {
                revision,
                error: ReplayError::ResultDisagrees { stated, .. },
                ..
            }) => {
                assert_eq!(revision, lying, "the first document that is wrong");
                assert_eq!(stated, nobody);
            }
            other => panic!("{other:?}"),
        }
    }

    let report = Store::check(&root);
    assert!(
        report
            .errors()
            .any(|finding| finding.to_string().contains("and replaying it produces")),
        "{:?}",
        report.findings()
    );
}

/// The README of the tree corpus, the revision at its head, and that
/// revision's document to copy new ones from.
fn readme_at_head(store: &Store) -> (RevisionId, FileId, RevisionDocument) {
    let head = head_of(store);
    let readme = *store
        .tree(&head)
        .expect("a tree")
        .files()
        .next()
        .expect("the README")
        .0;
    let base = store
        .get(&head)
        .expect("readable")
        .expect("the head")
        .clone();
    (head, readme, base)
}

/// A revision on `parents` that edits `file` with `document`, or says nothing
/// of it, under the `n`th of a run of change IDs.
fn revision_on(
    store: &mut Store,
    base: &RevisionDocument,
    file: FileId,
    n: usize,
    parents: &[RevisionId],
    document: Option<&str>,
) -> RevisionId {
    const DIGITS: &[u8] = b"klmnopqrstuvwxyz";
    let mut change = String::from("ztkwnrvzlmyxqsotnkwl");
    for place in (0..4).rev() {
        change.push(DIGITS[(n >> (4 * place)) & 15] as char);
    }
    let mut revision = base.clone();
    revision.change = change.parse().expect("a change ID");
    revision.parents = parents.iter().copied().collect();
    revision.added.clear();
    revision.moved.clear();
    revision.dropped.clear();
    revision.edited.clear();
    if let Some(document) = document {
        let document = OperationDocument::parse(document.as_bytes()).expect("it parses");
        let written = store.insert_operation(&document).expect("writing it");
        revision.edited = [(file, written)].into_iter().collect();
    }
    store.insert(&revision).expect("writing the revision");
    revision.id()
}

/// The README's title changed from `from` to `to`, stating `result`.
fn retitled(from: &str, to: &str, result: RevisionId) -> String {
    format!("historica\nresult {result}\n\ndelete 0 1\n-{from}\ninsert 0\n+{to}\n")
}

/// The rest of the README, under its title.
const README_REST: &str = "\nA journal kept in Historica, and the notes that came with it.\n";

/// Asking for `file` at `asked` refuses, naming `named` and the digest it
/// stated.
fn refuses_naming(
    store: &Store,
    asked: RevisionId,
    file: FileId,
    named: RevisionId,
    stated: RevisionId,
) {
    match store.content(&asked, &file) {
        Err(MaterialiseError::Content {
            revision,
            error: ReplayError::ResultDisagrees { stated: found, .. },
            ..
        }) => {
            assert_eq!(revision, named, "the first document that is wrong");
            assert_eq!(found, stated);
        }
        other => panic!("{other:?}"),
    }
}

/// Decision 0092: a reader that skipped an earlier digest and then fails on
/// a later step for any other reason walks again with every step hashed, so
/// the refusal names the earlier document, as it did when every step was.
#[test]
fn a_wrong_digest_on_the_way_is_named_before_a_later_step_that_fails() {
    let (root, mut store) = tree_corpus_store("a-wrong-digest-before-a-failing-step");
    let (head, readme, base) = readme_at_head(&store);
    let nobody = digest(b"no file holds these bytes");
    let lying = revision_on(
        &mut store,
        &base,
        readme,
        0,
        &[head],
        Some(&retitled("# Notes", "# Journal", nobody)),
    );
    // A delete quoting a title the file does not have, stating the digest
    // the edit would have produced had the quote agreed.
    let log = format!("# Log\n{README_REST}");
    let misquoting = revision_on(
        &mut store,
        &base,
        readme,
        1,
        &[lying],
        Some(&retitled(
            "# Not the title",
            "# Log",
            digest(log.as_bytes()),
        )),
    );
    // A delete past the end of the file.
    let beyond = revision_on(
        &mut store,
        &base,
        readme,
        2,
        &[lying],
        Some(&format!(
            "historica\nresult {}\n\ndelete 99 1\n-# Journal\n",
            digest(README_REST.as_bytes())
        )),
    );
    let store = Store::open(&root).expect("reopening");
    for asked in [misquoting, beyond] {
        refuses_naming(&store, asked, readme, lying, nobody);
    }
}

/// Decision 0092: a merge whose parents agree is owed every check its
/// parents are. Two edits can produce one state and state different digests
/// of it; the merge holds the state the wrong one states, and refuses
/// whichever parent its ID sorts first.
#[test]
fn agreeing_parents_are_each_held_to_the_digest_they_state() {
    let (root, mut store) = tree_corpus_store("agreeing-parents-each-held");
    let (head, readme, base) = readme_at_head(&store);
    let nobody = digest(b"no file holds these bytes");
    let journal = format!("# Journal\n{README_REST}");
    // The same edit twice, one stating a digest no file has and one the
    // right digest, a pair to a change ID, until one pair's honest revision
    // sorts before its lying one and another's after.
    let (mut before, mut after) = (None, None);
    for n in 0..64 {
        let lying = revision_on(
            &mut store,
            &base,
            readme,
            2 * n,
            &[head],
            Some(&retitled("# Notes", "# Journal", nobody)),
        );
        let honest = revision_on(
            &mut store,
            &base,
            readme,
            2 * n + 1,
            &[head],
            Some(&retitled(
                "# Notes",
                "# Journal",
                digest(journal.as_bytes()),
            )),
        );
        if honest < lying {
            before.get_or_insert((honest, lying));
        } else {
            after.get_or_insert((honest, lying));
        }
        if before.is_some() && after.is_some() {
            break;
        }
    }
    let pairs = [before.expect("one before"), after.expect("one after")];
    let merges = pairs.map(|(honest, lying)| {
        revision_on(&mut store, &base, readme, 1000, &[honest, lying], None)
    });
    // Each merge on a store just opened, before anything has read a parent:
    // a parent read first is held in memory under its own digest, and the
    // walk takes it from there.
    for ((honest, lying), merge) in pairs.into_iter().zip(merges) {
        let store = Store::open(&root).expect("reopening");
        refuses_naming(&store, merge, readme, lying, nobody);
        assert_eq!(
            store.content(&honest, &readme).expect("the README").text(),
            journal
        );
    }
}

/// Decision 0093: a walk lets go of a state once the last step that reads
/// it has, so that step moves it rather than copying it. Which step is last
/// is counted before the walk, and a state two steps read is held for both:
/// a fork both sides edit, a statement a revision that skips the file holds,
/// and a merge of two sides that agree, each asked about on a store just
/// opened so that nothing is taken from memory.
#[test]
fn a_state_two_steps_read_is_there_for_both() {
    let (root, mut store) = tree_corpus_store("a-state-two-steps-read");
    let (head, readme, base) = readme_at_head(&store);
    let titled = |title: &str| format!("{title}\n{README_REST}");
    let to = |from: &str, to: &str| retitled(from, to, digest(titled(to).as_bytes()));
    // The head's state is read by three edits.
    let journal = revision_on(
        &mut store,
        &base,
        readme,
        0,
        &[head],
        Some(&to("# Notes", "# Journal")),
    );
    let log = revision_on(
        &mut store,
        &base,
        readme,
        1,
        &[head],
        Some(&to("# Notes", "# Log")),
    );
    let again = revision_on(
        &mut store,
        &base,
        readme,
        2,
        &[head],
        Some(&to("# Notes", "# Journal")),
    );
    // A revision that says nothing of the file holds `journal`'s state, and
    // an edit on it reads that state through it.
    let quiet = revision_on(&mut store, &base, readme, 3, &[journal], None);
    let diary = revision_on(
        &mut store,
        &base,
        readme,
        4,
        &[quiet],
        Some(&to("# Journal", "# Diary")),
    );
    // A merge of the two sides that agree, and an edit on the merge.
    let merge = revision_on(&mut store, &base, readme, 5, &[journal, again], None);
    let after = revision_on(
        &mut store,
        &base,
        readme,
        6,
        &[merge],
        Some(&to("# Journal", "# Book")),
    );
    // And one revision on both edits, which reads `journal` twice over.
    let both = revision_on(&mut store, &base, readme, 7, &[diary, after], None);
    // A file created on `journal` waits for it and reads none of it, and a
    // revision on the creation and `both` reaches `journal` both ways.
    let notes: FileId = "zzzzkkkkllllmmmmnnnnoooo".parse().expect("a file ID");
    let payload = store
        .insert_payload(b"Fresh\n")
        .expect("writing the payload");
    let mut created = base.clone();
    created.change = "ztkwnrvzlmyxqsotnkwlkkkz".parse().expect("a change ID");
    created.parents = [journal].into_iter().collect();
    created.added.clear();
    created.moved.clear();
    created.dropped.clear();
    created.edited.clear();
    created.added = [(notes, "notes.md".to_string())].into_iter().collect();
    created.text = [(notes, payload)].into_iter().collect();
    let anew = store.insert(&created).expect("writing the creation");
    let whole = revision_on(&mut store, &base, readme, 9, &[both, anew], None);
    for (asked, title) in [
        (head, "# Notes"),
        (journal, "# Journal"),
        (log, "# Log"),
        (quiet, "# Journal"),
        (diary, "# Diary"),
        (merge, "# Journal"),
        (after, "# Book"),
        (anew, "# Journal"),
    ] {
        let store = Store::open(&root).expect("reopening");
        assert_eq!(
            store.content(&asked, &readme).expect("the README").text(),
            titled(title),
            "asked at the revision that says {title}"
        );
    }
    // The two sides disagree, and nothing states the merge: the algorithm
    // answers, from both sides' states, each read in full. The revision on
    // the creation and `both` holds the same README, and the created file.
    let merged =
        "# Book\n# Diary\n\nA journal kept in Historica, and the notes that came with it.\n";
    for (asked, file, text) in [
        (both, readme, merged),
        (whole, readme, merged),
        (whole, notes, "Fresh\n"),
    ] {
        let store = Store::open(&root).expect("reopening");
        assert_eq!(
            store.content(&asked, &file).expect("the file").text(),
            text,
            "asked at {asked}"
        );
    }
    // And one store asked about all of them in turn, which reads each from
    // the last.
    let store = Store::open(&root).expect("reopening");
    for (asked, file, text) in [
        (after, readme, titled("# Book")),
        (diary, readme, titled("# Diary")),
        (log, readme, titled("# Log")),
        (merge, readme, titled("# Journal")),
        (quiet, readme, titled("# Journal")),
        (whole, notes, "Fresh\n".to_string()),
        (both, readme, merged.to_string()),
        (anew, readme, titled("# Journal")),
    ] {
        assert_eq!(
            store.content(&asked, &file).expect("the file").text(),
            text,
            "asked at {asked}, with the store warm"
        );
    }
}

#[test]
fn an_undelivered_operation_document_is_a_note() {
    // Transport has more to deliver, which is ordinary — the same judgement
    // decision 0006 made about an undelivered parent.
    let (root, store) = tree_corpus_store("undelivered-operations");
    let head = head_of(&store);
    for entry in fs::read_dir(root.join("operations")).expect("operations") {
        fs::remove_file(entry.expect("an entry").path()).expect("removing");
    }

    let report = Store::check(&root);
    assert!(report.is_ok(), "{:?}", report.findings());
    let missing = report
        .notes()
        .filter(|finding| {
            matches!(
                finding,
                Finding::MissingOperations { .. } | Finding::MissingPayload { .. }
            )
        })
        .count();
    assert_eq!(missing, 4, "{:?}", report.findings());

    // Asking for content says what is missing rather than guessing. The
    // README's chain starts at its payload, so that is the absence it meets.
    let store = Store::open(store.root()).expect("reopening");
    let tree = store.tree(&head).expect("the tree still replays");
    let (file, _) = tree.files().next().expect("the README");
    assert!(matches!(
        store.content(&head, file),
        Err(historica::store::MaterialiseError::MissingPayload { .. }
            | historica::store::MaterialiseError::MissingOperations { .. })
    ));
}

#[test]
fn a_concurrent_history_materialises_rather_than_being_refused() {
    // The revisions corpus has a merge in it, and the store now walks it:
    // 0008's rules for the tree, 0007's replay for content.
    let (_, store) = corpus_store("concurrent");
    let merge = store
        .revisions()
        .find(|(_, revision)| revision.parents.len() > 1)
        .map(|(id, _)| *id)
        .expect("the corpus has a merge");

    let merged = store.merged_tree(&merge).expect("a tree at a merge");
    assert!(
        merged.tree.is_empty() && merged.contested.is_empty(),
        "these revisions state no tree facts, so the file set is empty"
    );
}

/// One revision recorded from the folder as it stands, for the tests below.
fn record_folder(
    store: &mut Store,
    base: &Path,
    parents: Vec<RevisionId>,
    message: &str,
) -> historica::record::Recorded {
    record_folder_by(
        store,
        base,
        parents,
        message,
        "Adam Harris <adam@example.com>",
    )
}

/// [`record_folder`], by somebody else.
fn record_folder_by(
    store: &mut Store,
    base: &Path,
    parents: Vec<RevisionId>,
    message: &str,
    author: &str,
) -> historica::record::Recorded {
    use historica::record::{Clock as _, Platform, Recording, Restriction, record};
    use historica::working::Working;

    let mut platform = Platform;
    let working = Working::read(base, store.skipped()).expect("the folder");
    record(
        store,
        &working,
        &Recording {
            parents,
            author: author.to_owned(),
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

/// Decision 0030 deferred "materialising a revision into a directory
/// elsewhere", which needs no position and no rule beyond an empty
/// destination, and left it waiting for something to need it.
///
/// This is that, and the whole shape of what needs it: lay a past revision out
/// somewhere, work in it, and record the result against that revision — with
/// the folder beside the store never moving, so 0030's refusal is untouched
/// and no position is written anywhere. What makes it worth sharing `update`'s
/// machinery rather than writing the loop per caller is the three files here:
/// a payload is written as its bytes rather than as text, and a mode comes
/// with the file it belongs to.
#[test]
fn a_revision_is_laid_out_in_an_empty_directory_and_recorded_back_from_it() {
    use historica::fs::{Disk, Filesystem as _};
    use historica::update;
    use historica::working::Working;

    let root = scratch("lay-out");
    let base = root.join("repo");
    fs::create_dir_all(&base).expect("a repository");
    let mut store = Store::init(base.join("history")).expect("a new store");

    fs::write(base.join("notes.md"), "First thought.\n").expect("a file");
    fs::write(base.join("photo.bin"), [0u8, 159, 146, 150]).expect("bytes, not lines");
    fs::write(base.join("run.sh"), "#!/bin/sh\necho hi\n").expect("a script");
    Disk.set_executable(&base.join("run.sh"), true)
        .expect("a mode this platform has");
    let first = record_folder(&mut store, &base, Vec::new(), "Start a journal");

    fs::write(base.join("notes.md"), "First thought.\nA draft.\n").expect("a file");
    record_folder(&mut store, &base, vec![first.revision], "A draft");

    let elsewhere = root.join("elsewhere");
    fs::create_dir_all(&elsewhere).expect("an empty directory");
    let into = Working::read(&elsewhere, store.skipped()).expect("walking nothing");
    let plan =
        update::plan_into(&store, &into, &elsewhere, &first.revision).expect("laying it out");
    let applied = update::apply(&store, &into, &elsewhere, &plan).expect("applying");
    assert_eq!(applied.wrote.len(), 3, "{applied:?}");

    assert_eq!(
        fs::read_to_string(elsewhere.join("notes.md")).expect("the file"),
        "First thought.\n",
        "the past revision, not the head"
    );
    assert_eq!(
        fs::read(elsewhere.join("photo.bin")).expect("the payload"),
        vec![0u8, 159, 146, 150],
        "a payload is its bytes"
    );
    assert_eq!(
        Disk.executable(&elsewhere.join("run.sh")).expect("asking"),
        Some(true),
        "the mode came with the file"
    );

    // Work in it, and record against the revision it holds. The store is the
    // origin's throughout: nothing was exported and no history was copied.
    fs::write(elsewhere.join("notes.md"), "First thought.\nAnother way.\n").expect("a file");
    let branched = record_folder(&mut store, &elsewhere, vec![first.revision], "Another way");
    let tree = store.tree(&branched.revision).expect("its tree");
    let (file, _) = tree
        .files()
        .find(|(_, path)| *path == "notes.md")
        .expect("notes.md");
    assert_eq!(
        store
            .content(&branched.revision, file)
            .expect("its content")
            .text(),
        "First thought.\nAnother way.\n"
    );

    // The folder beside the store never moved, which is the whole point.
    assert_eq!(
        fs::read_to_string(base.join("notes.md")).expect("the folder"),
        "First thought.\nA draft.\n"
    );
    assert!(Store::check(store.root()).is_ok());

    // And the safety rule: a directory holding something is refused by name.
    let again = Working::read(&elsewhere, store.skipped()).expect("walking it again");
    let error = update::plan_into(&store, &again, &elsewhere, &first.revision)
        .expect_err("a directory that holds something");
    let rendered = error.to_string();
    assert!(rendered.contains("notes.md"), "{rendered}");
    assert!(rendered.contains("holding nothing"), "{rendered}");
}

/// Decision 0025's per-file rule over `Disk`, where the guard is
/// fs-transaction's: `write_if` stages the plan's look as an expectation
/// inside the apply that writes, so the comparison and the write are one
/// operation — and a set of one op takes the journal-free fast path, so no
/// journal file ever appears beside a person's own files.
#[test]
fn a_raced_edit_is_left_by_the_disk_update_too() {
    use historica::update;
    use historica::working::Working;

    let root = scratch("update-drift");
    let base = root.join("repo");
    fs::create_dir_all(&base).expect("a repository");
    let mut store = Store::init(base.join("history")).expect("a new store");

    fs::write(base.join("notes.md"), "First thought.\n").expect("a file");
    let first = record_folder(&mut store, &base, Vec::new(), "Start a journal");
    fs::write(base.join("notes.md"), "First thought.\nA second one.\n").expect("a file");
    let second = record_folder(&mut store, &base, vec![first.revision], "A second thought");

    // The folder stands at the first revision — recorded bytes, so the plan
    // may write the head back over them.
    fs::write(base.join("notes.md"), "First thought.\n").expect("recorded bytes");
    let working = Working::read(&base, store.skipped()).expect("the folder");
    let plan = update::plan(
        &store,
        &working,
        &base,
        &second.revision,
        &historica::following::Following::Everything,
    )
    .expect("a plan");
    assert_eq!(plan.writes.len(), 1, "one file differs");

    // The race: an edit lands after the plan looked and before apply does.
    fs::write(base.join("notes.md"), "work the plan never saw\n").expect("the race");

    let applied = update::apply(&store, &working, &base, &plan).expect("applying");
    assert!(applied.wrote.is_empty(), "{applied:?}");
    assert_eq!(
        applied.left,
        [(
            "notes.md".to_owned(),
            "it changed underneath the update".to_owned()
        )]
    );
    assert_eq!(
        fs::read_to_string(base.join("notes.md")).expect("still here"),
        "work the plan never saw\n",
        "a raced edit is not update's to clobber"
    );
    // The fast path journaled nothing next to the person's own files.
    assert!(!base.join(".fstx-journal").exists());
}

/// The guard itself, arm by arm: `Disk::write_if` answers `Drifted` and
/// leaves the destination alone wherever the path does not hold exactly what
/// the caller said — present where nothing was expected, holding other
/// bytes, or gone — and writes only where the expectation holds, making the
/// destination's directories on the way.
#[test]
fn write_if_answers_drifted_rather_than_writing_over_a_race() {
    use historica::fs::{Disk, Filesystem as _, Guarded};

    let root = scratch("write-if");
    let path = root.join("doc.md");

    // A guarded create expects nothing; something standing there is a drift.
    fs::write(&path, "raced").expect("the race");
    assert_eq!(
        Disk.write_if(&path, None, b"new").expect("an answer"),
        Guarded::Drifted
    );
    assert_eq!(fs::read_to_string(&path).expect("untouched"), "raced");

    // A replacement expects the bytes last seen, exactly.
    assert_eq!(
        Disk.write_if(&path, Some(b"stale"), b"new")
            .expect("an answer"),
        Guarded::Drifted
    );
    assert_eq!(fs::read_to_string(&path).expect("untouched"), "raced");
    assert_eq!(
        Disk.write_if(&path, Some(b"raced"), b"new")
            .expect("an answer"),
        Guarded::Written
    );
    assert_eq!(fs::read_to_string(&path).expect("replaced"), "new");

    // A file that went away is a drift too, not a quiet re-creation.
    let gone = root.join("gone.md");
    assert_eq!(
        Disk.write_if(&gone, Some(b"was"), b"new")
            .expect("an answer"),
        Guarded::Drifted
    );
    assert!(!gone.exists());

    // A guarded create lands where nothing stands, parents included.
    let fresh = root.join("deep/fresh.md");
    assert_eq!(
        Disk.write_if(&fresh, None, b"made").expect("an answer"),
        Guarded::Written
    );
    assert_eq!(fs::read_to_string(&fresh).expect("created"), "made");
}

#[test]
fn abandoning_a_head_leaves_the_change_abandoned_and_the_content_its_parents() {
    use historica::record::{Abandoning, Clock as _, Platform, abandon};

    let base = scratch("abandon-library");
    let mut store = Store::init(base.join("history")).expect("a new store");

    fs::write(base.join("notes.md"), "First thought.\n").expect("a file");
    let first = record_folder(&mut store, &base, Vec::new(), "Start a journal");
    fs::write(base.join("notes.md"), "First thought.\nA draft.\n").expect("a file");
    let second = record_folder(&mut store, &base, vec![first.revision], "A draft");

    let mut platform = Platform;
    let abandoned = abandon(
        &mut store,
        &Abandoning {
            only: false,
            revision: second.revision,
            author: "Adam Harris <adam@example.com>".to_owned(),
            when: platform.now().expect("a clock"),
            message: "The draft does not survive its own example".to_owned(),
        },
        &mut platform,
    )
    .expect("abandoning a head");

    // Decision 0013: the change is `Abandoned` — every revision of it
    // superseded by a revision of another change — and reached deliberately.
    let history = store.history();
    assert!(matches!(
        history.change_state(&second.change),
        ChangeState::Abandoned
    ));

    // The tombstone is the head, and the only current one.
    let heads = history.childless();
    let superseded = history.superseded();
    let current: Vec<_> = heads.difference(&superseded).collect();
    assert_eq!(current, vec![&abandoned.revision]);

    // Content at the tombstone is content at its parent: nothing was undone,
    // because nothing that was undone was ever an ancestor.
    let file = *first.plan.added.keys().next().expect("the file");
    assert_eq!(
        store
            .content(&abandoned.revision, &file)
            .expect("content at the tombstone")
            .text(),
        store
            .content(&first.revision, &file)
            .expect("content at the parent")
            .text(),
    );
    assert!(Store::check(store.root()).is_ok());
}

#[test]
fn abandoning_wants_a_reason_and_a_run_that_is_a_line() {
    use historica::record::{Abandoning, Clock as _, Platform, RecordError, abandon};

    let base = scratch("abandon-refusals-library");
    let mut store = Store::init(base.join("history")).expect("a new store");

    fs::write(base.join("notes.md"), "Base.\n").expect("a file");
    let root = record_folder(&mut store, &base, Vec::new(), "Base");
    fs::write(base.join("notes.md"), "Base.\nLeft.\n").expect("a file");
    let left = record_folder(&mut store, &base, vec![root.revision], "Left");
    fs::write(base.join("notes.md"), "Base.\nRight.\n").expect("a file");
    let _right = record_folder(&mut store, &base, vec![root.revision], "Right");

    let platform = Platform;
    let abandoning = |revision, message: &str| Abandoning {
        revision,
        only: false,
        author: "Adam Harris <adam@example.com>".to_owned(),
        when: platform.now().expect("a clock"),
        message: message.to_owned(),
    };

    // No reason is a refusal: the reason is the only thing a tombstone carries.
    assert!(matches!(
        abandon(&mut store, &abandoning(left.revision, "  "), &mut Platform),
        Err(RecordError::NoReasonGiven)
    ));
    // A fork is two lines of work where a person named one.
    assert!(matches!(
        abandon(&mut store, &abandoning(root.revision, "why"), &mut Platform),
        Err(RecordError::Forked { .. })
    ));
}

/// Squash a run in the library, as the CLI does, with the clock and the
/// random source the platform gives.
fn squash_run(
    store: &mut Store,
    base: RevisionId,
    tip: RevisionId,
    message: Option<&str>,
) -> Result<historica::record::squash::Squashed, historica::record::RecordError> {
    use historica::record::squash::{Squashing, squash};
    use historica::record::{Clock as _, Platform};

    let mut platform = Platform;
    squash(
        store,
        &Squashing {
            base,
            tip,
            message: message.map(str::to_owned),
            reviser: "Adam Harris <adam@example.com>".to_owned(),
            revised: platform.now().expect("a clock"),
        },
        &mut platform,
    )
}

/// Every file at a revision, by path, as its bytes: what two revisions have
/// to agree on to hold the same folder.
fn folder_at(store: &Store, revision: &RevisionId) -> Vec<(String, String)> {
    let tree = store.tree(revision).expect("a tree");
    let mut files: Vec<(String, String)> = tree
        .entries()
        .map(|(file, entry)| {
            let held = match entry.payload {
                Some(payload) => format!("bytes {payload}"),
                None => store.content(revision, file).expect("content").text(),
            };
            (entry.path.clone(), held)
        })
        .collect();
    files.sort();
    files
}

/// Decision 0082. A run with a split and the merge that joined it — two
/// lines through one page, the shape a device racing itself leaves — is one
/// revision after a squash: it stands on the base, holds exactly what the tip
/// held, and supersedes every revision of the run, whose changes are then
/// squashed away (0001's `Abandoned`).
#[test]
fn a_squash_states_the_tip_once_and_supersedes_the_run() {
    let base = scratch("squash-library");
    let mut store = Store::init(base.join("history")).expect("a new store");

    fs::write(base.join("day.md"), "Morning.\n").expect("a file");
    fs::write(base.join("old.md"), "Going.\n").expect("a file");
    fs::write(base.join("photo.bin"), [0xff, 0x00, 0x01]).expect("bytes");
    let root = record_folder(&mut store, &base, Vec::new(), "Begin");

    fs::write(base.join("day.md"), "Morning. It rained\n").expect("typing");
    let left = record_folder(&mut store, &base, vec![root.revision], "");
    fs::write(base.join("day.md"), "Morning. It rained all day\n").expect("typing");
    let right = record_folder(&mut store, &base, vec![root.revision], "");
    // Joined by a sync, which names itself so that every device writes the
    // same merge: the work is still one author's.
    fs::write(base.join("day.md"), "Morning. It rained all day.\n").expect("joined");
    let joined = record_folder_by(
        &mut store,
        &base,
        vec![left.revision, right.revision],
        "Join",
        "Sync <merge@example.com>",
    );
    fs::remove_file(base.join("old.md")).expect("a deletion");
    fs::write(base.join("new.md"), "Arrived.\n").expect("an addition");
    fs::write(base.join("photo.bin"), [0xff, 0x00, 0x02]).expect("new bytes");
    let tip = record_folder(&mut store, &base, vec![joined.revision], "Tidy");

    let squashed = squash_run(&mut store, root.revision, tip.revision, None).expect("a squash");

    assert_eq!(squashed.superseded.len(), 4);
    assert_eq!(
        folder_at(&store, &squashed.revision),
        folder_at(&store, &tip.revision),
        "the squash holds what the tip held"
    );
    let document = store
        .get(&squashed.revision)
        .expect("readable")
        .expect("held")
        .clone();
    assert_eq!(document.parents, BTreeSet::from([root.revision]));
    assert_eq!(document.author, "Adam Harris <adam@example.com>");
    assert_eq!(
        document.message, "Join\n\nTidy",
        "the run's messages, in order"
    );

    let history = store.history();
    let current: Vec<_> = history
        .childless()
        .difference(&history.superseded())
        .copied()
        .collect();
    assert_eq!(current, vec![squashed.revision]);
    for change in [left.change, right.change, joined.change, tip.change] {
        assert!(matches!(
            history.change_state(&change),
            ChangeState::Abandoned
        ));
    }
    assert!(Store::check(store.root()).is_ok());
}

/// What stood on the tip is carried onto the squash in the same act, and
/// holds what it held; a change bookmark on the squashed work follows it.
#[test]
fn a_squash_carries_what_stood_on_the_tip() {
    let base = scratch("squash-carry-library");
    let mut store = Store::init(base.join("history")).expect("a new store");

    fs::write(base.join("day.md"), "One.\n").expect("a file");
    let root = record_folder(&mut store, &base, Vec::new(), "Begin");
    fs::write(base.join("day.md"), "One.\nTwo.\n").expect("typing");
    let middle = record_folder(&mut store, &base, vec![root.revision], "");
    fs::write(base.join("day.md"), "One.\nTwo.\nThree.\n").expect("typing");
    let tip = record_folder(&mut store, &base, vec![middle.revision], "");
    fs::write(base.join("day.md"), "One.\nTwo.\nThree.\nTomorrow.\n").expect("more");
    let later = record_folder(&mut store, &base, vec![tip.revision], "Tomorrow");
    store
        .set_name("draft", Name::Change(tip.change))
        .expect("a bookmark");

    let squashed =
        squash_run(&mut store, root.revision, tip.revision, Some("The day")).expect("a squash");

    let [step] = squashed.carried.steps.as_slice() else {
        panic!(
            "one revision carried, not {:?}",
            squashed.carried.steps.len()
        );
    };
    assert_eq!(step.predecessor, later.revision);
    assert_eq!(
        folder_at(&store, &step.revision),
        folder_at(&store, &later.revision)
    );
    assert_eq!(squashed.advanced, vec!["draft".to_owned()]);
    assert!(Store::check(store.root()).is_ok());
}

#[test]
fn a_squash_refuses_what_it_cannot_state_as_one_revision() {
    use historica::record::RecordError;

    let base = scratch("squash-refusals-library");
    let mut store = Store::init(base.join("history")).expect("a new store");

    fs::write(base.join("day.md"), "One.\n").expect("a file");
    let root = record_folder(&mut store, &base, Vec::new(), "Begin");
    fs::write(base.join("day.md"), "One.\nTwo.\n").expect("typing");
    let middle = record_folder(&mut store, &base, vec![root.revision], "");
    fs::write(base.join("day.md"), "One.\nTwo.\nThree.\n").expect("typing");
    let tip = record_folder(&mut store, &base, vec![middle.revision], "");
    fs::write(base.join("day.md"), "One.\nTwo.\nElsewhere.\n").expect("a branch");
    let branch = record_folder(&mut store, &base, vec![middle.revision], "Elsewhere");

    // A range of one is the revision itself.
    assert!(matches!(
        squash_run(&mut store, middle.revision, tip.revision, None),
        Err(RecordError::NothingToSquash { .. })
    ));
    // A base the tip does not stand on.
    assert!(matches!(
        squash_run(&mut store, branch.revision, tip.revision, None),
        Err(RecordError::NotBehind { .. })
    ));
    // Work standing on the middle of the run, from outside it.
    assert!(matches!(
        squash_run(&mut store, root.revision, tip.revision, None),
        Err(RecordError::StandsInside { revision, .. }) if revision == middle.revision
    ));
    // A run squashed once cannot be squashed again.
    fs::write(base.join("day.md"), "One.\nTwo.\nElsewhere, later.\n").expect("typing");
    let later = record_folder(&mut store, &base, vec![branch.revision], "");
    squash_run(&mut store, middle.revision, later.revision, None).expect("the branch");
    assert!(matches!(
        squash_run(&mut store, middle.revision, later.revision, None),
        Err(RecordError::AlreadyRewritten { .. })
    ));
    assert!(Store::check(store.root()).is_ok());
}

/// What a power cut in the middle of a capture leaves is a store `check`
/// accepts, and the next capture finishes the work.
///
/// Decision 0075's argument, run against the disk. A record files every
/// payload and operation document, then the revision naming them, then moves
/// a bookmark, and `Disk` orders those writes rather than draining the drive
/// after each one — so what survives a crash is some *prefix* of the
/// sequence. The two prefixes this stages are the ones a person meets: the
/// content landed and the revision did not, and a streamed payload was
/// caught between its staging file and its rename. Neither is an error, both
/// are notes naming exactly the files that nothing names, and recording the
/// folder again reuses the content already there rather than refusing it.
#[test]
fn a_capture_a_crash_interrupted_is_a_store_check_accepts() {
    let base = scratch("interrupted-capture");
    let mut store = Store::init(base.join("history")).expect("a new store");
    for number in 0..3 {
        fs::write(
            base.join(format!("note-{number}.md")),
            format!("# Note {number}\n\nbody {number}\n"),
        )
        .expect("a file");
    }
    let recorded = record_folder(&mut store, &base, Vec::new(), "First capture");

    // The crash: the revision document — the last thing a record writes
    // before the bookmark — did not survive. The content before it did.
    let mut named = files_under(&base.join("history/revisions"));
    assert_eq!(named.len(), 1, "one revision: {named:?}");
    fs::remove_file(named.pop().expect("the revision")).expect("losing it");
    // And a streamed payload was caught between its staging file and the
    // rename that would have published it — 0067's scratch, dot-prefixed and
    // suffixed `.partial`, which sits in `operations/` where everything that
    // is not a document is a payload.
    let operations = base.join("history/operations");
    fs::write(
        operations.join(".half-a-photograph.12345.0.partial"),
        b"\x89PNG\r\n\x1a\nnot all of it",
    )
    .expect("the scratch");

    let report = Store::check(store.root());
    assert!(
        report.is_ok(),
        "content nothing names is not an error: {:?}",
        report.errors().collect::<Vec<_>>()
    );
    let mut unnamed = 0;
    for finding in report.notes() {
        match finding {
            Finding::UnnamedPayload { .. } => unnamed += 1,
            other => panic!("an interrupted capture earns no other note: {other}"),
        }
    }
    assert_eq!(
        unnamed,
        4,
        "three payloads and the scratch: {:?}",
        report.findings()
    );

    // Reopened, the store holds no revision — and recording the same folder
    // again finishes the capture, naming the payloads already on disk rather
    // than writing them twice.
    let mut reopened = Store::open(store.root()).expect("reopening");
    assert!(reopened.is_empty(), "the revision did not survive");
    let again = record_folder(&mut reopened, &base, Vec::new(), "First capture, again");
    assert_ne!(
        again.revision, recorded.revision,
        "a new change, a new revision"
    );
    let payloads: Vec<_> = files_under(&operations)
        .into_iter()
        .filter(|path| !path.to_string_lossy().ends_with(".partial"))
        .collect();
    assert_eq!(
        payloads.len(),
        3,
        "the same three payloads, once each: {payloads:?}"
    );
    let report = Store::check(reopened.root());
    assert!(report.is_ok(), "{:?}", report.errors().collect::<Vec<_>>());
    let mut unnamed = report.notes().map(ToString::to_string);
    assert!(
        unnamed.all(|note| note.contains(".partial")),
        "every payload is named now, and only the scratch is not: {:?}",
        report.findings()
    );
}

/// Every file under a directory, at any depth — a store files its documents
/// under stem directories (0041), so one level is never the whole of it.
fn files_under(directory: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    for entry in fs::read_dir(directory).expect("a directory") {
        let path = entry.expect("an entry").path();
        if path.is_dir() {
            found.extend(files_under(&path));
        } else {
            found.push(path);
        }
    }
    found
}

#[test]
fn stand_ins_for_a_destroyed_document_read_alike_whichever_is_listed_first() {
    // Decision 0014: two replicas may redact one document differently, both
    // redactions survive the sync, and the rule that reads them together
    // must not depend on which arrived first. With the original destroyed
    // the first stand-in is the shape, so two that disagree about it have to
    // be read in one order everywhere — and a file's name is presentation,
    // so the order the directory lists them in cannot be it.
    let original =
        OperationDocument::parse(b"historica\n\ninsert 0\n+one\n+two\n").expect("a document");
    let target = original.id();
    let mut narrow = original.clone();
    narrow.forgets = Some(target);
    narrow.operations[0].items[0] = narrow.operations[0].items[0].forgetting();
    let mut askew =
        OperationDocument::parse(b"historica\n\ninsert 3\n+three\n").expect("a document");
    askew.forgets = Some(target);

    let read = |test: &str, first: &OperationDocument, second: &OperationDocument| {
        let root = scratch(test).join("history");
        Store::init(&root).expect("a new store");
        fs::write(root.join("operations/a.ops.txt"), first.write()).expect("writing");
        fs::write(root.join("operations/b.ops.txt"), second.write()).expect("writing");
        let store = Store::open(&root).expect("reopening");
        store
            .effective_operation(&target)
            .expect("a read")
            .expect("a stand-in")
    };
    assert_eq!(
        read("stand_ins_listed_narrow_first", &narrow, &askew),
        read("stand_ins_listed_askew_first", &askew, &narrow),
    );
}

/// `prune_keeping` lets go of what `prune` would, less the revisions a
/// caller keeps and what they stand on: a squashed run with one revision
/// still named elsewhere keeps that revision and the run behind it, loses
/// the rest, and a plain prune afterwards clears what is left.
#[test]
fn pruning_keeps_what_a_caller_names_and_what_it_stands_on() {
    let base = scratch("prune-keeping-library");
    let mut store = Store::init(base.join("history")).expect("a new store");

    fs::write(base.join("notes.md"), "Base.\n").expect("a file");
    let root = record_folder(&mut store, &base, Vec::new(), "Base");
    let mut run = Vec::new();
    let mut parent = root.revision;
    for line in ["One.", "Two.", "Three."] {
        let text = fs::read_to_string(base.join("notes.md")).expect("the file");
        fs::write(base.join("notes.md"), format!("{text}{line}\n")).expect("a file");
        let recorded = record_folder(&mut store, &base, vec![parent], line);
        parent = recorded.revision;
        run.push(recorded.revision);
    }
    let squashed = squash_run(&mut store, root.revision, run[2], None).expect("a squash");

    // Keeping the second of the run keeps the first, which it stands on,
    // and lets the third go.
    let keeping = BTreeSet::from([run[1]]);
    let would = store.prunable_keeping(&keeping).expect("a plan");
    assert_eq!(would.revisions, vec![run[2]]);
    let pruned = store.prune_keeping(&keeping).expect("pruning");
    assert_eq!(pruned.revisions, vec![run[2]]);
    for kept in [run[0], run[1], squashed.revision, root.revision] {
        assert!(store.revision(&kept).is_some(), "{kept} is kept");
    }
    assert_eq!(
        folder_at(&store, &run[1]),
        vec![("notes.md".to_owned(), "Base.\nOne.\nTwo.\n".to_owned())],
        "what a kept revision names is kept with it"
    );

    // Nothing kept: the rest of the run goes, and the squash holds the tip.
    let pruned = store.prune().expect("pruning");
    let mut gone = pruned.revisions.clone();
    gone.sort();
    let mut expected = vec![run[0], run[1]];
    expected.sort();
    assert_eq!(gone, expected);
    assert_eq!(
        folder_at(&store, &squashed.revision),
        vec![(
            "notes.md".to_owned(),
            "Base.\nOne.\nTwo.\nThree.\n".to_owned()
        )]
    );
    assert!(Store::check(store.root()).is_ok());
}
