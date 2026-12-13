//! A layer held in memory, from the writer's record to the reader's
//! suppression, with no directory on any disk.
//!
//! `loop.rs` drives the same machinery on a real disk, which is the check that
//! it works where people keep their histories. This is the check that it
//! works *only* through historica's `Filesystem`: every chain below — the
//! writer's own, the copy kept of it, the copy carried onward — lives in one
//! [`Memory`], and if anything in the crate still reached `std::fs` behind the
//! seam, a receive here would find nothing where it looked, or leave something
//! on the disk where it should not.
//!
//! It is also the shape a caller's own tests are meant to take: a
//! [`Layers::on`] or [`Repo::on`] over an `Arc<Memory>`, and no temporary
//! directory to make, clean, or wait on.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use historica::format::Timestamp;
use historica::fs::Filesystem;
use historica::record::{self, Kinds, Platform, Recording, Restriction};
use historica::store::{STORE_DIR, Store};
use historica::working::Working;

use historica_remark::layer::{Layers, MANIFEST_PATH, Memory};
use historica_remark::{Annotation, Motivation, Reader, Repo, Selector};

/// A store with a working folder, in memory.
struct Chain {
    files: Arc<Memory>,
    root: PathBuf,
}

impl Chain {
    fn new(files: &Arc<Memory>, root: &str) -> Self {
        let root = PathBuf::from(root);
        files.create_directory(&root).unwrap();
        Store::init_on(Arc::clone(files), root.join(STORE_DIR)).unwrap();
        Chain {
            files: Arc::clone(files),
            root,
        }
    }

    fn write(&self, path: &str, text: &str) {
        let full = self.root.join(path);
        self.files.create_directory(full.parent().unwrap()).unwrap();
        self.files.write(&full, text.as_bytes()).unwrap();
    }

    fn remove(&self, path: &str) {
        self.files.remove_file(&self.root.join(path)).unwrap();
    }

    fn record(&self, when: &str, message: &str) -> String {
        let mut store = Store::open_on(Arc::clone(&self.files), self.root.join(STORE_DIR)).unwrap();
        let parents: Vec<_> = store.history().childless().into_iter().collect();
        let working =
            Working::read_on(Arc::clone(&self.files), &self.root, store.skipped()).unwrap();
        let recording = Recording {
            parents,
            author: "Mom".to_string(),
            when: when.parse::<Timestamp>().unwrap(),
            message: message.to_string(),
            moves: Vec::new(),
            at: Vec::new(),
            accepted: Default::default(),
            taking: std::collections::BTreeMap::new(),
            only: Restriction::Everything,
            kinds: Kinds::default(),
            extensions: BTreeMap::new(),
        };
        let recorded = record::record(&mut store, &working, &recording, &mut Platform).unwrap();
        recorded.revision.to_string()
    }

    /// The chain, ready to leave, read through the same seam as the copies.
    fn export(&self) -> historica_remark::Export {
        Repo::on(Arc::clone(&self.files), &self.root)
            .export("mom")
            .unwrap()
            .unwrap()
    }
}

fn remark_document(target: &str) -> String {
    let mut note = Annotation::new(target, Motivation::Questioning);
    note.at = Some("3f9c".to_string());
    note.selector = Some(Selector::quoting("the lake"));
    note.body = format!("On {target}?");
    note.render().unwrap()
}

fn read(files: &Memory, path: &Path) -> Option<String> {
    historica::fs::read_to_string(files, path).ok()
}

/// Keep, read, carry, receive again after the writer withdrew a document, and
/// suppress — all of it over one `Memory`, and none of it on the disk.
#[test]
fn a_layer_lives_and_travels_in_memory() {
    let files = Arc::new(Memory::default());
    let reader = Reader::new();

    // A nested document, so laying the head out again has a directory to
    // clear and not only files.
    let mom = Chain::new(&files, "/mom");
    mom.write("first.md", &remark_document("doc:1"));
    mom.write("deeper/second.md", &remark_document("doc:2"));
    let first_head = mom.record("2026-01-01T00:00:00+00:00", "two");

    let layers = Layers::on(Arc::clone(&files), "/grandpa/history/remarks");
    let got = layers
        .keep("mom", "Mom", &mom.export(), MANIFEST_PATH)
        .unwrap();
    assert_eq!(got.head.as_deref(), Some(first_head.as_str()));
    assert_eq!(got.files, 2);
    assert_eq!(layers.names().unwrap(), vec!["mom"]);
    assert_eq!(layers.sender("mom"), "Mom");

    let kept = layers.layer("mom").unwrap();
    assert!(kept.exists());
    assert_eq!(kept.origin().as_deref(), Some("mom"));
    assert_eq!(kept.remarks(&reader, "Mom", None).unwrap().len(), 2);
    assert!(
        read(&files, &kept.root().join("deeper/second.md")).is_some(),
        "the head is laid out as files, in memory"
    );

    // Carried onward to a third reader, still in memory, still Mom's chain.
    let carried = kept.export("mom").unwrap().unwrap();
    let dad = Repo::on(Arc::clone(&files), "/dad/mom");
    dad.receive("mom", &carried, MANIFEST_PATH).unwrap();
    assert_eq!(dad.head().unwrap(), kept.head().unwrap());

    // Mom withdraws the nested one; receiving again clears it from the head,
    // directory and all, and leaves the store and its notes where they were.
    mom.remove("deeper/second.md");
    mom.record("2026-01-02T00:00:00+00:00", "one");
    let again = layers
        .keep("mom", "Mom", &mom.export(), MANIFEST_PATH)
        .unwrap();
    assert_eq!(again.files, 1);
    assert_eq!(
        kept.documents()
            .unwrap()
            .into_iter()
            .map(|(path, _)| path)
            .collect::<Vec<_>>(),
        vec!["first.md"]
    );
    assert_eq!(
        files.look(&kept.root().join("deeper")).unwrap(),
        None,
        "the withdrawn document's directory went with it"
    );
    assert_eq!(kept.sender().as_deref(), Some("Mom"));

    // Suppression is a note on the same filesystem.
    layers.suppress("mom", "first.md").unwrap();
    assert_eq!(layers.suppressed("mom").unwrap(), vec!["first.md"]);
    layers.unsuppress("mom", "first.md").unwrap();
    assert!(layers.suppressed("mom").unwrap().is_empty());

    for held in ["/mom", "/grandpa", "/dad"] {
        assert!(
            !Path::new(held).exists(),
            "{held} reached the disk, so something went around the seam"
        );
    }
}

/// An absent root and an absent repository answer emptily over memory exactly
/// as they do over a disk.
#[test]
fn nothing_kept_in_memory_is_an_empty_answer() {
    let files = Arc::new(Memory::default());
    let layers = Layers::on(Arc::clone(&files), "/kept");
    assert!(layers.names().unwrap().is_empty());
    assert!(layers.suppressed("mom").unwrap().is_empty());

    let absent = Repo::on(Arc::clone(&files), "/nowhere");
    assert!(!absent.exists());
    assert_eq!(absent.head().unwrap(), None);
    assert!(absent.documents().unwrap().is_empty());
    assert!(absent.export("nowhere").unwrap().is_none());
    assert_eq!(absent.sender(), None);
}

/// Every file under `dir`, relative to it, with its bytes.
fn tree_of(files: &Memory, dir: &Path) -> BTreeMap<PathBuf, Vec<u8>> {
    let mut out = BTreeMap::new();
    let mut pending = vec![dir.to_path_buf()];
    while let Some(at) = pending.pop() {
        for entry in files.entries(&at).unwrap() {
            if entry.kind.is_directory() {
                pending.push(entry.path);
            } else {
                let bytes = files.read(&entry.path).unwrap();
                out.insert(entry.path.strip_prefix(dir).unwrap().to_path_buf(), bytes);
            }
        }
    }
    out
}

/// A copy of the history alone is the history a whole copy holds, made and
/// brought up to a later head alike, with no folder beside it.
#[test]
fn a_copy_of_the_history_alone_is_the_whole_copys_history() {
    let files = Arc::new(Memory::default());
    let mom = Chain::new(&files, "/mom");
    let store = || Store::open_on(Arc::clone(&files), mom.root.join(STORE_DIR)).unwrap();
    let copies = Arc::new(Memory::default());
    let (whole, alone) = (Path::new("/whole"), Path::new("/alone"));
    let both = |head: &str| {
        let head = head.parse().unwrap();
        store()
            .export_onto(Arc::clone(&copies), whole, &head)
            .unwrap();
        store()
            .export_history_onto(Arc::clone(&copies), alone, &head)
            .unwrap();
        assert_eq!(
            tree_of(&copies, &whole.join(STORE_DIR)),
            tree_of(&copies, &alone.join(STORE_DIR)),
            "one history"
        );
        let beside: Vec<_> = copies
            .entries(alone)
            .unwrap()
            .into_iter()
            .map(|entry| entry.path)
            .collect();
        assert_eq!(beside, vec![alone.join(STORE_DIR)], "and no folder");
    };

    mom.write("first.md", &remark_document("doc:1"));
    mom.write("deeper/second.md", &remark_document("doc:2"));
    both(&mom.record("2026-01-01T00:00:00+00:00", "two"));
    mom.write("first.md", &remark_document("doc:1 again"));
    mom.remove("deeper/second.md");
    both(&mom.record("2026-01-02T00:00:00+00:00", "an edit, one gone"));
}
