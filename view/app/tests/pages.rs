//! A repository recorded on disk, and its pages laid out in a terminal's
//! cells and pressed as a reader would.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::time::{Duration, Instant};

use crossterm::event::{KeyCode, KeyEvent, KeyModifiers, MouseButton, MouseEvent, MouseEventKind};
use historica::record::{Clock as _, Platform, Recording, Restriction, record};
use historica::store::Store;
use historica::working::Working;
use historica_app::repo::Repository;
use historica_app::term::Session;
use historica_app::{LOCAL, Open};
use historica_hub_app::{Content, Page};
use historica_view::pages::Place;

/// The smallest PNG there is: one transparent pixel.
const PIXEL: &[u8] = &[
    0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a, 0, 0, 0, 0x0d, 0x49, 0x48, 0x44, 0x52, 0, 0, 0,
    1, 0, 0, 0, 1, 8, 6, 0, 0, 0, 0x1f, 0x15, 0xc4, 0x89, 0, 0, 0, 0x0d, 0x49, 0x44, 0x41, 0x54,
    0x78, 0x9c, 0x63, 0, 1, 0, 0, 5, 0, 1, 0x0d, 0x0a, 0x2d, 0xb4, 0, 0, 0, 0, 0x49, 0x45, 0x4e,
    0x44, 0xae, 0x42, 0x60, 0x82,
];

fn scratch(test: &str) -> PathBuf {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("pages-{test}"));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(root.join("docs")).unwrap();
    root
}

fn recorded(base: &Path, store: &mut Store, message: &str) {
    let working = Working::read(base, store.skipped()).unwrap();
    let recording = Recording {
        parents: store.history().childless().into_iter().collect(),
        author: "Ada Lovelace <ada@example.com>".to_owned(),
        when: Platform.now().unwrap(),
        message: message.to_owned(),
        moves: Vec::new(),
        at: Vec::new(),
        accepted: BTreeSet::new(),
        taking: BTreeMap::new(),
        only: Restriction::Everything,
        kinds: Default::default(),
        extensions: Default::default(),
    };
    record(store, &working, &recording, &mut Platform).unwrap();
}

/// Three revisions of a README, a guide it links to and a picture.
fn repository(test: &str) -> PathBuf {
    let base = scratch(test);
    let mut store = Store::init(base.join("history")).unwrap();
    fs::write(
        base.join("README.md"),
        "# Notes\n\nRead [the guide](docs/guide.md).\n\n![A pixel](docs/pixel.png)\n",
    )
    .unwrap();
    fs::write(base.join("docs/pixel.png"), PIXEL).unwrap();
    recorded(&base, &mut store, "The first of it");
    fs::write(base.join("docs/guide.md"), "# Guide\n\nBegin here.\n").unwrap();
    recorded(&base, &mut store, "A guide");
    let long: String = (1..=80).map(|line| format!("line {line}\n")).collect();
    fs::write(base.join("long.txt"), long).unwrap();
    recorded(&base, &mut store, "A long file");
    base
}

fn session(folder: &Path) -> Session {
    let repository = Repository::open(folder).unwrap();
    Session::new(Open::new(repository, true, true), 80, 24)
}

fn press(session: &mut Session, keys: &str) -> String {
    for key in keys.chars() {
        let code = match key {
            '\n' => KeyCode::Enter,
            key => KeyCode::Char(key),
        };
        session.key(&KeyEvent::new(code, KeyModifiers::NONE));
        session.settle();
    }
    session.paint().text()
}

/// The frame once it has `text` in it, which something on another thread is
/// to bring about.
fn wait_for(session: &mut Session, text: &str) -> String {
    let start = Instant::now();
    loop {
        session.settle();
        let frame = session.paint().text();
        if frame.contains(text) || start.elapsed() > Duration::from_secs(20) {
            return frame;
        }
        std::thread::sleep(Duration::from_millis(20));
    }
}

#[test]
fn the_overview_is_the_folder_s() {
    let base = repository("overview");
    let frame = session(&base).paint().text();
    assert!(frame.contains("pages-overview"), "{frame}");
    assert!(frame.contains("3 revisions"), "{frame}");
    assert!(frame.contains("A long file — Ada Lovelace"), "{frame}");
    assert!(frame.contains("Read the guide."), "{frame}");
}

#[test]
fn a_repository_is_found_from_within_it() {
    let base = repository("within");
    for from in ["", "docs", "history"] {
        let found = Repository::open(&base.join(from)).unwrap();
        assert_eq!(found.folder(), fs::canonicalize(&base).unwrap());
    }
    let why = Repository::open(Path::new("/")).err().unwrap();
    assert!(why.contains("historica init"), "{why}");
}

#[test]
fn a_store_that_does_not_read_says_so() {
    let base = scratch("unread");
    fs::create_dir_all(base.join("history")).unwrap();
    fs::write(base.join("history/historica.txt"), "historica-99\n").unwrap();
    assert!(Repository::open(&base).is_err());
}

#[test]
fn a_document_s_pictures_are_in_the_page() {
    let base = repository("pictures");
    let repository = Repository::open(&base).unwrap();
    let Page::Repository {
        shown: Content::Overview {
            overview, front, ..
        },
        ..
    } = repository.page(LOCAL)
    else {
        panic!("not the overview");
    };
    let html = overview.readme.unwrap().html;
    assert!(html.contains("src=\"data:image/png;base64,iVBOR"), "{html}");
    assert!(html.contains("alt=\"A pixel\""), "{html}");
    let text = repository.picture(&front.id, &Place::Path("README.md".to_owned()));
    assert!(text.starts_with(LOCAL), "only a picture is one: {text}");
}

#[test]
fn keys_go_to_a_revision_and_back() {
    let mut session = session(&repository("keys"));
    let frame = press(&mut session, "3");
    assert!(frame.contains("3 revisions, newest first."), "{frame}");
    assert_eq!(frame.matches('●').count(), 3, "{frame}");
    let frame = press(&mut session, "jj\n");
    assert!(frame.contains("A guide\n"), "{frame}");
    assert!(frame.contains("docs/guide.md"), "{frame}");
    let frame = press(&mut session, "h");
    assert!(frame.contains("newest first."), "{frame}");
    let frame = press(&mut session, "h");
    assert!(frame.contains("Read the guide."), "{frame}");
    let frame = press(&mut session, "l");
    assert!(frame.contains("newest first."), "{frame}");
}

#[test]
fn a_link_in_a_document_is_followed_here() {
    let mut session = session(&repository("links"));
    let frame = session.paint().text();
    let (row, line) = frame
        .lines()
        .enumerate()
        .find(|(_, line)| line.contains("the guide"))
        .unwrap();
    let column = line[..line.find("the guide").unwrap()].chars().count() + 2;
    for kind in [
        MouseEventKind::Moved,
        MouseEventKind::Down(MouseButton::Left),
        MouseEventKind::Up(MouseButton::Left),
    ] {
        session.mouse(MouseEvent {
            kind,
            column: column as u16,
            row: row as u16,
            modifiers: KeyModifiers::NONE,
        });
    }
    let frame = wait_for(&mut session, "Begin here.");
    assert!(frame.contains("docs / guide.md"), "{frame}");
    assert!(frame.contains("Begin here."), "{frame}");
}

#[test]
fn a_page_gone_back_to_is_where_it_was_read_to() {
    let mut session = session(&repository("places"));
    press(&mut session, "2");
    let frame = wait_for(&mut session, "long.txt");
    assert!(frame.contains("long.txt"), "{frame}");
    // The last of the links is the file's.
    session.key(&KeyEvent::new(KeyCode::Char('G'), KeyModifiers::NONE));
    let open = Rc::clone(session.open());
    open.act(historica_app::keys::Act::Go(format!(
        "{LOCAL}/files?path=long.txt"
    )));
    let frame = wait_for(&mut session, "line 1\n");
    assert!(!frame.contains("line 40\n"), "{frame}");
    let frame = press(&mut session, "  ");
    assert!(!frame.contains("line 1\n"), "{frame}");
    let read = frame.lines().nth(3).unwrap().to_owned();
    press(&mut session, "1");
    press(&mut session, "h");
    let frame = wait_for(&mut session, &read);
    assert_eq!(frame.lines().nth(3), Some(read.as_str()), "{frame}");
}

#[test]
fn what_is_recorded_while_it_is_open_is_shown() {
    let base = repository("watched");
    let mut session = session(&base);
    let mut store = Store::open(base.join("history")).unwrap();
    fs::write(base.join("more.txt"), "more\n").unwrap();
    recorded(&base, &mut store, "Recorded since");
    let frame = wait_for(&mut session, "Recorded since");
    assert!(frame.contains("4 revisions"), "{frame}");
}
