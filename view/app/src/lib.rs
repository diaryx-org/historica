//! A repository's pages in a window or a terminal, read from its folder.
//!
//! The pages are the hub's own components (`historica-hub-app`), answered
//! from the store in the folder where the hub answers from the one it was
//! pushed. [`App`] is the page of both hosts: [`window`] gives it to
//! dioxus-native, and [`term`] paints it into a terminal's cells.

use std::cell::{Cell, RefCell};
use std::pin::Pin;
use std::rc::Rc;
use std::sync::Arc;
use std::time::Duration;

use blitz_traits::navigation::{NavigationOptions, NavigationProvider};
use dioxus::prelude::*;
use futures_channel::mpsc::{UnboundedSender, unbounded};
use futures_util::StreamExt;
use historica_hub_app::{DESK_CSS, Desk, HUB_CSS, Host, Workspace, use_desk};
use unit::{Appearance, Density, Keys, Theme, Unit, UnitRoot, use_unit};

pub mod keys;
pub mod repo;
pub mod term;
pub mod window;

pub use historica_hub_app::LOCAL;
use keys::Act;
use repo::Repository;

/// What a terminal's cells need of the pages' styles.
const CELLS_CSS: &str = include_str!("cells.css");

/// The repository shown, and what its host is.
pub struct Open {
    pub repository: RefCell<Repository>,
    /// Whether the page is drawn in a terminal's cells.
    pub cells: bool,
    /// Whether the terminal is dark; a window says for itself.
    pub dark: Cell<bool>,
    unit: Cell<Option<Unit>>,
    acts: RefCell<Option<UnboundedSender<Act>>>,
}

impl Open {
    pub fn new(repository: Repository, cells: bool, dark: bool) -> Rc<Self> {
        Rc::new(Self {
            repository: RefCell::new(repository),
            cells,
            dark: Cell::new(dark),
            unit: Cell::new(None),
            acts: RefCell::new(None),
        })
    }

    /// The page's unit, once it is built.
    pub fn unit(&self) -> Option<Unit> {
        self.unit.get()
    }

    /// Hand `act` to the page, which carries it out in a moment.
    pub fn act(&self, act: Act) {
        if let Some(acts) = self.acts.borrow().as_ref() {
            let _ = acts.unbounded_send(act);
        }
    }

    /// What a link that only the renderer sees pressed is followed by: one
    /// in a document, which is HTML and not the pages' own.
    pub fn links(&self) -> Option<Arc<dyn NavigationProvider>> {
        let acts = self.acts.borrow().clone()?;
        Some(Arc::new(Links(acts)))
    }
}

struct Links(UnboundedSender<Act>);

impl NavigationProvider for Links {
    fn navigate_to(&self, options: NavigationOptions) {
        if let Some(act) = keys::follow(options.url.as_str()) {
            let _ = self.0.unbounded_send(act);
        }
    }
}

thread_local! {
    /// What [`App`] shows. A host's launch takes a function with no
    /// arguments, on the thread that calls it.
    static OPEN: RefCell<Option<Rc<Open>>> = const { RefCell::new(None) };
}

/// Set what an [`App`] built on this thread shows.
pub fn show(open: Rc<Open>) {
    OPEN.with_borrow_mut(|shown| *shown = Some(open));
}

/// The whole page.
#[component]
pub fn App() -> Element {
    let open = use_hook(|| {
        OPEN.with_borrow(Clone::clone)
            .expect("a host shows a repository before it builds the page")
    });
    use_context_provider({
        let open = open.clone();
        move || host(open)
    });
    let desk = use_desk();
    use_acts(open.clone(), desk);
    let appearance = use_signal(|| match (open.cells, open.dark.get()) {
        (false, _) => Appearance::System,
        (true, true) => Appearance::Dark,
        (true, false) => Appearance::Light,
    });
    let styles = use_hook(|| match open.cells {
        true => format!("{HUB_CSS}{DESK_CSS}{CELLS_CSS}"),
        false => format!("{HUB_CSS}{DESK_CSS}"),
    });
    let (keys, density, theme) = match open.cells {
        true => (
            Keys::Host,
            Density::Cell,
            Theme {
                font: blitz_tui::FACE,
                heading_font: blitz_tui::FACE,
                ..Theme::default()
            },
        ),
        false => (Keys::Page, Density::Regular, Theme::default()),
    };
    rsx! {
        UnitRoot { keys, density, theme, appearance: appearance(), class: "hub",
            style { "{styles}" }
            KeepUnit {}
            if !open.cells {
                window::Setup { appearance }
            }
            Workspace {}
        }
    }
}

/// Hands the page's unit to its host.
#[component]
fn KeepUnit() -> Element {
    let unit = use_unit();
    use_hook(move || {
        OPEN.with_borrow(|open| {
            if let Some(open) = open {
                open.unit.set(Some(unit));
            }
        });
    });
    rsx! {}
}

fn host(open: Rc<Open>) -> Host {
    let clip = RefCell::new(None);
    let pictures = open.clone();
    let cells = open.cells;
    let name = open.repository.borrow().name();
    Host {
        name,
        page: Rc::new(move |address| open.repository.borrow().page(address)),
        picture: Rc::new(move |at, place| pictures.repository.borrow().picture(at, place)),
        copy: Rc::new(move |text| copy(&mut clip.borrow_mut(), text)),
        sleep,
        cells,
    }
}

/// Carries out what the keys and links ask, and shows the folder's changes.
fn use_acts(open: Rc<Open>, desk: Desk) {
    use_hook(|| {
        let (sender, mut acts) = unbounded();
        *open.acts.borrow_mut() = Some(sender);
        let folder = open.repository.borrow().folder().to_path_buf();
        let mut changed = repo::watch(folder);
        spawn({
            let open = open.clone();
            async move {
                while let Some(repository) = changed.next().await {
                    open.repository.replace(repository);
                    desk.refresh();
                }
            }
        });
        spawn(async move {
            while let Some(act) = acts.next().await {
                match act {
                    Act::Go(address) => desk.go(&address),
                    Act::Back => desk.back(),
                    Act::Forward => desk.forward(),
                    Act::Web(address) => {
                        let _ = webbrowser::open(&address);
                    }
                    Act::Refresh => {
                        let folder = open.repository.borrow().folder().to_path_buf();
                        if let Ok(repository) = Repository::open(&folder) {
                            open.repository.replace(repository);
                        }
                        desk.refresh();
                    }
                }
            }
        });
    });
}

/// Put `text` on the system's clipboard, kept open in `board`: whether it
/// went.
fn copy(board: &mut Option<arboard::Clipboard>, text: &str) -> bool {
    if board.is_none() {
        *board = arboard::Clipboard::new().ok();
    }
    board
        .as_mut()
        .is_some_and(|board| board.set_text(text).is_ok())
}

/// A wait on a thread of its own: neither host has a runtime to time with.
fn sleep(wait: Duration) -> Pin<Box<dyn Future<Output = ()>>> {
    let (done, waited) = futures_channel::oneshot::channel::<()>();
    let _ = std::thread::Builder::new().spawn(move || {
        std::thread::sleep(wait);
        let _ = done.send(());
    });
    Box::pin(async move {
        let _ = waited.await;
    })
}
