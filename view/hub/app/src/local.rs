//! What the pages ask of where they are, outside a browser.
//!
//! On the worker that is nothing: it renders each page once and sends no
//! events, so a link is a plain link and none of this is reached. In a window
//! or a terminal there is a [`Host`], which answers an address with its page
//! as the worker would, and a [`Desk`], which keeps the page shown and the
//! way back.

use std::collections::HashMap;
use std::pin::Pin;
use std::rc::Rc;
use std::time::Duration;

use dioxus::prelude::*;
use historica_view::pages::Place;
use unit::Unit;

use crate::Page;
use crate::address::bytes_href;

/// The address of the repository a host has open, which its pages' links are
/// under. A scheme of its own, so that a link in a document, which only the
/// renderer sees pressed, is told from one that leads to the web.
pub const LOCAL: &str = "historica://local";

/// What a window or a terminal gives the pages.
#[derive(Clone)]
#[allow(clippy::type_complexity)]
pub struct Host {
    /// What the repository is called.
    pub name: String,
    /// The page at an address under [`LOCAL`].
    pub page: Rc<dyn Fn(&str) -> Page>,
    /// Where a renderer reads the picture at a place at a revision from.
    pub picture: Rc<dyn Fn(&str, &Place) -> String>,
    /// Put text on the clipboard: whether it went.
    pub copy: Rc<dyn Fn(&str) -> bool>,
    /// A wait, for what goes after a while.
    pub sleep: fn(Duration) -> Pin<Box<dyn Future<Output = ()>>>,
    /// Whether the page is drawn in a terminal's character cells, where a
    /// graph is characters and not a picture.
    pub cells: bool,
}

/// The page a host shows, the ones behind and ahead of it, and how far down
/// each was read, which going back returns to.
#[derive(Clone, Copy)]
pub struct Desk {
    pub(crate) shown: Signal<Page>,
    here: Signal<String>,
    back: Signal<Vec<String>>,
    ahead: Signal<Vec<String>>,
    read: CopyValue<HashMap<String, f64>>,
}

impl PartialEq for Desk {
    fn eq(&self, other: &Self) -> bool {
        self.here == other.here
    }
}

/// The desk of the page's host, opened at the front page. The host gives its
/// [`Host`] as a context first.
pub fn use_desk() -> Desk {
    let host = use_context::<Host>();
    let shown = use_signal(|| (host.page)(LOCAL));
    let here = use_signal(|| LOCAL.to_owned());
    let back = use_signal(Vec::new);
    let ahead = use_signal(Vec::new);
    let read = use_hook(|| CopyValue::new(HashMap::new()));
    use_context_provider(|| crate::Shown(shown));
    use_context_provider(|| Desk {
        shown,
        here,
        back,
        ahead,
        read,
    })
}

impl Desk {
    /// The address of the page shown.
    pub fn here(&self) -> String {
        self.here.cloned()
    }

    /// Whether there is a page to go back to, and one to go forward to.
    pub fn ways(&self) -> (bool, bool) {
        (!self.back.read().is_empty(), !self.ahead.read().is_empty())
    }

    /// Show the page at `address`.
    pub fn go(mut self, address: &str) {
        // Pages open at their top: there is no line to go to in one yet.
        let address = address.split('#').next().unwrap_or(address);
        let was = self.here.peek().clone();
        if was != address {
            self.back.write().push(was);
            self.ahead.write().clear();
        }
        self.read.write().remove(address);
        self.show(address.to_owned());
    }

    pub fn back(mut self) {
        let Some(address) = self.back.write().pop() else {
            return;
        };
        let was = self.here.peek().clone();
        self.ahead.write().push(was);
        self.show(address);
    }

    pub fn forward(mut self) {
        let Some(address) = self.ahead.write().pop() else {
            return;
        };
        let was = self.here.peek().clone();
        self.back.write().push(was);
        self.show(address);
    }

    /// The page shown, asked for again: the repository has changed.
    pub fn refresh(self) {
        let here = self.here.peek().clone();
        self.show(here);
    }

    /// How far down the page shown has been read.
    pub(crate) fn scrolled(mut self, to: f64) {
        let here = self.here.peek().clone();
        self.read.write().insert(here, to);
    }

    pub(crate) fn was_at(self, address: &str) -> f64 {
        self.read.read().get(address).copied().unwrap_or(0.0)
    }

    fn show(mut self, address: String) {
        let page = (consume_context::<Host>().page)(&address);
        if *self.shown.peek() != page {
            self.shown.set(page);
        }
        if *self.here.peek() != address {
            self.here.set(address);
        }
    }
}

fn host() -> Option<Host> {
    try_consume_context::<Host>()
}

/// Whether links are followed here, rather than by whoever loaded the page.
pub(crate) fn taken_over() -> bool {
    try_consume_context::<Desk>().is_some()
}

/// Whether the repository is a folder here, with no address of its own.
pub(crate) fn local() -> bool {
    host().is_some()
}

/// What the repository is called, where its address does not say.
pub(crate) fn name() -> Option<String> {
    host().map(|host| host.name)
}

pub(crate) fn cells() -> bool {
    host().is_some_and(|host| host.cells)
}

pub(crate) fn picture(base: &str, at: &str, place: &Place) -> String {
    match host() {
        Some(host) => (host.picture)(at, place),
        None => bytes_href(base, at, place),
    }
}

pub(crate) fn go(_shown: Signal<Page>, path: String, _push: bool) {
    if let Some(desk) = try_consume_context::<Desk>() {
        desk.go(&path);
    }
}

pub(crate) fn use_history(_shown: Signal<Page>) {}

pub(crate) fn use_timer(unit: Unit) {
    use_hook(move || {
        if let Some(host) = host() {
            unit.set_timer(host.sleep);
        }
    });
}

pub(crate) fn forget_query() {}

pub(crate) fn open(_url: &str) {}

pub(crate) async fn copy(text: &str) -> bool {
    host().is_some_and(|host| (host.copy)(text))
}

pub(crate) async fn refresh(_shown: Signal<Page>) {}

pub(crate) async fn auth(
    _path: &str,
    _body: serde_json::Value,
) -> Result<serde_json::Value, String> {
    Err("only a browser signs in".to_owned())
}

pub(crate) async fn call(
    _method: &str,
    _path: &str,
    _body: serde_json::Value,
) -> Result<serde_json::Value, String> {
    Err("only a browser changes a repository".to_owned())
}
