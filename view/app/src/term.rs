//! The terminal: the same page on a Blitz document with no window, painted
//! into character cells.

use std::io;
use std::rc::Rc;
use std::sync::Arc;
use std::time::Duration;

use base64::Engine;
use base64::engine::general_purpose::STANDARD;
use blitz_dom::{Document, DocumentConfig};
use blitz_traits::net::{Bytes, NetHandler, NetProvider, Request};
use blitz_tui::{FACE, Grid, LEADING, Metrics, PaintOptions, SIZE, Terminal};
use crossterm::event::{
    self, Event, KeyCode, KeyEvent, KeyEventKind, KeyModifiers, MouseEventKind,
};
use dioxus::html::{Key, Modifiers, NamedKey};
use dioxus::prelude::*;
use dioxus_native::DioxusDocument;
use dioxus_vdom::{ScopeId, VirtualDom};
use historica_hub_app::LOCAL;

use crate::keys::{self, Act, Pressed};
use crate::{App, Open, show};

/// The page, laid out for a terminal of `cols` by `rows`.
pub struct Session {
    pub doc: DioxusDocument,
    open: Rc<Open>,
    look: PaintOptions,
    cols: u16,
    rows: u16,
}

impl Session {
    pub fn new(open: Rc<Open>, cols: u16, rows: u16) -> Self {
        show(open.clone());
        let look = PaintOptions::new(Metrics::measure(FACE, SIZE, LEADING));
        let config = DocumentConfig {
            viewport: Some(blitz_tui::viewport(
                look.metrics,
                cols,
                rows,
                open.dark.get(),
            )),
            base_url: Some(format!("{LOCAL}/")),
            html_parser_provider: Some(Arc::new(blitz_html::HtmlProvider)),
            net_provider: Some(Arc::new(Pictures)),
            ..DocumentConfig::default()
        };
        let mut doc = DioxusDocument::new(VirtualDom::new(App), config);
        doc.inner
            .borrow_mut()
            .add_user_agent_stylesheet(blitz_dom::UserAgentStylesheet::parse(
                &blitz_tui::cell_stylesheet(FACE, SIZE, LEADING),
            ));
        doc.initial_build();
        if let Some(links) = open.links() {
            doc.inner.borrow_mut().set_navigation_provider(links);
        }
        let mut session = Self {
            doc,
            open,
            look,
            cols,
            rows,
        };
        session.resize(cols, rows);
        session.settle();
        session
    }

    pub fn open(&self) -> &Rc<Open> {
        &self.open
    }

    fn resize(&mut self, cols: u16, rows: u16) {
        (self.cols, self.rows) = (cols, rows);
        let m = self.look.metrics;
        let viewport = blitz_tui::viewport(m, cols, rows, self.open.dark.get());
        self.doc.inner.borrow_mut().set_viewport(viewport);
        let (w, h) = m.px(cols, rows);
        if let Some(unit) = self.open.unit() {
            self.doc
                .vdom
                .in_scope(ScopeId::ROOT, || unit.set_viewport(w.into(), h.into()));
        }
    }

    pub fn settle(&mut self) -> bool {
        blitz_tui::settle(&mut self.doc, 0.0)
    }

    pub fn paint(&self) -> Grid {
        blitz_tui::paint(&self.doc.inner.borrow(), &self.look, self.cols, self.rows)
    }

    /// A key: to unit, whose menu or button has it first, then the page's
    /// own keys, then Blitz, which has Tab.
    pub fn key(&mut self, pressed: &KeyEvent) {
        let Some(event) = blitz_tui::input::key(pressed) else {
            return;
        };
        let (key, mods) = (event.key.clone(), event.modifiers);
        if let Some(unit) = self.open.unit() {
            let taken = self
                .doc
                .vdom
                .in_scope(ScopeId::ROOT, || unit.key(&key, mods));
            if taken {
                return;
            }
        }
        let done = keys::press(&mut self.doc.inner.borrow_mut(), &key, mods);
        match done {
            Pressed::Act(act) => self.open.act(act),
            Pressed::Done => {}
            Pressed::Not if key == Key::Named(NamedKey::Tab) => {
                let mut doc = self.doc.inner.borrow_mut();
                match mods.contains(Modifiers::SHIFT) {
                    true => doc.focus_prev_node(),
                    false => doc.focus_next_node(),
                };
            }
            Pressed::Not => {}
        }
    }

    pub fn mouse(&mut self, me: crossterm::event::MouseEvent) {
        let m = self.look.metrics;
        // The wheel scrolls what is under the pointer, which Blitz finds by
        // the last move.
        let wheel = !matches!(
            me.kind,
            MouseEventKind::Down(_)
                | MouseEventKind::Up(_)
                | MouseEventKind::Drag(_)
                | MouseEventKind::Moved
        );
        let moved = crossterm::event::MouseEvent {
            kind: MouseEventKind::Moved,
            ..me
        };
        for me in wheel.then_some(moved).into_iter().chain([me]) {
            let event = blitz_tui::input::mouse(&self.doc.inner.borrow(), &me, m, 0.0);
            if let Some(event) = event {
                self.doc.handle_ui_event(event);
            }
        }
    }
}

/// Show `open` in the terminal until it is quit.
pub fn run(open: Rc<Open>) -> io::Result<()> {
    if let Some(dark) = blitz_tui::ask_dark() {
        open.dark.set(dark);
    }
    let (cols, rows) = crossterm::terminal::size()?;
    let mut session = Session::new(open, cols, rows);
    let mut out = Terminal::enter()?;
    let done = turns(&mut session, &mut out);
    out.leave()?;
    done
}

fn turns(session: &mut Session, out: &mut Terminal) -> io::Result<()> {
    let mut grid = session.paint();
    out.draw(&grid, &session.doc.inner.borrow())?;
    loop {
        let mut acted = false;
        if event::poll(Duration::from_millis(50))? {
            while {
                match event::read()? {
                    Event::Key(key) if quits(&key) => return Ok(()),
                    Event::Key(key) if key.kind != KeyEventKind::Release => session.key(&key),
                    Event::Mouse(me) => session.mouse(me),
                    _ => {}
                }
                event::poll(Duration::ZERO)?
            } {}
            acted = true;
        }
        // Asked each turn: a resize while the terminal answers what it was
        // asked at the start is lost.
        let (cols, rows) = crossterm::terminal::size()?;
        if (cols, rows) != (session.cols, session.rows) {
            session.resize(cols, rows);
            out.clear()?;
            acted = true;
        }
        if session.settle() || acted {
            let next = session.paint();
            if next != grid {
                out.draw(&next, &session.doc.inner.borrow())?;
                grid = next;
            }
        }
    }
}

fn quits(key: &KeyEvent) -> bool {
    match key.modifiers {
        KeyModifiers::NONE => key.code == KeyCode::Char('q'),
        KeyModifiers::CONTROL => matches!(key.code, KeyCode::Char('c' | 'q')),
        _ => false,
    }
}

/// The page at `address`, as one frame.
pub fn frame(open: Rc<Open>, address: Option<&str>, cols: u16, rows: u16) -> Grid {
    let mut session = Session::new(open, cols, rows);
    if let Some(address) = address {
        session.open.act(Act::Go(address.to_owned()));
        session.settle();
    }
    session.paint()
}

/// The pictures out of the history, which are in their addresses. Nothing is
/// fetched for a terminal.
struct Pictures;

impl NetProvider for Pictures {
    fn fetch(&self, _doc: usize, request: Request, handler: Box<dyn NetHandler>) {
        let url = request.url.as_str();
        let bytes = url
            .strip_prefix("data:")
            .and_then(|rest| rest.split_once(";base64,"))
            .and_then(|(_, encoded)| STANDARD.decode(encoded).ok());
        if let Some(bytes) = bytes {
            handler.bytes(url.to_owned(), Bytes::from(bytes));
        }
    }
}
