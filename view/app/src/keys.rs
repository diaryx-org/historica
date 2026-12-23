//! The keys, the same in a window and a terminal.
//!
//! ↓ and ↑ (or j and k) go from one link of the page to the next, and scroll
//! where there is none in view to go to, so that both a list of revisions and
//! a long diff are read with the one key. Tab still goes through everything,
//! as Blitz has it.

use blitz_dom::{BaseDocument, NodeId};
use dioxus::html::{Key, Modifiers, NamedKey};
use historica_hub_app::LOCAL;
use historica_hub_app::address::Ask;

/// What a key, or a link in a document, asks of the desk.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Act {
    /// The page at an address under [`LOCAL`].
    Go(String),
    /// An address on the web, which a browser opens.
    Web(String),
    Back,
    Forward,
    /// Read the folder again.
    Refresh,
}

/// What became of a key.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Pressed {
    /// It was not one of these.
    Not,
    /// It moved or scrolled the page.
    Done,
    Act(Act),
}

/// How far a key scrolls, in CSS pixels: three of a terminal's rows.
const STEP: f64 = 72.0;

/// Where a link leads.
pub fn follow(href: &str) -> Option<Act> {
    if href.starts_with(LOCAL) {
        return Some(Act::Go(href.to_owned()));
    }
    ["https://", "http://", "mailto:"]
        .iter()
        .any(|scheme| href.starts_with(scheme))
        .then(|| Act::Web(href.to_owned()))
}

/// Take a key for the page in `doc`.
pub fn press(doc: &mut BaseDocument, key: &Key, mods: Modifiers) -> Pressed {
    let act = Pressed::Act;
    let held = mods & (Modifiers::CONTROL | Modifiers::ALT | Modifiers::META);
    let named = match key {
        Key::Named(named) => Some(*named),
        _ => None,
    };
    if held == Modifiers::ALT || (held == Modifiers::META && cfg!(target_os = "macos")) {
        return match named {
            Some(NamedKey::ArrowLeft) => act(Act::Back),
            Some(NamedKey::ArrowRight) => act(Act::Forward),
            _ => Pressed::Not,
        };
    }
    if !held.is_empty() {
        return Pressed::Not;
    }
    let section = |ask: Ask| act(Act::Go(ask.href(LOCAL)));
    if let Some(named) = named {
        match named {
            NamedKey::ArrowDown => step(doc, true),
            NamedKey::ArrowUp => step(doc, false),
            NamedKey::PageDown => page(doc, 1.0),
            NamedKey::PageUp => page(doc, -1.0),
            NamedKey::Home => scroll(doc, f64::MIN / 4.0),
            NamedKey::End => scroll(doc, f64::MAX / 4.0),
            NamedKey::Backspace | NamedKey::BrowserBack => return act(Act::Back),
            NamedKey::BrowserForward => return act(Act::Forward),
            NamedKey::F5 => return act(Act::Refresh),
            NamedKey::Enter => return enter(doc),
            _ => return Pressed::Not,
        }
        return Pressed::Done;
    }
    let Key::Character(typed) = key else {
        return Pressed::Not;
    };
    match typed.as_str() {
        "j" => step(doc, true),
        "k" => step(doc, false),
        // A button is pressed by it.
        " " if on_button(doc) => return Pressed::Not,
        " " => page(
            doc,
            if mods.contains(Modifiers::SHIFT) {
                -1.0
            } else {
                1.0
            },
        ),
        "g" => scroll(doc, f64::MIN / 4.0),
        "G" => scroll(doc, f64::MAX / 4.0),
        "h" | "[" => return act(Act::Back),
        "l" | "]" => return act(Act::Forward),
        "r" => return act(Act::Refresh),
        "1" => return section(Ask::Overview),
        "2" => return section(Ask::path(None, "")),
        "3" => return section(Ask::History { part: 1 }),
        "4" => return section(Ask::Proposals),
        _ => return Pressed::Not,
    }
    Pressed::Done
}

fn scroller(doc: &BaseDocument) -> Option<NodeId> {
    doc.query_selector(".hub-scroll").ok().flatten()
}

/// Return: the link or the summary that has the focus.
fn enter(doc: &mut BaseDocument) -> Pressed {
    if let Some(href) = focused_href(doc) {
        return follow(&href).map_or(Pressed::Not, Pressed::Act);
    }
    let summary = doc.get_focussed_node_id().and_then(|id| {
        let node = doc.get_node(id)?;
        node.data
            .is_element_with_tag_name(&blitz_dom::local_name!("summary"))
            .then_some(node.parent?)
    });
    match summary {
        Some(details) => {
            doc.toggle_details_open(details);
            Pressed::Done
        }
        None => Pressed::Not,
    }
}

fn on_button(doc: &BaseDocument) -> bool {
    doc.get_focussed_node_id()
        .and_then(|id| doc.get_node(id))
        .is_some_and(|node| {
            node.data
                .is_element_with_tag_name(&blitz_dom::local_name!("button"))
        })
}

fn focused_href(doc: &BaseDocument) -> Option<String> {
    let node = doc.get_node(doc.get_focussed_node_id()?)?;
    let element = node.element_data()?;
    let href = element.attr(blitz_dom::local_name!("href"))?;
    Some(href.to_owned())
}

/// To the next link in view below the one with the focus, or above it, or
/// else a few rows that way.
fn step(doc: &mut BaseDocument, down: bool) {
    let Some(scroller) = scroller(doc) else {
        return;
    };
    if take_next(doc, scroller, down) {
        return;
    }
    scroll(doc, if down { STEP } else { -STEP });
    take_next(doc, scroller, down);
}

fn take_next(doc: &mut BaseDocument, scroller: NodeId, down: bool) -> bool {
    let Some(view) = doc.get_client_bounding_rect(scroller) else {
        return false;
    };
    let stops = doc
        .query_selector_all(".hub-scroll a[href], .hub-scroll summary")
        .unwrap_or_default();
    let seen = |id: NodeId| {
        doc.get_client_bounding_rect(id).is_some_and(|at| {
            at.height > 0.0
                && at.y >= view.y - 1.0
                && at.y + at.height <= view.y + view.height + 1.0
        })
    };
    let here = doc
        .get_focussed_node_id()
        .and_then(|id| stops.iter().position(|stop| *stop == id))
        .filter(|at| seen(stops[*at]));
    let next = match (here, down) {
        (Some(at), true) => stops[at + 1..].iter().copied().find(|id| seen(*id)),
        (Some(at), false) => stops[..at].iter().rev().copied().find(|id| seen(*id)),
        (None, true) => stops.iter().copied().find(|id| seen(*id)),
        (None, false) => stops.iter().rev().copied().find(|id| seen(*id)),
    };
    let Some(next) = next else { return false };
    doc.set_focus_to(next);
    doc.shell_provider.request_redraw();
    true
}

/// Most of a screenful, `way` 1 down and -1 up.
fn page(doc: &mut BaseDocument, way: f64) {
    let tall = scroller(doc)
        .and_then(|id| doc.get_client_bounding_rect(id))
        .map_or(0.0, |at| at.height);
    scroll(doc, way * (tall - STEP).max(STEP));
}

fn scroll(doc: &mut BaseDocument, by: f64) {
    if let Some(scroller) = scroller(doc) {
        doc.scroll_by(scroller, 0.0, by, blitz_dom::ScrollBehavior::Instant);
        doc.shell_provider.request_redraw();
    }
}
