//! A repository open from a folder, as its host shows it.

use std::time::Duration;

use dioxus::html::geometry::PixelsVector2D;
use dioxus::html::{MountedEvent, ScrollBehavior};
use dioxus::prelude::*;
use unit::icon::paths;
use unit::prelude::*;

use crate::{About, Desk, Host, Page, RepoNav, client, section_of};

/// The desk's own styles, after the hub's.
pub const DESK_CSS: &str = include_str!("desk.css");

/// The pages of the repository a host has open, under a bar that stays: the
/// way back and forward, and the repository's sections. It goes in the host's
/// `UnitRoot`, after [`use_desk`](crate::use_desk).
#[component]
pub fn Workspace() -> Element {
    client::use_timer(use_unit());
    let desk = use_context::<Desk>();
    let cells = use_context::<Host>().cells;
    let (back, forward) = desk.ways();
    let here = desk.here();
    let page = desk.shown.cloned();
    let way = |path: &'static str, sign: &'static str| match cells {
        true => rsx! { "{sign}" },
        false => rsx! { Icon { d: path } },
    };
    rsx! {
        div { class: "hub-desk",
            header { class: "hub-header",
                Button {
                    variant: Variant::Ghost,
                    label: "Back",
                    disabled: !back,
                    onpress: move |_| desk.back(),
                    {way(paths::CHEVRON_LEFT, "‹")}
                }
                Button {
                    variant: Variant::Ghost,
                    label: "Forward",
                    disabled: !forward,
                    onpress: move |_| desk.forward(),
                    {way(paths::CHEVRON_RIGHT, "›")}
                }
                if let Page::Repository { repo, shown } = &page {
                    RepoNav { repo: repo.clone(), section: section_of(shown) }
                }
            }
            // By its address, so that each page opens at its top.
            for address in [here] {
                div {
                    key: "{address}",
                    class: "hub-scroll",
                    onscroll: move |event| desk.scrolled(event.scroll_top()),
                    onmounted: move |event| return_to(event, desk.was_at(&address)),
                    div { class: "hub-page",
                        match page.clone() {
                            Page::Repository { repo, shown } => rsx! { About { repo, shown } },
                            Page::Missing { why } => rsx! {
                                Heading { level: 1, "Not here" }
                                Text { dim: true, "{why}" }
                            },
                            _ => rsx! {},
                        }
                    }
                }
            }
        }
    }
}

/// Scroll a page gone back to down to where it was read to.
fn return_to(event: MountedEvent, top: f64) {
    if top <= 0.0 {
        return;
    }
    let sleep = consume_context::<Host>().sleep;
    spawn(async move {
        // It has no height to scroll through until it is laid out.
        sleep(Duration::from_millis(40)).await;
        let _ = event
            .scroll(PixelsVector2D::new(0.0, top), ScrollBehavior::Instant)
            .await;
    });
}
