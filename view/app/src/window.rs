//! The window.

use std::rc::Rc;
use std::sync::Arc;
use std::time::Duration;

use dioxus::html::{Key, Modifiers, MountedData};
use dioxus::prelude::*;
use dioxus_native::winit::event::{ElementState, WindowEvent};
use dioxus_native::winit::window::{Theme, Window};
use dioxus_native::{Config, LogicalSize, NodeHandle, WindowAttributes};
use historica_hub_app::{Desk, LOCAL};
use unit::{Appearance, use_unit};

use crate::keys::{self, Pressed};
use crate::{App, OPEN, Open, show, sleep};

/// Show `open` in a window until it is closed.
pub fn run(open: Rc<Open>) {
    let title = title(&open);
    show(open);
    let window = WindowAttributes::default()
        .with_title(title)
        .with_surface_size(LogicalSize::new(1100.0, 780.0));
    dioxus_native::launch_cfg(
        App,
        vec![],
        vec![Box::new(Config::new().with_window_attributes(window))],
    );
}

fn title(open: &Open) -> String {
    open.repository.borrow().page(LOCAL).title()
}

/// What the window gives the page: its keys, its links, its size and its
/// appearance. Nothing where there is no window, as in a test.
#[component]
pub(crate) fn Setup(appearance: Signal<Appearance>) -> Element {
    let window = use_hook(dioxus::core::try_consume_context::<Arc<dyn Window>>);
    match window {
        Some(_) => rsx! { InWindow { appearance } },
        None => rsx! {},
    }
}

#[component]
fn InWindow(appearance: Signal<Appearance>) -> Element {
    let open = use_hook(|| OPEN.with_borrow(Clone::clone));
    let unit = use_unit();
    let window = dioxus_native::use_window();
    let mut handle = use_signal(|| None::<NodeHandle>);
    let mut held = use_signal(Modifiers::empty);
    let mut appearance = appearance;
    let size = move |window: &dyn Window| {
        let size = window
            .surface_size()
            .to_logical::<f64>(window.scale_factor());
        unit.set_viewport(size.width, size.height);
    };
    let theme = |theme: Option<Theme>| match theme {
        Some(Theme::Dark) => Appearance::Dark,
        Some(Theme::Light) => Appearance::Light,
        None => Appearance::System,
    };
    use_hook(|| {
        size(window.as_ref());
        appearance.set(theme(window.theme()));
    });
    // The window is called what its page is.
    let desk = use_context::<Desk>();
    use_effect({
        let (open, window) = (open.clone(), window.clone());
        move || {
            let here = desk.here();
            if let Some(open) = &open {
                window.set_title(&open.repository.borrow().page(&here).title());
            }
        }
    });
    dioxus_native::use_window_event({
        let (open, window) = (open.clone(), window.clone());
        move |event, _| match event {
            WindowEvent::SurfaceResized(_) | WindowEvent::ScaleFactorChanged { .. } => {
                size(window.as_ref());
            }
            WindowEvent::ThemeChanged(now) => appearance.set(theme(Some(*now))),
            WindowEvent::ModifiersChanged(now) => held.set(modifiers(now.state())),
            WindowEvent::KeyboardInput { event, .. } if event.state == ElementState::Pressed => {
                let Some(key) = key(&event.logical_key) else {
                    return;
                };
                let handle = handle.peek().clone();
                let Some(mut doc) = handle.as_ref().and_then(NodeHandle::try_doc_mut) else {
                    return;
                };
                if let Pressed::Act(act) = keys::press(&mut doc, &key, *held.peek())
                    && let Some(open) = &open
                {
                    open.act(act);
                }
            }
            _ => {}
        }
    });
    rsx! {
        div {
            onmounted: move |event| {
                let data: Rc<MountedData> = event.data();
                let Some(node) = data.downcast::<NodeHandle>().cloned() else {
                    return;
                };
                handle.set(Some(node.clone()));
                let links = open.as_ref().and_then(|open| open.links());
                spawn(async move {
                    // The document is the page's while it is being built.
                    while node.is_connected() {
                        if let Some(mut doc) = node.try_doc_mut() {
                            doc.set_base_url(&format!("{LOCAL}/"));
                            if let Some(links) = links {
                                doc.set_navigation_provider(links);
                            }
                            return;
                        }
                        sleep(Duration::from_millis(10)).await;
                    }
                });
            },
        }
    }
}

fn modifiers(now: dioxus_native::winit::keyboard::ModifiersState) -> Modifiers {
    let mut held = Modifiers::empty();
    held.set(Modifiers::SHIFT, now.shift_key());
    held.set(Modifiers::CONTROL, now.control_key());
    held.set(Modifiers::ALT, now.alt_key());
    held.set(Modifiers::META, now.meta_key());
    held
}

/// winit's key, as the pages' hosts share one.
fn key(key: &dioxus_native::winit::keyboard::Key) -> Option<Key> {
    use dioxus::html::NamedKey;
    use dioxus_native::winit::keyboard::{Key as Winit, NamedKey as Named};
    Some(match key {
        Winit::Character(typed) => Key::Character(typed.to_string()),
        Winit::Named(named) => Key::Named(match named {
            Named::ArrowDown => NamedKey::ArrowDown,
            Named::ArrowUp => NamedKey::ArrowUp,
            Named::ArrowLeft => NamedKey::ArrowLeft,
            Named::ArrowRight => NamedKey::ArrowRight,
            Named::PageDown => NamedKey::PageDown,
            Named::PageUp => NamedKey::PageUp,
            Named::Home => NamedKey::Home,
            Named::End => NamedKey::End,
            Named::Enter => NamedKey::Enter,
            Named::Backspace => NamedKey::Backspace,
            Named::BrowserBack => NamedKey::BrowserBack,
            Named::BrowserForward => NamedKey::BrowserForward,
            Named::F5 => NamedKey::F5,
            _ => return None,
        }),
        _ => return None,
    })
}
