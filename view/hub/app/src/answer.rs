//! A page's address answered from an open store.
//!
//! The hub's Durable Object asks this of a repository it opened from R2, and
//! the desktop app of one it opened from a folder, so an address means the
//! same page in both.

use historica_view::pages::{Body, FilesPage, Place};
use historica_view::view::{Failure, View};

use crate::address::{Ask, bytes_href, decode, encode};
use crate::{Answer, Content};

/// Where a document's pictures are, when it is read at the front.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Pictures {
    /// In the exported folder beside the store, under `raw/`: the hub has
    /// them there without opening the store.
    Exported,
    /// In the history, as every other revision's are.
    History,
}

/// The page `ask` names, or why there is none.
pub fn answer(view: &View, base: &str, ask: Ask, pictures: Pictures) -> Answer {
    match content(view, base, ask, pictures) {
        Ok(Some(shown)) => Answer::Shown(shown),
        Ok(None) => Answer::Missing("There is nothing at that address.".to_owned()),
        Err(failure) => Answer::Missing(failure.0),
    }
}

/// What the page `ask` names shows. Everything a document renders to is
/// sanitised here, once, for the worker's markup and the client's alike.
fn content(
    view: &View,
    base: &str,
    ask: Ask,
    pictures: Pictures,
) -> Result<Option<Content>, Failure> {
    Ok(Some(match ask {
        Ask::Overview => {
            let front = view.front_entry()?;
            let mut overview = view.overview(&front.id)?;
            if let Some(readme) = overview.readme.as_mut() {
                let bytes = (pictures == Pictures::History).then_some(front.id.as_str());
                readme.html = sanitise(base, None, bytes, &readme.html, &readme.path);
            }
            Content::Overview {
                overview,
                front,
                revisions: view.revisions(),
            }
        }
        Ask::History { part } => Content::History(view.history_page(part)?),
        Ask::Revision { id, against } => {
            Content::Revision(view.revision_page(&id, against.as_deref())?)
        }
        Ask::Proposals => Content::Proposals(view.proposals()?),
        Ask::Proposal { name } => match view.proposal_page(&name)? {
            Some(page) => Content::Proposal(page),
            None => {
                return Err(Failure(format!(
                    "{name} is not an open proposal: it may have been decided."
                )));
            }
        },
        Ask::Files { at, place, face } => {
            let Some(mut page) = view.files_page(at.as_deref(), &place, face)? else {
                return Ok(None);
            };
            if let FilesPage::File(file) = &mut page
                && let Body::Document(html) = &mut file.body
            {
                let at = (!file.latest).then_some(file.at.id.as_str());
                let bytes = match pictures {
                    Pictures::Exported => at,
                    Pictures::History => Some(file.at.id.as_str()),
                };
                *html = sanitise(base, at, bytes, html, &file.path);
            }
            Content::Files(page)
        }
        // The worker's to answer: a store does not say who may read it.
        Ask::Settings => return Ok(None),
    }))
}

/// `html` made safe to show, with its relative references read against the
/// document at `from`, as the revision `at` has the folder, or the front: a
/// link opens what it names in Files, and a picture is the file's own bytes,
/// as the revision `bytes` has them or the exported folder.
fn sanitise(base: &str, at: Option<&str>, bytes: Option<&str>, html: &str, from: &str) -> String {
    let directory = from
        .rsplit_once('/')
        .map(|(directory, _)| directory.to_owned())
        .unwrap_or_default();
    let rewrite = Rewrite {
        base: base.to_owned(),
        at: at.map(str::to_owned),
        bytes: bytes.map(str::to_owned),
        directory,
    };
    ammonia::Builder::default()
        .url_relative(ammonia::UrlRelative::PassThrough)
        .add_generic_attributes(["align"])
        .attribute_filter(
            move |element, attribute, value| match (element, attribute) {
                ("a", "href") => Some(rewrite.link(value).into()),
                (_, "src" | "href" | "cite") => Some(rewrite.source(value).into()),
                _ => Some(value.into()),
            },
        )
        .clean(html)
        .to_string()
}

/// Where a document's relative references lead.
struct Rewrite {
    /// `/<owner>/<slug>`.
    base: String,
    at: Option<String>,
    bytes: Option<String>,
    directory: String,
}

impl Rewrite {
    /// The path within the repository `reference` names, and its fragment;
    /// `None` where it leads elsewhere, or within the document.
    fn within(&self, reference: &str) -> Option<(String, String)> {
        let scheme = reference
            .split(['/', '?', '#'])
            .next()
            .is_some_and(|first| first.contains(':'));
        if scheme || reference.starts_with("//") || reference.starts_with('#') {
            return None;
        }
        let (path, fragment) = match reference.split_once('#') {
            Some((path, fragment)) => (path, format!("#{fragment}")),
            None => (reference, String::new()),
        };
        let path = path.split('?').next().unwrap_or(path);
        Some((resolve(path, &self.directory), fragment))
    }

    fn link(&self, reference: &str) -> String {
        match self.within(reference) {
            Some((path, fragment)) => {
                Ask::path(self.at.as_deref(), &path).href(&self.base) + &fragment
            }
            None => reference.to_owned(),
        }
    }

    fn source(&self, reference: &str) -> String {
        match (self.within(reference), &self.bytes) {
            (Some((path, _)), Some(at)) => bytes_href(&self.base, at, &Place::Path(path)),
            // At the front, the exported folder has it, without opening the
            // store.
            (Some((path, fragment)), None) => {
                let path: Vec<String> = path.split('/').map(encode).collect();
                format!("{}/raw/{}{fragment}", self.base, path.join("/"))
            }
            (None, _) => reference.to_owned(),
        }
    }
}

/// `reference` read against `directory`, as a path from the root.
fn resolve(reference: &str, directory: &str) -> String {
    let mut parts: Vec<String> = match reference.starts_with('/') {
        true => Vec::new(),
        false => directory
            .split('/')
            .filter(|part| !part.is_empty())
            .map(str::to_owned)
            .collect(),
    };
    for part in reference.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                parts.pop();
            }
            part => parts.push(decode(part)),
        }
    }
    parts.join("/")
}

#[cfg(test)]
mod tests {
    use super::*;

    const AT: &str = "2686b27369fed20b8cb8999c19396fc6f195ce36d68048848a7432ec61ffaa46";

    #[test]
    fn a_document_s_links_open_in_files_and_its_pictures_are_bytes() {
        let html = concat!(
            "<a href=\"../src/lib.rs#L3\">a</a>",
            "<a href=\"/docs\">b</a>",
            "<img src=\"a pic.png\">",
        );
        let front = sanitise("/ada/notes", None, None, html, "docs/guide.md");
        assert!(
            front.contains(r#"href="/ada/notes/files?path=src/lib.rs#L3""#),
            "{front}"
        );
        assert!(
            front.contains(r#"href="/ada/notes/files?path=docs""#),
            "{front}"
        );
        assert!(
            front.contains(r#"src="/ada/notes/raw/docs/a%20pic.png""#),
            "{front}"
        );

        let then = sanitise("/ada/notes", Some(AT), Some(AT), html, "docs/guide.md");
        assert!(
            then.contains(&format!("/ada/notes/files/{AT}?path=docs")),
            "{then}"
        );
        assert!(
            then.contains(&format!(
                "/ada/notes/files/{AT}/bytes?path=docs/a%20pic.png"
            )),
            "{then}"
        );
    }

    #[test]
    fn a_document_cannot_run_or_leave_by_a_script() {
        let html = concat!(
            "<script>alert(1)</script>",
            "<a href=\"javascript:alert(1)\" onclick=\"alert(1)\">x</a>",
            "<a href=\"java\tscript:alert(1)\">y</a>",
            "<a href=\"https://example.org/\">z</a><a href=\"#part\">w</a>",
        );
        let clean = sanitise("/ada/notes", None, None, html, "README.md");
        assert!(!clean.contains("script"), "{clean}");
        assert!(!clean.contains("onclick"), "{clean}");
        assert!(clean.contains(r#"href="https://example.org/""#), "{clean}");
        assert!(clean.contains(r##"href="#part""##), "{clean}");
    }
}
