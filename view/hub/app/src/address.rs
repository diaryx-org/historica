//! Where each page of a repository is.
//!
//! An [`Ask`] is what a page is asked for, spelled as an address by
//! [`Ask::href`] and read back by [`Ask::within`] and [`Ask::asked`], so the
//! links the pages draw and the routes the worker takes are one list:
//!
//! ```text
//! /<owner>/<slug>                      the front page
//! …/history?part=2                     the revision graph, in parts
//! …/history/<revision>?against=<other> what a revision did
//! …/proposals, …/proposals?name=<bookmark>
//! …/files?path=<path>                  a folder or a file, at the front
//! …/files/<revision>?path=<path>       the same at another moment
//! …/files/<revision>?file=<id>&as=blame
//! …/settings                           its owner's alone
//! ```
//!
//! A repository's published files are under the same two segments, and the
//! folder it was exported from can have any name, `history` or `files`
//! among them. So these are read strictly: a revision is its whole digest,
//! nothing follows it, and everything else a page is asked by is in the
//! query. `…/history/revisions/2026-10/a.rev.txt` stays a published file.

use historica_view::pages::{Face, Place};
use serde::{Deserialize, Serialize};

/// A page of a repository.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Ask {
    /// The front page.
    Overview,
    /// Part `part` of the revision graph, from 1.
    History { part: usize },
    /// One revision, against the one named or its own parents.
    Revision { id: String, against: Option<String> },
    /// The open proposals.
    Proposals,
    /// One of them, by its bookmark.
    Proposal { name: String },
    /// A folder or a file, at `at` or at the front.
    Files {
        at: Option<String>,
        place: Place,
        face: Option<Face>,
    },
    /// Who may read it.
    Settings,
}

impl Ask {
    /// The folder at `path`, or the file.
    pub fn path(at: Option<&str>, path: &str) -> Self {
        Ask::Files {
            at: at.map(str::to_owned),
            place: Place::Path(path.to_owned()),
            face: None,
        }
    }

    /// The revision `id`, by what it did.
    pub fn revision(id: &str) -> Self {
        Ask::Revision {
            id: id.to_owned(),
            against: None,
        }
    }

    /// This page's address in the repository at `base`, `/<owner>/<slug>`.
    pub fn href(&self, base: &str) -> String {
        match self {
            Ask::Overview => base.to_owned(),
            Ask::History { part: 1 } => format!("{base}/history"),
            Ask::History { part } => format!("{base}/history?part={part}"),
            Ask::Revision { id, against: None } => format!("{base}/history/{id}"),
            Ask::Revision {
                id,
                against: Some(against),
            } => format!("{base}/history/{id}?against={against}"),
            Ask::Proposals => format!("{base}/proposals"),
            Ask::Proposal { name } => format!("{base}/proposals?name={}", escaped(name)),
            Ask::Files { at, place, face } => {
                let mut query = match place {
                    Place::Path(path) if path.is_empty() => Vec::new(),
                    Place::Path(path) => vec![format!("path={}", escaped(path))],
                    Place::File(file) => vec![format!("file={}", escaped(file))],
                };
                if let Some(face) = face {
                    query.push(format!("as={}", word(*face)));
                }
                let mut href = format!("{base}/files");
                if let Some(at) = at {
                    href.push('/');
                    href.push_str(at);
                }
                if !query.is_empty() {
                    href.push('?');
                    href.push_str(&query.join("&"));
                }
                href
            }
            Ask::Settings => format!("{base}/settings"),
        }
    }

    /// The page at `rest`, the segments after a repository's own two, before
    /// its query is read. `None` where it is a published file's.
    pub fn within(rest: &[&str]) -> Option<Self> {
        let rest = match rest {
            [rest @ .., ""] => rest,
            rest => rest,
        };
        Some(match rest {
            [] => Ask::Overview,
            ["history"] => Ask::History { part: 1 },
            ["history", id] if is_revision(id) => Ask::revision(id),
            ["proposals"] => Ask::Proposals,
            ["files"] => Ask::path(None, ""),
            ["files", at] if is_revision(at) => Ask::path(Some(at), ""),
            ["settings"] => Ask::Settings,
            _ => return None,
        })
    }

    /// This page, as its query narrows it. What the page does not take, or
    /// cannot read, is passed over.
    pub fn asked(self, query: impl IntoIterator<Item = (String, String)>) -> Self {
        let mut ask = self;
        for (key, value) in query {
            match (&mut ask, key.as_str()) {
                (Ask::History { part }, "part") => *part = value.parse().unwrap_or(1).max(1),
                (Ask::Revision { against, .. }, "against") if is_revision(&value) => {
                    *against = Some(value);
                }
                (Ask::Proposals, "name") => ask = Ask::Proposal { name: value },
                (Ask::Files { place, .. }, "path") => *place = Place::Path(value),
                (Ask::Files { place, .. }, "file") => *place = Place::File(value),
                (Ask::Files { face, .. }, "as") => *face = read_word(&value),
                _ => {}
            }
        }
        ask
    }
}

/// The page at `address`, one of a repository's at `base`. `None` where it is
/// not under `base`, or is a file's.
pub fn read(base: &str, address: &str) -> Option<Ask> {
    let rest = address.strip_prefix(base)?;
    let rest = rest.split('#').next().unwrap_or(rest);
    let (path, query) = rest.split_once('?').unwrap_or((rest, ""));
    if !(path.is_empty() || path.starts_with('/')) {
        return None;
    }
    let parts: Vec<&str> = path.split('/').skip(1).collect();
    let pairs = query
        .split('&')
        .filter_map(|pair| pair.split_once('='))
        .map(|(key, value)| (key.to_owned(), decode(value)));
    Some(Ask::within(&parts)?.asked(pairs))
}

/// The address of `place`'s own bytes at the revision `at`.
pub fn bytes_href(base: &str, at: &str, place: &Place) -> String {
    let query = match place {
        Place::Path(path) => format!("path={}", escaped(path)),
        Place::File(file) => format!("file={}", escaped(file)),
    };
    format!("{base}/files/{at}/bytes?{query}")
}

/// Whether `text` is a revision's whole digest.
pub fn is_revision(text: &str) -> bool {
    text.len() == 64
        && text
            .bytes()
            .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
}

fn word(face: Face) -> &'static str {
    match face {
        Face::Rendered => "rendered",
        Face::Content => "content",
        Face::Changes => "changes",
        Face::Blame => "blame",
    }
}

fn read_word(text: &str) -> Option<Face> {
    [Face::Rendered, Face::Content, Face::Changes, Face::Blame]
        .into_iter()
        .find(|face| word(*face) == text)
}

/// `text` as a query's value, with a path's `/` left to be read.
fn escaped(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for byte in text.bytes() {
        match byte {
            b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'-' | b'_' | b'.' | b'~' | b'/' => {
                out.push(byte as char);
            }
            _ => out.push_str(&format!("%{byte:02X}")),
        }
    }
    out
}

/// `text` as one segment of a path, or a query's value.
pub fn encode(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for byte in text.bytes() {
        match byte {
            b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'-' | b'_' | b'.' | b'~' => {
                out.push(byte as char)
            }
            _ => out.push_str(&format!("%{byte:02X}")),
        }
    }
    out
}

/// A path segment with its percent-escapes read.
pub fn decode(text: &str) -> String {
    let bytes = text.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut at = 0;
    while at < bytes.len() {
        if bytes[at] == b'%'
            && let Some(hex) = text.get(at + 1..at + 3)
            && let Ok(byte) = u8::from_str_radix(hex, 16)
        {
            out.push(byte);
            at += 3;
            continue;
        }
        out.push(bytes[at]);
        at += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}

#[cfg(test)]
mod tests {
    use super::*;

    const REVISION: &str = "2686b27369fed20b8cb8999c19396fc6f195ce36d68048848a7432ec61ffaa46";

    #[test]
    fn every_page_reads_back_from_its_own_address() {
        for ask in [
            Ask::Overview,
            Ask::History { part: 1 },
            Ask::History { part: 7 },
            Ask::revision(REVISION),
            Ask::Revision {
                id: REVISION.into(),
                against: Some(REVISION.into()),
            },
            Ask::Proposals,
            Ask::Proposal {
                name: "changes/a b&c".into(),
            },
            Ask::path(None, ""),
            Ask::path(None, "docs/a & b?#%.md"),
            Ask::path(Some(REVISION), "é"),
            Ask::Files {
                at: Some(REVISION.into()),
                place: Place::File("kxryz".into()),
                face: Some(Face::Blame),
            },
            Ask::Settings,
        ] {
            for base in ["/ada/notes", "historica://local"] {
                let href = ask.href(base);
                assert_eq!(read(base, &href), Some(ask.clone()), "{href}");
            }
        }
    }

    #[test]
    fn a_published_folder_can_have_a_page_s_name() {
        for path in [
            vec!["history", "history", "historica.txt"],
            vec!["history", "2686b273"],
            vec!["files", "README.md"],
            vec!["files", REVISION, "bytes"],
            vec!["settings", "x"],
            vec!["offer.txt"],
        ] {
            assert_eq!(Ask::within(&path), None, "{path:?}");
        }
    }
}
