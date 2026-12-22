//! One repository, open in memory.
//!
//! historica reads a store through a synchronous [`Filesystem`], and R2 is
//! asynchronous, so a store cannot be opened over R2 the way it is opened over
//! a disk: its files have to be gathered first, as the browser gathers them.
//! A worker that did that on every request would spend each request reading
//! the whole history. A Durable Object, one per repository, does it once and
//! keeps the store open between requests, and asks R2 only whether the
//! manifest has moved — one `head` — before answering.
//!
//! It answers three things: a page, and a file as any revision has it, both
//! from the store, and which blob a path of the repository is, from its
//! listings ([`Site`]). The listings are read
//! first and alone, so serving a file never waits on the store.
//!
//! The store is opened from what `push.sh` uploaded: the manifest, its
//! pages, and the store's `history/` as one archive, which the site listing
//! the manifest names names. Every file the manifest lists is taken from the archive and hashed
//! against the digest the manifest names it by, so an archive that disagrees
//! with the manifest is refused rather than half-believed — the same check
//! `historica fetch` makes, and the page makes, of a copy anywhere.
//!
//! A Durable Object has 128 MB, and a store open in it is the whole history,
//! so little of that is kept as it is. The archive is read a window at a time
//! ([`crate::archive`]); its files are kept deflated, and the ones no page
//! reads, files of bytes, are left in R2; and between pages the store holds
//! no more of what it has read than [`HOLDING`].
//!
//! Nothing reaches this but the hub's worker, and the worker reaches it only
//! through a [`Granted`](crate::gate::Granted), which only the read gate
//! makes: a private repository's object answers only for a reader the gate
//! let through. It is named by the repository's id, which is never reused.
//!
//! [`Filesystem`]: historica::fs::Filesystem

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use std::path::Path;
use std::rc::Rc;

use futures_util::lock::Mutex;
use historica::format::digest;
use historica_hub_app::address::{Ask, bytes_href};
use historica_hub_app::{Answer, Content};
use historica_view::memory::Memory;
use historica_view::pages::{Body, FilesPage, Place};
use historica_view::published::{Listed, Listing, Published};
use historica_view::view::{Bytes, Failure, ROOT, View};
use worker::{Bucket, DurableObject, Env, Range, Request, Response, State, durable_object};

use crate::gate::prefix;
use crate::route::Within;
use crate::site::{MANIFEST, Site, blob, site_of};
use crate::{BUCKET, archive, content_type};

/// The status `/bytes` answers with a digest under, rather than with bytes.
pub const LEFT: u16 = 202;

/// The header a page's answer names the push it was drawn from in.
pub const PUSH: &str = "x-historica-push";

/// How many bytes of documents a store holds between one page and the next,
/// and of files it has replayed. What it holds of either is several times
/// wider than the bytes, so this is a small part of the 128 MB there are.
const HOLDING: usize = 2 << 20;

/// The most a store's files may take, packed, for the hub to open it.
///
/// A store of 15 MB packed, 51 MB as pushed, came to 80 MB of the object's
/// memory and stayed there. An object that passes its 128 MB is ended, and any
/// other sharing its isolate with it, so one that would is not begun.
const LARGEST: usize = 24 << 20;

/// What a call to the bucket or the runtime answers. Bare `Result` is the
/// standard one, for what the store answers.
type Result<T, E = worker::Error> = std::result::Result<T, E>;

/// A repository's listings, as the manifest it read them with left them.
struct Opened {
    /// Which push it read: when R2's manifest says otherwise, the repository
    /// has been pushed to since ([`pushed`]).
    etag: String,
    site: Site,
    listing: Listing,
}

/// A repository's store, open.
struct Loaded {
    /// Which push it was opened by, as [`Opened::etag`].
    etag: String,
    view: View,
}

#[durable_object]
pub struct Repository {
    env: Env,
    opened: RefCell<Option<Rc<Opened>>>,
    loaded: RefCell<Option<Rc<Loaded>>>,
    /// Held while a store is being opened.
    opening: Mutex<()>,
}

impl DurableObject for Repository {
    fn new(_state: State, env: Env) -> Self {
        Self {
            env,
            opened: RefCell::new(None),
            loaded: RefCell::new(None),
            opening: Mutex::new(()),
        }
    }

    /// Three questions, each by query:
    ///
    /// - `GET /page?id=…&base=…&ask=…`: the page `ask`, an [`Ask`] in JSON,
    ///   names, as an [`Answer`] in JSON, its links under `base`. Always
    ///   `200`; a page that is not there is [`Answer::Missing`], and the
    ///   worker answers it with a `404`. [`PUSH`] names the push it is of.
    /// - `GET /bytes?id=…&at=…&place=…`: the file at `place`, a [`Place`] in
    ///   JSON, as the revision `at` has it, or `404`. A file of bytes, which
    ///   this does not hold, is `202` and the digest it is kept in R2 under,
    ///   for the worker to read.
    /// - `GET /file?id=…&kind=site|raw|git&path=…`: which blob that path is,
    ///   as a [`Found`](crate::site::Found) in JSON, or `404` where the
    ///   repository's listings do not name it.
    async fn fetch(&self, request: Request) -> Result<Response> {
        let url = request.url()?;
        let query: HashMap<String, String> = url.query_pairs().into_owned().collect();
        let Some(id) = query.get("id").and_then(|id| id.parse::<i64>().ok()) else {
            return Response::error("id is wanted", 400);
        };
        match url.path() {
            "/file" => {
                let path = query.get("path").cloned().unwrap_or_default();
                let within = match query.get("kind").map(String::as_str) {
                    Some("site") => Within::Site(path),
                    Some("raw") => Within::Raw(path),
                    Some("git") => Within::Git(path),
                    _ => return Response::error("kind is site, raw or git", 400),
                };
                let found = match self.open(id).await? {
                    Some(opened) => opened.site.resolve(&within),
                    None => None,
                };
                match found {
                    Some(found) => Response::from_json(&found),
                    None => Response::error("not here", 404),
                }
            }
            "/page" => {
                let (Some(base), Some(ask)) = (query.get("base"), query.get("ask")) else {
                    return Response::error("base and ask are wanted", 400);
                };
                let ask: Ask = serde_json::from_str(ask)?;
                let spelled = base.trim_start_matches('/');
                let mut push = None;
                let answer = match self.load(id).await {
                    Ok(Some(loaded)) => {
                        push = Some(loaded.etag.clone());
                        answer(&loaded.view, base, ask)
                    }
                    Ok(None) => Answer::Missing(format!("Nothing is published as {spelled}.")),
                    Err(failure) => {
                        Answer::Missing(format!("{spelled} could not be read: {failure}"))
                    }
                };
                let mut response = Response::from_json(&answer)?;
                if let Some(push) = push {
                    response.headers_mut().set(PUSH, &push)?;
                }
                Ok(response)
            }
            "/bytes" => {
                let (Some(at), Some(place)) = (query.get("at"), query.get("place")) else {
                    return Response::error("at and place are wanted", 400);
                };
                let place: Place = serde_json::from_str(place)?;
                let Some(loaded) = self.load(id).await? else {
                    return Response::error("not here", 404);
                };
                // Whatever the reader asked for wrongly is not here.
                let Ok(Some((path, bytes))) = loaded.view.bytes_at(at, &place) else {
                    return Response::error("not here", 404);
                };
                let mut response = match bytes {
                    Bytes::Here(bytes) => Response::from_bytes(bytes)?,
                    Bytes::Left(digest) => Response::ok(digest)?.with_status(LEFT),
                };
                response
                    .headers_mut()
                    .set("content-type", content_type(&path))?;
                Ok(response)
            }
            _ => Response::error("not here", 404),
        }
    }
}

impl Repository {
    /// The repository's listings, read again where the manifest has moved.
    /// `None` where nothing has been pushed to it.
    async fn open(&self, id: i64) -> Result<Option<Rc<Opened>>> {
        let bucket = self.env.bucket(BUCKET)?;
        let prefix = prefix(id);
        let Some(manifest) = bucket.head(format!("{prefix}{MANIFEST}")).await? else {
            return Ok(None);
        };
        if let Some(opened) = self.opened.borrow().as_ref()
            && opened.etag == pushed(&prefix, &manifest)?
        {
            return Ok(Some(opened.clone()));
        }
        // Read again, whole, so the etag, the text and the site listing it
        // names are all of one push.
        let Some(manifest) = bucket.get(format!("{prefix}{MANIFEST}")).execute().await? else {
            return Ok(None);
        };
        let etag = pushed(&prefix, &manifest)?;
        let site_key = site_of(&prefix, &manifest)?;
        let text = manifest
            .body()
            .ok_or_else(|| worker::Error::RustError("the manifest has no body".into()))?
            .text()
            .await?;
        let mut published = Published::read(&text).map_err(failed)?;
        let pages = published.pages();
        for (path, digest) in &pages {
            let bytes = read(&bucket, blob(digest)).await?;
            published.page(path, &bytes).map_err(failed)?;
        }
        let listing = published.listing().map_err(failed)?;
        let listed = String::from_utf8(read(&bucket, site_key).await?)
            .map_err(|_| worker::Error::RustError("the site listing is not text".into()))?;
        let site = Site::new(&pages, &listing, &listed).map_err(worker::Error::RustError)?;
        let opened = Rc::new(Opened {
            etag,
            site,
            listing,
        });
        *self.opened.borrow_mut() = Some(opened.clone());
        Ok(Some(opened))
    }

    /// The repository's store, opened again where the manifest has moved.
    async fn load(&self, id: i64) -> Result<Option<Rc<Loaded>>> {
        let Some(opened) = self.open(id).await? else {
            return Ok(None);
        };
        if let Some(loaded) = self.loaded.borrow().as_ref()
            && loaded.etag == opened.etag
        {
            return Ok(Some(loaded.clone()));
        }
        // One at a time: requests that arrive together wait for the first
        // one's store rather than each gather their own.
        let _opening = self.opening.lock().await;
        if let Some(loaded) = self.loaded.borrow().as_ref()
            && loaded.etag == opened.etag
        {
            return Ok(Some(loaded.clone()));
        }
        // What the last push left goes before what this one brought comes.
        *self.loaded.borrow_mut() = None;
        let bucket = self.env.bucket(BUCKET)?;
        let listing = &opened.listing;
        let archive = opened.site.archive().ok_or_else(|| {
            worker::Error::RustError("the site listing names no history.tar".into())
        })?;
        let memory = gather(&bucket, &blob(archive), listing).await?;
        let view = View::open_holding(memory, HOLDING).map_err(failed)?;
        let loaded = Rc::new(Loaded {
            etag: opened.etag.clone(),
            view,
        });
        *self.loaded.borrow_mut() = Some(loaded.clone());
        Ok(Some(loaded))
    }
}

/// A store's files, out of the archive at `key`: each one `listing` names,
/// hashed against the digest it is named by.
///
/// Every file of lines is packed, since a page may replay any of them. A file
/// that is not text is one no page reads the inside of, and it is left in
/// R2, where a push put it under its digest.
async fn gather(bucket: &Bucket, key: &str, listing: &Listing) -> Result<Memory> {
    let mut memory = Memory::new();
    let mut header = false;
    let mut wanted: BTreeMap<&str, &Listed> = listing
        .files
        .iter()
        .map(|file| (file.path.as_str(), file))
        .collect();

    let (mut at, mut width) = (0, archive::WINDOW);
    loop {
        let range = Range::OffsetWithLength {
            offset: at,
            length: width,
        };
        let object = bucket.get(key).range(range).execute().await?;
        let Some((size, body)) = object
            .as_ref()
            .and_then(|object| Some((object.size(), object.body()?)))
        else {
            return Err(missing(key));
        };
        let window = body.bytes().await?;
        let last = at + window.len() as u64 >= size;
        let through = archive::files(&window, last, |path, bytes| {
            if path == listing.header {
                memory.insert(Path::new(ROOT).join("historica.txt"), bytes.to_vec());
                header = true;
                return Ok(());
            }
            let Some(file) = wanted.remove(path) else {
                return Ok(());
            };
            let digest = digest(bytes);
            if digest.to_string() != file.digest {
                return Err(worker::Error::RustError(format!(
                    "{path} in the archive is not the file the manifest names"
                )));
            }
            let place = Path::new(ROOT).join(&file.store);
            match std::str::from_utf8(bytes) {
                Ok(_) => memory.pack(place, bytes, digest),
                Err(_) => memory.leave(place, digest, bytes.len() as u64),
            }
            Ok(())
        })?;
        if memory.width() > LARGEST {
            return Err(worker::Error::RustError(
                "its history is larger than the hub can show yet. `historica fetch` and `git \
                 clone` still take a copy"
                    .to_owned(),
            ));
        }
        if last {
            break;
        }
        at += through as u64;
        width = match through {
            0 => width * 2,
            _ => archive::WINDOW,
        };
    }

    let absent = match header {
        true => wanted.keys().next().copied(),
        false => Some(listing.header.as_str()),
    };
    match absent {
        Some(path) => Err(worker::Error::RustError(format!(
            "the archive has no {path}"
        ))),
        None => Ok(memory),
    }
}

/// Which push `manifest`, repository `prefix`'s manifest object, is: its
/// etag, and the site listing it names. R2's etag is the hash of the bytes,
/// so a push that changes only the site listing leaves it as it was.
pub fn pushed(prefix: &str, manifest: &worker::Object) -> Result<String> {
    Ok(format!(
        "{} {}",
        manifest.http_etag(),
        site_of(prefix, manifest)?
    ))
}

/// The page `ask` names, or why there is none.
fn answer(view: &View, base: &str, ask: Ask) -> Answer {
    match content(view, base, ask) {
        Ok(Some(shown)) => Answer::Shown(shown),
        Ok(None) => Answer::Missing("There is nothing at that address.".to_owned()),
        Err(failure) => Answer::Missing(failure.0),
    }
}

/// What the page `ask` names shows. Everything a document renders to is
/// sanitised here, once, for the worker's markup and the client's alike.
fn content(view: &View, base: &str, ask: Ask) -> Result<Option<Content>, Failure> {
    Ok(Some(match ask {
        Ask::Overview => {
            let front = view.front_entry()?;
            let mut overview = view.overview(&front.id)?;
            if let Some(readme) = overview.readme.as_mut() {
                readme.html = sanitise(base, None, &readme.html, &readme.path);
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
                *html = sanitise(base, at, html, &file.path);
            }
            Content::Files(page)
        }
        // The worker's to answer: a store does not say who may read it.
        Ask::Settings => return Ok(None),
    }))
}

fn failed(failure: historica_view::view::Failure) -> worker::Error {
    worker::Error::RustError(failure.0)
}

async fn read(bucket: &Bucket, key: String) -> Result<Vec<u8>> {
    let object = bucket.get(&key).execute().await?;
    let Some(body) = object.as_ref().and_then(|object| object.body()) else {
        return Err(missing(&key));
    };
    body.bytes().await
}

fn missing(key: &str) -> worker::Error {
    worker::Error::RustError(format!("{key} is not in the bucket"))
}

/// `html` made safe to show, with its relative references read against the
/// document at `from`, as the revision `at` has the folder, or the front: a
/// link opens what it names in Files, and a picture is the file's own bytes.
fn sanitise(base: &str, at: Option<&str>, html: &str, from: &str) -> String {
    let directory = from
        .rsplit_once('/')
        .map(|(directory, _)| directory.to_owned())
        .unwrap_or_default();
    let rewrite = Rewrite {
        base: base.to_owned(),
        at: at.map(str::to_owned),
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

/// Where a document's relative references lead on the hub.
struct Rewrite {
    /// `/<owner>/<slug>`.
    base: String,
    at: Option<String>,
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
        match (self.within(reference), &self.at) {
            (Some((path, _)), Some(at)) => bytes_href(&self.base, at, &Place::Path(path)),
            // At the front, the exported folder has it, without opening the
            // store.
            (Some((path, fragment)), None) => {
                let path: Vec<String> = path.split('/').map(crate::encode).collect();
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
            part => parts.push(crate::decode(part)),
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
        let front = sanitise("/ada/notes", None, html, "docs/guide.md");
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

        let then = sanitise("/ada/notes", Some(AT), html, "docs/guide.md");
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
        let clean = sanitise("/ada/notes", None, html, "README.md");
        assert!(!clean.contains("script"), "{clean}");
        assert!(!clean.contains("onclick"), "{clean}");
        assert!(clean.contains(r#"href="https://example.org/""#), "{clean}");
        assert!(clean.contains(r##"href="#part""##), "{clean}");
    }
}
