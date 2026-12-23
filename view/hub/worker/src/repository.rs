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

use futures_util::StreamExt as _;
use futures_util::lock::Mutex;
use historica::format::digest;
use historica_hub_app::Answer;
use historica_hub_app::address::Ask;
use historica_hub_app::answer::{Pictures, answer};
use historica_view::memory::Memory;
use historica_view::pages::Place;
use historica_view::published::{Listed, Listing, Published};
use historica_view::view::{Bytes, ROOT, View};
use worker::{Bucket, DurableObject, Env, Request, Response, State, durable_object};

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
                        answer(&loaded.view, base, ask, Pictures::Exported)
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
        let (archive, gzipped) = opened.site.archive().ok_or_else(|| {
            worker::Error::RustError("the site listing names no history.tar.gz".into())
        })?;
        let memory = gather(&bucket, &blob(archive), gzipped, listing).await?;
        let view = View::open_holding(memory, HOLDING).map_err(failed)?;
        let loaded = Rc::new(Loaded {
            etag: opened.etag.clone(),
            view,
        });
        *self.loaded.borrow_mut() = Some(loaded.clone());
        Ok(Some(loaded))
    }
}

/// A store's files, out of the archive at `key`, `gzipped` or not: each one `listing` names,
/// hashed against the digest it is named by.
///
/// Every file of lines is packed, since a page may replay any of them. A file
/// that is not text is one no page reads the inside of, and it is left in
/// R2, where a push put it under its digest.
async fn gather(bucket: &Bucket, key: &str, gzipped: bool, listing: &Listing) -> Result<Memory> {
    let mut memory = Memory::new();
    let mut header = false;
    let mut wanted: BTreeMap<&str, &Listed> = listing
        .files
        .iter()
        .map(|file| (file.path.as_str(), file))
        .collect();

    let object = bucket.get(key).execute().await?;
    let body = object.as_ref().and_then(|object| object.body());
    let mut arriving = body.ok_or_else(|| missing(key))?.stream()?;
    let mut each = |memory: &mut Memory, path: &str, bytes: &[u8]| {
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
        match memory.width() > LARGEST {
            true => Err(worker::Error::RustError(
                "its history is larger than the hub can show yet. `historica fetch` and `git \
                 clone` still take a copy"
                    .to_owned(),
            )),
            false => Ok(()),
        }
    };
    let mut reader = archive::Reader::new(gzipped);
    while let Some(bytes) = arriving.next().await {
        reader.take(&bytes?, |path, bytes| each(&mut memory, path, bytes))?;
    }
    reader.finish(|path, bytes| each(&mut memory, path, bytes))?;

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
