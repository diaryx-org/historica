//! The hub's API, as a push uses it.
//!
//! A push is the same three steps `../push.sh` takes:
//!
//! 1. the bytes of each file not sent before: small ones many at a time, as a
//!    tar archive naming each by its digest, to `…/blobs`, and a large one
//!    alone, to `…/blobs/<sha256>`;
//! 2. the site listing, `<sha256> <path>` for every file but `offer.txt`;
//! 3. `offer.txt`, the manifest, which moves the repository to what it names,
//!    with the site listing's digest beside it.
//!
//! The hub takes the manifest only where the copy holds every head the
//! hub's does: a push never drops history pushed from somewhere else
//! unless it is forced.
//!
//! The hub never says whether it holds a blob already. What was sent is
//! remembered beside the site, so a push sends what changed since the last;
//! where the hub answers 409, lacking something this remembers sending, the
//! push sends everything again, once.
//!
//! Every request can be sent twice and mean what it did once, so one the hub
//! fails, rather than refuses, is sent again after a wait.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs;
use std::io::{self, Write as _};
use std::path::Path;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::thread;
use std::time::Duration;

use serde::Deserialize;
use sha2::{Digest as _, Sha256};
use ureq::Agent;

use crate::config::hex;
use crate::site::{Built, MANIFEST};

/// A hub, and the push key its requests carry.
pub struct Hub {
    base: String,
    key: String,
    agent: Agent,
    /// Whether the hub has done something this key asked.
    taken: AtomicBool,
}

/// Why the hub, or the way to it, did not do what was asked.
#[derive(Debug)]
pub struct Refused {
    /// The hub's status, where it answered.
    status: Option<u16>,
    message: String,
}

impl fmt::Display for Refused {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(&self.message)
    }
}

impl Refused {
    fn other(message: impl ToString) -> Self {
        Refused {
            status: None,
            message: message.to_string(),
        }
    }

    /// Whether the hub refused the push because its copy is not one this
    /// push descends from, or moved while it was made.
    pub fn diverged(&self) -> bool {
        self.status == Some(412)
    }

    /// Whether the hub has no such address.
    fn unknown(&self) -> bool {
        self.status == Some(404)
    }

    /// Whether the same request may do better in a moment. `taken` is whether
    /// the hub has done something this key asked already: after that, no
    /// answer is a connection lost and not a wrong address, and a key not
    /// taken is the hub unable to look it up, which it cannot tell from there
    /// being none.
    fn passing(&self, taken: bool) -> bool {
        match self.status {
            Some(429 | 500..=599) => true,
            Some(401) | None => taken,
            Some(_) => false,
        }
    }

    /// Whether the hub lacks something a request named.
    fn missing(&self) -> bool {
        self.status == Some(409)
    }
}

impl Hub {
    pub fn new(base: &str, key: &str) -> Self {
        let agent: Agent = Agent::config_builder()
            .http_status_as_error(false)
            // A connection for each file sent at once, kept between files.
            .max_idle_connections_per_host(AT_ONCE)
            .build()
            .into();
        Hub {
            base: base.to_owned(),
            key: key.to_owned(),
            agent,
            taken: AtomicBool::new(false),
        }
    }

    pub fn base(&self) -> &str {
        &self.base
    }

    /// The handle of the account this key is, or `None` where it has none
    /// yet.
    pub fn handle(&self) -> Result<Option<String>, Refused> {
        #[derive(Deserialize)]
        struct Account {
            username: Option<String>,
        }
        let url = format!("{}/api/account", self.base);
        let response = self
            .agent
            .get(&url)
            .header("authorization", &format!("Bearer {}", self.key))
            .call()
            .map_err(|error| Refused::other(format!("{}: {error}", self.base)))?;
        let (status, text) = read(response)?;
        match status {
            200 => {
                let account: Account = serde_json::from_str(&text).map_err(|error| {
                    Refused::other(format!("{url} did not answer as a hub does: {error}"))
                })?;
                Ok(account.username)
            }
            401 => Err(Refused {
                status: Some(401),
                message: format!(
                    "{} does not take that key: make one at {}/account/, after verifying your email",
                    self.base, self.base
                ),
            }),
            404 => Err(Refused::other(format!(
                "{} is not a hub, or one too old to answer /api/account",
                self.base
            ))),
            status => Err(Refused {
                status: Some(status),
                message: format!("GET /api/account: {status} {}", text.trim()),
            }),
        }
    }

    /// `PUT` `body`, of the type it is beside, at `path` under the hub, and
    /// again after each of [`WAITS`] while the hub fails at it. Fine for any
    /// 2xx.
    fn put(&self, path: &str, body: (&str, &[u8])) -> Result<(), Refused> {
        let mut waits = WAITS.iter();
        loop {
            let refused = match self.put_once(path, body) {
                Ok(()) => {
                    self.taken.store(true, Ordering::Relaxed);
                    return Ok(());
                }
                Err(refused) => refused,
            };
            match waits.next() {
                Some(wait) if refused.passing(self.taken.load(Ordering::Relaxed)) => {
                    thread::sleep(*wait);
                }
                _ => return Err(refused),
            }
        }
    }

    fn put_once(&self, path: &str, (kind, bytes): (&str, &[u8])) -> Result<(), Refused> {
        let url = format!("{}{path}", self.base);
        let response = self
            .agent
            .put(&url)
            .header("authorization", &format!("Bearer {}", self.key))
            .header("content-type", kind)
            .send(bytes)
            .map_err(|error| Refused::other(format!("PUT {path}: {error}")))?;
        let (status, text) = read(response)?;
        if (200..300).contains(&status) {
            Ok(())
        } else {
            Err(Refused {
                status: Some(status),
                message: format!("PUT {path}: {}", text.trim()),
            })
        }
    }
}

fn read(mut response: ureq::http::Response<ureq::Body>) -> Result<(u16, String), Refused> {
    let status = response.status().as_u16();
    let text = response
        .body_mut()
        .read_to_string()
        .map_err(|error| Refused::other(format!("reading the hub's answer: {error}")))?;
    Ok((status, text))
}

/// Push `built` to `<owner>/<slug>`, remembering what was sent in
/// `place`/sent. How many files' bytes went up.
pub fn push(
    hub: &Hub,
    owner: &str,
    slug: &str,
    private: bool,
    force: bool,
    built: &Built,
    place: &Path,
) -> Result<usize, Refused> {
    let api = format!("/api/repos/{owner}/{slug}");
    let remembered = place.join("sent");

    // Make the repository, or check it is ours, and make it as private as
    // this push says.
    let settings: &[u8] = if private {
        br#"{"private":true}"#
    } else {
        br#"{"private":false}"#
    };
    hub.put(&api, ("application/json", settings))?;

    let mut sent: BTreeSet<String> = fs::read_to_string(&remembered)
        .map(|text| text.lines().map(str::to_owned).collect())
        .unwrap_or_default();
    let listing = built.listing_text();
    let manifest = fs::read(built.site.join(MANIFEST))
        .map_err(|error| Refused::other(format!("{MANIFEST}: {error}")))?;
    let offer = format!(
        "{api}/offer?site={}{}",
        hex(&Sha256::digest(listing.as_bytes())),
        if force { "&force=1" } else { "" }
    );

    let mut uploaded = 0;
    let mut again = false;
    loop {
        uploaded += blobs(hub, &api, built, &mut sent, &remembered)?;
        let moved = hub
            .put(&format!("{api}/site"), ("text/plain", listing.as_bytes()))
            .and_then(|()| hub.put(&offer, ("text/plain", &manifest)));
        match moved {
            Ok(()) => break,
            Err(refused) if refused.missing() && !again => {
                eprintln!("historica hub: {refused}; sending every file again");
                sent.clear();
                again = true;
            }
            Err(refused) => return Err(refused),
        }
    }

    // What the hub holds now is what this push listed.
    let listed: BTreeSet<&String> = built.listing.values().collect();
    let text: String = listed.iter().map(|digest| format!("{digest}\n")).collect();
    fs::write(&remembered, text)
        .map_err(|error| Refused::other(format!("{}: {error}", remembered.display())))?;
    Ok(uploaded)
}

/// How long to wait before each time a request the hub failed is sent again.
const WAITS: [Duration; 4] = [
    Duration::from_secs(1),
    Duration::from_secs(2),
    Duration::from_secs(4),
    Duration::from_secs(8),
];

/// How many requests a push sends at once.
const AT_ONCE: usize = 6;

/// The most files sent in one archive. The hub writes each to its bucket,
/// six at once, so this many is some seconds' work. It takes up to 500.
const MOST: usize = 200;

/// The most bytes of files sent in one archive, and the size from which a
/// file goes alone. The hub holds an archive whole, and takes up to 8 MB.
const WIDEST: u64 = 4 << 20;

/// A file to send: its digest, its path in the site, and its size.
type Sent<'a> = (&'a str, &'a str, u64);

/// `files` as the requests they go in, each at most [`MOST`] of them and
/// [`WIDEST`] bytes, unless it is one file. The large ones come first, so
/// that a push does not end waiting on one.
fn batches(mut files: Vec<Sent<'_>>) -> Vec<Vec<Sent<'_>>> {
    files.sort_by_key(|&(digest, _, size)| (std::cmp::Reverse(size), digest));
    let mut batches: Vec<Vec<Sent<'_>>> = Vec::new();
    let mut width = 0;
    for file in files {
        match batches.last_mut() {
            Some(batch) if batch.len() < MOST && width + file.2 <= WIDEST => {
                width += file.2;
                batch.push(file);
            }
            _ => {
                width = file.2;
                batches.push(vec![file]);
            }
        }
    }
    batches
}

/// `files`, read from `site`, as a tar archive naming each by its digest.
fn archived(site: &Path, files: &[Sent<'_>]) -> io::Result<Vec<u8>> {
    let mut builder = tar::Builder::new(Vec::new());
    for (digest, path, _) in files {
        let bytes = fs::read(site.join(path))
            .map_err(|error| io::Error::new(error.kind(), format!("{path}: {error}")))?;
        let mut header = tar::Header::new_ustar();
        header.set_size(bytes.len() as u64);
        header.set_mode(0o644);
        header.set_entry_type(tar::EntryType::Regular);
        builder.append_data(&mut header, digest, bytes.as_slice())?;
    }
    builder.into_inner()
}

/// Send the bytes of `files`: one alone, or many as an archive.
fn send(hub: &Hub, api: &str, site: &Path, files: &[Sent<'_>]) -> Result<(), Refused> {
    if files.len() > 1 {
        let tar = archived(site, files).map_err(Refused::other)?;
        match hub.put(&format!("{api}/blobs"), ("application/x-tar", &tar)) {
            // A hub from before it took archives takes each file alone.
            Err(refused) if refused.unknown() => {}
            answered => return answered,
        }
    }
    for (digest, path, _) in files {
        let bytes = fs::read(site.join(path))
            .map_err(|error| Refused::other(format!("{path}: {error}")))?;
        hub.put(
            &format!("{api}/blobs/{digest}"),
            ("application/octet-stream", &bytes),
        )?;
    }
    Ok(())
}

/// Send the bytes of every file of `built` whose digest is not in `sent`,
/// each digest once, in [`batches`], [`AT_ONCE`] of them at a time, adding
/// each to `sent` and to `remembered` as it goes, so a push stopped halfway
/// does not send them again.
fn blobs(
    hub: &Hub,
    api: &str,
    built: &Built,
    sent: &mut BTreeSet<String>,
    remembered: &Path,
) -> Result<usize, Refused> {
    let log = fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(remembered)
        .map_err(|error| Refused::other(format!("{}: {error}", remembered.display())))?;
    let mut pending: BTreeMap<&str, &str> = BTreeMap::new();
    for (path, digest) in &built.listing {
        if !sent.contains(digest) {
            pending.entry(digest).or_insert(path);
        }
    }
    let pending = pending
        .into_iter()
        .map(|(digest, path)| {
            let size = fs::metadata(built.site.join(path))
                .map_err(|error| Refused::other(format!("{path}: {error}")))?
                .len();
            Ok((digest, path, size))
        })
        .collect::<Result<Vec<_>, Refused>>()?;
    let pending = batches(pending);
    let next = AtomicUsize::new(0);
    let log = Mutex::new(log);
    let done: Mutex<Vec<String>> = Mutex::new(Vec::new());
    let failed: Mutex<Option<Refused>> = Mutex::new(None);

    thread::scope(|scope| {
        for _ in 0..AT_ONCE.min(pending.len()) {
            scope.spawn(|| {
                while failed.lock().expect("not poisoned").is_none() {
                    let Some(files) = pending.get(next.fetch_add(1, Ordering::Relaxed)) else {
                        break;
                    };
                    let one = send(hub, api, &built.site, files).and_then(|()| {
                        let digests: String = files
                            .iter()
                            .map(|(digest, ..)| format!("{digest}\n"))
                            .collect();
                        log.lock()
                            .expect("not poisoned")
                            .write_all(digests.as_bytes())
                            .map_err(|error| {
                                Refused::other(format!("{}: {error}", remembered.display()))
                            })
                    });
                    match one {
                        Ok(()) => done
                            .lock()
                            .expect("not poisoned")
                            .extend(files.iter().map(|(digest, ..)| (*digest).to_owned())),
                        Err(refused) => {
                            failed.lock().expect("not poisoned").get_or_insert(refused);
                        }
                    }
                }
            });
        }
    });

    if let Some(refused) = failed.into_inner().expect("not poisoned") {
        return Err(refused);
    }
    let done = done.into_inner().expect("not poisoned");
    let uploaded = done.len();
    sent.extend(done);
    Ok(uploaded)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An archive past the worker's `MOST` or `WIDEST` is refused.
    #[test]
    fn a_batch_is_one_the_worker_takes() {
        let worker = include_str!("../../worker/src/push.rs");
        let limit = |name: &str| -> u64 {
            let start = format!("\nconst {name}: usize = ");
            let value = worker.split(&start).nth(1).expect(name);
            let value = value.split(';').next().expect(name);
            let (number, shift) = value.split_once(" << ").unwrap_or((value, "0"));
            number.parse::<u64>().expect(name) << shift.parse::<u32>().expect(name)
        };
        assert!(MOST as u64 <= limit("MOST"));
        assert!(WIDEST <= limit("WIDEST"));
    }

    #[test]
    fn every_file_is_in_one_batch_and_no_batch_is_too_much() {
        let names: Vec<String> = (0..1000).map(|at| format!("{at:064x}")).collect();
        let files: Vec<Sent<'_>> = names
            .iter()
            .enumerate()
            .map(|(at, name)| {
                let size = match at {
                    0 => 3 * WIDEST,
                    1..=5 => WIDEST / 2,
                    _ => at as u64,
                };
                (name.as_str(), "x", size)
            })
            .collect();
        let batches = batches(files.clone());
        assert_eq!(batches[0], [files[0]]);
        for batch in &batches {
            assert!(batch.len() <= MOST);
            let width: u64 = batch.iter().map(|file| file.2).sum();
            assert!(batch.len() == 1 || width <= WIDEST, "{width}");
        }
        assert!(batches.len() <= 9, "{}", batches.len());
        let mut every: Vec<Sent<'_>> = batches.concat();
        every.sort();
        assert_eq!(every, files);
    }

    #[test]
    fn a_refusal_is_final_and_a_failure_is_not() {
        let refused = |status| Refused {
            status,
            message: String::new(),
        };
        for status in [500, 503, 429] {
            assert!(refused(Some(status)).passing(false), "{status}");
        }
        for status in [400, 403, 404, 409, 412, 413] {
            assert!(!refused(Some(status)).passing(true), "{status}");
        }
        // A key the hub has taken once, it takes.
        assert!(!refused(Some(401)).passing(false));
        assert!(refused(Some(401)).passing(true));
        assert!(!refused(None).passing(false));
        assert!(refused(None).passing(true));
    }
}
