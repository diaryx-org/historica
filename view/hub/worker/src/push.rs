//! Changes to a repository: making one, pushing to it, forking it, and its
//! members.
//!
//! ```text
//! PUT    /api/repos/<owner>/<slug>                   make it, or make it private or public
//! PUT    /api/repos/<owner>/<slug>/blobs/<digest>    the bytes of one file
//! PUT    /api/repos/<owner>/<slug>/blobs             the bytes of many, as a tar
//! PUT    /api/repos/<owner>/<slug>/site              the site listing, staged
//! PUT    /api/repos/<owner>/<slug>/offer?site=<sha256>[&force=1]
//!                                                    the manifest, last
//! POST   /api/repos/<owner>/<slug>/fork              a fork, under the sender's handle
//! GET    /api/repos/<owner>/<slug>/members           who the owner added
//! PUT    /api/repos/<owner>/<slug>/members/<handle>  add one
//! DELETE /api/repos/<owner>/<slug>/members/<handle>  take one off
//! ```
//!
//! Each is sent with a push key as the bearer token, as `push.sh` sends it,
//! or with a browser's session. Nobody writes to a repository they do not
//! own: only the owner pushes to it or changes its members, and a
//! repository is made only under its maker's own handle. A contribution is a
//! fork, which is the contributor's.
//!
//! # A push
//!
//! `push.sh` sends the bytes of every file the hub has not had from it, then
//! the site listing, then the manifest. The manifest is what moves when the
//! repository is pushed to, so everything it names is there before it moves.
//!
//! The site listing is staged under its own digest, not served, and the
//! manifest names it by that digest, in its metadata. So taking the manifest
//! is the one write that moves the repository: a push refused at the last
//! step, or stopped halfway, leaves what is served as it was.
//!
//! Most of a store's files are a few hundred bytes, and what a request costs
//! is asking whose key it carries and writing down what it brought. So small
//! files come many to a request, as a tar archive naming each by its digest,
//! and are asked about and written down once. They are still kept one by
//! one: the archive is how they travel, and not how they are stored.
//!
//! # No push replaces history
//!
//! A push moves the repository only forward: the manifest is refused unless
//! the copy it lists holds every head of the copy the hub has, which is to
//! say all of its history ([`Lineage::lacks`]). A copy without one is work
//! pushed from somewhere else that this push would drop, and the pusher
//! fetches it first; `?force=1` takes the manifest anyway, as a prune or a
//! publish of another target wants.
//!
//! The check reads the hub's manifest, and the manifest is written only if
//! it is still the one read: an R2 write conditional on its etag, or on there
//! being none, which R2 decides atomically. Two pushes racing each other both
//! pass the check, and the second to write is refused, so neither loses the
//! other's work without being told.
//!
//! # Why every push sends the bytes
//!
//! Files are kept once by digest, so the hub could skip bytes it already
//! has. It does not, and no answer here says whether it had them. A pusher
//! who could ask "do you hold this digest?" could learn whether a file is in
//! somebody else's repository, a private one included: whether a document
//! with a guessed salary in it, say, is anyone's. So:
//!
//! - **A blob is taken only with its bytes**, hashed here against the digest
//!   it is sent as, and refused where they differ. Bytes that are already
//!   in the bucket are written over with the same bytes, and the answer is
//!   the same `204` either way.
//! - **A repository holds a digest only once its bytes were pushed to it**,
//!   or it was forked with it, and its listings may name nothing else. A
//!   manifest naming a digest the repository does not hold is refused, and
//!   the refusal names only digests missing from *this* repository, which is
//!   what the pusher already sent or did not. Without this, a pusher could
//!   list a guessed digest without its bytes and read whether the hub serves
//!   it.
//!
//! What a push costs is what it changes: `push.sh` remembers what it sent,
//! and that memory is the pusher's own.
//!
//! # Letting go
//!
//! When a manifest is taken, the repository stops holding what neither of
//! its listings names, and a blob no repository holds any more is deleted.
//! That is decision 0052's withdrawal arriving at the hub: a `forget` at the
//! origin destroys the bytes here too, unless another repository, such as a
//! fork taken before the forget, still serves them. A push racing another
//! repository's withdrawal of the same bytes can lose them; pushing again
//! sends them again.

use std::collections::HashMap;

use futures_util::{StreamExt as _, TryStreamExt as _, stream};
use historica_view::published::{Lineage, Published};
use serde::Deserialize;
use worker::{Conditional, Env, Method, Request, Response, Result};

use crate::BUCKET;
use crate::account::{self, Account};
use crate::answers;
use crate::archive;
use crate::db::{self, Row};
use crate::gate::{self, Reader};
use crate::route::{Named, handle_ok, slug_ok};
use crate::site::{self, MANIFEST, SITE, SITE_METADATA, Site, blob, digest_ok, site_of, staged};

/// A request to `/api/repos/<owner>/<slug>/<rest…>`.
pub async fn answer(
    mut request: Request,
    env: &Env,
    named: &Named,
    rest: &[String],
) -> Result<Response> {
    let rest: Vec<&str> = rest.iter().map(String::as_str).collect();
    let method = request.method();
    let Some(actor) = account::of(env, &request).await? else {
        return Response::error(
            "sign in, or send a push key as the bearer token: make one at /account",
            401,
        );
    };
    let Some(handle) = actor.username.clone() else {
        return Response::error("choose a handle at /account first", 403);
    };
    match (method, rest.as_slice()) {
        (Method::Put, []) => {
            let body = request.text().await?;
            settings(env, &actor, &handle, named, &body).await
        }
        (Method::Post, ["fork"]) => {
            let body = request.text().await?;
            fork(env, &actor, &handle, named, &body).await
        }
        (method, rest) => {
            let row = match owned(env, &actor, named).await? {
                Ok(row) => row,
                Err(refused) => return Ok(refused),
            };
            match (method, rest) {
                (Method::Put, ["blobs", digest]) => {
                    let bytes = request.bytes().await?;
                    put_blob(env, &row, digest, bytes).await
                }
                (Method::Put, ["blobs"]) => {
                    let width = request
                        .headers()
                        .get("content-length")?
                        .and_then(|width| width.parse::<usize>().ok());
                    // Asked before it is read, where the sender says.
                    if width.is_some_and(|width| width > WIDEST) {
                        return too_wide();
                    }
                    let tar = request.bytes().await?;
                    if tar.len() > WIDEST {
                        return too_wide();
                    }
                    put_blobs(env, &row, &tar).await
                }
                (Method::Put, ["site"]) => {
                    let text = request.text().await?;
                    put_site(env, &row, &text).await
                }
                (Method::Put, ["offer"]) => {
                    let query: HashMap<String, String> =
                        request.url()?.query_pairs().into_owned().collect();
                    let Some(site) = query.get("site").filter(|site| digest_ok(site)) else {
                        return Response::error(
                            "name the site listing this manifest goes with, as ?site=<its SHA-256 digest>; \
                             a client that sends none is older than this hub, and wants updating",
                            400,
                        );
                    };
                    let force = query.get("force").is_some_and(|force| force == "1");
                    let text = request.text().await?;
                    put_offer(env, &row, &text, site, force).await
                }
                (Method::Get, ["members"]) => {
                    let members = db::members(env, row.id).await?;
                    Response::from_json(&serde_json::json!({
                        "owner": row.named.owner,
                        "members": members,
                    }))
                }
                (method @ (Method::Put | Method::Delete), ["members", member]) => {
                    member_change(env, &row, member, method == Method::Put).await
                }
                _ => Response::error("not a change the hub makes", 404),
            }
        }
    }
}

/// `named`, where `actor` owns it; otherwise the refusal: `404` where they
/// may not read it either, so a private repository stays unseen.
async fn owned(
    env: &Env,
    actor: &Account,
    named: &Named,
) -> Result<std::result::Result<Row, Response>> {
    let Some(row) = db::repository(env, named).await? else {
        return Response::error(format!("nothing is published as {}", named.spelled()), 404)
            .map(Err);
    };
    if row.owner == actor.id {
        return Ok(Ok(row));
    }
    let spelled = named.spelled();
    let readable = gate::grant(env, row, Reader::Account(actor.id.clone()))
        .await?
        .is_some();
    if readable {
        Response::error(format!("{spelled} is not yours: fork it to change it"), 403).map(Err)
    } else {
        Response::error(format!("nothing is published as {spelled}"), 404).map(Err)
    }
}

#[derive(Deserialize, Default)]
struct Settings {
    private: Option<bool>,
}

/// `PUT /api/repos/<owner>/<slug>`: make the repository, under the sender's
/// own handle, or change whether it is private.
async fn settings(
    env: &Env,
    actor: &Account,
    handle: &str,
    named: &Named,
    body: &str,
) -> Result<Response> {
    let settings: Settings = if body.trim().is_empty() {
        Settings::default()
    } else {
        match serde_json::from_str(body) {
            Ok(settings) => settings,
            Err(error) => return Response::error(format!("not settings: {error}"), 400),
        }
    };
    let row = match db::repository(env, named).await? {
        Some(_) => match owned(env, actor, named).await? {
            Ok(row) => row,
            Err(refused) => return Ok(refused),
        },
        None => {
            if named.owner != handle {
                return Response::error(
                    format!("a repository is made under your own handle, {handle}"),
                    403,
                );
            }
            db::create(
                env,
                &actor.id,
                &named.slug,
                settings.private.unwrap_or(false),
                None,
            )
            .await?;
            let row = db::repository(env, named).await?.ok_or_else(|| {
                worker::Error::RustError("the new repository is not there".into())
            })?;
            return described(&row).map(|response| response.with_status(201));
        }
    };
    if let Some(private) = settings.private
        && private != row.private
    {
        if !private {
            let chain = db::chain(env, row.id, &Reader::Anyone).await?;
            if !chain.is_some_and(|chain| chain.may_be_public()) {
                return Response::error(
                    "a fork of a private repository stays private while that repository is",
                    409,
                );
            }
        }
        db::set_private(env, row.id, private).await?;
    }
    let row = db::repository(env, named).await?.unwrap_or(row);
    described(&row)
}

fn described(row: &Row) -> Result<Response> {
    Response::from_json(&serde_json::json!({
        "owner": row.named.owner,
        "slug": row.named.slug,
        "private": row.private,
        "forkedFrom": row.forked_from,
    }))
}

/// `PUT …/blobs/<digest>`: one file's bytes, checked against the digest they
/// are sent as, and held by the repository from then on.
async fn put_blob(env: &Env, row: &Row, digest: &str, bytes: Vec<u8>) -> Result<Response> {
    if let Err(why) = checked(digest, &bytes) {
        return Response::error(why, 400);
    }
    // Held first, so a withdrawal racing this one sees a holder and leaves
    // the blob alone; then written, whether or not the bucket had it.
    db::hold(env, row.id, &[digest]).await?;
    env.bucket(BUCKET)?
        .put(blob(digest), bytes)
        .execute()
        .await?;
    Response::empty().map(|response| response.with_status(204))
}

/// The widest archive of files taken at once. It is held whole while its
/// files are hashed, in the 128 MB every request to this worker shares.
const WIDEST: usize = 8 << 20;

/// The most files one archive may hold, each being a write of its own to the
/// bucket, and a worker being allowed only so many.
const MOST: usize = 500;

/// How many files of an archive are written at once: as many connections as
/// Cloudflare lets one request wait on.
const AT_ONCE: usize = 6;

fn too_wide() -> Result<Response> {
    Response::error(
        format!("an archive of files is at most {WIDEST} bytes: send fewer in each"),
        413,
    )
}

/// `PUT …/blobs`: many files' bytes, as a tar archive naming each by its
/// digest. All of them are checked before any is held, so an archive with one
/// wrong file in it changes nothing.
async fn put_blobs(env: &Env, row: &Row, tar: &[u8]) -> Result<Response> {
    let files = match unpacked(tar) {
        Ok(files) => files,
        Err(why) => return Response::error(why, 400),
    };
    let digests: Vec<&str> = files.iter().map(|(digest, _)| digest.as_str()).collect();
    // Held first, as `put_blob` does and for its reason.
    db::hold(env, row.id, &digests).await?;
    let bucket = env.bucket(BUCKET)?;
    stream::iter(files)
        .map(|(digest, bytes)| {
            let written = bucket.put(blob(&digest), bytes).execute();
            async move { written.await.map(|_| ()) }
        })
        .buffer_unordered(AT_ONCE)
        .try_collect::<()>()
        .await?;
    Response::empty().map(|response| response.with_status(204))
}

/// The files of `tar`, each by the digest it is named by, which its bytes
/// hash to; or why it is not taken.
fn unpacked(tar: &[u8]) -> std::result::Result<Vec<(String, Vec<u8>)>, String> {
    let mut files = Vec::new();
    let read = archive::files(tar, true, |digest, bytes| {
        if files.len() == MOST {
            return Err(Unread(format!(
                "an archive holds at most {MOST} files: send fewer in each"
            )));
        }
        checked(digest, bytes).map_err(Unread)?;
        files.push((digest.to_owned(), bytes.to_vec()));
        Ok(())
    });
    match read {
        Ok(_) => Ok(files),
        Err(Unread(why)) => Err(why),
    }
}

/// Why an archive was not taken.
struct Unread(String);

impl From<std::io::Error> for Unread {
    fn from(error: std::io::Error) -> Self {
        Unread(format!("that is not a tar archive: {error}"))
    }
}

/// Whether `bytes` are what `digest` names, or why not.
fn checked(digest: &str, bytes: &[u8]) -> std::result::Result<(), String> {
    if !digest_ok(digest) {
        return Err("a blob is named by its SHA-256 digest, in lowercase hex".to_owned());
    }
    let hashed = historica::format::digest(bytes).to_string();
    if hashed != digest {
        return Err(format!("these bytes hash to {hashed}, not {digest}"));
    }
    Ok(())
}

/// `PUT …/site`: the site listing, naming only what the repository holds,
/// staged by its digest for the manifest to name.
async fn put_site(env: &Env, row: &Row, text: &str) -> Result<Response> {
    let listed = match site::listed(text) {
        Ok(listed) => listed,
        Err(why) => return Response::error(format!("{SITE}: {why}"), 400),
    };
    let digests: Vec<&str> = listed.values().map(String::as_str).collect();
    if let Some(refused) = unheld(env, row, &digests).await? {
        return Ok(refused);
    }
    let digest = historica::format::digest(text.as_bytes()).to_string();
    env.bucket(BUCKET)?
        .put(staged(&gate::prefix(row.id), &digest), text.to_owned())
        .execute()
        .await?;
    Response::empty().map(|response| response.with_status(204))
}

/// `PUT …/offer?site=<digest>`: the manifest, with the staged site listing
/// whose digest is `listed_as`, which moves the repository to what they
/// name, if it descends from what the repository has or `force` is given.
async fn put_offer(
    env: &Env,
    row: &Row,
    text: &str,
    listed_as: &str,
    force: bool,
) -> Result<Response> {
    let mut published = match Published::read(text) {
        Ok(published) => published,
        Err(failure) => return Response::error(format!("{MANIFEST}: {}", failure.0), 400),
    };
    let pages = published.pages();
    let digests: Vec<&str> = pages.iter().map(|(_, digest)| digest.as_str()).collect();
    if let Some(refused) = unheld(env, row, &digests).await? {
        return Ok(refused);
    }
    let bucket = env.bucket(BUCKET)?;
    for (path, digest) in &pages {
        let bytes = read(&bucket, &blob(digest)).await?;
        if let Err(failure) = published.page(path, &bytes) {
            return Response::error(failure.0, 400);
        }
    }
    let listing = match published.listing() {
        Ok(listing) => listing,
        Err(failure) => return Response::error(failure.0, 400),
    };
    let lineage = match published.lineage() {
        Ok(lineage) => lineage,
        Err(failure) => return Response::error(failure.0, 400),
    };
    let prefix = gate::prefix(row.id);
    let site_key = staged(&prefix, listed_as);
    // A 409, as for a file the hub lacks, so a client sends it again.
    let Some(listed) = bucket.get(&site_key).execute().await? else {
        return Response::error(
            format!(
                "no site listing {listed_as} has been pushed to {}: push it first",
                row.named.spelled()
            ),
            409,
        );
    };
    let listed = listed
        .body()
        .ok_or_else(|| worker::Error::RustError(format!("{SITE} has no body")))?
        .text()
        .await?;
    let site = match Site::new(&pages, &listing, &listed) {
        Ok(site) => site,
        Err(why) => return Response::error(why, 400),
    };
    let named: Vec<&str> = site.named().into_iter().collect();
    if let Some(refused) = unheld(env, row, &named).await? {
        return Ok(refused);
    }

    // What the repository has now, which this push must descend from.
    let manifest_key = format!("{prefix}{MANIFEST}");
    let current = bucket.get(&manifest_key).execute().await?;
    let only_if = match &current {
        Some(current) => Conditional {
            etag_matches: Some(current.etag()),
            ..Conditional::default()
        },
        None => Conditional {
            etag_does_not_match: Some("*".into()),
            ..Conditional::default()
        },
    };
    let previous_site = match &current {
        Some(current) => Some(site_of(&prefix, current)?),
        None => None,
    };
    if let Some(current) = current
        && !force
    {
        let spelled = row.named.spelled();
        let earlier = match lineage_of(&bucket, current).await {
            Ok(earlier) => earlier,
            Err(why) => {
                return Response::error(
                    format!(
                        "{spelled}'s copy on the hub cannot be read to compare with ({why}): \
                         push with --force to replace it"
                    ),
                    412,
                );
            }
        };
        let lacking = lineage.lacks(&earlier);
        if !lacking.is_empty() {
            let shown: Vec<&str> = lacking.iter().take(20).copied().collect();
            return Response::error(
                format!(
                    "{spelled} has history this push does not: {} {} not in it. \
                     Fetch its offer.txt into your store and push again, \
                     or push with --force to replace that history.\n{}",
                    lacking.len(),
                    if lacking.len() == 1 {
                        "head of the hub's copy is"
                    } else {
                        "heads of the hub's copy are"
                    },
                    shown.join("\n"),
                ),
                412,
            );
        }
    }

    let mut metadata = HashMap::new();
    metadata.insert(SITE_METADATA.to_owned(), listed_as.to_owned());
    let taken = bucket
        .put(&manifest_key, text.to_owned())
        .custom_metadata(metadata)
        .only_if(only_if)
        .execute()
        .await?;
    if taken.is_none() {
        return Response::error(
            format!(
                "{} was pushed to while this push was being made: push again",
                row.named.spelled()
            ),
            412,
        );
    }
    if let Some(previous) = previous_site
        && previous != site_key
    {
        bucket.delete(previous).await?;
    }
    answers::forget(&bucket, row.id).await?;
    let orphans = db::settle(env, row.id, &named).await?;
    for chunk in orphans.chunks(1000) {
        let keys: Vec<String> = chunk.iter().map(|digest| blob(digest)).collect();
        bucket.delete_multiple(keys).await?;
    }
    Response::empty().map(|response| response.with_status(204))
}

/// The lineage of the copy `manifest`, a repository's manifest object, lists.
async fn lineage_of(
    bucket: &worker::Bucket,
    manifest: worker::Object,
) -> std::result::Result<Lineage, String> {
    let body = manifest.body().ok_or("its manifest has no body")?;
    let text = body.text().await.map_err(|error| error.to_string())?;
    let mut published = Published::read(&text).map_err(|failure| failure.0)?;
    for (path, digest) in published.pages() {
        let bytes = read(bucket, &blob(&digest))
            .await
            .map_err(|error| error.to_string())?;
        published.page(&path, &bytes).map_err(|failure| failure.0)?;
    }
    published.lineage().map_err(|failure| failure.0)
}

/// The refusal for a listing that names digests the repository does not
/// hold, if it does.
async fn unheld(env: &Env, row: &Row, digests: &[&str]) -> Result<Option<Response>> {
    let missing = db::missing(env, row.id, digests).await?;
    if missing.is_empty() {
        return Ok(None);
    }
    let shown: Vec<&str> = missing.iter().take(20).map(String::as_str).collect();
    Response::error(
        format!(
            "{} named here {} not been pushed to {}: send {} bytes first\n{}",
            missing.len(),
            if missing.len() == 1 {
                "file has"
            } else {
                "files have"
            },
            row.named.spelled(),
            if missing.len() == 1 { "its" } else { "their" },
            shown.join("\n"),
        ),
        409,
    )
    .map(Some)
}

#[derive(Deserialize, Default)]
struct Fork {
    slug: Option<String>,
}

/// `POST …/fork`: a fork of `named` under the sender's handle, by the same
/// slug or the one asked for. It copies the manifest and the site listing,
/// and holds what they name; no file is copied, since every one is a blob
/// both repositories serve.
async fn fork(
    env: &Env,
    actor: &Account,
    handle: &str,
    named: &Named,
    body: &str,
) -> Result<Response> {
    let asked: Fork = if body.trim().is_empty() {
        Fork::default()
    } else {
        match serde_json::from_str(body) {
            Ok(asked) => asked,
            Err(error) => return Response::error(format!("not a fork: {error}"), 400),
        }
    };
    let reader = Reader::Account(actor.id.clone());
    let missing = || Response::error(format!("nothing is published as {}", named.spelled()), 404);
    let Some(parent) = db::repository(env, named).await? else {
        return missing();
    };
    let Some(parent) = gate::grant(env, parent, reader.clone()).await? else {
        return missing();
    };
    let slug = asked.slug.unwrap_or_else(|| named.slug.clone());
    if !slug_ok(&slug) {
        return Response::error(format!("{slug} is not a name a repository can have"), 400);
    }
    let into = Named {
        owner: handle.to_owned(),
        slug,
    };
    if db::repository(env, &into).await?.is_some() {
        return Response::error(format!("you have a {} already", into.spelled()), 409);
    }
    let bucket = env.bucket(BUCKET)?;
    let not_yet = || Response::error(format!("nothing is pushed to {} yet", named.spelled()), 409);
    let manifest_key = format!("{}{MANIFEST}", parent.prefix());
    let Some(manifest) = bucket.get(&manifest_key).execute().await? else {
        return not_yet();
    };
    let site_key = site_of(&parent.prefix(), &manifest)?;
    let manifest = manifest
        .body()
        .ok_or_else(|| worker::Error::RustError(format!("{manifest_key} has no body")))?
        .bytes()
        .await?;
    let Some(listed) = bucket.get(&site_key).execute().await? else {
        return not_yet();
    };
    let listed = listed
        .body()
        .ok_or_else(|| worker::Error::RustError(format!("{site_key} has no body")))?
        .bytes()
        .await?;
    let site = historica::format::digest(&listed).to_string();
    let chain = db::chain(env, parent.id(), &reader)
        .await?
        .ok_or_else(|| worker::Error::RustError("the repository is not there".into()))?;
    let fork = chain.fork(&actor.id);
    db::create(env, &actor.id, &into.slug, fork.private, Some(parent.id())).await?;
    let row = db::repository(env, &into)
        .await?
        .ok_or_else(|| worker::Error::RustError("the fork is not there".into()))?;
    db::inherit(env, parent.id(), row.id).await?;
    // The site listing staged and the manifest naming it, as a push writes
    // them.
    let prefix = gate::prefix(row.id);
    bucket.put(staged(&prefix, &site), listed).execute().await?;
    let mut metadata = HashMap::new();
    metadata.insert(SITE_METADATA.to_owned(), site);
    bucket
        .put(format!("{prefix}{MANIFEST}"), manifest)
        .custom_metadata(metadata)
        .execute()
        .await?;
    described(&row).map(|response| response.with_status(201))
}

/// `PUT` or `DELETE …/members/<handle>`.
async fn member_change(env: &Env, row: &Row, handle: &str, add: bool) -> Result<Response> {
    if !handle_ok(handle) {
        return Response::error(format!("{handle} is not a handle"), 400);
    }
    let Some(user) = db::account(env, handle).await? else {
        return Response::error(format!("no account is {handle}"), 404);
    };
    if user == row.owner {
        return if add {
            Response::empty().map(|response| response.with_status(204))
        } else {
            Response::error("the owner is always a member", 409)
        };
    }
    db::set_member(env, row.id, &user, add).await?;
    Response::empty().map(|response| response.with_status(204))
}

async fn read(bucket: &worker::Bucket, key: &str) -> Result<Vec<u8>> {
    let object = bucket.get(key).execute().await?;
    let Some(body) = object.as_ref().and_then(|object| object.body()) else {
        return Err(worker::Error::RustError(format!(
            "{key} is not in the bucket"
        )));
    };
    body.bytes().await
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tar(files: &[(&str, &[u8])]) -> Vec<u8> {
        let mut builder = tar::Builder::new(Vec::new());
        for (name, bytes) in files {
            let mut header = tar::Header::new_ustar();
            header.set_size(bytes.len() as u64);
            header.set_entry_type(tar::EntryType::Regular);
            builder.append_data(&mut header, name, *bytes).unwrap();
        }
        builder.into_inner().unwrap()
    }

    fn named(bytes: &[u8]) -> String {
        historica::format::digest(bytes).to_string()
    }

    #[test]
    fn an_archive_is_each_file_by_its_digest() {
        let (one, two) = (named(b"one"), named(b""));
        let files = unpacked(&tar(&[(&one, b"one"), (&two, b"")])).unwrap();
        assert_eq!(files, [(one, b"one".to_vec()), (two, Vec::new())]);
    }

    #[test]
    fn an_archive_with_one_wrong_file_is_refused_whole() {
        let one = named(b"one");
        let wrong = unpacked(&tar(&[(&one, b"one"), (&named(b"two"), b"three")]));
        assert!(wrong.unwrap_err().contains("hash to"));
        let unnamed = unpacked(&tar(&[(&one, b"one"), ("offer.txt", b"two")]));
        assert!(unnamed.unwrap_err().contains("named by"));
    }

    #[test]
    fn what_is_not_an_archive_or_is_cut_short_is_refused() {
        assert!(unpacked(&[7; 2000]).is_err());
        let bytes = vec![7; 2000];
        let whole = tar(&[(&named(&bytes), &bytes)]);
        assert!(unpacked(&whole[..1500]).is_err());
    }

    #[test]
    fn an_archive_of_too_many_files_is_refused() {
        let one = named(b"one");
        let most: Vec<(&str, &[u8])> = vec![(&one, b"one"); MOST];
        assert_eq!(unpacked(&tar(&most)).unwrap().len(), MOST);
        let over: Vec<(&str, &[u8])> = vec![(&one, b"one"); MOST + 1];
        assert!(unpacked(&tar(&over)).unwrap_err().contains("at most"));
    }
}
