//! The pages a repository has already answered.
//!
//! A repository's Durable Object works out one page at a time, so everyone
//! reading it waits on whatever the slowest page costs. But a page is
//! settled by what was pushed, its address and the code that draws it: until
//! one of those changes, working it out again gives the same [`Answer`]. So
//! each is kept in R2 the first time, and read from there after, without
//! asking the object.
//!
//! R2 and not Cloudflare's cache, for three reasons. The cache is promised
//! only at a custom domain; each of its places would work a page out for
//! itself; and nothing could empty it when a push takes history away, where
//! a `forget` at the origin is to destroy what the hub has too.
//!
//! What is kept says nothing of who may read it. Only [`Granted`] reaches it,
//! as only that reaches the object, so a private repository's pages are kept
//! as a public one's are and read only by those the gate lets through.
//!
//! An answer is under its repository's own prefix, [`kept`], and a push
//! empties that ([`forget`]). One worked out while a push was landing could
//! be written after, so [`keep`] looks again once it has written: either the
//! manifest had not moved, and the push's own emptying comes later and finds
//! it, or it had, and it is taken away here. What a deploy leaves behind, and
//! pages nobody returns to, go by the bucket's lifecycle rule on [`ANSWERS`].

use historica::format::digest;
use historica_hub_app::Answer;
use historica_hub_app::address::{Ask, encode};
use worker::{Bucket, Context, Env, Result, WorkerVersionMetadata, console_error};

use crate::BUCKET;
use crate::gate::{Granted, prefix};
use crate::repository::{PUSH, pushed};
use crate::site::MANIFEST;

/// Where answers are in the bucket. The lifecycle rule names this.
const ANSWERS: &str = "answers/";

/// The binding that says which deployed version of the worker this is.
const VERSION: &str = "VERSION";

/// Where repository `id`'s answers are.
fn kept(id: i64) -> String {
    format!("{ANSWERS}{id}/")
}

/// Where one answer is: by the worker that drew it, the push it was drawn
/// from, the address its links are under, and what was asked. Each is
/// written with its length, so no two lists of them run together the same.
fn key(id: i64, version: &str, push: &str, base: &str, ask: &str) -> String {
    let mut named = String::new();
    for part in [version, push, base, ask] {
        named.push_str(&format!("{} {part}\n", part.len()));
    }
    format!("{}{}", kept(id), digest(named.as_bytes()))
}

/// What `ask` shows of the repository `granted` opened: as it was answered
/// before, or from its Durable Object.
pub async fn answer(env: &Env, context: &Context, granted: &Granted, ask: &Ask) -> Result<Answer> {
    let base = format!("/{}", granted.row().named.spelled());
    let ask = serde_json::to_string(ask)?;
    let bucket = env.bucket(BUCKET)?;
    let version = env.get_binding::<WorkerVersionMetadata>(VERSION)?.id();

    let push = current(&bucket, granted.id()).await?;
    let key = push
        .as_deref()
        .map(|push| key(granted.id(), &version, push, &base, &ask));
    if let Some(key) = &key
        && let Some(object) = bucket.get(key).execute().await?
        && let Some(body) = object.body()
        && let Ok(answer) = serde_json::from_slice(&body.bytes().await?)
    {
        return Ok(answer);
    }

    let asked = format!(
        "https://repository/page?id={}&base={}&ask={}",
        granted.id(),
        encode(&base),
        encode(&ask),
    );
    let mut answered = granted.stub(env)?.fetch_with_str(&asked).await?;
    // The push the object drew it from, which may be later than the one
    // looked at above.
    let from = answered.headers().get(PUSH)?;
    let text = answered.text().await?;
    let answer: Answer = serde_json::from_str(&text)?;
    // Why a page is missing may be that something could not be read just
    // now, so only a page that is there is kept.
    if let (Some(key), Some(push), Answer::Shown(_)) = (key, push, &answer)
        && from.as_ref() == Some(&push)
    {
        let id = granted.id();
        context.wait_until(async move {
            if let Err(failure) = keep(&bucket, id, &key, &push, text).await {
                console_error!("an answer was not kept: {failure}");
            }
        });
    }
    Ok(answer)
}

/// Keep `text`, drawn from `push`, unless the repository has moved on.
async fn keep(bucket: &Bucket, id: i64, key: &str, push: &str, text: String) -> Result<()> {
    bucket.put(key, text).execute().await?;
    if current(bucket, id).await?.as_deref() != Some(push) {
        bucket.delete(key).await?;
    }
    Ok(())
}

/// Which push repository `id` is at, or `None` before its first.
async fn current(bucket: &Bucket, id: i64) -> Result<Option<String>> {
    let prefix = prefix(id);
    match bucket.head(format!("{prefix}{MANIFEST}")).await? {
        Some(manifest) => pushed(&prefix, &manifest).map(Some),
        None => Ok(None),
    }
}

/// Take away every answer kept for repository `id`, once its manifest has
/// moved.
pub async fn forget(bucket: &Bucket, id: i64) -> Result<()> {
    loop {
        let found = bucket.list().prefix(kept(id)).execute().await?;
        let keys: Vec<String> = found.objects().iter().map(worker::Object::key).collect();
        if !keys.is_empty() {
            bucket.delete_multiple(keys).await?;
        }
        if !found.truncated() {
            return Ok(());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_answer_is_kept_apart_by_everything_that_settles_it() {
        let one = key(7, "v1", "p1", "/ada/notes", "\"overview\"");
        assert!(one.starts_with("answers/7/"), "{one}");
        assert_eq!(one, key(7, "v1", "p1", "/ada/notes", "\"overview\""));
        for other in [
            key(8, "v1", "p1", "/ada/notes", "\"overview\""),
            key(7, "v2", "p1", "/ada/notes", "\"overview\""),
            key(7, "v1", "p2", "/ada/notes", "\"overview\""),
            key(7, "v1", "p1", "/bea/notes", "\"overview\""),
            key(7, "v1", "p1", "/ada/notes", "\"proposals\""),
        ] {
            assert_ne!(one, other);
        }
    }

    #[test]
    fn one_repository_s_answers_are_not_under_another_s() {
        assert!(!key(70, "v", "p", "/a/b", "x").starts_with(&kept(7)));
    }
}
