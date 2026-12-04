# 0096 — The library keeps nothing

[0078](0078-where-a-cache-is-kept.md) took caches out of the store and gave
the host the choice of where they go. It left the library deciding everything
else: five file formats with their own headers (`historica-revisions-1`,
`historica-catalogue-2`, `historica-working-1`, `historica-fetched-2`, and
states named by digest), the rules for reading each back, and when each is
written. A host could say *where*, or *nowhere*, and nothing more.

That made the cached path the one the library was built for. A caller that
opened a store once (a sync service, an editor plugin, a script) got the
uncached path as a degraded mode, and nothing in the library measured it.
[What a cold command reads](../proposals/what-a-cold-command-reads.md)
measured it, and found costs that only existed for a cache that was not
there: a `stat` per revision to check a stamp nothing would compare, and a
`log --limit 1` that parsed the whole history.

## The decision

- **The library keeps nothing between commands.** A store opened without a
  cache reads what each question needs, every time. That is the speed the
  library is built and measured for.

- **A host keeps what it wants through `historica::cache::Cache`.** The trait
  speaks in library types: [`RevisionCopy`], [`Filing`], [`FolderEntry`],
  [`FetchMemory`], and states as bytes. Every method has a default that keeps
  nothing, so a host implements only what it wants to keep. File names,
  headers, line formats and what to do when keeping fails are the host's.

- **What makes a cache unable to lie stays in the library.** Bytes are hashed
  before they are believed. Stamps are compared with what the filesystem
  reports now, and an entry is believed only if its time is strictly older
  than the [`Kept::written`] time the host reports, which is 0043's
  racy-mtime rule. A fetch's memory is believed only while the store holds
  the heads it names. The library also decides what is worth handing over
  and when: a state only where a walk paid for it (0035), a catalogue only
  where it changed (0036, 0077).

- **The host owes four things**, stated in the trait's documentation: one
  cache per store; nothing inside the store or the folder (0078); honouring
  `forget_states`, which is 0014's promise that destroyed bytes are gone; and
  reporting `written` by the clock of the store's filesystem.

- **`Store` takes the cache as a type parameter**, `Store<F = Disk, C =
  NoCache>`, as it takes the filesystem (0025). A boxed trait object would
  have made every `Store` lose `Send`, which Diaryx relies on, or made every
  host's cache prove it. `Store::open_caching_on(files, root, cache)` takes an
  `Option<C>`, so a host that decides at run time has one type for both and
  does no work for a cache it does not have.

- **`Working` does not hold one.** A host passes its cache to
  `Working::read_caching_on` and to `Working::remember`. A survey that
  `record` and `status` run remembers into the store's cache, which is where
  the folder's catalogue belongs when there is one.

- **The command line's cache is `cli/src/cli/cache/directory.rs`**, a
  `Directory<F: Filesystem>` that writes the same five formats to the same
  directory 0078 chose, so caches already on disk are still read. It is
  generic over the filesystem so that another host can lift it. The
  library's own tests include that file by path to exercise the cached path;
  nothing in the library depends on it.

## What this changes for a caller

- `Store::open_caching_on(files, root, path)` becomes
  `Store::open_caching_on(files, root, Some(cache))`, and the store's type
  names the cache. `Store::cache_directory` is gone; `Store::cache` returns
  the host's cache.
- `Working::read_caching_on` takes `&C`, and `Working::remember` takes the
  cache to keep into.
- Functions over a store gain a parameter: `fn f<F: Filesystem, C:
  Cache>(store: &Store<F, C>)`. A caller that lets types be inferred changes
  nothing.
- `historica-minisign fetch` no longer shares `historica fetch`'s memory of
  which manifest pages it applied, because that memory is the command line's
  now. It reads every page, and gets the same answers.

## What it costs

**A trait to keep stable.** The five kinds of record are public types, and
1.0 freezes them. Adding a sixth kind of cache is an added method with a
default, which is not a break. Changing what a `Filing` holds is.

**Laziness on the cached path.** The library used to binary-search the
catalogue's text and parse only the line a lookup wanted. It now receives
every filing at once. Measured on 3,500 revisions, the cached path makes the
same reads and the same system calls as before; a host with a catalogue
large enough for the parse to matter can keep it however it likes.

**Each host writes its own.** Diaryx opened stores with `open_caching_on`
and a directory. It now needs a `Cache`, and the command line's
`Directory` is the one to start from.

[`RevisionCopy`]: ../../src/cache.rs
[`Filing`]: ../../src/cache.rs
[`FolderEntry`]: ../../src/cache.rs
[`FetchMemory`]: ../../src/cache.rs
[`Kept::written`]: ../../src/cache.rs
