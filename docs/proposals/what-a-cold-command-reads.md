---
title: What a cold command reads
part_of: '[Proposals](/docs/proposals/proposals.md)'
status: implemented
created: 2026-12-03
updated: 2026-12-14
description: 'With caching left to the host, the speed that counts is the library opened with nothing kept. A cold command reads every revision and, for any content question, every operations document, so that it can find one by digest. A document can be looked for where its writer filed it and believed by its hash, and `log` can parse what it prints. A graph index is the wrong answer to this.'
---

# What a cold command reads

## Status

Implemented 2026-12-03, unreleased, except for change 1, which is deferred.
Argued the same day. Adam settled the open questions:

1. **The cache code leaves the library.** Decision
   [0096](/docs/decisions/0096-the-library-keeps-nothing.md) is the
   authority: a `Cache` trait in library types, and the command line's
   `Directory` as the example implementation.
2. **`log` refuses at the first broken document it reaches**, still before
   printing anything. `check` reads every document.

What was built, against the body below:

- **Change 1 is deferred.** Building it showed the proposal missed decision
  0014. Every content read asks which documents forget the digest it holds,
  and `status`'s digest comparison refuses wherever the store holds any
  forgetting document. Both are claims about every document in
  `operations/`, and a hinted lookup cannot answer them. Cold, those
  questions still read the whole directory, so a hint would save nothing
  without weakening 0014's guarantee. It would work only if forgetting
  documents had one known place in the format.
- **Change 1 is built for payloads**, 2026-12-14, which is open question 3.
  The objection above is about documents. A payload forgets nothing and is
  never parsed, so with nothing kept the pass reads every document as
  before and places each payload at the path its revision filed it under,
  `operations/<month>/<stem>/<path>`, without reading it. A reader hashes
  what it finds there, and other bytes at that path cost the search a
  misplaced digest always cost. Only a payload stated by the revision that
  adds its file has such a path; one restated later, renamed, or parted
  from a colliding name is hashed as before. `check` reads every payload,
  and so does a store with a cache, since a kept catalogue is believed by
  the next pass. `status` compares digests on a placement nothing hashed,
  as it already did on a kept catalogue's. On 1,000 files of 400 lines and
  20 edits, with no cache, `cat` went from 5.2 ms to 2.6 and `status` from
  10.4 to 7.6.
- **Change 2 is built as proposed**: opening takes no stamps without a
  cache. 7,007 `statx` calls fell to 3,505 at 3,500 revisions.
- **Change 3 is built**, and found a larger cost behind it:
  `History::divergent_changes` was quadratic, about 80 ms of `log`'s 90 at
  3,500 revisions. With both fixed, `log --limit 1` went from 106 ms to
  about 37.

## The premise

Caching belongs to the application, not the library. The library already
does half of this: `Store::open` keeps nothing, and the host names a
directory if it wants caches ([0078](/docs/decisions/0078-where-a-cache-is-kept.md)).
The other half is a change in what counts as fast. If a cache is something
a host may or may not supply, the library's speed is the speed it has with
none, and every caller that opens a store once (a sync service, an editor
plugin, a script, a phone) gets exactly that.

So this measures the library cold: no cache directory at all, not an
emptied one being refilled.

## What it measured

A store built by `record`, release build, aarch64 Linux on btrfs: 20 files
of 200 lines, then 3,485 revisions each editing one line of one file, named
on the command line. 7,026 files in `history/`. Fastest of five, with the
machine under other load, so the absolute numbers are high and the
proportions are what to read.

| command | cold | cached |
|---|---|---|
| `names` | 31 ms | 32 ms |
| `log --limit 1` | 106 ms | 107 ms |
| `log` | 115 ms | 117 ms |
| `files <head>` | 44 ms | 33 ms |
| `cat <head> f1.txt` | 77 ms | 56 ms |
| `status` | 230 ms | 240 ms |
| `check` | 261 ms | 211 ms |

The cache is worth little on this shape. The cost is in what each command
opens, counted with `strace`:

| command | revision documents opened | operations documents opened | `statx` |
|---|---|---|---|
| `names` | 3,502 | 0 | 7,007 |
| `files <head>` | 3,502 | 0 | 7,007 |
| `cat <head> f1.txt` | 3,502 | 3,522 | 10,510 |
| `status` | 3,502 | 3,522 | 10,557 |

`cat f1.txt` needs the 175 documents of f1's history. `status` needs the
20 documents the head's files were last edited by, since
[0081](/docs/decisions/0081-who-states-a-file.md) compares the digests they
state. Both open all 3,522.

## Where the time goes

**Finding a document by digest means hashing every document.**
[0019](/docs/decisions/0019-the-name-a-store-is-written-with.md) gave files
readable names instead of digests, and
[0036](/docs/decisions/0036-where-a-digest-is.md) answered the question it
raised, *which file holds this digest*, with a catalogue: walk
`operations/` and hash what is there. Cached, the catalogue is read from
the host's directory. Cold, it is built from scratch on every command, by
reading the whole of `operations/`. This is the largest cold cost, and it
grows with the history whatever the command asks.

**Opening reads every revision.** One open, one read, one hash and the
revision-only parse of [0061](/docs/decisions/0061-what-a-command-does-not-have-to-parse.md)
per document: about 27 ms here, around 8 µs each. Every command needs the
graph to find heads and ancestry, so most of this is owed. The two `statx`
per revision are not: they are 0058's stamps, taken to check a cached copy
against, and they are taken when there is no cache to check.

**`log` parses everything it covers before printing.** `cli/src/cli/mod.rs`
holds every document in the range to the parser before the first line, so
that a history is never shown with a revision quietly missing. With no
range that is every revision. `--limit 1` pays the same 75 ms as `log`.

## Why not a graph index

An index of parents, generation numbers, heads and 0081's statements, kept
beside the store and believed on a size-and-time key, would make the cached
column fast. It does nothing for the cold column, which under this premise
is the one that counts. If an application wants one, nothing stops it
keeping one: the library's graph is public, and a host can serialise
`Store::history` however it likes.

There is also the old objection, which still stands. 0061 refused a cache
of parsed facts because nothing can check one for less than the parse it
saves. Moving caches out of the store (0078) changed who can corrupt one,
not whether it has to be believed.

## The proposal

### 1. A document is looked for where its writer filed it

0016 and 0041 already say where a revision's operations live: in
`operations/<month>/<the revision's stem>/<the file's path>.ops.txt`, beside
the revision's own `revisions/<month>/<stem>.rev.txt`. A reader holding the
revision has its stem, and has the file's path at that revision, so it
knows where the writer put the document.

- **A reader opens that path first.** It hashes what it reads, and believes
  it only where the hash is the digest the revision states. This is 0049's
  rule, and the reason a lookup needs no catalogue to be safe: *a hit never
  needed the walk*. A file that is not there, or holds the wrong bytes, is a
  miss.
- **A miss falls back to the walk, unchanged.** A store someone rearranged,
  or one written by another tool, costs what it costs today and gets the
  same answers.
- **An absence still walks.** "This store holds no such document" is a claim
  about every file, and a guessed path cannot settle it. That is the case
  0049 kept the walk for, and it stays.

Cold, `cat f1.txt` would open 175 operations documents, not 3,522, and
`status` 20. No format change, and nothing new is written.

`check` keeps reading everything, on 0035's grounds: it wants the work,
not the answer.

### 2. Opening takes no stamps it cannot use

`revisions::load` takes each file's size and time to check 0058's cached
copy against. With no cache, nothing uses them. That is 7,000 `statx` calls
at 3,500 revisions, gone with a branch. It is small, and it is the kind of
cost this premise should keep out of the cold path everywhere: work done
for a cache when there is no cache.

### 3. `log` parses what it prints, and `check` parses everything

`log`'s order does not need the parse. `presentation` is a topological sort
that reads a revision's time only when the revision becomes ready, so it
can be produced lazily. A filter (`--author`, `--grep`, `--since`) needs the
fields of each candidate it tests. `--limit` stops after enough survive.

What changes is the promise in `log`'s comment. Today `log` refuses to
print anything if any document in its range fails to parse. Under this
change, `log` refuses at the first document it reaches that fails, which
may be after lines are already printed. A document that will not parse is
still never skipped and never shown wrong; `check` still finds it from any
range. The question is whether `log --limit 1` should be allowed not to
notice a broken document it was never going to print.

At 3,500 revisions, `log --limit 1` would cost about what `names` costs.

## What this does not do

- **Opening still reads every revision.** That is linear, about 8 µs a
  revision on this machine, so 0.8 s at 100,000. Reading less would mean
  finding a revision by digest without hashing them all, which means either
  a digest in the filename (a change to 0019's names, and to `arrange`), or
  a heads file someone has to believe. Neither is argued here. At the sizes
  measured, it is the smallest of the costs above.
- **The tree is still replayed from the root.** `files <head>` costs 13 ms
  over `names` here. A revision stating its tree by digest, the shape
  [the state at a revision without the walk](/docs/tasks/closed/the-state-at-a-revision-without-the-walk.md)
  recorded and set aside, would make that constant. It is a change to the
  grammar, so if it is ever wanted, the time to decide is before 1.0 fixes
  the headers. Nothing measured here asks for it yet.

## Open questions

1. **Does the cache code leave the library?** The premise says caching
   belongs to the application. Today the library holds where caches go
   (0078) and also what they are (0035's checkpoints, 0036's catalogue,
   0043's folder catalogue, 0058's revision copy, 0094's in-memory states),
   with their headers and their rules for being believed. Moving those
   behind a trait the CLI implements would make the library's cold path the
   only one it has. Is that the intent, or is "optional" enough?
2. **`log`'s promise,** as in 3: refuse before printing anything, or refuse
   at the first broken document reached?
3. **Whether 1 should also look for payloads** where the writer filed them.
   They are named by the same layout, and `cat` of a binary file walks for
   them the same way.
