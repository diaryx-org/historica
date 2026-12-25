# 0109 — A store is migrated one form at a time

[0108](0108-a-store-written-before-1-0-is-migrated.md) made
`historica-migrate` the only code that knows an old form existed, and then
said two things about it that this overturns:

> **It restates one thing today.** A `bytes` line without a size is given
> the size of the payload the store holds …
>
> **It is not released.** `publish = false`. It is run from this repository
> against the stores that exist, and deleted when none are left to bring
> forward.

The first was true and was written as a function, `restate`, with every old
form in one `match`. The second assumed that 1.0 was the last time the stored
form would change. It is the first time anything outside this repository
could hold a store, so it is the first form somebody may need to come back
from, not the last. Diaryx keeps a library on a phone; when the form moves
again that library is upgraded by an app, from whatever form it was last
written in, without a person running a command from this checkout.

What that wants is what a database has: an ordered series of migrations, each
taking the schema from one version to the next, and an upgrade that runs
every one between where the data is and where it is going.

## The decision

- **`historica-migrate` is a library of steps.** One step for each boundary
  at which the stored form changed, oldest first, in `migrate/src/steps/`: a
  module per step and one list, `STEPS`, naming them in order. A step reads
  one form and writes the next. A migration runs every step from the form the
  store is in to the form asked for. The next form is one more module and one
  more entry, and no listed step is edited, because a store migrated last
  year and one migrated today must come out the same.

- **A store's form is read from what it holds.** v0.2.0 recorded its form:
  `historica.txt` began with the highest numbered preamble the store held.
  Since rc.1 nothing does. [0047](0047-one-spelling-for-the-format.md) made
  the preamble one word, and the header block
  [0069](0069-a-place-to-say-a-store-is-newer.md) reserved in `historica.txt`
  is empty in every store a release wrote. So each form no step reads, and
  then each step, oldest first, is asked for a file below the store that is in
  its form, and the first to name one is the store's form; a store none names
  is in the form the library reads. This is a statement about what a store
  holds, not about which release wrote it. An rc.1 store with no file of bytes
  in it is already in the 1.0 form; an rc.8 store can be in rc.1's, because
  rc.8's carry and squash restated a `bytes` line without a size as they
  found it.

  It works because every change to the form so far is visible in the
  documents, and 0047 promises the next break is too: an incompatible format
  takes a new preamble. A marker in `historica.txt` naming the form would be a
  change to the library's stored form, and is not made here. It is listed
  below as a question.

- **The forms are these.** The crate's documentation carries the same table.

  | Form | Written by | What marks it | Migrated |
  |------|-----------|---------------|----------|
  | `V0_2` | v0.2.0, and development builds before rc.1 | `historica-v0` … `historica-v5` in `historica.txt` and every document; rules in `skipped.txt` | no |
  | `Rc1` | v1.0.0-rc.1 to rc.7 (no rc.3 was tagged) | a `bytes` line with no size; rc.1 to rc.4 also a `cache/` inside the store | to `V1` |
  | `V1` | v1.0.0-rc.8 and later | every `bytes` line states its size | the form 1.0 reads |

  Releases that changed something without making a form: rc.5 keeps its
  caches outside the store ([0078](0078-where-a-cache-is-kept.md)); rc.6 lets
  a copy go without a payload's bytes
  ([proposal](../proposals/bytes-held-elsewhere.md)), which spells nothing
  differently; after rc.8, a resolution that empties its file
  says `nothing`, and `names/change-sets/` holds change sets
  ([0091](0091-a-change-set.md)). Those are new spellings, so no older store
  holds one and no step is owed. Before v0.2.0 the store had other markers
  and suffixes ([0020](0020-a-document-says-it-is-text.md),
  [0021](0021-the-store-explains-itself.md)); no tag wrote them, and such a
  folder is not a store to this crate.

- **A step owns everything that describes its forms.** The crate used the
  library's `digest`, `FORMAT_NOTE` and `check`, and the first two describe
  whatever form the library reads. A step that called them would write
  something different the day the library moved on. So:

  - the digest is the crate's own, SHA-256 in lowercase hex, tested against
    the library's while the two agree;
  - the grammar a step reads and writes is in the crate. `steps/revision.rs`
    is the revision document and the bookmark as rc.1 to 1.0 spell them, and
    once a step uses it it does not change; a form that spells them otherwise
    brings a module of its own;
  - the note a step writes into `format.txt` is a copy kept beside the step
    (`steps/rc1/format.txt`). A test holds it equal to the library's while
    the step writes the form the library reads. When the library's note
    changes, that test fails: if the form changed, the change is a new form
    and a new step, and the copy stays; if only the words did, they are
    copied;
  - what is still taken from the library is the `Filesystem` a host hands
    over, which is I/O and not a form, and `check`, which judges only a store
    brought to the library's own form, where it is the right judge by
    definition. A store brought to an older form is not checked, and
    `Outcome::checked` says so.

- **Several steps give one mapping, and the guarantees 0108 gave.** The store
  passes from step to step in memory: every path the new store will hold,
  each still the old store's file or bytes a step wrote. A payload nothing
  restates is not read until it is copied. Each step's renames are composed
  into one map from the digest a revision had in the store read to the digest
  it has in the store written; what a revision was called between two steps
  was never on disk and appears nowhere. Each step repoints the bookmarks
  pinning what it renamed. Once every step has run, a file under `claims/`
  naming a revision the store read and the store written do not share is
  left out and listed, and the new store is written, file by file, with
  nothing replaced. The store read is never written; a destination that
  exists is refused before any step runs; the same store in gives
  the same store out.

- **A form no step reads is refused by name, before anything is written.**
  `Error::Unsupported` names the form and a file in it. `V0_2` is the one
  such form. A step from it would re-preamble every document, which renames
  every operation document as well as every revision and carries through each
  `edit`, `keep` and `forgets` line; would move `skipped.txt`'s rules into
  `skipped/` ([0045](0045-one-rule-to-a-file.md)); and would have to restate
  `historica-v0`'s `add` with `edit` as a payload
  ([0017](0017-content-that-arrives-whole.md)). That is not small, and there
  is one store to test it on.

- **An app can call it.** `survey_on` reports a store's form without writing
  anything; `migrate_on` takes the host's `Filesystem`, the two folders and
  the form to reach. Nothing in the library prints or exits, and every
  refusal is a variant of a `#[non_exhaustive]` `Error`. `survey` and
  `migrate` are the same on disk. The binary is a wrapper over those two:
  `historica-migrate <store>` says what form a store is in,
  `historica-migrate <store> <new store>` migrates it.

- **It is kept.** The crate is the record of every form a release wrote and
  the way out of each, so it is not deleted when the last store this
  repository knows of has been brought forward. It stays `publish = false`:
  whether it is published is a separate call.

## What this costs

A copy of `format.txt` per form the steps write, and a test that fails
whenever the library's copy changes, until someone says whether the form did.

A step is never edited, so a mistake in one is corrected by the next step
rather than in place. A store already migrated by the faulty step then holds
the mistake, and the correcting step must recognise it.

Asking each step for its evidence reads the store's documents once more
before the run, which is the price of not having a marker to read instead.

## What holds this to its word

`migrate/tests/stores/rc.7/` is a store v1.0.0-rc.7 wrote with its own
command: three files, a cropped photograph, an amendment, a pinned bookmark
and a followed one, and a forgotten payload. Its migration renames all four
revisions to digests pinned in the test, gives the forgotten payload its
stand-in's `length`, and passes `check`; twice gives the same store.
`migrate/tests/stores/v0.2.0/` is one v0.2.0 wrote, and is refused as
`V0_2` with nothing written; so is an rc.7 store holding one of its documents.
The corpus test from 0108 stands: `before-sizes/` must come out as the
library's `whole` corpus, byte for byte. In the crate, two steps run in
sequence (an invented one, then the real one) give one mapping with nothing
in between, a target short of the latest runs only the steps before it and is
not checked, and a store already in the latest form is copied as it is.

## What this does not decide

- **Whether the library should write a form marker.** A line in the header
  block of `historica.txt`, written by `init`, would let a store say what it
  is without being read through. It is a change to the library's stored form
  and to 0069's reading of that block, so it is not made here.
- **Whether `cache/` should leave the library.** The library still deletes a
  `cache/` an rc.1 to rc.4 store holds, which is knowledge of an old form
  outside this crate; the step from `Rc1` already leaves one out.
- **Whether a step from `V0_2` is worth writing.** It would need stores v0.2.0
  wrote with forgotten lines, resolutions and skip rules to test against.
- **Whether a migration to a form older than the latest belongs in the
  public API.** It is what lets the tests run a series one step at a time, and
  an app has no use for it yet.
- **Publishing the crate.**
