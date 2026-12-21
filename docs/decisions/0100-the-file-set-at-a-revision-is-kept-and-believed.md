# 0100 — The file set at a revision is kept, and believed

Every cache this project keeps is checked before anything is concluded from
it. A state is hashed against the result its document states
([0035](0035-the-cache-is-a-file-already-named.md)), a revision copy against the name it is filed
under ([0058](0058-what-a-command-does-not-have-to-open.md)), a catalogue
entry by reading what it points at. 0058 named the line and stayed behind it:

> A cache that answered "these are the heads" would be believed about
> structure rather than checked about content, which is the line this
> decision does not cross. If it is ever crossed, it is crossed for a command
> that can afford to be wrong and re-ask, and `check` will be the one that
> catches it.

This decision crosses it, for one record, and not the one 0058 expected.

## What a command was paying for

[0008](0008-tree.md) records the tree as changes, so the file set
at a revision is stated nowhere: it is every `add`, `move` and `remove` below
that revision, applied in order. [0081](0081-who-states-a-file.md) made which
revision states a file's content a second fact derived the same way. Both
need every revision document read whole, and after
[0098](0098-the-graph-is-read-from-the-lines-that-state-it.md) that reading
was the only whole reading a `status` did.

Measured with callgrind on a release build, on this repository's own history
imported from git (675 revisions, 650 files at the head), caches warm,
instructions executed:

| command              | before | file set kept |
|----------------------|--------|---------------|
| `status`             | 127.5M | 102.1M        |
| `log`                | 71.2M  | 69.3M         |
| `diff`               | 109.7M | 88.3M         |
| `cat head README.md` | 82.0M  | 63.8M         |

In time, the median of 41 runs: `status` 45 ms to 36, `diff` 39 to 33, `cat`
31 to 25, `log` unchanged.

**The heads were not the cost.** The record 0058 deferred was a heads file.
Deriving the heads was 1.5 ms of a command, and nearly all of that was
copying every revision into a `History` to ask. `Following::heads` now reads
the graph where the store holds it, and what is left is too small to keep a
file for. The heads are still derived on every command, from the documents,
and nothing here is believed about them.

## The decision

- **A host may keep the file set at a revision.** `Cache::keep_tree` is
  handed, under the revision's digest, every file that revision leaves: its
  identifier, path, kind, mode, the payload and size or the link target where
  it has one, and which revision states its content there (one, several, or
  none). `Cache::tree` gives it back. Both default to keeping nothing.

- **The library believes it.** Nothing states a digest for a file set, so
  there is nothing to hash one against, and checking it any other way is
  deriving it. A store that is given one uses it as the file set.

- **It is asked for by digest, so it cannot go stale.** A revision's digest
  covers its parents' digests, and so everything below it. A file set kept
  under a digest describes one history for as long as that digest means
  anything. No record of it is ever updated or invalidated: recording makes a
  new head, which has no kept file set until somebody asks for one.

- **It holds no content.** Only identifiers, paths and digests the revision
  documents already state in the clear. Every byte of every file read through
  it is still hashed against the result its own operation document states
  ([0031](0031-a-document-states-its-result.md)). Believing a
  wrong file set can name the wrong files; it cannot produce bytes no
  revision recorded.

- **`check` is handed none.** A store opened to read everything takes no
  kept file set and hands none over, as it takes no other cache.

- **Only what a store could have derived is taken.** The store must hold the
  revision and every revision below it, which is a walk of the graph and of
  no document. A file named twice, a path no revision could state, a kind
  without what the kind requires, a link to a file not in the set, a
  statement by a revision the store does not hold: any of these and the set
  is not one, the store derives, and the host is handed the answer in its
  place.

- **Only an uncontested set is kept.** Where concurrent revisions disagreed
  and a rule decided, a reader is told each time, and what was contested is
  not something a host is asked to carry. Such a revision is derived on
  every command, as before.

- **Few are kept.** The command line keeps four, as `trees/<digest>.txt`
  beside its other caches, and drops the oldest. A person stands on one head,
  or two while joining them, and compares against the one before.

The file, for the command line's host:

```text
historica-tree-1
<the revision>
file <file> <lines|bytes|link> <plain|executable> <stated> <path>
payload <digest> [<size>]
target <where a link points>
end <how many files>
```

`<stated>` is a revision's digest, `several` or `nothing`. The last line
counts the files, so that a file cut short is not read as a smaller folder.

## What else changed to make it worth having

A kept file set saves nothing while other questions still read every
document whole. Two did.

- **Which revisions state a file** is an index over every revision, built on
  any command that reads content. It needs each document's `edit` and `text`
  lines and its parents. `format::content_named` reads those lines alone:
  each is a key, a file and a digest of fixed lengths, ninety-four bytes with
  every field where it always is. A line of that key and any other shape
  sends the document to the whole reading, which accepts or refuses it in its
  own words, as 0098 arranged for the graph.

- **Whether text is held elsewhere** ([0089](0089-history-held-elsewhere.md))
  asks whether the catalogue places everything every document names. It asks
  through the same reading.

## Why this and not a statement in the format

The alternative considered at length was a `result` for the whole tree,
which 0031 deferred: a line in the revision document stating the digest of
the file set, or a revision that restates the set whole. Either makes the
record checkable, and either is a format change with a cost paid by every
store for ever: a second way to say what the changes already say, which a
writer can get wrong and a reader must then adjudicate
([0002](0002-revision-document.md) allows one byte sequence per
set of facts). A kept file set costs a store nothing. It is not in the
store, it is not synchronised, and a host that keeps none loses a few
milliseconds.

It remains open. If a statement of the tree is ever added, this record
becomes checkable against it and the belief ends there.

## What holds this to its word

In `tests/filesystem.rs`:

- `the_file_set_a_host_kept_is_the_one_the_store_derives`: the set handed
  over, and the set and content read back through it, against a store that
  keeps nothing.
- `a_kept_file_set_is_believed_and_check_is_handed_none`: the cost below,
  as a test.
- `a_kept_file_set_that_could_not_be_one_is_derived_again`.
- `a_kept_file_set_does_not_answer_for_a_store_missing_a_revision`.
- `a_new_revision_is_not_read_from_the_file_set_kept_for_its_parent`.

In the command line's `cache/directory.rs`, the file comes back as itself,
is refused cut at any byte or missing any line that must be there, and four
are kept. In `tests/corpus.rs`,
`reading_the_content_a_document_names_agrees_with_reading_the_document` holds
the new reading to the whole one over every revision document in the corpus.

## What it costs

**A cache can now make a command wrong.** Before this, deleting, truncating
or rewriting anything under the cache directory changed how long a command
took and nothing else. Now a file in `trees/` that is well formed and says
something false is what `status`, `files` and `diff` report, until `check`
is run or the file is removed. Nothing writes such a file by accident: it is
written whole, counted, and named for a digest. Someone who can write to the
cache directory can already replace the program.

**`check` does not look at it.** `check` examines the store, and the cache is
not in the store. A wrong file set is not found by `check`; it is made
irrelevant by it, since `check` derives. `--no-cache` runs any command
without it, and deleting the file is always safe.

**Forgetting is not affected.** A file set holds no content and no digest
that the revision documents do not publish. What it does hold is paths, and
forgetting leaves a revision's paths recorded
([0066](0066-forgetting-a-payload.md); a filename that is itself sensitive is
0014's deferred case, and is no more deferred for this). Content read through
a kept set goes through the same forgetting checks as content read any other
way.

## What this does not decide

**Whether a store opens without reading every revision.** It still reads
them, from the host's copy, after asking the filesystem for the stamp of
each: 675 calls on this history, about 2 ms. Not asking is a second thing to
believe, that a directory nobody was seen changing has not changed, and it
is left for a decision of its own.

**The catalogue's walk of `operations/`**, which is now a comparable share
of a `status` and is 0079's subject.

**A kept file set for several heads at once**, or for a contested one.
