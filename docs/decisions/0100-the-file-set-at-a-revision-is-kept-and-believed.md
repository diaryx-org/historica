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
| `status`             | 127.5M | 65.4M         |
| `log`                | 71.2M  | 69.3M         |
| `diff`               | 109.7M | 58.2M         |
| `cat head README.md` | 82.0M  | 56.8M         |

A clean `status` made 516 opens before and makes 167 after.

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

- **With the one revision stating a file goes the line it states it with.**
  The digest its `text` or `edit` line names, and for an `edit` the result
  the document it names states
  ([0031](0031-a-document-states-its-result.md)). Both are facts about
  documents their digests name, so neither can go out of date. They are what
  `status` compares a folder against, file by file, and reading them from
  the documents was one document parsed and one opened for every file.

- **The library believes it.** Nothing states a digest for a file set, so
  there is nothing to hash one against, and checking it any other way is
  deriving it. A store that is given one uses it as the file set.

- **It is asked for by digest, so it cannot go stale.** A revision's digest
  covers its parents' digests, and so everything below it. A file set kept
  under a digest describes one history for as long as that digest means
  anything. No record of it is ever updated or invalidated: recording makes a
  new head, which has no kept file set until somebody asks for one.

- **A kept result answers only while its document stands.** What can change
  under a kept result is this copy: the document forgotten on another device
  and removed here by a sync. Reading the result from the document was what
  noticed. So before a kept result is used, the catalogue is asked where the
  document is and the filesystem whether a file is still there, one question
  of a directory where there was an open, a hash and a parse. Anything else
  is read as before. That the file there is still that document is what the
  catalogue already believes of every path it names
  ([0036](0036-where-a-digest-is.md)).

- **It holds no content.** Identifiers, paths, and digests the store's
  documents state. Every byte of every file read through it is still hashed
  against the result its own operation document states. Believing a wrong
  file set can name the wrong files or call a changed file unchanged; it
  cannot produce bytes no revision recorded.

- **It goes when the states go.** A result is the digest of a file's
  content, and the digest of content that was destroyed is something to
  test a guess against ([0014](0014-forgetting.md)). `Cache::forget_states`
  lets go of every file set with every state, a store that forgets anything
  is handed file sets with no results in them, and `stated_digest` still
  answers nothing in such a store.

- **That nothing is held elsewhere is kept with it.**
  [0089](0089-history-held-elsewhere.md) asks, before a folder is compared,
  whether the catalogue places everything every revision names. The answer
  is kept beside the file set as what the catalogue came to when it was
  yes: the first eight bytes of each digest it holds and a constant for
  each, added together. While the catalogue comes to the same number the
  answer is taken; when it does not, every document is asked again. A sum,
  so that the answer steps with the file set, below.

- **The set at a new revision is stepped from its parent's.** A revision
  with one parent sees everything its parent sees and its own document. So
  where the host kept the parent's set and the new document only adds text
  files and states content, the set at the new revision is the parent's and
  what that document adds, the revision stating a file is the new one where
  it states it and the parent's answer where it does not, and one document
  is read to say so. A move, a removal, a mode, bytes, a link, or a second
  file at one path is left to the rules that decide those, from every
  document, as before. That nothing is held elsewhere steps too: if the
  catalogue now comes to what it came to for the parent and the digests the
  new document names, it is that catalogue and those, and it places them.

- **A `record` leaves the set for the command after it.** The command line
  ends a `record`, `amend`, `abandon`, `squash` or `carry` by opening the
  store as the next command would and asking what `status` asks first, so
  the two files that command would have written
  ([0101](0101-a-store-opens-from-the-graph-its-host-kept.md) is the other)
  are written by the command that had just flushed a revision to disk.
  Each write is a rename and a flush, three to five milliseconds here, and
  on a `status` that is otherwise twelve they were most of it.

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
- `a_kept_result_answers_only_while_its_document_stands`.
- `that_nothing_is_held_elsewhere_is_kept_with_the_file_set`.
- `the_file_set_at_a_new_revision_is_stepped_from_its_parents`: the parent's
  document is not read, and the set handed over is the one a host that kept
  nothing is handed, statement for statement.
- `a_revision_that_removes_a_file_is_derived_and_not_stepped`.

`a_record_leaves_the_host_what_the_next_command_wants`, in the command
line's `tests/cache.rs`: the `status` after a `record` writes neither file.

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

**A cache now holds something forgetting has to reach.** The paths in a
file set are not it: forgetting leaves a revision's paths recorded
([0066](0066-forgetting-a-payload.md); a filename that is itself sensitive is
0014's deferred case, and is no more deferred for this). The results are,
and they go with the states, as above. Between another device forgetting
and this one noticing, a file set here still names the digest, exactly as a
kept state here still holds the text; the document's absence is what ends
both, and a kept result asks about that every time it is used.

## What this does not decide

**Whether a store opens without reading every revision.** That is
[0101](0101-a-store-opens-from-the-graph-its-host-kept.md).

**The catalogue itself**, which a `status` still reads whole to ask where
five hundred documents are, and which is now a seventh of one.

**Stepping past a revision that moves or removes a file**, which is still
derived from every revision by the command after it.

**A kept file set for several heads at once**, or for a contested one.
