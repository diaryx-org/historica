# 0101 — A store opens from the graph its host kept

[0058](0058-what-a-command-does-not-have-to-open.md) made opening a store one
read: the host keeps every revision document verbatim, and a copy is used
where the file it stands for still reports the stamp it was kept with and
the copy hashes to its digest. It said what that was not:

> **Not an index of the graph.** Nothing derived is written down. The
> parents, the heads, the ancestry and the supersession are computed from
> the documents on every command exactly as they were.

With [0100](0100-the-file-set-at-a-revision-is-kept-and-believed.md) keeping
the file set, a `status` no longer wants anything from most revision
documents but their place in the graph. It was still paying to have all of
them: on this repository's own history (675 revisions, 1.4 MB of documents)
opening was a third of the command. Hashing the copies was the largest part
of that, then reading the graph lines out of each, then listing
`revisions/`.

## The decision

- **A host may keep the graph.** `Cache::keep_graph` is handed what each
  revision document says of the graph (its digest, change, parents, what it
  supersedes, and its message, which is the `Revision` the store already
  holds for it) with the file the document is in and that file's stamp, and
  the stamp of every directory at or under `revisions/`. `Cache::graph`
  gives it back. Both default to keeping nothing.

- **It stands while the filesystem says nothing moved.** Every directory
  reports the stamp it was kept with, so nothing was added, removed or
  renamed, and the directory is not listed. Every document reports the
  stamp it was kept with, which is 0058's condition and is kept for 0058's
  reason: a document somebody edited by hand is read, not believed. Every
  stamp must be older than the graph, which is
  [0043](0043-what-a-command-does-not-have-to-read.md)'s racy rule. If any
  of that fails the store opens as it did before, and hands the host the
  graph it read.

- **A store that opens from it holds no document.** It holds each
  revision's place in the graph. The heads, the ancestry and the
  supersession are still derived on every command; what changed is that
  they are derived from what the host says the documents say.

- **A document is read when something asks what else it says.** The first
  eight asked for are read one file each. A command that asks for more is
  reading the history, and is given every document from the host's copies
  (0058), with no second question of the filesystem, since opening asked
  it. Either way the bytes are hashed to the digest the graph listed them
  under, and what they say of the graph is compared with what the graph
  said.

- **A graph a document contradicts is let go, and the command stops.** By
  then the command has derived heads from it and may have printed them.
  `StoreError::Moved` names the file and says to run the command again; the
  host has been told to keep no graph, so the next command reads the store.

- **Nothing is written on the word of it.** `Store::insert_at`, the one door
  a revision goes through, reads every document first.

- **`check` is handed none**, and `Store::reading_everything` reads
  `revisions/` again if the store it is given opened from a graph.

The file, for the command line's host, is `graph.txt`:

```text
historica-graph-1
directory <size> <modified> <path>
revision <digest> <change> <parents> <superseded> <message bytes> <size> <modified> <path>
parent <digest>
supersedes <digest>
<the message, that many bytes, and a newline>
end <how many revisions>
```

## What is believed

Two things, and 0058's section on bytes and facts is the argument against
both: *a cache of parsed facts would be a second grammar for the revision
document ... and it would have to be believed*.

**That an unchanged directory holds the files it held.** This is the
filesystem's own promise about a directory's modification time, and the
racy rule covers the tick in which it cannot be told.

**That the graph file says what the documents said.** Nothing hashes it. It
is written whole and counted, so a file cut short is not read; a file that
is well formed and false is believed by every command that asks only about
the graph (`names`, the first line of `status`, which revision `head` is)
and caught by the first that reads a document the falsehood is about.

What is not believed is unchanged from 0058: that a document on disk still
holds the bytes it held. Its stamp is asked for on every command.

## What it costs

Instructions executed, same history, caches warm, against the commands as
0100 left them:

| command              | before | graph kept |
|----------------------|--------|------------|
| `names`              | 25.1M  | 11.6M      |
| `log --limit 5`      | 32.8M  | 17.8M      |
| `status`             | 65.4M  | 40.5M      |
| `diff`               | 58.2M  | 41.0M      |
| `cat head README.md` | 56.8M  | 53.1M      |
| `log`                | 69.3M  | 65.5M      |

The `status` and `diff` figures include what else changed with this: the
heads are derived once for a command and by sorting, the line `status`
prints is abbreviated against the graph without a table of every revision,
a kept result asks the filesystem directly, and `status` does not return
its memory piece by piece before the process returns all of it.

In time, on one of this machine's efficiency cores, which is where a
command this short is run: a clean `status` was 33 ms at the start of the
day 0100 was written, and is 11 to 13.

**A command can now fail and ask to be run again.** Only where the graph
file is wrong, which no command writes; but it is a failure no earlier
design had.

**A second copy of every message.** `graph.txt` is 768 KB here beside a
1.7 MB `revisions.txt`. The message is in the graph because it is in
`Revision`, and a `Revision` without one would be a different type.

**A revision arriving costs a listing and a write.** A record adds a file
and the directory's stamp moves. The next opening lists the directory,
believes each document that still reports the stamp it was kept with, reads
and hashes each that does not (the one that arrived), drops what the
directory has lost, and hands the host the graph that makes: the kept graph
mended, where it used to be every document read again. A `record` does
that opening itself before it returns (0100), so the command after it finds
the graph standing. A document whose stamp moved in a directory whose stamp
did not is one somebody edited, and that is still left to the pass that
reads everything.

The first `status` after a `record`, same history: 40 ms before 0100, 55 ms
with the graph kept and nothing mended, and 15 ms now, which is what the
second one takes.

## What holds this to its word

In `tests/filesystem.rs`, on a filesystem that counts what is asked of it:

- `a_store_opens_from_the_graph_its_host_kept`: no listing, no read, until a
  document is asked for, and then one.
- `a_kept_graph_is_not_believed_past_a_revision_arriving`, or leaving.
- `a_kept_graph_is_mended_by_reading_what_arrived`: one document read, and
  the next opening lists nothing.
- `a_kept_graph_is_not_believed_past_a_document_edited_by_hand`.
- `a_kept_graph_no_older_than_what_it_names_is_not_believed`.
- `a_kept_graph_that_is_wrong_is_let_go_when_a_document_says_otherwise`:
  the cost above, as a test.

`a_document_edited_by_hand_is_read_rather_than_believed` in the command
line's `tests/cache.rs` is 0058's and passes unchanged. The file itself is
tested in `cache/directory.rs`: it comes back as itself whatever a message
holds, and is refused cut at any byte.

## What this does not decide

**Whether the documents' stamps need asking.** They are a `stat` for each
revision, 0.6 to 0.9 ms here, and the largest part of opening that is left.
Not asking is believing that nobody edits a revision document in place,
which 0058 declined to and this does too.

**Keeping the message out of the graph.**
