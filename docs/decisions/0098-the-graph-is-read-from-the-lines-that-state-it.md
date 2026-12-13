# 0098 — The graph is read from the lines that state it

[0061](0061-what-a-command-does-not-have-to-parse.md) gave opening a store a
reading of its own, `format::revision`, which takes `change`, `parent` and
`supersedes` out of a revision document and interprets nothing else. It kept
one thing the whole parse did: the reading still walks every header line and
holds each to every rule that compares a key or a raw value. 0061 said why,
and gave the measurement behind it:

> walking the whole block to make them costs nothing measurable over stopping
> at `author`: the expense in the parser is parsing values and allocating for
> them, not reaching the lines.

That was measured on documents of 282 and 2,096 bytes written by `record`. It
does not hold on a store imported from git. This repository's own history is
585 revisions holding 1.41 MB of documents in 17,919 lines, because a commit
that touched thirty files is a document of sixty tree facts. Walking those
lines is four passes over every byte (the carriage return, the UTF-8, the
line end, the control character) and a key looked up and compared for each
line. Measured with callgrind on a release build, with the host's copies of
the documents warm:

| command          | before  | reading the graph lines only |
|------------------|---------|------------------------------|
| `names`          | 57.8M   | 39.4M                        |
| `log --limit 10` | 67.2M   | 48.8M                        |
| `status`         | 231.9M  | 213.6M                       |

Instructions executed. The difference is the same 18.4M for every command,
31 thousand for each revision in the store, and it is a third of what `names`
does.

Making the walk cheaper was tried first, since it changes no contract: the
line end and the separator found by a byte loop in place of `str::find`, and
the control character asked of bytes where a value is ASCII. `names` went
from 57.8M to 56.6M. The cost is reaching and checking every byte, and the
only way not to pay it is not to reach them.

## The decision

- **`format::revision_graph` reads the lines that state the graph, and
  `Store::open` calls that.** After the preamble it reads `change`, `parent`
  and `supersedes` for as long as a line is one of them, which the fixed
  order makes the top of the block. It then steps to the first empty line,
  which is the separator because no header line is empty, and takes the
  message verbatim. No line between is looked at.

- **What it refuses, it refuses in `revision_named`'s words.** A preamble
  that is not this format's, a `change` that is absent, repeated, or below a
  `parent`, a `parent` below a `supersedes`, a digest stated twice or
  malformed, a block that ends before any other header, an empty message
  after a separator: each sends the document to `format::revision_named`,
  and the error is the one that function gives. The cheap reading has no
  wording of its own.

- **What it no longer refuses is everything from the first other header to
  the separator.** A key no `rank` knows, a key out of order or repeated, a
  missing `author` or `when`, a padded value, a control character, a
  carriage return or bytes that are not UTF-8 in those lines, a last line
  with no newline. This is the part of 0061 that is overturned: "everything
  structural above is still refused at open" is now true of the graph's own
  lines and of nothing below them.

- **Each of those is refused when the revision is read whole.**
  `RevisionDocument::parse` is unchanged and holds every rule, and a store
  parses a document whole the first time anything asks for its author, its
  moment or a tree fact. That is where 0061 already put what a value means,
  and the error names the same file. A command that never asks what a faulty
  revision did never says so.

- **`check` is unchanged**, and is where a store learns of a fault nothing
  has asked about. It reads every document whole and takes no cache.

- **`format::revision` and `format::revision_named` are unchanged.** They are
  public, they are 0061's reading with 0061's promise, and a caller holding a
  document and no store may want exactly that. The store stops calling them.

## What holds this to its word

`the_graph_reading_defers_only_what_the_whole_reading_refuses` in
`tests/strict.rs` runs the three readings over the corpus mutated a byte, a
line and a token at a time. The graph reading accepts whatever the whole
reading accepts and agrees with it about every field of the revision. It
never refuses what `revision_named` accepts. Whatever it lets past that
`revision_named` refuses, the whole reading refuses.

`a_fault_past_the_graph_is_found_when_the_revision_is_read_whole` in
`tests/store.rs` is the consequence, on a store: a document with a line no
reader knows is part of the graph, its tree is an error naming the file, and
`check` reports it.

## What it costs

**A store with a faulty revision opens.** Before this, one document with
`nonsense` below its `author` line stopped every command. Now `names` and
`log` answer, and say nothing about it. The store is no more wrong than it
was, since the digest covers the bytes and the graph's facts are read under
the same rules as ever, but the fault is reported by fewer commands. A
person who suspects a store runs `check`, which is what `check` is for.

**The message of such a revision is shown.** `log` prints a message it took
from a document whose block it did not read. The separator is found the same
way by every reading, so the message is the one the whole reading would
take, if the whole reading took the document at all.

## What this does not decide

**Whether opening should read every revision at all.** It still does: the
heads, the current revision of a change and the shortest unique spelling of
a digest are facts about the whole set. This makes each document cheaper to
read and leaves the count where it was.
