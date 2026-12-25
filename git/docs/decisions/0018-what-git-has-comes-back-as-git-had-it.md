# 0018 — What git has comes back as git had it

0004 makes a commit a function of its revision, so that a repository converted
and written back is the repository it was. Thirty-seven repositories were
converted to find out, and three things in them were not carried.

- **A message with a carriage return.** Git keeps a message as bytes. Historica
  refuses a carriage return, and filed one anyway, so `import` succeeded and
  the store could not be read: `write`, `log` and `check` all failed. Two
  repositories had 61 such commits between them.
- **A commit that changed nothing.** It was folded into its parent, which
  changed the object ID of every commit after it.
- **An annotated tag.** 0006 left it behind. Eighteen of the repositories have
  them, since it is what a release is, and a mirror written from a store had
  no releases.

## The decision

- **A message historica cannot hold is recorded readable and carried exact.**
  The revision's message has each CRLF as LF, any other carriage return as a
  line break, and bytes that are not UTF-8 replaced. The bytes git has go in a
  `git.message` header, in the spelling 0005 gave a signature. The header is
  written only where the two differ. A write uses it only while it still reads
  as the revision's message does: an amendment that rewords the revision keeps
  the header, and says something else.

- **A commit that changed nothing is a revision.** Historica's 0106 gives a
  converter the call that writes one.

- **An annotated tag crosses as a bookmark and a file.** The bookmark is on
  the revision, as a lightweight tag's is. The object goes beside it, byte for
  byte, at `history/claims/git/<revision>.<digest of the file>.tag.txt`:

  ```
  historica-git-tag-1
  revision d33f98eaaf5e…
  name v1.2
  tag 5c1f0b7e… 124

  object 88f58f9c…
  type commit
  tag v1.2
  tagger …
  ```

  `name` is the ref's, since a ref can be called what the object does not say.
  A `tag` line gives an object and its length. A tag on another tag has one
  line for each, from the one the ref names to the one on the commit. The
  digest in the name is 0017's rule, and for its reason.

- **A write puts the object back only on the commit it names.** Where the
  revision became another commit, what is written is a lightweight tag, and
  the report counts them. That is what an amended revision or a repository
  under another hash gives. The object is given to git and its ID compared
  with the one stated, so a damaged file is no tag.

- **Tags go last.** `write` places them once the commits are settled, with
  `git update-ref`. The stream's own `tag` command cannot name a ref other
  than the object does. A stream written to a file has no annotated tags in
  it, and says how many it is without.

- **The rule for who moved a ref is unchanged** (0007), and it compares what
  the ref names, which for these is the tag and not the commit. `git tag -f`
  on the same commit files a second object, and the one tagged later is the
  tag. A tag moved to another commit is still reported and not followed, since
  a bookmark on a revision is pinned (0006).

- **A tag as git has it is left alone** where import found it on the right
  commit and no write put it there. Otherwise a tag somebody made lightweight
  would be made annotated again from the file.

## Why the tag is not a revision's header

A header is part of the revision, so tagging one would make another revision.
A tag is made later, often by somebody else, and about a version that must not
change. That is the case 0015 met with a signature made here, and the same
directory answers it. Historica's `export`, `receive` and `fetch` carry it
unread (its 0104).

## What it costs

Two processes for each tag the first time it is written, and one
`git cat-file` for all of them at each import.

A filed tag is not taken back. A tag deleted in git was already kept as a
bookmark by the store, and one made lightweight stays annotated in the other
repositories written from the store.

## Measured

Seven of those repositories, imported and written back, compared by every
branch and tag and the object each names:

| repository | refs | annotated tags | before |
| --- | --- | --- | --- |
| `fs-transaction` | 8 | 7 | an empty commit, so other commits after it |
| `twig` | 49 | 48 | no tags |
| `prov` | 37 | 36 | no tags |
| `flower` | 13 | 12 | no tags |
| `fig` | 70 | 69 | no tags; two are on another tag |
| `blitz` | 76 | 75 | 32 CRLF messages, and a store that did not open |
| `typst` | 1 | 0 | 29 CRLF messages, and a store that did not open |

The first six are the same on both sides. `typst` is written again and is not
the same: 154 of its 4,977 commits carry a `change-id` header, which Jujutsu
puts there, and 841 commits are those or stand on them. Every commit has the
tree, people, dates and message it had. A store made from another with `receive`
writes the same tags.

## Migration

There is none in the tool. A store converted before this gains its annotated
tags at its next import. It keeps its folded commits, and a store that could
not be read still cannot be: both take a fresh import.

## What holds this to its word

In `tests/again.rs`: messages with CRLF, a lone carriage return, a byte that
is not UTF-8, and nothing in them; empty commits, the first included; tags
renamed, with no tagger, on another tag, made again, made lightweight, and on
a commit that became another. A SHA-256 repository gets its tag back. In
`tagged.rs`, a file cut at any byte is no tag.

## Deferred

- **A commit header git does not know**, such as Jujutsu's `change-id`.
  `git fast-export` leaves it out without a word and `git fast-import` has no
  way to write one, so a commit that has one comes back as another commit, and
  nothing in the report says so.
- **A tag on a tree or a blob**, which has no revision to be on. It is counted.
- **Annotating a tag from historica.** Nothing here makes one.
- **Following a tag moved to another commit**, annotated or not.
