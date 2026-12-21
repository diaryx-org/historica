# 0102 — A file of bytes always says how big it is

[0083](0083-a-file-of-bytes-says-how-big-it-is.md) gave a `bytes` line a
third word, the payload's size, and kept the two-word line readable:

> **A line without one is still a line.** Every `bytes` line written before
> this decision is two words long, and reads, writes back and builds a tree
> exactly as before.

That was a promise to stores written between 0017 and 0083, by release
candidates. It is the same kind of promise [0047](0047-one-spelling-for-the-format.md)
declined to carry into 1.0 for the numbered preambles: a second spelling of
one fact, kept for documents nobody outside this repository's tests holds,
and paid for by every reader for as long as the format lasts.

What it cost was not the parser's one branch. It was that a size could be
absent anywhere one was wanted. The tree's entry had a payload and no size.
A squash restated "none" as found. A merge taking one parent's version of a
contested file was refused with `Unsized`, because a recorder holding the
bytes would have written a line this one could not. A copy fetched without
its bytes (the case 0083 exists for) could say how big a photograph was
unless the photograph was old.

## The decision

- **`bytes <file> <digest> <size>` is the line, and the only one.** A `bytes`
  line that stops at its digest is refused where it stands, as
  `MissingSize`, with the remedy 0083 already named: `wc -c` prints the
  number.

- **A payload the tree settles on has a size.** `tree::Entry::size` is
  `None` exactly where `Entry::payload` is: for a file of lines, a link, and
  a file of bytes two concurrent revisions each stated (0008). A file set a
  host kept (0100) that says otherwise is not one this library builds, and
  is not believed.

- **A writer always has one.** `record`'s `Change::Whole` and
  `StatedContent::Whole` carry a `u64`, not an `Option`. `NotTaken::Unsized`
  is gone, since no parent can state a payload without its size.

## Who can still read

A store holding a two-word `bytes` line is not read by this release. No
command rewrites one, for 0047's reason: adding a word to a revision
document renames it, and every revision after it. A store that matters is
read with the release that wrote it and recorded again.

This repository's own history has eleven `bytes` lines and every one states
a size. The corpus in `tests/corpus/whole/` was written before 0083, and its
two revisions and the invalid documents quoting them are restated with
sizes, which renamed them.

## What this does not change

Everything else 0083 decided: the spelling of the number, that `record`
counts it in the read that takes the digest, that `check` holds it to the
bytes where the store has them (`SizeLies`), and that an offer still names a
payload by digest alone.

## What this does not decide

**Whether `RevisionDocument` should hold the size beside the digest.**
`bytes` and `sizes` are still two maps with the same keys, so a document
built in memory can still name a payload and no size, and is then written as
a line no reader accepts. One map of both would make that unsayable, at the
cost of every caller that reads `bytes`.
