# 0107 — A line written before sizes is read

[0102](0102-a-file-of-bytes-always-says-how-big-it-is.md) refused a `bytes`
line that stops at its digest. Its argument was that nothing outside this
repository's tests held one, so the second spelling was paid for by every
reader and owed to nobody.

The premise was wrong in the way that matters. Release candidates before
[0083](0083-a-file-of-bytes-says-how-big-it-is.md) wrote that line, and a
store they wrote is a store somebody may hold. 0102's answer to such a store
was to read it with the release that wrote it and record it again, which
renames every revision in it: the one thing a history is not supposed to
have happen to it for the convenience of its reader.

What 0102 was right about is where the cost was. It was never the parser's
one branch. It was that a size could be absent in every place that states
one: a squash restated "none", and a merge taking one parent's version of a
contested file was refused as `Unsized` unless the folder held the file.

## The decision

- **A `bytes` line that stops at its digest is read.** It parses, it writes
  back byte for byte, and the revision keeps its digest. `MissingSize` is
  gone. Reading rewrites nothing and renames nothing.

- **The tree says what the line said.** `tree::Entry::size` is `None` for a
  payload whose line states none, as 0083 had it. Nothing is filled in on
  the way to the tree, so a file set a host kept (0100) is the same record
  whether or not the copy holds the bytes.

- **A size that is wanted and not stated is counted from the bytes.**
  `Store::payload_size` counts a payload this store holds, in the read that
  hashes it, and `Store::entry_size` is the line's size or that count.
  Neither answers for a payload held elsewhere or forgotten: the size is
  unknown there, and is said to be.

- **A revision stating a payload always states its size.** This is the part
  of 0102 that stands. `record`'s `Change::Whole` and `StatedContent::Whole`
  carry a `u64`, so there is no way to plan a `bytes` line without one:

  - a squash, and a projection, state the size the tip's line states, or
    count the bytes; where neither is possible they refuse, as
    `RecordError::UnknownSize` and `ProjectError::UnknownSize`, naming the
    file and saying the bytes are held elsewhere;
  - a merge taking one parent's version of a contested file does the same,
    and `NotTaken::Unsized` is back with a narrower meaning: the line states
    no size *and* nothing here holds the bytes. Under 0083 it was refused
    whenever the folder lacked the file, bytes in the store or not.

- **A carried revision restates what it can count.** A carry (0059) copies
  its predecessor's lines. Where a line has no size and the store holds the
  bytes, the carried revision states it. Where the store does not, the line
  is restated as it was, because rewriting a parent is no reason to refuse
  the work standing on it. This is the one place a new revision can still
  hold a line without a size.

- **A stated size is still held to the bytes.** `check`'s `SizeLies` is
  unchanged, and has nothing to say about a line that states none.

## What it costs

Two spellings of one line, for as long as the format lasts. And two places
that used to succeed and now may not: before 0102 a squash or a projection
over a line with no size wrote another line with no size, with or without
the bytes. Now they need the bytes, or refuse. That is the price of new
revisions always stating a size, and it falls only on a copy that holds an
old history without its payloads.

A projection comparing against a base whose line has no size, in a target
that does not hold the bytes, finds no agreement and states the file again.
That is one more `bytes` line than strictly needed, with a size on it.

## What holds this to its word

`tests/corpus/whole/before-sizes/` is the corpus's two revisions as they
were first written, under the digests they had. In `tests/sizes.rs`: they
read and write back as themselves; a store of them opens, checks and renames
nothing, with the size counted where the photograph is held and unknown
where it is not; a squash over such lines states the counted size, and
refuses without the bytes. In `tests/taking.rs`: a merge whose parents
predate sizes takes a contested file with the size its bytes have, and is
refused as `Unsized` only on a device that holds neither the file nor the
bytes.

## What this does not decide

**Whether a line without a size should ever stop being read.** 0047's route
is still there: a format that drops it takes a new preamble.

**Whether a carry should refuse instead.** See above; it restates.

**Whether `RevisionDocument` should hold the size beside the digest.** 0102
left this open and it is more open now, since a size is again optional on
the way in.
