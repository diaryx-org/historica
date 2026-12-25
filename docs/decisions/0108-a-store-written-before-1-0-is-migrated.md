# 0108 — A store written before 1.0 is migrated

[0102](0102-a-file-of-bytes-always-says-how-big-it-is.md) refused a `bytes`
line that states no size. [0107](0107-a-line-written-before-sizes-is-read.md)
read it again, because a release candidate wrote such lines and a store
holding them is somebody's history.

0107 was right that the history is owed something and wrong about who owes
it. Reading the line put the old form back in the library for good: a size
that may be absent in the tree, a count taken from the payload wherever one
was wanted, and three refusals for the copy that does not hold the bytes.
Every old form accepted on the day of 1.0 is accepted forever, and this was
the first of however many a year of release candidates left behind.

## The decision

- **1.0 reads one format.** The library refuses what it does not write. A
  `bytes` line that stops at its digest is `MissingSize` again, and the
  library is as [0102](0102-a-file-of-bytes-always-says-how-big-it-is.md)
  left it: `tree::Entry::size` is stated wherever a payload is,
  `Store::payload_size` and `entry_size` are gone, and so are
  `RecordError::UnknownSize`, `ProjectError::UnknownSize` and
  `NotTaken::Unsized`.

- **An old store is brought forward by `historica-migrate`.** It is a crate
  of its own in `migrate/`, and the only code in this repository that knows
  an old form existed. `historica-migrate <store> <new store>` copies a
  store, restating each revision 1.0 would refuse, and never writes to the
  one it reads.

- **A migration renames, and says so.** A revision is named by its bytes, so
  a restated one has a new digest, and every revision citing it by `parent`
  or `supersedes` is restated in turn. The run prints each old digest beside
  the new one. A bookmark that pinned a restated revision pins what it
  became. A file under `claims/` that names one vouches for bytes the new
  store does not hold, so it is left behind and listed: a signature cannot
  be migrated, only made again.

- **The result is checked by the library.** The run ends with `check` over
  the new store and fails if it finds an error. That is what lets the crate
  be incomplete: it restates the forms listed in its `restate` function, and
  a store holding any other is reported as unsound rather than passed off as
  migrated.

- **It restates one thing today.** A `bytes` line without a size is given
  the size of the payload the store holds, or the `length` of the document
  standing where a forgotten one was. Where the store holds neither the run
  stops and names the line, as nothing there says how big the file is.

- **It is not released.** `publish = false`. It is run from this repository
  against the stores that exist, and deleted when none are left to bring
  forward.

## What this costs

Every copy of an old history must be migrated, and two copies migrated
apart agree only because the restatement is a function of the bytes: the
same store in gives the same digests out. A copy that lacks a payload
another holds cannot be migrated until it has fetched it with the release
that wrote it.

Signatures over restated revisions are lost and must be made again by
whoever holds the key. A git repository colocated with a migrated store
still names the old revisions wherever historica-git recorded them; nothing
here repairs that.

## Tests

`migrate/tests/before-sizes/` holds the two revisions of the `whole` corpus
as first written. A migration of them must produce, byte for byte, the two
the library's own corpus holds, which pins the size, the renamed parent and
both digests at once.
