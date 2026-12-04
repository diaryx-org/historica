# 0095 — A set ends in one flush

[0075](0075-what-a-capture-owes-the-drive.md) settled what a capture owes the
drive: order, not durability per file. Every payload is handed over as it
lands, and one barrier before the revision orders the lot. Its amendment
measured a first capture of 2,000 files at 0.4 s.

That measurement was taken on an Apple platform, and the bargain is an Apple
one. `fs-transaction` answers a *push* with `fsync(2)` and a *barrier* with
`F_BARRIERFSYNC`, and on Apple the two differ: `fsync` hands the bytes to the
drive and returns, and the barrier is a queue command. Off Apple every
strength is answered with `sync_all`. On Linux that is `fsync(2)`, which waits
for the drive, and there is no barrier to hand a push to. So a push there is
the whole drain, and a capture paid two of them per payload: one for the
file and one for its directory.

Measured on Linux (aarch64, btrfs), release build, `cargo xtask bench`:

| | before | after |
|---|---|---|
| first capture, 30 files | 199 ms | 21 ms |
| first capture, 200 files | 1,222 ms | 50 ms |
| first capture, 5,000 files | 31.2 s | 0.30 s |
| a capture of 30 edits | 187 ms | 33 ms |
| a capture of 2 edits | 37 ms | 27 ms |

The 5,000-file capture made 10,000 `fsync` calls before and makes two
`syncfs` and two `fsync` calls now. Its user time was 0.27 s before, so
nearly all of the 31 s was waiting on the drive. The "after" row for it is
timed on a quiet machine; the bench run, under a load average of 26 from
other builds, measured 1.16 s.

## The decision

- **On Linux, `Disk` creates without flushing.** `create_new` and
  `write_in_pieces` write the file, make whatever directories it needs, and
  push nothing. The filesystem the file is on is marked as owing a flush.

- **A barrier is `syncfs(2)`, once per filesystem that owes one.** `syncfs`
  writes every dirty page and every pending entry of one filesystem and
  flushes the drive's cache. That is stronger than the barrier asked for,
  since a barrier only orders and this also makes durable. But it is one
  call for a whole set, where the per-file push was one drain per file. A
  barrier with nothing owed does nothing.

- **A naming write pays what is owed before it lands.** `write` and
  `write_if` are how the store writes a bookmark, the marker and the other
  mutable files that name documents. On Apple, the revision document is
  pushed, and the naming write's own barrier carries it. On Linux nothing
  pushed it, and an `fsync` of the bookmark says nothing about another
  file's bytes. So the naming write settles first, and a bookmark never
  survives a crash the revision it names did not. A write with nothing owed
  pays nothing, so `update` replacing a folder full of files is unchanged.

- **The marks are per process.** The page cache a file waits in belongs to
  the machine, not to a `Disk`, and `Disk` is a unit any caller makes as
  often as it likes. One `Disk` settling what another ran up is a flush the
  other would have paid anyway.

- **A mark's handle is opened before the first write it covers.** Since
  Linux 5.8, `syncfs` reports a write that failed on its way to the drive,
  but only to a handle opened before the failure. Each filesystem's handle
  is opened the first time anything is written to it and held for the life
  of the process, so every write it settles is one it can report.

- **A mark is cleared before its flush and set again on failure.** A write
  landing during the flush marks the filesystem again, and the next
  settling pays it. A failed flush leaves everything it was settling still
  owed, and the caller is told.

## What a crash can leave

0075's amended section stands unchanged. With no barrier between files,
any document written since the last settling may be torn, empty, or
absent, and `check` reports each. What 0075 rules out is still ruled out: a
revision whose content did not survive, and a bookmark whose revision did
not. The settling is what both rest on, and it happens at the same two
places the barrier did.

A record whose revision no naming write follows leaves that revision
unflushed until the kernel writes it back on its own. On Apple it is pushed
and not barriered, which is the same promise.

## What it costs

**Another program's writes.** `syncfs` flushes the whole filesystem, so a
record on a filesystem where something else is writing a large file waits
for that file too. On ext4 a single `fsync` already commits the journal and
pays much of the same, so the change there is small. On btrfs, where
`fsync` writes only its own log, it is a real difference. The cost is
bounded by whatever the other program left dirty, and it is paid once per
set, not once per file.

**State in `Disk`.** `Disk` was a unit with no memory. It has a
process-wide table now: one entry per filesystem written to, holding an
open handle and a mark. It is small and never shrinks. A process that
writes to a filesystem keeps one descriptor open to it until it exits.

**A dependency.** The crate forbids `unsafe`, so `syncfs` comes through
`rustix`. It is a Linux-only dependency of the `disk` feature, and nothing
else uses it.

## Where it lives

In `Disk`, not in `fs-transaction`. The right place for a Linux barrier is
the backend that already holds the Apple one. But `fs-transaction`'s model is
a push per file and a barrier that orders pushes, and Linux has nothing that
fits it: a push that waits is the whole cost, and a push that does not wait
(`sync_file_range`) covers no metadata. What Linux offers is a flush of
everything, which makes the per-file push unnecessary rather than cheaper.
Expressing that there means a strength below *pushed*, meaning "written,
and owed to whoever settles", and a settling that covers every path rather
than one. It is worth proposing there. Until then, this crate is the only
one that knows where its sets end, which is the argument 0075 made for
`barrier` itself.

Every other platform is unchanged.
