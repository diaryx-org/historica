# 0097 — A merge takes a file from a parent

[0008](0008-tree.md) calls two concurrent `bytes` lines for one file a
divergence: neither is a winner, and a merge owes a choice.
[0028](0028-accepting-by-path.md) made the choice explicit, `--accept
<path>`, and it is made from the folder: the merge states whatever bytes the
folder holds there, read and hashed.

[Bytes held elsewhere](../proposals/bytes-held-elsewhere.md) and
[0089](0089-history-held-elsewhere.md) made a copy that holds every revision
and only some of the bytes an ordinary thing to be. Diaryx keeps a library as
a replica synced through its cloud, and a photograph may be held there and not
on the device. When two devices both replace one photograph, the join has to
choose a version, and a device without the chosen version's bytes cannot
record it: the folder does not hold them, so the path is contested bytes with
nothing to accept, and `--accept` alone takes neither side and drops the file.
The replica stays diverged until a device holding those bytes makes the join,
and if no device holds them, it stays diverged for good.

Nothing about the choice needs the bytes. The chosen parent already states the
photograph's digest and, since [0083](0083-a-file-of-bytes-says-how-big-it-is.md),
its size. A recorder that holds the bytes, reads them, and accepts them writes
exactly those two facts: a `bytes` line with the digest and the size. Where
the bytes are filed is not part of the revision.

## The decision

- **`Recording::taking` names a parent for a contested file of bytes, by
  path.** The merge states that file as the parent states it: the parent's
  digest and size, as a `bytes` line. Naming the path is accepting it.
- **The revision is the one a recorder holding the bytes writes.** Same
  parents, same author, moment, message and minted identifiers give the same
  document, byte for byte, whether the folder held the bytes or not. Two
  devices making the same choice make one join, not two.
- **Nothing is filed for a file the folder does not hold.** The store holds
  those bytes already or they are held elsewhere, and the file stays held
  elsewhere after the merge: the next survey reads the folder's silence as
  that, not as a deletion.
- **Refused, by path, with a reason (`NotTaken`):**
  - the named revision is not one of the merge's parents;
  - the path is not a file of bytes the parents state differently;
  - the folder holds the path with other bytes, so the folder and the choice
    disagree and a person decides which is meant;
  - the parent's statement has no size, from before 0083, so a recorder
    holding the bytes would write a line this one cannot;
  - the bytes were forgotten (0014), so nothing holds them, and stating them
    again would bring them back.
- **The choice is the caller's.** historica does not pick a winner, which is
  0008's position unchanged. `Store::stated_by(at, file)` answers what a
  caller choosing by recency needs: the revision whose statement of the file
  stands at `at`. Asked of each parent, its `when` is when that side last
  changed the file, which an edit to another file does not move.

## What this does not change

- 0008's divergence is still reported, and a merge that names no choice is
  still refused. `taking` is a way to make the choice, not a default.
- `--accept` still takes what the folder holds. The command line does not
  expose `taking` yet; it is a library field for a host that chooses on a
  person's behalf.
- Files of lines are not affected. Their merges are resolved by content
  (0032), and a resolution states a result a recorder has to work out.
