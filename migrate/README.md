# historica-migrate

Historica 1.0 reads one format. A store written by an earlier release
candidate may hold revisions it refuses, and this brings such a store forward.

    forge run --release -p historica-migrate -- <store> <new store>

`<store>` is the `history` folder to read, and is never written. `<new store>`
must not exist. When the run succeeds, the new folder has passed `historica
check` and can take the old one's place.

A revision is named by the digest of its bytes, so a restated revision has a
new name, and so does every revision after it. The run prints each old digest
beside the new one. That has consequences nothing here can undo:

- every copy of the history has to be migrated; the same store always gives
  the same new digests, so copies migrated apart still agree;
- files under `claims/` that name a restated revision are left behind and
  listed, since a signature cannot be carried to different bytes;
- a git repository colocated with the store still names the old revisions.

## What it restates

- A `bytes` line with no size, as written before sizes were stated, is given
  the size of the payload the store holds. If the store does not hold the
  payload the run stops; fetch it with the Historica that wrote the store.

That is the whole list. A store holding some other old form fails the check
that ends the run, and the new folder is left to be read.

See decision 0108 in `docs/decisions/`.
