# historica-migrate

Historica 1.0 reads one format. A store an earlier release wrote may be in an
older one, and this brings it forward, one step for each version boundary at
which the stored form changed, as a database runs its migrations.

It is a library first. An app upgrading a library it holds calls it with the
filesystem it already hands to Historica:

```rust
use historica_migrate::{Form, migrate_on, survey_on};

let survey = survey_on(&files, &store)?;
if survey.needs_migration() {
    let outcome = migrate_on(&files, &store, &new_store, Form::LATEST)?;
    // outcome.renamed: each old revision digest, and the new one
}
```

Nothing in it prints or exits, and every refusal is an `Error` variant.

The command is a thin wrapper over the same two calls:

    forge run --release -p historica-migrate -- <store>
    forge run --release -p historica-migrate -- <store> <new store>

With `<store>` alone it says what form the store is in and writes nothing.
With `<new store>` it migrates. `<store>` is the `history` folder to read, and
is never written. `<new store>` must not exist. When the run succeeds, the
new folder has passed `historica check` and can take the old one's place.

## The forms

| Form | Written by | Migrated |
|------|-----------|----------|
| `V0_2` | v0.2.0, and development builds before rc.1: numbered preambles | no; refused as `Error::Unsupported` |
| `Rc1` | v1.0.0-rc.1 to rc.7: `bytes` lines with no size, and through rc.4 a `cache/` inside the store | to `V1` |
| `V1` | v1.0.0-rc.8 and later | the form 1.0 reads |

A store does not say which release wrote it, so its form is read from what it
holds. The crate's documentation has the full list of what changed when.

## What a migration renames

A revision is named by the digest of its bytes, so a restated revision has a
new name, and so does every revision after it. The run reports each old
digest beside the new one, as one mapping however many steps ran. That has
consequences nothing here can undo:

- every copy of the history has to be migrated; the same store always gives
  the same new digests, so copies migrated apart still agree;
- files under `claims/` that name a restated revision are left behind and
  listed, since a signature cannot be carried to different bytes;
- a git repository colocated with the store still names the old revisions.

A `bytes` line with no size is given the size of the payload the store holds,
or the `length` its stand-in kept if it was forgotten. If the store holds
neither, the run stops; fetch the payload with the Historica that wrote the
store first.

## Adding a step

When the stored form changes again: add the form to `Form`, add a module under
`src/steps/` that takes a store from the previous form to the new one, and add
it to the end of `STEPS`. Do not edit an earlier step, or anything it uses
from `src/steps/revision.rs`: a store migrated by it before the change must
come out the same after.

See decisions 0108 and 0109 in `docs/decisions/`.
