---
title: A merge agrees by text
description: Decision 0032 lets a merge state a delta, or nothing, where its parents agree, and agreement is decided by comparing text — so two replicas making one edit, or a forgetting on each side, leave `record`, the reader and `check`'s walk answering differently, and `check` calls the store corrupt
status: done
created: 2026-10-13
updated: 2026-12-12
part_of: '[Closed tasks](/docs/tasks/closed/closed.md)'
---

# A merge agrees by text

**Status.** Done, in `ed631ff` on the branch `fix/a-merge-agrees-by-text`,
with `fce8baa` and `e9bf405` for the two faults the allowance was hiding.
[0032](/docs/decisions/0032-a-merge-states-its-resolution.md)'s paragraph
*Agreement is holding the same items* says what was decided: of the two
candidates below, the first. Agreement is identity. The second was built
first and the simulation refused it: text is what a forgetting takes away, so
agreement by text is read differently on replicas holding different
stand-ins, and an abandoned merge, which states nothing over parents that
differ, was read as an agreeing one once a line of it was forgotten.

Against *Done when*:

- **0032 says what agreement is.** The same items in the same order, by name.
- **`record`, the reader and `check` decide it the same way.** `record`,
  `merge` and `check` ask one function, `Store::agreed_content_of`. The
  reader's rule is unchanged, and the walk settles a merge that states
  nothing where its parents agree.
- **Both repros check clean**, and the git one. `tests/agreed.rs` pins each,
  with the shapes found on the way: one text under two names, a line neither
  side's copy of which survives, and a merge written the old way.
- **`agreed_by_text` is deleted.** Its allowance was wide: any history with a
  forgotten line in a merge's parent was excused every `ContentDisagrees`.
  Taking it away uncovered two faults that were not this task and that the
  soak could not pass without. A resolution keeping a second copy of a name
  out of the walk's order is now restated by `diff::resolve`, and `carry`
  refuses a merge the walk would read in another order on its new parents.
- **The soak.** `HISTORICA_SIMULATION_STRICT=1` also reports [a stand-in
  filed beside another copy](/docs/tasks/a-stand-in-filed-beside-another-copy.md),
  which is still open, so what was run is the simulation without this task's
  allowance and with that one's.

What is not healed: a merge already recorded that states nothing over one
text under two names, where a line of it has since been forgotten or where
no copy of a line stands in the walk. The rule reads it and the walk reads
both copies, as before. Nothing this tool writes from here on is one.

## Repro: the same edit made twice

Two replicas make one edit, and a person merges them and resolves the file to
what both sides say.

```console
$ historica init . && printf 'a\n' > f.txt && historica record -m root
$ cp -R history ../root-copy
$ printf 'x\na\n' > f.txt && historica record -m left
$ mv history ../left && cp -R ../root-copy history
$ historica record -m right           # the folder already says x, a
$ cp -Rn ../left/ history/            # a sync
$ historica merge                     # renders x twice, between markers
$ printf 'x\na\n' > f.txt
$ historica record --merge <left> --merge <right> -m merge
$ printf 'x\n' > f.txt && historica record -m child
$ historica check
error: <child>, file <f>: <child> deletes `a` at position 1, where its author's view held `x`; one of the two is corrupt, and the digests say which
```

`record` read the parents as agreeing, so the merge states nothing for
`f.txt` and its content is `x, a`. The child's delete is right against that.
`check`'s walk holds both `x`s, reads the merge as `x, x, a`, and finds the
child's quote at the wrong place.

Two more things follow from the same misreading:

- **The conflict markers are not refused.** `merge` renders the walk, which
  sees two `x`s and draws a contest; `record --merge` decides the file is
  agreed, so 0012's refusal of a marker line — which only the
  parents-differ branch asks — never runs. Recording without resolving
  writes the marker lines into history as content.
- **A merge across this one** meets each `x` under two names, which is the
  thing 0032's references exist to prevent.

## Repro: a forgetting on each side

```console
$ # root `a`; left records `a, x`; right records `a, y`; merged and resolved to `a, x, y`
$ historica check                     # nothing to report
$ historica forget <left> f.txt --lines 2
$ historica forget <right> f.txt --lines 2
$ historica check
error: <merge> states a resolution for the file <f>, which both its parents leave exactly the same; …
```

A forgotten item compares as `\ forgotten`, so two parents that differed
compare alike once each has a line forgotten, and the resolution the merge
had to state becomes, to `check`, one it was forbidden to state.
[0014](/docs/decisions/0014-forgetting.md) promises a forgotten store passes
`check`. The converse also happens in the simulation: a merge recorded where
the parents agreed, read on a replica holding a forgetting the recorder did
not, is reported as owing a resolution it does not state, and the delta it
did state is replayed at the wrong positions.

## Repro: a git history converted

`historica-git import` reaches the first repro from ordinary git work, where
two branches regenerating one file, or a cherry-pick, make the same edit
twice. Converting diaryx records all 3,247 commits and `check` then reports 39
errors of this kind, in generated TypeScript bindings that several branches
regenerated identically.

```console
$ git init -b main . && printf 'a\nb\n' > f.txt && git add . && git commit -m root
$ git switch -c side && printf 'x\na\nb\n' > f.txt && git commit -am side
$ git switch main && printf 'x\na\nb\n' > f.txt && git commit -am main
$ git merge --no-ff -m merge side && printf 'x\nb\n' > f.txt && git commit -am child
$ historica-git import . ../store && cd ../store && historica check
error: <child>, file <f>: <child> deletes `a` at position 1, where its author's view held `x`; one of the two is corrupt, and the digests say which
```

## Where it stands

The same edit made twice is settled where the two sides share the names.
`agreed_resolutions` settles each such merge for every walk: the reader,
`check` and `forget`, a merge that states a delta as well as one that states
nothing, and the merge `historica merge` is about to propose (0032's
paragraph *Every walk reads it so, and only by keeping*). The first repro and
the git repro check clean, `merge` draws no markers for heads that agree, and
`tests/agreed.rs` pins each.

What is left is the case where the two sides hold one text under **two
names**, and the forgetting repro below. Settling only drops second copies of
a name, so the walk is left as it was where a line arrived twice by two
documents. That happens when one side was amended, and when two replicas
record the same lines from different starting points. `HISTORICA_SIMULATION_STRICT=1`
still finds it in a few hundred rounds, for example with
`HISTORICA_SIMULATION_SEED=0x5eed0006`: two replicas each record, sync,
merge, and record again, with no amend and no forget.

Keeping one of the two by text was tried and handed a forgotten line back in
the simulation (`0x5eed0003`): the forgetting of the copy not kept could not
reach the copy kept. So that half still needs the decision below, and
`agreed_by_text` stays until it has one.

## What it needs

A decision before a fix: what *agree* means in 0032. The candidates the
simulation suggests:

- **Agreement is identity.** The parents agree where they hold the same
  items in the same order — the sequence of `(document, ordinal)` names, not
  the text. Forgetting changes no name, so it cannot flip agreement, and two
  replicas' identical edits are a disagreement that a resolution settles by
  keeping one side. Costs a merge of the same edit made twice a resolution
  where today it states nothing.
- **Agreement stays text, and the walk learns it.** The walk, at a merge
  whose parents agree by text, collapses to the agreed state. Keeps today's
  documents valid and moves the special case into the algorithm 0032
  demoted to proposing.

Whichever it is, `record`'s marker refusal has to ask the same question
`merge` rendered.

## Done when

0032 says what agreement is; `record`, the reader and `check` decide it the
same way; both repros check clean; and `agreed_by_text` in
`tests/simulation.rs` — which recognises this task's signature so that the
search can look past it — is deleted, with `HISTORICA_SIMULATION_STRICT=1
cargo xtask soak` passing.
