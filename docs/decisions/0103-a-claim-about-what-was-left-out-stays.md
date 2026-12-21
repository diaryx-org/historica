# 0103 — A claim about what was left out stays

[0053](0053-room-for-another-tool.md) has `export` carry `claims/` whole, and
prices what that gives away:

> That is a shape, not a content

It was written when a claim was named by its digest. A day later 0046 was
amended to let a claim's name be readable, and historica-minisign now files
one under the date and summary of the revision it vouches for:

```text
claims/2026-08/2026-08-18 drop the private export — author.claim.txt
```

So a person who exports up to a revision, in order to hand over less, hands
over the first line of the message of every signed revision they left out.
That is content. 0053's price was right for the names it knew.

## The decision

- **`export` leaves behind a file that names a revision this store holds and
  the copy is not given.** A file of a `travels-and-unions` directory names
  one by spelling its digest, whole, in its path or anywhere in its bytes.

- **What is filed under that file's name, with more after it, stays too.** A
  `.minisig` repeats its claim's readable name and not its digest.

- **The export says how many files it held back**, in a dry run and in the
  real thing, and `ExportPlan` and `Exported` have the count. One of them may
  be a statement the exporter meant to publish.

- **An export of everything opens none of these files.** With nothing left
  out there is nothing to look for.

`receive`, `fetch` and `offer` are unchanged. They move a store, or a copy
already made, and leave no revision out. 0054 is unchanged: an update still
withdraws nothing, so a file an earlier export published stays in that copy
until somebody deletes it there.

## Why 0053's two arguments do not stop this

**That a filter needs a grammar.** It needs one to ask what a file says. This
asks whether a file spells one of a set of digests the store already has,
which is the same question of any file, whichever tool wrote it. The class
stays a class, and transport still does not learn whose directory it is.

**That a filter drops the claim worth having.** A claim over a later head does
cover everything beneath it, but only for a reader who can get from that head
down to what they hold, and the later revision's document is the only thing
that says what its parents are. Without it the claim is a signature over a
digest that leads nowhere. If the copy is given the revision later, the claim
comes in the same export.

## What it costs

- **A head statement naming one head left out does not travel**, though it may
  name others that did. It was also the one signed sign, for whoever takes the
  copy, that their copy is partial. The exporter is told and can record a
  statement of the narrower heads.
- **A claim over a superseded revision does not travel** with the revision
  that replaced it, although a `supersedes` line already discloses the digest.
  The old summary is in the claim's name, and may be why the revision was
  amended.
- **A digest this store has no revision under holds nothing back.** That keeps
  a claim over a revision somebody else holds, and it also keeps one over a
  revision `prune` deleted here, name and all. Nothing in the store says the
  two apart.
- **A file that names a revision without its whole digest is not found.** An
  abbreviation is not looked for: how short one may be depends on what a store
  holds (0001).
- **A narrow export reads every file of the directory** when it is planned.

## Rejected alternatives

**Asking tools to go back to digest names.** 0046's amendment stands: a claim
has to be a file a person can write and name by hand. It would also leave the
digests and the files already written.

**Holding back by path alone.** Historica knows the summaries it left out, and
could look for them in names. Two revisions share a summary, a tool shortens
one its own way, and a claim named by hand need not carry one at all.
