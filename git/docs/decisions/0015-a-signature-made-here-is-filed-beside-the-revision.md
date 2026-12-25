# 0015 — A signature made here is filed beside the revision

> **Amended 2026-12-21.** The file is at `history/claims/git/`, named for the
> revision and its own bytes, and says which commit it was made over; one in
> the revision's document is stated before it; and `run receive` and
> `run fetch` sign nothing.
> [0017](0017-a-signature-says-what-it-is-over.md) has the argument.

0005 moved a signature and deferred making one:

> **Signing on the way out.** Nothing here makes a signature; it moves one.

That left a colocated repository with a history signed up to the day it was
colocated and unsigned from then on. A repository whose commits are signed
is, as 0005 says, not an unusual one, and one that stops being signed when
its owner starts recording with historica is a reason not to start.

## What is in the way

A signature is over a commit's bytes, and three things already decided meet
there.

- **0004 makes a commit a function of the revision.** A signature that
  lived only in `.git/` would make it a function of the machine: a second
  copy of the store, written out, would make the same revision a different
  commit, and two repositories of one history would not agree.
- **A revision document is immutable.** 0005's `git.signature` header is in
  the document, which is right for a signature that existed before the
  revision did. A revision recorded by historica exists before its commit,
  and giving it the header afterwards is an amendment: a second revision for
  every commit, and one whose signature the export then refuses, because it
  supersedes.
- **The commit cannot be known first.** Its bytes name a tree, and git makes
  the tree from what the revision recorded. Working the tree out from the
  folder beforehand, with git's index, is right only while git's ignore
  rules and historica's skip rules agree about every file, and 0011 lists
  the ways they do not.

## The decision

- **A signature made here is a file in the store, beside the revision and
  not in it.** `history/git-signatures/<revision digest>.sig.txt`: a header
  line, the revision, what `gpgsig` would call the signature (`sha1 ssh`),
  its length, a blank line, and the armour as git wrote it. Historica's 0046
  gives a directory at the store root it does not name to the tool that
  wrote it, so nothing in historica changes, `check` says nothing about it,
  and it moves with whatever moves the folder.

- **A write states it.** A revision with a file there is written as a commit
  with that signature, by any copy of the store, with no key. The commit is
  a function of the revision and the file filed for it, which is 0004 with
  one more thing the store holds. It is looked for before 0005's header.

- **An amendment has none, without a rule saying so.** The file is named for
  one digest. A revision that supersedes it has another, and is signed for
  itself or not at all. 0005 needed a rule to keep a carried header from
  outliving the commit it signed; here the name is the rule.

- **git makes the signature.** `git commit-tree -S`, told the tree, parents,
  people and message of the commit that was written. Which key, which
  format, which program and which agent are git's configuration, read as
  `git commit -S` reads it. The commit git makes, with its signature taken
  out, has to be the commit that was written, byte for byte. If it is not,
  nothing is filed and the run says the commit was left unsigned. This crate
  still writes no object and makes no signature.

- **Only where git is asked to sign, and only what the command recorded.**
  The run after a historica command (0009) signs when the repository's
  `commit.gpgsign` is true, and signs the revisions the statement names. A
  revision that arrived from another copy is written with the signature its
  recorder filed, or with none: a person is asked to put their key to what
  they recorded. `write` without `--wrote` signs nothing.

- **The commit is written twice.** Unsigned, so that there are bytes to
  sign; then, with the signature filed and that commit and everything
  standing on it forgotten from `commits`, again. The second write moves the
  refs to the signed commit and the unsigned one is left for `git gc`.

## What it costs

**Time.** The run after a `record` on this repository's history is about 150
ms unsigned and about 260 ms signed: a second write, and three more git
processes.

**A signature that has not arrived.** Two files now make one commit. A copy
that has the revision and not yet its signature writes it unsigned, and that
is a different commit from the one the recorder pushed. A sync that moves
the folder moves both, so this is a matter of order within one sync, but it
is a way to disagree that 0004 did not have.

**`export` does not carry it.** Historica's `export` (0042) builds a copy
from the directories it names and the two 0046 reserved. A store taken away
that way leaves the signatures behind, and its commits come out unsigned.

## What holds this to its word

`the_run_signs_what_the_command_recorded_where_git_is_asked_to`, in
`tests/again.rs`, with a key made for the test: nothing is signed until git
is asked, then the commit at HEAD carries a signature `git verify-commit`
accepts, a commit standing on it is signed too, a whole write somewhere with
no key makes the same commits, and with the file removed the commit is
written unsigned. In `signed.rs`: a signature comes out of a commit leaving
the commit it was put into, and a file cut at any byte is no signature.

## Deferred

- ~~**Reserving the directory in historica**, so that `export` carries it as
  it carries `claims/`.~~ 0017 files it in `claims/`.
- **One write and not two.** The first write only has to make the commit,
  and it also moves the refs and brings the index up.
- **Signing a revision somebody else recorded**, or one recorded before the
  repository asked for signatures, by naming it.
- ~~**A signed tag.** An annotated tag does not cross at all (0006).~~
  [0018](0018-what-git-has-comes-back-as-git-had-it.md): one made in
  git crosses with its signature, being the same object.
