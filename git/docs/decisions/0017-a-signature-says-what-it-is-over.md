# 0017 — A signature says what it is over

[0015](0015-a-signature-made-here-is-filed-beside-the-revision.md) filed a
signature at `history/git-signatures/<revision>.sig.txt` and left three things
wrong.

- **It did not travel.** Historica's `export`, `receive` and `fetch` leave
  behind a directory nobody reserved, so a copy made with them wrote the same
  revision as an unsigned commit, which is what 0004 says cannot happen.
- **One name could hold two files.** Two copies that each sign a revision have
  different signatures under one name, and a union keeps whichever was there.
- **A received revision was signed.** `run` signs the revisions the statement
  names, and `receive` and `fetch` name what they brought in. 0015 says only
  the recorder signs.

## The decision

- **The file is `history/claims/git/<revision>.<digest of the file>.sig.txt`.**
  Historica's 0104 gives this tool that directory, and it travels. The digest
  makes two signatures two files. A file whose bytes are not what its name
  says is not read.

- **It says which commit it was made over.**

  ```
  historica-git-signature-1
  revision d33f98eaaf5e…
  over 5c1f0b7e…
  kind sha1 ssh
  bytes 293

  -----BEGIN SSH SIGNATURE-----
  ```

  `over` is the SHA-256 of the commit's bytes with no signature in them, which
  are the bytes git signs. By hand, it is `git cat-file commit <commit>` with
  the `gpgsig` header taken out, through `shasum -a 256`. Take care of the
  end: a message from historica has no last newline, and `awk` adds one.

- **A commit states the signature in its revision's document, and otherwise
  the lowest-named file made over that commit, and otherwise none.** The
  document comes first because it cannot change: no file that arrives later
  alters a commit that was imported.

- **`run receive` and `run fetch` sign nothing**, and `write --received` is
  `write --wrote` for a statement one of them printed. A statement does not
  say who recorded what it names, so whoever passes it on has to.

## Why it has to say

A commit names its parents, so a signature on one covers which signature its
parent has. If a parent's file is missing, or two copies signed the parent and
the other signature is the one chosen, the commit above it is a different
commit and its signature is false. Before this it was stated anyway, and git
called the commit bad. Now it is left out, the commit is honestly unsigned, and
a `write` says how many there were.

The bytes are known only when git has made the commit, so a write states the
lowest signature on the chance, asks git what it made, and sends again whatever
was wrong and what stands on it. Nothing is sent again in the ordinary case,
which costs one `git cat-file`.

## What 0004 means now

A commit is a function of the revision, what stands beneath it, and the
signatures the store holds for them. Two copies with the same files, written
out whole, make the same commits.

**A signature that arrives late changes no commit already made.** A repository
remembers the commit it wrote for a revision (0007) and does not write it
again, so it can differ from a whole write of the same store until
`.git/historica/commits` is deleted. No rule avoids that and also gives two
copies one answer, and moving a branch somebody has pushed because a file
arrived is worse.

**A signature arriving for an old revision can leave later ones unsigned** in a
whole write, where it is lower than the one they were signed over. It takes two
people signing one revision, which only its recorder is now asked to do.

## Migration

There is none in the tool. No release wrote the old directory.

## Deferred

Saying that a commit already written lacks a signature the store now holds.
