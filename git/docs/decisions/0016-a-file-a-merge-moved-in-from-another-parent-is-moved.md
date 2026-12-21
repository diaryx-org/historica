# 0016 — A file a merge moved in from another parent is moved

0013 kept a file's identity across a merge wherever git stated a rename,
and said of the rest:

> Identity is kept wherever historica still has the file, and is not
> invented where it does not.

One case was left where historica has the file and git does not say so.
`git fast-export` states a merge as its difference from the first parent. A
file another parent brought, which the merge put at another path, is in that
difference as a file added, since the first parent never held it anywhere.

A history merged in under a directory of its own is nothing but that case.
This repository has three: `git/`, `minisign/` and `remark/` each arrived by
a merge whose other parent held the crate at the root. Imported, every file
of each crate ended at its merge and a new file began. The three directories
hold 125 of this repository's 654 files, and none of those had a history
before its merge: `blame` on `git/src/export.rs` gave 1,333 of 1,344 lines to
the merge, and `log --path` showed 3 revisions where it now shows 14.

## The decision

- **A file the parents hold that the merge commit has no place for is looked
  for in the merge commit.** No place means its path is gone, or 0013 gave
  the path to another file. It is looked for among the paths of the merge
  commit that no file of the parents is at.

- **It is found by its bytes.** What the file held at the parent that
  brought it, compared with what the merge commit holds at each such path.
  A parent other than the first is asked first. An empty file is found
  nowhere, and a link is not looked for.

- **Among paths holding the same bytes, the one that ends most like its
  own.** `src/lib.rs` is placed at `git/src/lib.rs` before anywhere else,
  which is what a directory does to a path. A file placed under another name
  altogether is placed only where one file and one path have those bytes.
  The order is by likeness, then identifier, then path, so that converting
  twice places everything alike (0003).

- **Where everything a parent brought went under one directory, the files
  the merge changed on the way go there too.** A manifest edited to join a
  workspace has other bytes in the merge commit than in its parent. If every
  file found by its bytes went from `path` to `dir/path` for one `dir`, a
  file of the same parent still without a place, whose `dir/path` no file is
  at, is placed there.

- **Nothing else changes.** What is not found is dropped as 0013 has it, and
  the path arrives as an `add`. A commit with one parent is converted as
  before. The tree a revision leaves is the tree it left before this, so the
  commit written back is the same commit.

## What it costs

A guess where git made none. Git's own rename detection is a guess of the
same kind, and this one is narrower: equal bytes, or one directory that
every equal-bytes file agreed on. A merge that deleted a file and added an
unrelated one with the same bytes and the same name under another directory
is read as a move.

It also disagrees with `git blame` in one place, and is right. Where the
first parent holds the path too (`src/lib.rs`, `LICENSE-MIT`, `Cargo.toml`),
git sees no rename, because the source is still there, and gives every line
of `git/src/lib.rs` to the merge. Historica holds two files at that path
before the merge and knows which went where.

## Measured

This repository, imported again. Lines of `blame` dated as `git blame` dates
them: `git/src/export.rs` 11 of 1,344 before and 1,330 after;
`git/src/import.rs` 150 of 1,602 and 1,596. The merge that brought `git/` in
states 63 moves and no `add`. `log --path git/src/export.rs` shows 14
revisions. `check` reports nothing and the store writes back to the same
commit at `main`.

`a_history_merged_in_under_a_directory_keeps_its_files`, in
`tests/again.rs`, holds a file moved, one whose path the first parent also
holds, and one the merge changed, each to the identifier it had.

## Deferred

- **A store already imported.** Identity is stated in the merge revision, so
  a store converted before this keeps what it has, and only a fresh import
  gives the files their history back.
- **A file moved by a merge and also changed, outside a directory.** It has
  neither the bytes nor a directory to be found by.
