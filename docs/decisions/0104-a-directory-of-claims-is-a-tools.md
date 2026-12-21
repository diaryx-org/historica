# 0104 — A directory of `claims/` is a tool's

[0053](0053-room-for-another-tool.md) lets a directory travel only when it is
in a table compiled into historica. A tool written after a release cannot have
one that release carries, and a second tool wanted one: historica-git files
signatures beside the revisions they belong to, and `export`, `receive` and
`fetch` left them behind.

## The decision

- **`claims/<tool>/` is that tool's.** It takes the name by writing it down
  where its own format is described, and files there as it likes. Nothing in
  historica changes: `claims/` is already walked whole, at any depth.

- **What it files there is what the class promises.** A file is never
  rewritten, and its name follows from its contents, so that two stores
  holding one name hold one file. A file that has to stay in one copy, or that
  changes, does not belong there.

- **Three names are spoken for.** Files directly in `claims/`, the months
  (`2026-08/`) and `heads/` are historica-minisign's, from before this.
  `git/` is historica-git's.

- **The registry stays two names long.** A line is added to it for a new
  travel class, not for a new tool.

## Why this is not the manifest 0053 refused

0053 refused a file in the store that declares how its directories travel,
since a store that arrived from somewhere else could then say what its reader
hands on. Nothing is declared here. How `claims/` travels is a constant in the
reader's own build, and all a store can do is put a file there, which it could
do already and which the reader already passed on. The choice to disclose is
made by the tool that writes the file, on the machine it is written on.

A line in the header block (0069) would be the same manifest, and every
release up to the one that learned it would refuse the store.

## What it costs

A tool that files where another does is stopped by nothing but this paragraph.
Every `export` carries every tool's files, less what
[0103](0103-a-claim-about-what-was-left-out-stays.md) holds back.
