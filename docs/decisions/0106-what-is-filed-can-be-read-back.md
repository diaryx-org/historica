# 0106 — What is filed can be read back

[0002](0002-revision-document.md) refuses a carriage return anywhere in a
revision document, so that one revision has one spelling. The parser held to
that. The writer did not: `historica record -m $'one\r\ntwo'` filed a revision
and reported success, and from then on the store did not open. `log`, `check`
and every other command stopped at that document, and there is no command that
takes one out.

historica-git reached the same place without anybody typing one. Git keeps a
commit's message as bytes, web forms send CRLF, and two repositories imported
cleanly into stores nothing could read.

That bridge also had to leave out a commit that changed no file, since
`record` refuses one, and move what stood on it.

## The decision

- **A message holding a carriage return is refused.** `record::check_message`
  says so before anything is planned, for `record`, `amend`, `squash`,
  `abandon` and `state`. The CLI asks before it carries out a `--move`, since
  a refusal that moved a file did something.

- **It is refused and not repaired.** A message is somebody's words, and a
  caller that has other bytes than it may file has to know. The one exception
  is a message written in an editor, where CRLF is how the editor ends a line
  and nobody chose it.

- **`Store::insert_at` reads a document back before it writes it.** A caller
  that builds a document itself does not go through `record`, and a field
  added later will have a rule of its own. The document is parsed, and one the
  parser refuses is `StoreError::Unwritable`, with nothing written.

- **`record::record_even_unchanged` writes a revision that states nothing
  about any file.** It is `record` in every other way. It is for work that
  already happened somewhere else: the revision still says who, when and why,
  and other work stands on it. `historica record` still refuses, because a
  person with nothing to record has made a mistake more often than a
  statement.

## Why the format did not change

Allowing a carriage return in a message would let two stores spell one message
two ways, which is what 0002 refused. And a store that held one would not open
in any release before it.

A revision that names no operation document is not new. A merge that needed no
help has always been one, so every reader already reads it.

## What it costs

One parse for each revision written. The document is in memory, and writing it
already hashes it and writes a file.

A store already holding such a revision still does not open. The message has
to be taken out by hand, or the store imported again.

## What holds this to its word

`tests/messages.rs`: each of the writers refuses, no file is written, and the
store still opens; and a revision that changed nothing is written where it is
asked for, the first of a history included, and `check` finds no error. In
`cli/tests/cli.rs`, a refused message leaves a `--move` undone, and an
editor's CRLF is recorded as LF.
