---
part_of: id:dx4hxn744/kv2bv2m
title: historica
contents:
- '[historica on diaryx.org](/www/index.md)'
- '[Audiences](/vocab/audiences.md)'
- '[Tasks](/docs/tasks/tasks.md)'
- '[Proposals](/docs/proposals/proposals.md)'
- '[Decisions](/docs/decisions/index.md)'
config: .config/prov.yaml
registry: registry.yaml
id: 1skvgz1
slug: historica
---
# Historica

Historica is an experiment in readable, convergent version control.

The repository format follows one non-negotiable rule:

> The readable files are the authority.

A person must be able to inspect the history, understand its relationships, and
recover stored content without decoding an opaque database or binary operation
log. Binary indexes and snapshots may eventually exist as disposable caches,
but deleting every cache must lose neither information nor meaning.

## What is here

A library and the command line built on it. Each module carries its own
argument in its rustdoc, and the choice behind it is written down in
[`docs/decisions/`](docs/decisions) rather than restated here.

| Module | What it is |
|---|---|
| `core` | immutable revisions naming their own digest, explicit parents and explicit supersession, so history is a Merkle DAG that merges by set union |
| `format` | the readable documents, parsed strictly enough that hashing the file is as trustworthy as hashing a canonical model |
| `tree` | the file set: files carry identifiers, paths hang off them, and there are no directories |
| `replay` | a file materialised from what was done to it, by arithmetic rather than interpretation |
| `merge` | concurrent branches merged by replaying the event graph, so nothing a merge needs is ever written down |
| `diff` | the writing half: what a revision did to a file, recorded from the folder as it stands |
| `record`, `working` | the writer, and the folder beside the store it is given |
| `fs` | persistence asked for rather than assumed, so a store can live somewhere `std::fs` cannot reach |
| `store` | the format as a folder a person can read, rearrange, and check with `shasum` |
| `conflict` | the view a person edits when two heads disagree |
| `revert` | one revision's work taken back out of the folder, keeping everything recorded since |
| `update`, `naming` | the folder made to hold a head, and the filenames both the writer and `arrange` produce |

The binary decides nothing the library has not: every answer a command gives is
one a caller can ask for directly.

Beside them, crates built on the library from outside it, each with its own
version. The first four have their own decisions and changelog, and each was
its own repository and moved here with its history:

| Directory | Crate | What it is |
|---|---|---|
| [`git/`](git) | `historica-git` | conversion between git repositories and historica stores |
| [`minisign/`](minisign) | `historica-minisign` | signed claims that vouch for a revision, and the keys a copy trusts |
| [`remark/`](remark) | `historica-remark` | a reader's remarks on a chain, and the layer that carries them back |
| [`view/`](view) | `historica-view` | a browser view of a store's history and the page a published copy is read through; in `view/hub`, a hub that serves one; and in `view/app`, the same pages in a window or a terminal |
| [`migrate/`](migrate) | `historica-migrate` | the steps that bring a store an earlier release wrote to the form this one reads, one version at a time; a library an app can call, and a command over it (not published) |

Each reaches only the library's public API, as any other caller would.
`historica git …` and `historica minisign …` run `historica-git` and
`historica-minisign` when they are on `PATH`.

### Where to read further

- **Why any of it is the way it is.**
  [`docs/decisions/index.md`](docs/decisions/index.md) lists every decision
  with a paragraph on what it settled and why. They are the authority; anything
  else here is a convenience.
- **What the commands do, and why they are that shape.**
  [`docs/cli.md`](docs/cli.md). `historica help` is the authority on what each
  one takes.
- **The documents themselves.**
  [`src/store/format.txt`](src/store/format.txt) is written for a person
  reading a store without this tool, and is copied into every store `init`
  makes.
- **The specification, executed.** [`tests/corpus/`](tests/corpus) is
  hand-written files — real histories, and invalid ones each refused for one
  stated reason. Its [README](tests/corpus/README.md) is the map.
- **The API.** `cargo doc --open`.
- **How it differs from git and the rest.**
  [`comparison.md`](comparison.md), which several decisions argue against by
  name.

## Installing

historica is published to crates.io as two packages, because the two have
different appetites. The command line is
[`historica-cli`](https://crates.io/crates/historica-cli):

```console
cargo install historica-cli
```

The program it installs is called `historica`. The library is
[`historica`](https://crates.io/crates/historica) — `historica = "1.0"` in a
`Cargo.toml` — and it holds everything: the binary decides nothing the library
has not, so every answer the commands give is one a caller can ask for
directly.

They are separate packages for one reason, which is what a library caller would
otherwise pay. `historica fetch` rides on the platform's own HTTP stack by
decision 0057, and while that lived behind a default feature of one package,
anyone writing `historica = "1.0"` compiled and linked WinRT, NSURLSession or
libcurl in order to build code they had no way to call. A seam a caller has to
know about is not a seam. So the transport sits in the package that has the
command, and depending on the library costs a library.

The command-line package installs a second program beside `historica`,
`historica-fetch`, by decision 0099. It is the same command line with that
HTTP stack linked into it, and `historica` starts it for `fetch`, `evict` and
content a command finds held elsewhere, so that no other command loads a
stack it does not use. A package that ships one ships both.

Both build on stable Rust 1.88 or newer, which is the floor the `msrv` job
holds them to, and both are MIT or Apache-2.0 at the reader's choice:
[`LICENSE-MIT`](LICENSE-MIT) and [`LICENSE-APACHE`](LICENSE-APACHE).

### What 1.0 promises

Two things, and they are not the same promise.

The **format** promises what decision 0047 spells on line one. A document
headed `historica` parses under the grammar this version reads, and 0004's
rule holds inside it: a reader's vocabulary only ever grows, so a document
written today still parses. A format that cannot keep that takes a new
spelling — `historica-2` — rather than a number, and the pre-1.0 spellings
`historica-v0` through `historica-v5` are refused by name and never reused.
This is the promise that would be expensive to retract, which is why it is the
one 1.0 was cut for.

A store a release before 1.0 wrote may hold a spelling 1.0 refuses, and the
library does not read it. [`historica-migrate`](migrate) copies such a store
forward, one form at a time, and says which revisions it renamed (decisions
0108 and 0109).

The **Rust API** promises ordinary semver, which before 1.0 it did not: a
change a caller would have to edit their own code for takes a 2.0, and the
smaller differences are written down as `Behavioural-change:` trailers, which
[`docs/CHANGELOG.md`](docs/CHANGELOG.md) collects under each release. That API
is also the whole of the plugin surface, by decision 0053: a tool built on
historica is an ordinary crate depending on it, and a fact the API does not
expose is a change to historica rather than a hole opened from outside.

Three things are outside both. A store's caches are disposable by decision
0003, kept outside it where the host says by decision 0078, and kept by the
host rather than the library by decision 0096. The `Cache` trait a host keeps
them through is API; what the command line writes in its cache directory is
nobody's interface — deleting it changes how long a command takes and nothing
else. The exact wording a command prints is not an
API, though what it has to say is, since a person reads it and 0021 makes that
a design constraint. And `xtask` is this repository's CI rather than a
published thing, which is what `publish = false` says.

## The command line

```console
$ historica init .
made a store at /home/adam/journal/history
$ historica log
nwlxsqot  4cf00b8c  (head)
    Adam Harris <adam@example.com>  2025-08-21T22:05:00-06:00
    dropped 1
    Withdraw the entry, keeping what it taught

mzvwutkl  d56419e5
    Adam Harris <adam@example.com>  2025-08-20T08:14:33-06:00
    moved 1  edited 1
    File the README under docs, and say what it covers

kxryzmor  55874ae7
    Adam Harris <adam@example.com>  2025-08-19T09:02:40-06:00
    edited 1
    Say why a path is not an identity

qpvuntsm  f23cda95
    Adam Harris <adam@example.com>  2025-08-19T00:47:11-06:00
    added 2
    Start a journal
$ historica files nwlxsqot
docs/README.md  swtlmnkqvzyrxopwstlnmkqv
$ historica cat nwlxsqot docs/README.md
# Notes

A journal kept in Historica, and the notes that came with it.
$ historica name main nwlxsqot
main -> change nwlxsqotvkzmuprysltnwxqk
$ historica name readme nwlxsqot docs/README.md
readme -> file swtlmnkqvzyrxopwstlnmkqv
$ historica cat nwlxsqot file:readme
# Notes

A journal kept in Historica, and the notes that came with it.
$ ls history/revisions
2025-08
$ ls history/revisions/2025-08
'2025-08-19 Start a journal.rev.txt'
'2025-08-19 Say why a path is not an identity.rev.txt'
'2025-08-20 File the README under docs, and say what it covers.rev.txt'
'2025-08-21 Withdraw the entry, keeping what it taught.rev.txt'
$ historica arrange
/home/adam/journal/history/revisions: 0 renamed, 4 already arranged
$ historica check
/home/adam/journal/history: nothing to report
```

`historica help` lists every command and what it takes.
[`docs/cli.md`](docs/cli.md) is why each one is that shape — including what a
target may be, how a path is told apart from a file identifier, and why `check`
separates the faults that mean a store contradicts itself from the notes that
never fail.

## Verified

Parts of the library are proved correct with
[Verus](https://github.com/verus-lang/verus), in place: the specifications sit
on the code that runs, and the proofs sit beside it in modules only Verus
compiles. An ordinary build sees none of it and gains no dependency.

- **The order of a document's operations.** What the parser admits is ordered
  pairwise, every operation against every one before it, and an operation is
  refused exactly when admitting it would break that
  ([`src/format/order.rs`](src/format/order.rs)).
- **Replay.** `State::applied`, which every materialised file passes through,
  replays a document exactly when nothing is a cause to refuse it, and then
  to exactly the file its operations describe, read position by position
  against the parent; every refusal names a cause that holds
  ([`src/replay.rs`](src/replay.rs)).
- **Reading through a redaction.** What a reader consumes for a document that
  forgetting documents stand in for is that document with each item forgotten
  exactly where one of them of its shape forgets it. Decision 0014's laws are
  proved of that: the order they arrive in and how often do not matter, more
  of them only forget more, and they destroy text without ever writing any.
  Proved for both grammars: an operation document's
  ([`src/format/operations.rs`](src/format/operations.rs)) and a
  resolution's, whose `keep`s stand as they are
  ([`src/format/resolution.rs`](src/format/resolution.rs)).
- **Merging.** The walk that merges concurrent work builds exactly the tree
  its model describes, one revision at a time, refuses exactly where the model
  refuses, and reads the merged file out of it as the model does; the model's
  theorem is that any two causal orders of one history merge to the same file,
  or both refuse. What that asks of the history is proved too: the ancestry
  the walk is handed is exactly reachability along parent edges, and the
  order it walks puts every revision after its parents
  ([`src/merge.rs`](src/merge.rs), [`src/ancestry.rs`](src/ancestry.rs)).
  A history with nothing concurrent in it takes a fast path that edits a
  list of lines and builds no tree; it is proved to read the same lines as
  the walk, each with the revision that wrote it, or to refuse alike.

What the proofs take on trust beyond Verus is in one file,
[`src/trusted.rs`](src/trusted.rs) — today, that SHA-256 is a function — and a
test fails if anything elsewhere in `src/` asks for more. [Decision 0076](docs/decisions/0076-proofs-on-the-code-that-runs.md)
is how this is arranged and what it costs. To check the proofs:

```console
cargo xtask proofs     # fetches the pinned Verus release once, then verifies
```

## Decisions

Choices that constrain later work are written down as they are made.
[`docs/decisions/index.md`](docs/decisions/index.md) lists every one of them
with a paragraph on what it decided and why, and
[`docs/loro.md`](docs/loro.md) is the initial Loro evaluation and the
conditions that would reverse it.

## Development

CI is a list rather than a YAML file. Every job the workflow runs is one
entry in the `job` list in `.config/ship.figl`, and [`ship ci`][ship] runs all
of them locally, in the same order, against the same commands; a job that is
more than a command is a `cargo xtask` task the entry runs:

```console
ship ci --list         # what the jobs are
ship ci                # all of them: fmt, clippy, doc, test, bare, wasi, msrv, proofs
ship ci clippy         # or one
```

[ship]: https://github.com/diaryx-org/ship

Which is to say the underlying commands are still the underlying commands:

```console
cargo fmt --all --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test
```

The conformance suite searches randomly from a seed, and `cargo test` runs it
at a fixed one so that two runs are the same run. `cargo xtask test` rotates it
and echoes what it chose, so that CI looks somewhere new each time and a red run
can still be made red again:

```console
HISTORICA_CONFORMANCE_SEED=0x0007c04f0000f00d cargo test --test conformance
```

A failure prints that line for you, along with the failing round shrunk to the
fewest replicas and actions that still reproduce it.

Two more searches run the same way. `tests/simulation.rs` is replicas that
meet only by copying files — any order, partway, never deleting — doing every
kind of work between copies, and it holds each one after every step to
`check`, to its cache changing nothing, to forgotten text staying forgotten,
and to agreeing with any replica holding the same files.
`HISTORICA_SIMULATION_SEED` replays it. `tests/strict.rs` feeds every parser
mutated corpus files and holds it to decision 0004: what is accepted writes
back byte for byte, and what is refused says why. A failure there prints the
`BOLERO_RANDOM_SEED` that replays it. Both run for seconds under `cargo test`;
to search for longer:

```console
cargo xtask soak                                  # many more rounds, a minute a parser
cargo xtask fuzz a_revision_document_is_read_as_written   # coverage-guided; nightly and cargo-bolero
```

The corpus checks with tools that are already installed, which is the claim the
format exists to make — every directory under `tests/corpus/` carries a
`MANIFEST`, and [its README](tests/corpus/README.md) says what each one pins:

```console
for d in tests/corpus/*/; do (cd "$d" && shasum -a 256 -c MANIFEST); done
```

### Measuring performance

Run the same workload with 1,000 files and 100 single-file edits:

```console
cargo xtask bench --git files=1000 revisions=100 edits=1 lines=3 runs=5
cargo xtask bench --git --no-cache files=1000 revisions=100 edits=1 lines=3 runs=5
```

The first command measures reads with Historica's cache disabled, empty,
and warm. It compares warm reads with Git. The second disables Historica's
persistent cache throughout, including during capture. Git keeps its index
and both programs use the operating system's normal page cache. The benchmark
reports the fastest samples. Edit time is the fastest edit across revisions.

You can also pass `--no-cache` to the Historica CLI. This skips cached reads
and writes, including remembered remote addresses. Commands such as `forget`
still remove previously cached copies.

### Releasing

A release is a tag, the GitHub release cut from it, and a `cargo publish` run by
hand. `ship` does the mechanical half — bump the version, regenerate the
changelog's unreleased region into a section under the new version, commit both,
tag — and stops there:

```console
ship changelog --write   # refresh the unreleased region
ship minor               # bump, cut, commit, tag — locally
ship minor --push
```

`ship` is the release tool historica and the other diaryx-org repositories all
cut releases with. It lives outside these repositories and is not on crates.io,
so it is a maintainer's tool rather than a contributor's: nothing in this
section is needed to build, test, or send a change. What makes historica
historica is [`.config/ship.figl`](.config/ship.figl) and nothing else. `as-is`
releases the version the tree already holds, for a bump committed earlier and
never tagged.

Without `--push` nothing leaves the machine, and the command prints the two
pushes it did not run. Nothing runs on the tag: the GitHub release is cut by
`ship` from the machine that pushed it — `ship github <tag>` is the same
step on its own, and it asks `ship notes` for the body rather than keeping
a second copy of the notes.

What the tag does not do is publish. crates.io is a separate `cargo publish` a
person runs, deliberately, because it is the only step here that cannot be taken
back: a GitHub release can be deleted and cut again, and a version number on
crates.io can never be reused, even after a yank.

`git/`, `minisign/` and `remark/` are released on their own, each at the
version in its own `Cargo.toml`, not at historica's, and tagged
`<crate>-v<version>` (`historica-git-v0.2.0`); historica and `cli/`, which
share `[workspace.package] version`, keep the plain `v<version>` tags. The tags
the three carried in their own repositories did not come with them, so the
first release of each from here is a bump, not `as-is`. `view/` is not
published and has no release.

The changelog's generated region needs [git-cliff]; `nix profile install
nixpkgs#git-cliff` or `cargo install git-cliff`. Its **Behavioural changes**
section is built from `Behavioural-change:` trailers on the commits themselves —
[`docs/CHANGELOG.md`](docs/CHANGELOG.md) says how to write one.

[git-cliff]: https://git-cliff.org
