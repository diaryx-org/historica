# 0099 — The transport is a program beside this one

[0057](0057-the-stack-a-fetch-rides-on.md) links the platform's own HTTP
stack into the command line through `nyquest`, so that a fetch rides the
system's TLS roots, proxy configuration and update cadence. On Linux that
stack is libcurl, and it is a shared library with shared libraries of its
own. Linking it into `historica` means the loader finds and binds all of
them before `main` runs, for every command, and two commands in the whole
program make a request.

What that costs depends on the libcurl a build finds. Measured with
callgrind on `historica help`, which does nothing else:

| build                                   | shared objects | with the stack | without |
|-----------------------------------------|----------------|----------------|---------|
| nixpkgs' libcurl (HTTP/3, SSH, Kerberos) | 29             | 15.2M          | 0.4M    |
| the libcurl this machine's Forge links  | 8              | 4.7M           | 0.4M    |

Instructions executed. The first is the shape a distribution's libcurl has,
and there it was 5 ms of a 7 ms `help`. The second is about 1 ms. Either
way it is the whole of what `help` does, and no command but `fetch` and
`evict` gets anything for it.

## The decision

- **The package builds two programs, and `historica` links no transport.**
  `historica-fetch` is the same command line with `nyquest` linked into it.
  `cargo install historica-cli` installs both, as it installs every program
  a package has.

- **They are one source tree, and differ in one module.** A feature belongs
  to a package and not to a program, so nothing in `Cargo.toml` can say "this
  one without". What separates them is which files each root names.
  `src/fetch_main.rs` takes `cli/fetch.rs` and `cli/ahead.rs`, the only code
  that names `nyquest`, and calls them `transport`. `src/main.rs` takes
  `src/sibling.rs` under that name. Everything else is `cli/`, compiled into
  both, and it calls `crate::transport`. A program links the crates its code
  names, so one has the stack in it and the other does not.

- **`historica` starts `historica-fetch` for three things**: `fetch`,
  `evict`, and the content a command finds held elsewhere
  ([0089](0089-history-held-elsewhere.md)).
  The first two are handed over whole, as `historica-fetch --cache-dir <dir>
  -C <folder> fetch …`, and the code that program ends with is this one's.
  The third is `fetch-content <url> <digest>…`, a command neither usage text
  lists because no person types it: it fetches those digests, and on failure
  says why on stderr with nothing in front and exits 1. The caller opens the
  store again afterwards, as it did when the fetch was in-process.

- **The other program is the one beside this one.** It is looked for in the
  directory `historica` itself is in, and started by that path. 0057 refused
  to exec `curl` because "what that trusts is whichever file is first on
  `PATH`", and the program installed with this one is not found that way.
  Where nothing is beside it, the name is asked of `PATH`, which is
  [0072](0072-a-command-this-tool-does-not-have.md)'s spelling: it is what
  `historica fetch` would mean in a program with no `fetch` of its own.
  Where there is none anywhere, the command says which program is missing.

- **`-C` and the cache directory cross with the command.** The folder is
  passed as `-C`. The cache directory is passed as `--cache-dir`, already
  settled, so that the flag, the environment and the platform default mean
  one directory to both programs.

- **0057 stands.** The request is made by the same code through the same
  stack, and the `http` feature still decides whether there is a transport
  at all: without it neither `historica-fetch` nor `sibling.rs` is built, and
  `fetch` says so as it did.

## What it costs

**Two files to install.** A package manager that moves `historica` somewhere
alone has moved a program that cannot fetch, and it finds out when someone
fetches. The message names `historica-fetch`.

**A process per fetch.** A command that finds content held elsewhere starts
another program and opens the store twice, once before and once after. That
is against a network request, and it is the path 0089 already made the slow
one.

**Two programs that must agree.** They are built from one tree at one
version, and nothing checks at run time that the one beside is that one.
What crosses between them is a command line, an exit code and a line on
stderr, and `tests/sibling.rs` holds the first two.

**The unit tests are compiled into both.** `cli/` is in each program, so its
tests run twice.

## What this does not decide

**The stack on Apple and Windows.** `NSURLSession` and WinRT load with
frameworks a process may have loaded anyway, and nothing here measured them.
The split is the same on every platform because the source is.

**Whether `historica-git` and the tools like it should start it.** They use
the library's `Source` trait with a transport of their own, and still do.
