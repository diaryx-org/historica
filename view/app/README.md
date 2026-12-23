# historica view

A repository's overview, files, history and proposals, in a window or a
terminal, read from its folder. Nothing is written to it.

```console
cd view/app
cargo run --release -- ~/some/repo           # a window, where there is a display
cargo run --release -- --tui ~/some/repo     # the terminal
```

The binary is `historica-view`. With it on `PATH`, `historica view` runs it,
in the repository it is run in. `--app` and `--tui` choose the window or the
terminal; without either, there is a window where there is a display to open
one on.

The page is read again when something is recorded. What is in the folder and
not yet recorded is not shown.

## Keys

| Key | Does |
|---|---|
| `j` `k`, `↓` `↑` | go to the next link in view, or scroll where there is none |
| `Enter` | open it, or fold a file of a diff |
| `h` `l`, `[` `]`, `Backspace`, Alt with `←` `→` | back, forward |
| `1` `2` `3` `4` | Overview, Files, History, Proposals |
| `Space`, `PageDown`, `PageUp` | a screenful |
| `g` `G`, `Home` `End` | the top, the bottom |
| `r`, `F5` | read the folder again |
| `q` | quit, in the terminal |

The mouse works in both.

## How it fits together

The pages are the hub's own components ([`../hub/app`](../hub/README.md)). The
hub answers an address from a store it opened from R2, and this from one it
opened from a folder, with the same `historica_hub_app::answer`; a page
changed for one is changed for both. `historica_hub_app::Workspace` puts them
under a bar with a way back, in place of a browser's.

[Blitz](https://github.com/diaryx-org/blitz), from diaryx-org's fork, lays the
page out. In a window `dioxus-native` draws it. In a terminal `blitz-tui`
paints it into character cells, where the revision graph is box-drawing
characters. It is arranged as
[flower](https://tangled.org/adammharris.com/flower) is.

| Path | What it is |
|---|---|
| `src/main.rs` | the command line |
| `src/repo.rs` | the store read from its folder, its pages by address, and the watch for changes |
| `src/lib.rs` | the page both hosts show |
| `src/keys.rs` | the keys, the same in both |
| `src/window.rs` | the window |
| `src/term.rs` | the terminal |
| `src/cells.css` | what a terminal's cells need of the pages' styles |
| `stack/` | features only, so that Blitz is built as Diaryx and kdbx build it |
| `tests/pages.rs` | a recorded repository, laid out and pressed |

`--dump` prints one 80 by 24 frame of the terminal's and quits, and `--at
/history` with it chooses the page:

```console
cargo run --release -- --dump --at /history ~/some/repo
```

This is a Cargo workspace of its own, like the hub, so that neither the
command line nor the hub resolves Blitz or wgpu. CI does not build it: check
it with `cargo test --release` and `cargo clippy --all-targets` here.
