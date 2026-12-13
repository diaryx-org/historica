//! Historica's command-line front end.
//!
//! Decision 0006 calls `init`, `check`, and `arrange` "the first commands
//! owed"; decision 0003 calls that kind of work "interface work — owed to
//! users, not to correctness". Everything here is that: the commands read the
//! readable files and render them, and the only ones that write are the three
//! whose writing is specified — `init` makes the layout, `arrange` renames
//! presentation, `name` moves a bookmark.
//!
//! Nothing here decides anything the library has not decided already. Where a
//! history is concurrent and merging is not built, the command says so in the
//! library's own words rather than picking an order.

mod cli;
// Decision 0099: this program links no transport. What needs one is handed
// to `historica-fetch`, started from beside it.
#[cfg(feature = "http")]
#[path = "sibling.rs"]
mod transport;

fn main() -> std::process::ExitCode {
    cli::main()
}
