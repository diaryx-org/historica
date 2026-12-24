//! Historica's command-line front end.
//!
//! Decision 0003 calls this kind of work "interface work — owed to users, not
//! to correctness". The commands read the readable files and render them, and
//! what they write, the library writes.
//!
//! Nothing here decides anything the library has not decided already.

mod cli;
// Decision 0099: this program links no transport. What needs one is handed
// to `historica-fetch`, started from beside it.
#[cfg(feature = "http")]
#[path = "sibling.rs"]
mod transport;

fn main() -> std::process::ExitCode {
    cli::main()
}
