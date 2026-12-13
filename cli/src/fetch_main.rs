//! `historica-fetch`: the command line with the transport in it.
//!
//! Decision 0099. This is `historica` whole, and every command answers from
//! it as it does from that one. What differs is `transport`: here it is the
//! code that makes a request, through the platform's own HTTP stack (decision
//! 0057), and in `historica` it is the code that starts this program. So an
//! HTTP stack is loaded by the commands that use one and by no other.

#[path = "cli/ahead.rs"]
mod ahead;
mod cli;
#[path = "cli/fetch.rs"]
mod fetch;

mod transport {
    pub(crate) use crate::fetch::{content, evict, fetch};
}

fn main() -> std::process::ExitCode {
    cli::main()
}
