//! The transport, in the program that links none.
//!
//! Decision 0099. `fetch`, `evict` and the content a command finds held
//! elsewhere (decision 0089) are the work of `historica-fetch`, which is this
//! command line with the platform's HTTP stack linked into it. This program
//! starts that one and reports what it said.
//!
//! It is looked for beside this program first, because the one installed with
//! this program is the one meant, and decision 0057 refused to let what a
//! fetch trusts be "whichever file is first on `PATH`". `PATH` is asked only
//! where nothing is beside it, which is decision 0072's spelling and no more
//! than `historica fetch` would have meant with no `fetch` in this program.

use std::path::Path;
use std::process::{Command, Stdio};

use historica::core::RevisionId;

use crate::cli::Failure;
use crate::cli::cache::{self, Store};

const PROGRAM: &str = "historica-fetch";

/// The other program, told where this one keeps its caches.
fn program() -> Command {
    let beside = std::env::current_exe()
        .ok()
        .and_then(|this| {
            Some(
                this.parent()?
                    .join(format!("{PROGRAM}{}", std::env::consts::EXE_SUFFIX)),
            )
        })
        .filter(|path| path.is_file());
    let mut command = match beside {
        Some(path) => Command::new(path),
        None => Command::new(PROGRAM),
    };
    if let Some(directory) = cache::base() {
        command.arg("--cache-dir").arg(directory);
    } else {
        command.arg("--no-cache");
    }
    command
}

/// Why the other program did not start.
fn unstarted(error: &std::io::Error) -> String {
    match error.kind() {
        std::io::ErrorKind::NotFound => format!(
            "asking a published copy for anything is the work of `{PROGRAM}`, \
             which is installed with this program, and none is beside it or \
             on $PATH"
        ),
        _ => format!("{PROGRAM}: {error}"),
    }
}

/// One command, handed over whole: its arguments, the directory `-C` named,
/// and back again the code it ended with.
fn handed(command: &str, base: &Path, rest: Vec<String>) -> Result<u8, Failure> {
    let status = program()
        .arg("-C")
        .arg(base)
        .arg(command)
        .args(rest)
        .status()
        .map_err(|error| Failure::error(unstarted(&error)))?;
    match status.code() {
        Some(code) => Ok(u8::try_from(code).unwrap_or(1)),
        None => Err(Failure::error(format!("{PROGRAM} was killed"))),
    }
}

pub fn fetch(base: &Path, rest: Vec<String>) -> Result<u8, Failure> {
    handed("fetch", base, rest)
}

pub fn evict(base: &Path, rest: Vec<String>) -> Result<u8, Failure> {
    handed("evict", base, rest)
}

/// The content a command needs, by digest, or why not.
///
/// The caller opens the store again afterwards, so what the other program
/// wrote is read from the files and nothing this process held is believed.
pub fn content(store: &mut Store, url: &str, digests: &[RevisionId]) -> Result<(), String> {
    let folder = store.root().parent().unwrap_or(store.root());
    let output = program()
        .arg("-C")
        .arg(folder)
        .arg("fetch-content")
        .arg(url)
        .args(digests.iter().map(ToString::to_string))
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .output()
        .map_err(|error| unstarted(&error))?;
    if output.status.success() {
        return Ok(());
    }
    Err(String::from_utf8_lossy(&output.stderr).trim().to_owned())
}
