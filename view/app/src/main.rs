//! `historica view`: a repository's history, files and proposals, in a window
//! where there is a display to open one on, and in the terminal where there is
//! not, unless `--app` or `--tui` says otherwise.

use std::env;
use std::path::PathBuf;
use std::process::ExitCode;
use std::rc::Rc;

use historica_app::repo::Repository;
use historica_app::{Open, term, window};

const USAGE: &str = "\
usage: historica view [--app | --tui] [FOLDER]

Shows the repository in FOLDER, or in the nearest folder above it; the one
this is run in, unless FOLDER is given. Nothing is written to it.

      --app        in a window (where there is a display)
  -t, --tui        in the terminal (where there is none)
      --dump       print one 80x24 frame of the terminal's and quit
      --dump-html  the same, in its colours
      --at PAGE    with --dump, the page at an address: `/history`, `/files`
  -h, --help       print this
  -V, --version

Keys:
  j k, arrows      the next link, or scroll       Enter   open it
  h l, [ ]         back, forward                  Space   a screenful
  1 2 3 4          overview, files, history, proposals
  g G              the top, the bottom            r       read it again
  q                quit (in the terminal)";

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    App,
    Tui,
    Dump { html: bool },
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(why) => {
            eprintln!("historica view: {why}");
            ExitCode::FAILURE
        }
    }
}

fn run() -> Result<(), String> {
    let mut mode = None;
    let mut folder = None;
    let mut at = None;
    let mut args = env::args_os().skip(1);
    while let Some(arg) = args.next() {
        match arg.to_str() {
            Some("-h" | "--help") => {
                println!("{USAGE}");
                return Ok(());
            }
            Some("-V" | "--version") => {
                println!("historica-view {}", env!("CARGO_PKG_VERSION"));
                return Ok(());
            }
            Some("--app") => mode = Some(Mode::App),
            Some("-t" | "--tui") => mode = Some(Mode::Tui),
            Some("--dump") => mode = Some(Mode::Dump { html: false }),
            Some("--dump-html") => mode = Some(Mode::Dump { html: true }),
            Some("--at") => {
                let page = args.next().and_then(|page| page.into_string().ok());
                at = Some(page.ok_or("--at takes a page's address, such as `/history`")?);
            }
            Some(flag) if flag.starts_with('-') => {
                return Err(format!("no such option: {flag}\n\n{USAGE}"));
            }
            _ if folder.is_some() => return Err(format!("one folder at a time\n\n{USAGE}")),
            _ => folder = Some(PathBuf::from(arg)),
        }
    }
    let mode = mode.unwrap_or(match displayed() {
        true => Mode::App,
        false => Mode::Tui,
    });
    let repository = Repository::open(&folder.unwrap_or_default())?;
    let open = |cells| Open::new(repository, cells, true);
    match mode {
        Mode::App => window::run(open(false)),
        Mode::Tui => term::run(open(true)).map_err(|error| error.to_string())?,
        Mode::Dump { html } => print(open(true), at.as_deref(), html),
    }
    Ok(())
}

fn print(open: Rc<Open>, at: Option<&str>, html: bool) {
    let address = at.map(|at| format!("{}{at}", historica_app::LOCAL));
    let frame = term::frame(open, address.as_deref(), 80, 24);
    match html {
        true => print!("{}", frame.html()),
        false => print!("{}", frame.text()),
    }
}

/// Whether there is a display to open a window on.
fn displayed() -> bool {
    if cfg!(any(target_os = "macos", target_os = "windows")) {
        return env::var_os("SSH_CONNECTION").is_none();
    }
    ["WAYLAND_DISPLAY", "DISPLAY"]
        .iter()
        .any(|name| env::var_os(name).is_some_and(|value| !value.is_empty()))
}
