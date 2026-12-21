//! Parsing a command line, and doing what it says.
//!
//! The argument grammar is small enough to read in one sitting, which is why
//! it is hand-written: a dependency here would be a dependency the format's
//! promise — that the files can be read with what is already installed —
//! never asked for.

use std::env;
use std::fmt;
use std::io::{self, Write as _};
use std::path::{Path, PathBuf};

use cache::Store;
use historica::format::Timestamp;
use historica::record::{Kinds, Restriction, survey};
use historica::store::{
    Bookmark, Content, Extent, Forgetting, HEADER_FILE, MutableConflict, Name, Placement,
    STORE_DIR, StoreError,
};
use historica::working::{Pattern, Rule, SKIPPED_DIR, Scope};
use historica::wrote::{self, Line, Statement};

mod arrange;
mod blame;
pub(crate) mod cache;
mod change_set;
mod diff;
#[cfg(feature = "dispatch")]
mod dispatch;
pub(crate) mod elsewhere;
mod export;
mod offer;
mod record;
pub(crate) mod render;
mod revert;
pub(crate) mod target;
mod update;

/// What `historica help` prints, and what a usage error prints after itself.
///
/// Three pieces rather than one string, because one command is only in some
/// builds: decision 0057 puts the transport behind a feature, and a usage text
/// that named a command this binary does not have would be the one line in it
/// that is not true.
pub fn usage() -> String {
    format!("{COMMANDS}{FETCHING}{REST}{DISPATCH}")
}

/// The `fetch` entry, in a build that has a transport.
#[cfg(feature = "http")]
const FETCHING: &str =
    "  fetch <url> [--join-unrelated] [--no-bytes] [--history] [--name <bookmark>]...
        [--fields]         take what a published copy holds and this store
                           lacks: the URL is the manifest `offer` wrote, and
                           every path in it resolves against the directory
                           that manifest sits in. adds history and stops —
                           `update` is the folder's catch-up. --no-bytes
                           leaves every file of bytes with the copy; --history
                           takes no content at all, and --name the content of
                           one line. a command that reads a file fetches the
                           content it lacks from the copy fetched from last
  fetch <url> <path>...    take the content of the files named, and nothing
                           else
  evict <url> <path>... [--dry-run]
                           let go of the bytes of the files named, from the
                           store and the folder, where the copy holds them
";

/// Nothing, in a build without one. Such a build fetches through the library's
/// `Source` trait, which is where a host that has its own transport brings it.
#[cfg(not(feature = "http"))]
const FETCHING: &str = "";

const COMMANDS: &str = "\
usage: historica [-C <dir>] [--cache-dir <dir> | --no-cache] <command> [<arguments>]

reading a store
  status [--onto <target>] [--merge <target>]
                           how the folder differs from what is recorded
  log [<target>|<from>..<to>] [--limit <count>] [--author <text>]
      [--grep <text>] [--since <when>] [--until <when>] [--path <path>]
      [--fields]
                           the history, newest first; the filters compose and
                           --limit counts what they left. a range covers what
                           <to> has behind it and <from> does not, which is
                           defined for two revisions the graph left concurrent
                           as readily as for two along a chain. --path follows
                           the file rather than the name, so a rename is not a
                           break in it, and a range reads it at <to>. --since
                           and --until are read in each revision's own offset,
                           and a bare `YYYY-MM-DD` is that whole day there.
                           --fields prints the same listing for something that
                           is not a person: a `historica-log-1` header, then
                           one line per revision of
                             <digest> <change> <when> <marks|-> <parent>...
                           spelled whole, single-spaced, nothing escaped
                           because no field can hold a space. what a person
                           wrote is not there — `show` prints the document it
                           lives in, byte for byte
  show <target> [<path>]   one document as stored: a revision, or what it
                           did to one file
  files <target>           the file set at a revision
  cat <target> <path>      one file's content at a revision
  diff [<target>] [<path>] [--onto <target>] [--color <when>]
                           what changed: the folder against the position,
                           or what a revision did. A rendering, not the
                           stored document — `show` is that. A rename
                           between two revisions is stated, because the
                           store recorded it; one in the folder is a drop
                           and an add, because the folder cannot see it.
                           <when> is `auto`, which colours a terminal and
                           nothing else, `always`, or `never`
  blame [<target>] <path> [--lines <first>..<last>]
                           who wrote each line: the change, the author, and
                           the day. Read from the operations rather than
                           guessed at, so a line keeps its author through a
                           rename and through a merge that did not touch it
  names                    the bookmarks, and what they point at
  skip                     the rules saying what history does not take

writing a store
  record [<path>...] [-m <message>]
                           record what the folder now says; with paths, only
                           what those say, the rest being left unlooked at
         [--onto <target>] [--merge <target>] [--move <old>=<new>]
         [--at <file>=<path>] [--accept <path>] [--bytes <path>]
         [--lines <path>] [--dry-run] [--fields]
                           --bytes and --lines say which kind a file being
                           added is, where the sniff — valid UTF-8 with no
                           NUL is lines — would answer otherwise. Only for a
                           file this records for the first time: a kind is
                           fixed when a file is added, and changing it later
                           is a drop and an add
  amend [<target>]         rewrite the head as the folder now stands
        [-m <message>] [--move <old>=<new>] [--dry-run] [--fields]
                           a revision work stands on takes -m and nothing
                           else: the folder states the head's content and
                           can state no other, so that is a reword, and what
                           stood on it is carried onto the new message
  merge [<target>...]      write what two lines of work say together:
                           what is named, and every head that is not
  update [<target>] [--dry-run]
                           make the folder hold a head: write what it
                           records, remove what it does not, touch nothing
                           unrecorded
  revert <target> [--parent <side>] [--dry-run]
                           take one revision's work back out of the folder,
                           keeping everything recorded since, and print the
                           `record` that writes the undoing down. A merge is
                           undone against the parent named, which is kept
  abandon <target> [--only] [-m <why>] [--dry-run] [--fields]
                           supersede this revision, and everything standing
                           on it, with a tombstone that says why. --only
                           abandons the one revision and carries what stood
                           on it onto the tombstone, so the work above
                           survives the work beneath it
  squash <base>..<tip> [-m <message>] [--dry-run] [--fields]
                           supersede the run between them with one revision
                           on the base that states what the tip holds. it
                           reads no folder, so work standing on the tip is
                           carried across, verbatim; with no -m the run's
                           own messages are kept, in order
  carry [<target>] [--onto <destination>] [--dry-run] [--fields]
                           restate work against a different parent. with no
                           --onto that parent is the rewrite the store
                           already holds, and with no target it repairs
                           every revision `check`'s note names: nothing is
                           stamped or minted, so two replicas repairing one
                           history write the same bytes. --onto is the same
                           restating with a person deciding, so the revision
                           named is stamped and the stack above it derives
                           from that
  prune [--dry-run] [--fields]
                           delete superseded revisions nothing stands on, and
                           content only they name, printing every file
  receive <dir> [--dry-run] [--join-unrelated] [--fields]
                           import immutable history from another local store
  export <dir> [<target>] [--files-only] [--dry-run]
                           write a fresh repository at <dir>: the folder as
                           <target> has it, and the history that leads there.
                           bookmarks and the cache stay here, the shared
                           rules travel and the private ones do not, and
                           nothing unrecorded or skipped can travel, because
                           the copy is assembled rather than mirrored.
                           compressing it is tar's job. --files-only writes
                           the same folder and no history under it, which is
                           for looking at a revision rather than working on
                           one, and wants an empty directory
  offer <dir> [--into <file>]
                           list the transferable files of a published copy, to
                           standard output, for a reader that cannot list the
                           directory it is fetching from: a kind, a digest,
                           what the entry forgets, and the path. writes
                           nothing — redirect it beside the copy, as
                           `offer.txt`, after the `export` that made it.
                           --into keeps a paged manifest at that file instead,
                           beside the copy: each run writes one page of what
                           changed, so a fetcher that was current reads the
                           manifest and that page rather than the whole listing
";

const REST: &str = "  change-set [list]        the change sets proposed here, newest first: a line
                           of work beside the history, waiting to be accepted
                           or declined
  change-set show <id>     one change set: what it proposes, its steps, and
                           what has been decided
  change-set propose [-m <title>] [--on <target>]
                           begin a change set on the head: an opening
                           revision that records nothing and carries the
                           title, under the bookmark change-sets/<id>.
                           record its steps with --onto change-sets/<id>
  change-set submit <id>   say it is finished, at the tip it has now
  change-set accept <id> [<merge>] [--tip <target>]
                           say which merge took it in. accepting is a merge
                           whose parents include the tip, so record that
                           first, with --merge change-sets/<id>. --tip is
                           the tip you reviewed, and a change set whose tip
                           has moved since is refused
  change-set decline <id> [-m <why>]
                           abandon it with one tombstone that says why
  forget <target> <path> [--lines <first>..<last>] [--dry-run] [--fields]
                           destroy those lines everywhere history quotes
                           them, leaving their shape; the file's paths,
                           authors, and times stay recorded. A file of bytes
                           has no lines to name: forget it without a span,
                           and its whole content goes
  identity <author>        say who you are, once, for every repository
  init [<dir>]             make a store in <dir>/history
  check [<dir>] [--complete]
                           read a store and report every fault; --complete
                           also fails when a head's history is not all here
  arrange [-n] [--refile]  rename revision files to readable ones, where they
                           sit: a folder you put a revision in is one you
                           meant. --refile moves them under `YYYY-MM/` too,
                           which is how a store written flat catches up
  name <bookmark> <target> [<path>] [--revision] [--private|--shared]
       [--fields]
                           point a bookmark at a change, pin a revision, or
                           name the file that <path> holds. --private keeps
                           the bookmark's own name out of an `export`; with
                           neither flag, a bookmark keeps the axis it has
  name --delete <bookmark> [--fields]
                           remove a bookmark. the label goes and nothing
                           recorded does — the work is still reached by
                           change ID or digest, and `prune` takes only
                           superseded revisions. local, like every deletion
                           here: a replica that still holds the name brings
                           it back on the next receive
  skip [--private] <path>... [--name <name>]
       [--glob <pattern> [--except <pattern>]...]
                           stop history taking a path, a directory, or a
                           name in which `*` is any run of characters.
                           --glob takes a gitignore pattern matched from the
                           root, `**/` for any depth, and each --except
                           narrows the --glob before it. --private keeps the
                           rule's own text out of an `export`; with no
                           arguments, print the rules

a <target> is `head`, a bookmark, a change ID, or a revision digest; the last
two may
be abbreviated to any unambiguous prefix, and their alphabets do not overlap,
so one argument accepts either. `log` also takes two of them as
`<from>..<to>`; a bookmark whose own name holds `..` is looked up whole first,
so it still names itself.

a <path> is a path, or `file:` and a file identifier or a file bookmark — an
identifier abbreviates to any prefix unique among the files at that revision.
`path:` says the rest is a path, for a file whose own name begins `file:`.

--fields on a writing command says where it wrote, for something that is not a
person: a `historica-wrote-1` header, then a line of
  revision <digest> | name <bookmark> | unname <bookmark> | gone <digest>
`revision` and `name` are now in `revisions/` and `names/`, `unname` is a
bookmark removed, and `gone` is a digest nothing is there under. digests are
spelled whole, and a name takes the rest of the line, so a reader splits once.
nothing a document says is restated — the digest is the pointer and the
document is one read away. having written nothing is the header and no lines,
which is what lets a wrapper do nothing at all, and it is what a command that
failed leaves behind too, with the exit code saying so. `--dry-run --fields` is
refused: a plan is not on disk.

what a command has read is kept outside the store, so the next one need not
read it again, in a directory per store below --cache-dir, or
$HISTORICA_CACHE_DIR, or $XDG_CACHE_HOME/historica, or ~/Library/Caches/historica
on macOS and ~/.cache/historica elsewhere. deleting any of it loses nothing.
--no-cache skips cache reads and writes. forgetting still removes cached copies.
";

/// The last paragraph, in a build that can reach a program beside this one.
///
/// Decision 0072. It says the rule rather than listing what this machine
/// happens to have installed: a listing would be a second answer that goes
/// stale between the printing and the typing, and `PATH` is already the thing
/// a person can read.
#[cfg(feature = "dispatch")]
const DISPATCH: &str = "
a word that is none of the above is looked for on $PATH as `historica-<word>`,
and run with the arguments as given, in the directory `-C` names. so
`historica git import` is `historica-git import`, and the tool answers for
itself. that is a spelling and not a plugin interface: such a tool is an
ordinary program that works by its own name, and this one neither registers
nor authorises it.
";

/// Nothing, in a build without a process to spawn — a wasi guest, where the
/// tools beside this one are reached by their own names or not at all.
#[cfg(not(feature = "dispatch"))]
const DISPATCH: &str = "";

/// Why a command stopped, and what the process should exit with.
///
/// A command that has already said its piece on stdout — `check`, which
/// reports faults rather than raising them — returns a code instead.
#[derive(Debug)]
pub struct Failure {
    message: Option<String>,
    code: u8,
    usage: bool,
}

impl Failure {
    /// Something went wrong: exit 1, having said why.
    pub fn error(message: impl fmt::Display) -> Self {
        Self {
            message: Some(message.to_string()),
            code: 1,
            usage: false,
        }
    }

    /// The command line itself was wrong: exit 2, and print the usage.
    pub fn usage(message: impl fmt::Display) -> Self {
        Self {
            message: Some(message.to_string()),
            code: 2,
            usage: true,
        }
    }

    /// What to print, if anything.
    pub fn message(&self) -> Option<&str> {
        self.message.as_deref()
    }

    /// Whether the usage text belongs after the message.
    pub fn wants_usage(&self) -> bool {
        self.usage
    }

    /// The process exit code.
    pub fn code(&self) -> u8 {
        self.code
    }
}

impl From<StoreError> for Failure {
    fn from(error: StoreError) -> Self {
        Self::error(error)
    }
}

/// Decision 0074: `--dry-run` and `--fields` together are refused.
///
/// A plan is not a claim the store can be held to — it describes a store that
/// does not exist yet, so every line of it is false at the moment it is
/// printed, and that is the one property the header promises. A machine
/// readable plan is a reasonable thing to want and is its own header.
fn no_statement_of_a_plan(command: &str, dry_run: bool, fields: bool) -> Result<(), Failure> {
    if dry_run && fields {
        return Err(Failure::usage(format!(
            "`{command} --dry-run --fields` is refused: `--fields` states what \
             is on disk, and a plan is not on disk. ask for one or the other"
        )));
    }
    Ok(())
}

/// Run one command line, returning the code to exit with.
pub fn run(arguments: impl IntoIterator<Item = String>) -> Result<u8, Failure> {
    let mut arguments = arguments.into_iter();
    let mut base: Option<PathBuf> = None;
    let mut disabled = false;
    let mut cache_dir: Option<PathBuf> = None;

    let command = loop {
        let Some(argument) = arguments.next() else {
            return printing(|out| out.write_all(usage().as_bytes()));
        };
        match argument.as_str() {
            "-C" => {
                let directory = arguments
                    .next()
                    .ok_or_else(|| Failure::usage("`-C` wants a directory"))?;
                base = Some(PathBuf::from(directory));
            }
            "--no-cache" => disabled = true,
            "--cache-dir" => {
                let directory = arguments
                    .next()
                    .ok_or_else(|| Failure::usage("`--cache-dir` wants a directory"))?;
                cache_dir = Some(PathBuf::from(directory));
            }
            "-h" | "--help" | "help" => {
                return printing(|out| out.write_all(usage().as_bytes()));
            }
            "-V" | "--version" => {
                return printing(|out| writeln!(out, "historica {}", env!("CARGO_PKG_VERSION")));
            }
            other if other.starts_with('-') => {
                return Err(Failure::usage(format!("`{other}` is not an option here")));
            }
            _ => break argument,
        }
    };

    let rest: Vec<String> = arguments.collect();
    if disabled && cache_dir.is_some() {
        return Err(Failure::usage("choose either --cache-dir or --no-cache"));
    }
    cache::init(cache_dir, disabled);
    // Decision 0074: a command asked for a statement leaves one behind even
    // when it stops. Asked here rather than in each command because the point
    // is to cover the paths a command has no answer for — an I/O failure part
    // way through applying a plan — and those are exactly the ones that never
    // reach the printing at the end of it.
    let stating = STATING.contains(&command.as_str()) && rest.iter().any(|word| word == "--fields");
    let base = match base {
        Some(directory) => directory,
        None => env::current_dir().map_err(|error| Failure::error(format!("$PWD: {error}")))?,
    };

    let done = match command.as_str() {
        "init" => init(&base, rest),
        "check" => check(&base, rest),
        "arrange" => arrange(&base, rest),
        "status" => status(&base, rest),
        "log" => log(&base, rest),
        "show" => show(&base, rest),
        "files" => files(&base, rest),
        "cat" => cat(&base, rest),
        "diff" => diff::diff_command(&base, rest),
        "blame" => blame::blame_command(&base, rest),
        "names" => names(&base, rest),
        "name" => name(&base, rest),
        "skip" => skip(&base, rest),
        "record" | "amend" | "abandon" | "squash" | "carry" => {
            let dry = rest.iter().any(|word| word == "--dry-run");
            let root = locate(&base)?;
            let done = match command.as_str() {
                "record" => record::record(&base, root, rest),
                "amend" => record::amend(root, rest),
                "abandon" => record::abandon(&base, root, rest),
                "squash" => record::squash(root, rest),
                _ => record::carry(root, rest),
            };
            if !dry && matches!(done, Ok(0)) {
                settle(&base);
            }
            done
        }
        "prune" => prune(&base, rest),
        "receive" => receive(&base, rest),
        "export" => export::export(&base, locate(&base)?, rest),
        "offer" => offer::offer(&base, rest),
        #[cfg(feature = "http")]
        "fetch" => crate::transport::fetch(&base, rest),
        // Decision 0099: not a command a person types, so not in the usage
        // text. It is what a command that finds content held elsewhere
        // asks of the program that has the transport.
        #[cfg(feature = "http")]
        "fetch-content" => fetch_content(&base, rest),
        #[cfg(feature = "http")]
        "evict" => crate::transport::evict(&base, rest),
        #[cfg(not(feature = "http"))]
        "evict" => Err(Failure::usage(
            "this build of historica has no transport in it, so it cannot ask \
             a copy whether it holds what `evict` would let go of",
        )),
        // Named rather than left to fall through, because "there is no `fetch`
        // command" would be true of this binary and false of historica.
        #[cfg(not(feature = "http"))]
        "fetch" => Err(Failure::usage(
            "this build of historica has no transport in it, so it has no \
             `fetch`. the library's `Source` trait is where a host brings its \
             own; without one, `export`, an archive, and `receive` are the way \
             a store travels",
        )),
        "forget" => forget(&base, rest),
        "merge" => record::merge(locate(&base)?, rest),
        "change-set" => change_set::change_set(&base, locate(&base)?, rest),
        "update" => update::update(locate(&base)?, rest),
        "revert" => revert::revert(locate(&base)?, rest),
        "identity" => record::set_identity(rest),
        // Decision 0072: a word this tool has no command for may still name a
        // program beside it. Dispatch reports the same "no such command" when
        // `PATH` has nothing to offer either, so a typo reads as a typo.
        #[cfg(feature = "dispatch")]
        other => dispatch::dispatch(other, &base, rest),
        #[cfg(not(feature = "dispatch"))]
        other => Err(Failure::usage(format!("there is no `{other}` command"))),
    };

    match done {
        // A usage error is a command line that was wrong, so nothing ran and
        // the pipeline is misconfigured rather than unlucky. Handing it a
        // well-formed statement of nothing would hide the typo behind a
        // wrapper that did its nothing and reported success.
        Err(failure) if stating && !failure.wants_usage() => {
            let _ = printing(|out| writeln!(out, "{}", wrote::HEADER));
            Err(failure)
        }
        done => done,
    }
}

/// What `main` is, in either program this package builds.
///
/// Decision 0099: `historica` and `historica-fetch` are one command line, and
/// differ in what [`crate::transport`] is. So the wording of a failure, and
/// the name it is said under, are the same from both.
pub fn main() -> std::process::ExitCode {
    use std::process::ExitCode;
    match run(env::args().skip(1)) {
        Ok(code) => ExitCode::from(code),
        Err(failure) => {
            if let Some(message) = failure.message() {
                eprintln!("historica: {message}");
            }
            if failure.wants_usage() {
                eprintln!();
                eprint!("{}", usage());
            }
            ExitCode::from(failure.code())
        }
    }
}

/// `fetch-content <url> <digest>...` — the content behind these digests, from
/// the copy at this URL.
///
/// Decision 0099. [`elsewhere`] asks this of the program beside it, which
/// reads the reason back from stderr, so a fetch that fails says why there
/// with nothing in front of it and the code says that it failed.
#[cfg(feature = "http")]
fn fetch_content(base: &Path, rest: Vec<String>) -> Result<u8, Failure> {
    let mut rest = rest.into_iter();
    let url = rest
        .next()
        .ok_or_else(|| Failure::usage("`fetch-content` wants a URL"))?;
    let digests = rest
        .map(|word| {
            word.parse::<historica::core::RevisionId>()
                .map_err(|_| Failure::usage(format!("`{word}` is not a digest")))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut store = cache::open(&locate(base)?)?;
    match crate::transport::content(&mut store, &url, &digests) {
        Ok(()) => Ok(0),
        Err(because) => {
            eprintln!("{because}");
            Ok(1)
        }
    }
}

/// The commands `--fields` states a written store for, decision 0074's roster.
///
/// `merge` is not among them: it reads the store and writes the folder, so
/// every statement it could make would be the empty one.
const STATING: [&str; 10] = [
    "record", "amend", "abandon", "squash", "carry", "prune", "forget", "name", "receive", "fetch",
];

/// `init [<dir>]` — write the layout decision 0006 settled on.
fn init(base: &Path, arguments: Vec<String>) -> Result<u8, Failure> {
    let mut arguments = arguments.into_iter();
    let directory = match arguments.next() {
        Some(path) => base.join(path),
        None => base.to_path_buf(),
    };
    if let Some(extra) = arguments.next() {
        return Err(Failure::usage(format!(
            "`init` takes one directory, and `{extra}` is a second"
        )));
    }

    let store = historica::store::Store::init(directory.join(STORE_DIR))?;
    let root = store
        .root()
        .canonicalize()
        .unwrap_or_else(|_| store.root().to_path_buf());
    printing(|out| writeln!(out, "made a store at {}", root.display()))
}

/// `check [<dir>]` — every fault at once, errors and notes kept apart.
fn check(base: &Path, arguments: Vec<String>) -> Result<u8, Failure> {
    let mut complete = false;
    let mut rest = Vec::new();
    for argument in arguments {
        match argument.as_str() {
            "--complete" => complete = true,
            other => rest.push(other.to_owned()),
        }
    }

    let mut rest = rest.into_iter();
    let root = match rest.next() {
        Some(path) => named(base, &path),
        None => located_for_check(base)?,
    };
    if let Some(extra) = rest.next() {
        return Err(Failure::usage(format!(
            "`check` takes one directory, and `{extra}` is a second"
        )));
    }

    let report = historica::store::Store::check(&root);
    // Canonical for the report's last line: `check .` should name the store,
    // not repeat the punctuation that found it.
    let shown = root.canonicalize().unwrap_or(root);
    printing(|out| render::report(out, &shown, &report, complete))?;
    // Decision 0006: notes never fail, so this can be run in anger without
    // teaching anyone to ignore it. `--complete` asks the second question —
    // whether delivery has finished — and only that question fails on a note.
    Ok(u8::from(
        !report.is_ok() || (complete && !report.is_complete()),
    ))
}

/// `arrange [-n] [--refile]` — advisory names, deterministically.
///
/// `--refile` is the only thing that overrules a person's own filing, which is
/// why it is a flag rather than the default: decision 0041 files a revision
/// under its month, and decision 0016 says a name — or a folder — that differs
/// is usually somebody arranging their own history.
fn arrange(base: &Path, arguments: Vec<String>) -> Result<u8, Failure> {
    let mut dry_run = false;
    let mut placement = Placement::Kept;
    let mut rest = Vec::new();
    for argument in arguments {
        match argument.as_str() {
            "-n" | "--dry-run" => dry_run = true,
            "--refile" => placement = Placement::Refiled,
            other => rest.push(other.to_owned()),
        }
    }
    if let Some(extra) = rest.first() {
        return Err(Failure::usage(format!(
            "`arrange` takes no arguments, and `{extra}` is one"
        )));
    }

    arrange::arrange(&locate(base)?, dry_run, placement)
}

/// `prune [--dry-run]` — the disk half of decision 0013.
///
/// Abandoning is the graph and pruning is disk. What may go is exactly what
/// [`Store::prunable`] names, and every file removed is printed, because
/// pruning is the undo history and the loss should be visible while it is
/// still one `cp` away from being reversed.
fn prune(base: &Path, arguments: Vec<String>) -> Result<u8, Failure> {
    let mut dry_run = false;
    let mut fields = false;
    for argument in arguments {
        match argument.as_str() {
            "-n" | "--dry-run" => dry_run = true,
            "--fields" => fields = true,
            other => {
                return Err(Failure::usage(format!(
                    "`{other}` is not an argument `prune` takes"
                )));
            }
        }
    }
    no_statement_of_a_plan("prune", dry_run, fields)?;

    let root = locate(base)?;
    // Decision 0013: prune refuses to run on a store `check` calls broken.
    // Deletion is the one act that must not be aimed by files that cannot be
    // trusted, and notes never fail here as they never fail anywhere.
    let report = historica::store::Store::check(&root);
    if !report.is_ok() {
        return Err(Failure::error(
            "this store does not pass `check`, and prune deletes nothing from \
             a store it cannot trust; `historica check` says what is wrong",
        ));
    }

    let mut store = cache::open(&root)?;
    let pruned = if dry_run {
        store.prunable()?
    } else {
        store.prune()?
    };

    if fields {
        // The three kinds of thing pruning destroys are three directories and
        // one line kind: `gone` is a digest nothing is there under, and a
        // caller checking is asking the same question of each.
        let statement: Statement = pruned
            .revisions
            .iter()
            .chain(&pruned.operations)
            .chain(&pruned.payloads)
            .map(|id| Line::Gone(*id))
            .collect();
        return printing(|out| render::wrote(out, &statement));
    }

    printing(|out| {
        if pruned.is_empty() {
            return writeln!(
                out,
                "nothing here is prunable: nothing superseded is unreferenced"
            );
        }
        let verb = if dry_run { "would remove" } else { "removed" };
        for file in &pruned.files {
            writeln!(out, "{verb} {STORE_DIR}/{}", file.display())?;
        }
        Ok(())
    })
}

/// `receive <dir> [--dry-run] [--join-unrelated]`.
///
/// Copying remains transport. Receiving is the content-aware union needed
/// after two copies have changed independently: immutable documents are added,
/// mutable disagreements stop the operation, and neither working copy moves.
fn receive(base: &Path, arguments: Vec<String>) -> Result<u8, Failure> {
    let mut dry_run = false;
    let mut fields = false;
    let mut join_unrelated = false;
    let mut source = None;
    for argument in arguments {
        match argument.as_str() {
            "-n" | "--dry-run" => dry_run = true,
            "--fields" => fields = true,
            "--join-unrelated" => join_unrelated = true,
            other if other.starts_with('-') => {
                return Err(Failure::usage(format!(
                    "`{other}` is not an argument `receive` takes"
                )));
            }
            other if source.is_none() => source = Some(other.to_owned()),
            other => {
                return Err(Failure::usage(format!(
                    "`receive` wants one source directory, not `{other}`"
                )));
            }
        }
    }
    no_statement_of_a_plan("receive", dry_run, fields)?;
    let source = source.ok_or_else(|| Failure::usage("`receive` wants a source directory"))?;
    let root = locate(base)?;
    let mut here = cache::open(&root)?;
    // Read and never written, and perhaps on a drive this machine sees once:
    // nothing is kept for it.
    let there = historica::store::Store::open(named(base, &source))?;

    if dry_run {
        let plan = here
            .receive_plan(&there, join_unrelated)
            .map_err(Failure::error)?;
        let conflicts = !plan.conflicts().is_empty();
        printing(|out| {
            writeln!(out, "would receive {} revisions", plan.revisions().len())?;
            writeln!(
                out,
                "would receive {} content documents",
                plan.documents().len()
            )?;
            writeln!(out, "would receive {} payloads", plan.payloads().len())?;
            // Decision 0062: the bookmark rather than the name, because a
            // plan now holds one both stores state and disagree the axis of,
            // and `would receive name main` where the receiver has `main`
            // would read as a contradiction.
            for (name, bookmark) in plan.names() {
                writeln!(out, "would receive bookmark {name} -> {bookmark}")?;
            }
            if !plan.skipped().is_empty() {
                writeln!(out, "would receive {} rules", plan.skipped().len())?;
            }
            // Decision 0053: a class, not a tool, so this says what these
            // files are rather than whose they are.
            if !plan.reserved().is_empty() {
                writeln!(
                    out,
                    "would receive {} files another tool wrote",
                    plan.reserved().len()
                )?;
            }
            if !plan.destroys().is_empty() {
                writeln!(
                    out,
                    "would destroy {} forgotten originals",
                    plan.destroys().len()
                )?;
            }
            for conflict in plan.conflicts() {
                match conflict {
                    MutableConflict::Name { name, here, there } => {
                        writeln!(
                            out,
                            "conflict: name {name} is {here} here and {there} there"
                        )?;
                    }
                }
            }
            Ok(())
        })?;
        return Ok(u8::from(conflicts));
    }

    let received = here
        .receive(&there, join_unrelated)
        .map_err(Failure::error)?;
    if fields {
        let mut statement = Statement::new();
        statement.extend(received.revisions.iter().map(|id| Line::Revision(*id)));
        statement.extend(received.names.iter().map(|name| Line::Name(name.clone())));
        return printing(|out| render::wrote(out, &statement));
    }

    printing(|out| {
        writeln!(out, "received {} revisions", received.revisions.len())?;
        writeln!(out, "received {} content documents", received.documents)?;
        writeln!(out, "received {} payloads", received.payloads)?;
        if !received.names.is_empty() {
            writeln!(out, "received {} bookmarks", received.names.len())?;
        }
        if received.skipped != 0 {
            writeln!(out, "received {} rules", received.skipped)?;
        }
        if received.reserved != 0 {
            writeln!(
                out,
                "received {} files another tool wrote",
                received.reserved
            )?;
        }
        if received.destroyed != 0 {
            writeln!(out, "destroyed {} forgotten originals", received.destroyed)?;
        }
        Ok(())
    })
}

/// `forget <target> <path> [--lines <first>..<last>] [--dry-run]`.
///
/// Decision 0014: destroy the payload, preserve the shape. The span is
/// resolved at the named revision and every document quoting those items is
/// rewritten as a forgetting document — which is why there is no `-m` here:
/// the reason for a redaction is usually the redacted thing.
///
/// Decision 0066 makes `--lines` the spelling for a file that has lines,
/// rather than the spelling for forgetting. A file of bytes has one extent
/// and no way to name part of it, so the command that destroys it names no
/// span — and which of the two a path is was decided when it was added, so
/// nothing has to be told twice.
fn forget(base: &Path, arguments: Vec<String>) -> Result<u8, Failure> {
    let mut lines: Option<String> = None;
    let mut dry_run = false;
    let mut fields = false;
    let mut rest: Vec<String> = Vec::new();
    let mut arguments = arguments.into_iter();
    while let Some(argument) = arguments.next() {
        match argument.as_str() {
            "--lines" => {
                lines = Some(arguments.next().ok_or_else(|| {
                    Failure::usage("`--lines` wants a span, as `<first>..<last>`")
                })?);
            }
            "-n" | "--dry-run" => dry_run = true,
            "--fields" => fields = true,
            other if other.starts_with('-') => {
                return Err(Failure::usage(format!(
                    "`{other}` is not an argument `forget` takes"
                )));
            }
            other => rest.push(other.to_owned()),
        }
    }
    no_statement_of_a_plan("forget", dry_run, fields)?;
    let mut rest = rest.into_iter();
    let spelling = rest
        .next()
        .ok_or_else(|| Failure::usage("`forget` wants a revision to read the span at"))?;
    let path = rest
        .next()
        .ok_or_else(|| Failure::usage("`forget` wants a path"))?;
    if let Some(extra) = rest.next() {
        return Err(Failure::usage(format!(
            "`forget` takes a target and one path, and `{extra}` is a third argument"
        )));
    }
    // No span is the whole of a file of bytes, and the wrong request for a
    // file of lines — which the store refuses by name, since it is the store
    // that knows which kind the path is.
    let extent = match lines {
        Some(lines) => {
            let (first, last) = span(&lines)?;
            Extent::Lines { first, last }
        }
        None => Extent::Whole,
    };

    let mut store = open(base)?;
    let revision = target::resolve(&store, &spelling)?;
    let file = target::file_in(&store, &revision, &path)?;
    let forgetting = Forgetting {
        revision,
        file,
        extent,
    };

    let plan = if dry_run {
        store.forget_plan(&forgetting)
    } else {
        store.forget(&forgetting)
    }
    .map_err(Failure::error)?;

    if fields {
        // The stand-ins are documents in `operations/`, which this vocabulary
        // has no kind for and 0074 does not owe one: what a caller reacting to
        // a redaction needs is which digests stopped being readable.
        let statement: Statement = plan.targets.iter().map(|id| Line::Gone(*id)).collect();
        return printing(|out| render::wrote(out, &statement));
    }

    printing(|out| {
        // Decision 0023: an amendment restates its predecessor's text under
        // items of its own, so what this destroys at the amendment is still
        // shown by the revision it superseded. Said whether or not anything
        // was destroyed here, since forgetting at the head again is how a
        // person would check.
        for predecessor in &plan.superseded {
            writeln!(
                out,
                "{} still holds that text: this revision supersedes it, and \
                 it keeps its own copy until it is forgotten there too or \
                 `prune` takes it",
                predecessor.abbreviate(12)
            )?;
        }
        if plan.is_empty() {
            return match extent {
                Extent::Lines { .. } => writeln!(
                    out,
                    "those lines are already forgotten everywhere they are quoted"
                ),
                // Every quote of a payload is its digest, so destroying the
                // one file it is covered all of them at once.
                Extent::Whole => writeln!(out, "those bytes are already forgotten"),
            };
        }
        let (wrote, destroyed) = if dry_run {
            ("would write", "would destroy")
        } else {
            ("wrote", "destroyed")
        };
        for document in &plan.writes {
            writeln!(
                out,
                "{wrote} a forgetting document for {}",
                document
                    .forgets()
                    .expect("a stand-in names its target")
                    .abbreviate(12)
            )?;
        }
        for file in &plan.destroys {
            writeln!(out, "{destroyed} {STORE_DIR}/{}", file.display())?;
        }
        // Decision 0066: a file of bytes is replaced whole, so each version
        // of it is its own payload — and a person who thinks they have
        // forgotten the photograph has forgotten one of them.
        if !plan.elsewhere.is_empty() {
            writeln!(
                out,
                "this file holds {} other version{} elsewhere in its history, \
                 each forgotten on its own",
                plan.elsewhere.len(),
                if plan.elsewhere.len() == 1 { "" } else { "s" }
            )?;
        }
        // Decision 0014's "what forgetting cannot hide", said where the
        // person is: a tool that implied otherwise would be worse than one
        // that says nothing.
        match extent {
            Extent::Lines { .. } => writeln!(
                out,
                "the shape and place of those lines, and the revisions around \
                 them, are still recorded; only the text is destroyed — and \
                 only on this replica until the forgetting documents sync"
            ),
            Extent::Whole => writeln!(
                out,
                "the file's name, its length, and the revisions around it are \
                 still recorded; only the content is destroyed — and only on \
                 this replica until the forgetting document syncs"
            ),
        }
    })
}

/// A span of lines, as `--lines` spells it.
pub(super) fn span(spelled: &str) -> Result<(usize, usize), Failure> {
    let malformed = || Failure::usage("a span is `<first>..<last>`, or one line number");
    match spelled.split_once("..") {
        Some((first, last)) => Ok((
            first.parse().map_err(|_| malformed())?,
            last.parse().map_err(|_| malformed())?,
        )),
        None => {
            let line: usize = spelled.parse().map_err(|_| malformed())?;
            Ok((line, line))
        }
    }
}

/// `status [--onto <target>] [--merge <target>]` — the folder against the store.
///
/// Decision 0015. Reads the folder and the store, writes nothing, and mints
/// nothing: two runs over an unchanged folder print the same bytes.
fn status(base: &Path, arguments: Vec<String>) -> Result<u8, Failure> {
    let mut onto: Option<String> = None;
    let mut joining: Vec<String> = Vec::new();

    let mut arguments = arguments.into_iter();
    while let Some(argument) = arguments.next() {
        let mut value = |flag: &str| {
            arguments
                .next()
                .ok_or_else(|| Failure::usage(format!("`{flag}` wants a value")))
        };
        match argument.as_str() {
            "--onto" => onto = Some(value("--onto")?),
            "--merge" => joining.push(value("--merge")?),
            other => {
                return Err(Failure::usage(format!(
                    "`{other}` is not an argument `status` takes"
                )));
            }
        }
    }

    let root = locate(base)?;
    let mut store = cache::open(&root)?;
    let repository = root
        .parent()
        .ok_or_else(|| Failure::error("this store has no repository around it"))?
        .to_path_buf();

    // Decision 0011: a rename is stated, and status states nothing, so a
    // folder somebody typed `mv` in shows an `added` and a `dropped` — and the
    // suggestion beside them is where the survey says it noticed.
    let parents = target::parents(&store, onto.as_deref(), &joining)?;
    let working = elsewhere::read_folder(&mut store, &repository, &parents, None)?;
    // The whole folder: `status` says how the folder and the store differ, and
    // a report of some of that difference is a report a person has to
    // remember the shape of.
    let surveyed = survey(
        &store,
        &working,
        &parents,
        &[],
        &[],
        &Restriction::Everything,
        // Decision 0017: `status` describes a folder rather than recording
        // it, and what a file *would* be recorded as is the sniff's answer
        // until somebody says otherwise on the command that records.
        &Kinds::default(),
    )
    .map_err(Failure::error)?;

    let printed = printing(|out| render::status(out, &store, &parents, &surveyed));
    // The process ends here, and what these hold is returned with it:
    // handing each allocation back first was a twentieth of the command.
    std::mem::forget((store, working, surveyed));
    printed
}

/// `log [<target>|<from>..<to>]` — the graph, newest first, and what to leave
/// out of it.
///
/// The filters compose by keeping only what satisfies all of them, and
/// `--limit` counts what they left rather than what they were given: a limit
/// applied first would silently mean "of the newest N revisions, the ones that
/// match", which is a different question and never the one asked.
///
/// Decision 0063 puts a range in the same argument position, because it
/// answers the same question about a smaller part of the graph. The filters
/// compose with it as they compose with each other.
fn log(base: &Path, arguments: Vec<String>) -> Result<u8, Failure> {
    let store = open(base)?;
    let mut spelling: Option<String> = None;
    let mut path: Option<String> = None;
    let mut fields = false;
    let mut filter = render::Filter::default();

    let mut arguments = arguments.into_iter();
    while let Some(argument) = arguments.next() {
        let mut value = |flag: &str| {
            arguments
                .next()
                .ok_or_else(|| Failure::usage(format!("`{flag}` wants a value")))
        };
        match argument.as_str() {
            "--limit" => {
                let count = value("--limit")?;
                filter.limit = Some(count.parse().map_err(|_| {
                    Failure::usage(format!(
                        "`--limit` wants how many entries to stop after, and \
                         `{count}` is not a count"
                    ))
                })?);
            }
            "--author" => filter.author = Some(value("--author")?),
            "--grep" => filter.grep = Some(value("--grep")?),
            "--since" => filter.since = Some(bound("--since", &value("--since")?, "00:00:00")?),
            "--until" => filter.until = Some(bound("--until", &value("--until")?, "23:59:59")?),
            "--path" => path = Some(value("--path")?),
            "--fields" => fields = true,
            other if other.starts_with('-') => {
                return Err(Failure::usage(format!(
                    "`{other}` is not an argument `log` takes"
                )));
            }
            other if spelling.is_none() => spelling = Some(other.to_owned()),
            other => {
                return Err(Failure::usage(format!(
                    "`log` takes one target or one range, and `{other}` is a \
                     second"
                )));
            }
        }
    }

    let reach = match &spelling {
        Some(spelling) => Some(target::reach(&store, spelling)?),
        None => None,
    };
    if let Some(path) = &path {
        // Decision 0008: a path is a fact about a file rather than the file's
        // name, so what a person typed is read once, at one revision, and the
        // file it named is what the log then follows — through the `move` that
        // renamed it as readily as through the edits either side.
        let at = read_at(&store, position(reach.as_ref()), path)?;
        filter.file = Some(target::file_in(&store, &at, path)?);
    }

    let shown = render::shown(&store, reach.as_ref());
    // Decision 0064: every sentence below is written for a person, and a
    // caller splitting lines into fields would meet one where it expected a
    // revision. The machine reading says the same thing by having a header
    // and no lines under it.
    if shown.is_empty() && !fields {
        // An empty range is an answer rather than a fault, and a different
        // answer from an empty store: it says the work asked about is already
        // behind the revision it was held up against.
        let said = match &reach {
            Some(target::Reach::Between { from, to }) => format!(
                "{} holds nothing {} does not",
                target::spelled(&store, to),
                target::spelled(&store, from)
            ),
            _ => "no revisions here yet".to_owned(),
        };
        return printing(|out| writeln!(out, "{said}"));
    }

    // Decision 0061: an author, a moment and a message all live in the part of
    // a document that opening the store no longer reads, so `log` is where
    // they are parsed. Every document it reaches is held to the parser here,
    // before a byte is printed — a history rendered with a revision quietly
    // missing from it would be the tool disagreeing with the files. What it
    // reaches is what it prints and what it tested to choose them, so a limit
    // is also a limit on the parsing.
    let chosen = render::chosen(&store, &shown, &filter)?;
    if fields {
        return printing(|out| render::fields(out, &store, &chosen));
    }
    printing(|out| render::log(out, &store, &chosen, &filter))
}

/// The revision a target argument names, where it named one at all.
///
/// A range names a position at its far end. That is the end a `--path` is
/// read at, and the choice is the same one [`read_at`] makes for a lone
/// target: the file a person typed the name of is the file it is now.
fn position(reach: Option<&target::Reach>) -> Option<historica::core::RevisionId> {
    match reach {
        None => None,
        Some(target::Reach::From(id)) => Some(*id),
        Some(target::Reach::Between { to, .. }) => Some(*to),
    }
}

/// The revision a `--path` value is read at.
///
/// The revision `log` was given, and the head where it was given none, which is
/// the position every other command works from. Where there are several heads
/// there is no such position, and inventing one would mean answering about a
/// line of work nobody named.
fn read_at(
    store: &Store,
    from: Option<historica::core::RevisionId>,
    path: &str,
) -> Result<historica::core::RevisionId, Failure> {
    if let Some(id) = from {
        return Ok(id);
    }
    let found = target::following(store)?.heads(store);
    let heads = found.heads;
    match heads.len() {
        0 => Err(Failure::error("this store holds no revisions yet")),
        1 => Ok(heads.into_iter().next().expect("one head")),
        several => Err(Failure::error(format!(
            "this store has {several} heads, so there is no one place to read \
             `{path}` at; say which revision to read it at, as \
             `historica log <target> --path {path}`:\n{}",
            target::described_with_held(store, &heads, &found.held)
        ))),
    }
}

/// The wall clock a `--since` or `--until` value bounds.
///
/// The format keeps the offset each author was in and decision 0002 keeps
/// timestamps out of identity, causality, and ordering alike, so there is no
/// shared instant here for a bound to name. What a bound compares against is
/// therefore the date and time the author read, in their own offset — and a
/// bare date is that whole day there, which is why the two flags fill in a
/// different time of day for one.
fn bound(flag: &str, value: &str, time: &str) -> Result<String, Failure> {
    if let Ok(timestamp) = value.parse::<Timestamp>() {
        return Ok(render::wall(timestamp.as_str()).to_owned());
    }
    // Held to being a real date by the parser that already knows about leap
    // years, with an offset supplied only to give it something to check.
    if format!("{value}T00:00:00+00:00")
        .parse::<Timestamp>()
        .is_ok()
    {
        return Ok(format!("{value}T{time}"));
    }
    Err(Failure::usage(format!(
        "`{flag}` wants a date, as `YYYY-MM-DD`, or a whole time, as \
         `YYYY-MM-DDThh:mm:ss±hh:mm`; `{value}` is neither"
    )))
}

/// `show <target> [<path>]` — a stored document, byte for byte.
fn show(base: &Path, arguments: Vec<String>) -> Result<u8, Failure> {
    let store = open(base)?;
    let mut arguments = arguments.into_iter();
    let spelling = arguments
        .next()
        .ok_or_else(|| Failure::usage("`show` wants a target"))?;
    let path = arguments.next();
    if let Some(extra) = arguments.next() {
        return Err(Failure::usage(format!(
            "`show` takes a target and one path, and `{extra}` is a third argument"
        )));
    }

    let id = target::resolve(&store, &spelling)?;
    let document = store
        .get(&id)?
        .ok_or_else(|| Failure::error(format!("this store does not hold the revision {id}")))?;

    let document_bytes = match path {
        None => document.write(),
        Some(path) => {
            let file = target::file_in(&store, &id, &path)?;
            // Decision 0017 gives a revision three ways to say what one file
            // holds, and `show` prints whichever it used, byte for byte,
            // because the readable file is the authority.
            if let Some(named) = document.edited.get(&file) {
                // Decision 0032: an `edit` line names either grammar, and
                // `show` prints what is stored — so it asks which grammar
                // rather than assuming the older one. A merge is exactly
                // where a person most wants the stored bytes.
                match store.body(named).map_err(Failure::error)? {
                    Some(body) => body.write(),
                    // Decision 0014: the bytes were destroyed, and what is
                    // stored — and printed, byte for byte — is what stands
                    // in for them.
                    None => stands_in(&store, named)?.ok_or_else(|| {
                        Failure::error(format!(
                            "{} names the content document {named}, \
                             which this store does not hold yet",
                            id.abbreviate(12)
                        ))
                    })?,
                }
            } else if let Some(payload) = document
                .text
                .get(&file)
                .or_else(|| document.bytes.get(&file))
            {
                // Decision 0067: printed straight out of the store's own file,
                // in pieces, because a payload is the one thing `show` prints
                // that has no bound on its size. Nothing is buffered, and
                // nothing is printed until the file has hashed to the digest
                // this revision names.
                if print_payload(&store, payload)? {
                    return Ok(0);
                }
                stands_in(&store, payload)?.ok_or_else(|| {
                    Failure::error(format!(
                        "{} names the content {payload}, \
                         which this store does not hold yet",
                        id.abbreviate(12)
                    ))
                })?
            } else {
                return Err(Failure::error(format!(
                    "{} said nothing about {path}; `show {spelling}` lists what it did",
                    id.abbreviate(12)
                )));
            }
        }
    };

    printing(|out| out.write_all(&document_bytes))
}

/// Print one payload byte for byte, without holding it.
///
/// Decision 0067. `false` means this store has not been delivered those bytes,
/// and nothing was printed; the caller says so in the words its own command
/// wants. Verified before a byte leaves, because [`Store::payload_in_pieces`]
/// finds the file by hashing it.
fn print_payload(store: &Store, payload: &historica::core::RevisionId) -> Result<bool, Failure> {
    let mut held = false;
    let mut refused = None;
    printing(|out| {
        match store.payload_in_pieces(payload, &mut |piece| out.write_all(piece)) {
            Ok(found) => {
                held = found;
                Ok(())
            }
            // A pipe that closed is `printing`'s own answer, so it is handed
            // back as the failure it started as.
            Err(StoreError::Io { error, .. }) => Err(error),
            Err(error) => {
                refused = Some(error);
                Ok(())
            }
        }
    })?;
    if let Some(error) = refused {
        return Err(Failure::error(error));
    }
    Ok(held)
}

/// The stored bytes of whatever stands in for a destroyed document.
///
/// Several forgetting documents may name one digest — replicas redact
/// independently — and each is a real file of the store, so each is printed.
fn stands_in(
    store: &Store,
    target: &historica::core::RevisionId,
) -> Result<Option<Vec<u8>>, Failure> {
    // Either grammar, because a resolution's minted items are destroyed by a
    // stand-in written as a resolution — decision 0032's second grammar
    // reaching 0014, and a stand-in has the shape of what it stands in for.
    let mut bytes: Vec<u8> = Vec::new();
    for document in store.forgetting(target).map_err(Failure::error)? {
        bytes.extend(document.write());
    }
    for document in store
        .forgetting_resolution(target)
        .map_err(Failure::error)?
    {
        bytes.extend(document.write());
    }
    // And decision 0066's third: a payload's bytes are destroyed whole, and
    // what stands where they were is two headers.
    if let Some(document) = store.forgotten_payload(target).map_err(Failure::error)? {
        bytes.extend(document.write());
    }
    if bytes.is_empty() {
        return Ok(None);
    }
    Ok(Some(bytes))
}

/// `files <target>` — the file set, which is what the tree facts replay to.
fn files(base: &Path, arguments: Vec<String>) -> Result<u8, Failure> {
    let store = open(base)?;
    let mut arguments = arguments.into_iter();
    let spelling = arguments
        .next()
        .ok_or_else(|| Failure::usage("`files` wants a target"))?;
    if let Some(extra) = arguments.next() {
        return Err(Failure::usage(format!(
            "`files` takes one target, and `{extra}` is a second"
        )));
    }

    let id = target::resolve(&store, &spelling)?;
    let tree = store.tree(&id).map_err(Failure::error)?;
    printing(|out| {
        let mut buffered = io::BufWriter::new(out);
        render::files(&mut buffered, &tree)?;
        buffered.flush()
    })
}

/// `cat <target> <path>` — one file, materialised.
fn cat(base: &Path, arguments: Vec<String>) -> Result<u8, Failure> {
    let mut store = open(base)?;
    let mut arguments = arguments.into_iter();
    let spelling = arguments
        .next()
        .ok_or_else(|| Failure::usage("`cat` wants a target"))?;
    let path = arguments
        .next()
        .ok_or_else(|| Failure::usage("`cat` wants a path"))?;
    if let Some(extra) = arguments.next() {
        return Err(Failure::usage(format!(
            "`cat` takes a target and a path, and `{extra}` is a third argument"
        )));
    }

    let id = target::resolve(&store, &spelling)?;
    if !path.starts_with(target::FILE_PREFIX) {
        let name = historica::format::nfc(path.strip_prefix(target::PATH_PREFIX).unwrap_or(&path));
        if let Some(state) = store.local_text_at_path(&id, &name) {
            return printing(|out| out.write_all(state.text().as_bytes()));
        }
    }
    let resolved = store.resolved_tree(&[id]).map_err(Failure::error)?;
    let tree = &resolved.tree;
    let file = target::file_in_tree(&store, tree, &id, &path)?;
    // Decision 0040: a link has no bytes, and printing the target where the
    // content goes would be a rendering standing in for a file. Named here
    // rather than left to the store's own refusal so that the reader is told
    // what it points at, which is the question they were asking.
    if let Some(target) = tree.target(&file) {
        return Err(Failure::error(format!(
            "`{path}` is a link to `{}`, so there is nothing to print; \
             what it holds is where it points",
            historica::update::materialise(tree, tree.path(&file).unwrap_or(&path), target)
                .unwrap_or_else(|| target.to_string())
        )));
    }
    // Decision 0089: a file of lines whose content a fetch left with the
    // copy is fetched from it before a byte is printed, or refused whole.
    let reopened = if let Some(at) = tree.path(&file) {
        let at = [at.to_owned()];
        elsewhere::held_whole(&mut store, &[id], Some(&at))?
    } else {
        false
    };
    // Decision 0017: whichever kind of file it is, byte for byte. A picture
    // written to a terminal is a mess and a picture written to a pipe is a
    // picture, and choosing between those is the shell's business.
    let content = if reopened {
        store.content_at(&id, &file)
    } else {
        store.content_in(tree, &[id], &file)
    }
    .map_err(Failure::error)?;
    match content {
        Content::Lines(state) => printing(|out| out.write_all(state.text().as_bytes())),
        // Decision 0067: straight from the store's file to the stream, in
        // pieces, so `cat` of a video is a pipe rather than an allocation.
        // Verified before the first byte leaves, because the file it comes
        // from is found by hashing it.
        Content::Whole(payload) => {
            if !print_payload(&store, &payload)? {
                // Decisions 0066 and 0067: 0067 moved this question to
                // whoever asks for the bytes, and this is one of them.
                return Err(Failure::error(
                    store
                        .absent_payload(&payload, &id)
                        .map_err(Failure::error)?,
                ));
            }
            Ok(0)
        }
    }
}

/// `names` — the only mutable files in a store, and what they resolve to.
fn names(base: &Path, arguments: Vec<String>) -> Result<u8, Failure> {
    let store = open(base)?;
    if let Some(extra) = arguments.first() {
        return Err(Failure::usage(format!(
            "`names` takes no arguments, and `{extra}` is one"
        )));
    }

    printing(|out| render::names(out, &store))
}

/// `name <bookmark> <target> [<path>] [--revision] [--private|--shared]` —
/// move a bookmark. `name --delete <bookmark>` removes one.
///
/// Decision 0024 gives this the third argument `show` already takes, and means
/// by it what `show` means: this revision, and one file in it. With two
/// arguments the bookmark points at the work, with three it points at a file.
///
/// Decision 0062 adds the travel axis, and makes stating it deliberate in both
/// directions: neither flag keeps whatever the bookmark already had, because
/// the common caller of the move is `record`.
///
/// Decision 0073 adds the other direction, in this command rather than a word
/// of its own: deleting a bookmark is something done to a bookmark, and `name`
/// is where a person says what one is.
fn name(base: &Path, arguments: Vec<String>) -> Result<u8, Failure> {
    let mut pin = false;
    // Decision 0062's axis, and `None` is *keep whatever it has*: a bookmark
    // that un-privatised itself because somebody moved it would be the leak
    // the axis exists to prevent, and moving one is what `record` does on
    // every commit.
    let mut axis: Option<bool> = None;
    let mut delete = false;
    let mut fields = false;
    // What a deletion refuses, kept as it was typed: the flags shape a target
    // and an axis, and a bookmark that is going has neither.
    let mut shaping: Vec<String> = Vec::new();
    let mut rest = Vec::new();
    for argument in arguments {
        match argument.as_str() {
            "--revision" => {
                pin = true;
                shaping.push(argument);
            }
            "--change" => {
                pin = false;
                shaping.push(argument);
            }
            "--private" => {
                axis = Some(true);
                shaping.push(argument);
            }
            "--shared" => {
                axis = Some(false);
                shaping.push(argument);
            }
            "--delete" => delete = true,
            "--fields" => fields = true,
            _ => rest.push(argument),
        }
    }
    if delete {
        return delete_name(base, rest, &shaping, fields);
    }
    let mut rest = rest.into_iter();
    let bookmark = rest
        .next()
        .ok_or_else(|| Failure::usage("`name` wants a bookmark"))?;
    let spelling = rest
        .next()
        .ok_or_else(|| Failure::usage("`name` wants a target"))?;
    let path = rest.next();
    if let Some(extra) = rest.next() {
        return Err(Failure::usage(format!(
            "`name` takes a bookmark, a target, and one path, and `{extra}` is a \
             fourth argument"
        )));
    }
    if pin && path.is_some() {
        return Err(Failure::usage(
            "a file bookmark has nothing to pin: a file identifier is minted \
             once and survives every rename and every amendment, so `--revision` \
             names nothing here",
        ));
    }

    let mut store = open(base)?;
    let id = target::resolve(&store, &spelling)?;
    let target = match (path, pin) {
        // A file is resolved at the revision named, and the bookmark holds only
        // what it resolved to: which file, never which version of it.
        (Some(path), _) => Name::File(target::file_in(&store, &id, &path)?),
        (None, true) => Name::Revision(id),
        (None, false) => {
            // Decision 0006 makes `change` the default: a bookmark that follows
            // amend and rebase is the one a person wants nearly always.
            let revision = store.revision(&id).ok_or_else(|| {
                Failure::error(format!("this store does not hold the revision {id}"))
            })?;
            Name::Change(revision.change)
        }
    };

    let private = match axis {
        Some(stated) => stated,
        None => store.bookmark(&bookmark).is_some_and(|had| had.private),
    };
    let stated = Bookmark { target, private };
    store.set_bookmark(&bookmark, stated)?;
    if fields {
        // What the bookmark now points at is in `names/`, which is where a
        // caller reads it: this says the file is there and no more.
        let statement: Statement = [Line::Name(bookmark.clone())].into_iter().collect();
        return printing(|out| render::wrote(out, &statement));
    }
    printing(|out| {
        writeln!(out, "{bookmark} -> {stated}")?;
        // Decision 0062's deferred item, said where a person would otherwise
        // find out by syncing: the axis unions toward private, so a replica
        // that has not heard puts the flag back.
        if axis == Some(false) {
            writeln!(
                out,
                "note: a replica still calling `{bookmark}` private will make \
                 it private again on the next receive"
            )?;
        }
        Ok(())
    })
}

/// `name --delete <bookmark>` — the other direction of decision 0073.
///
/// One bookmark, because deleting is a thing a person does deliberately to a
/// name they typed, and a command that took a list would take a typo with it.
/// A bookmark that is not here is an error rather than a silent success, which
/// is where this parts company with the library: `Store::remove_name` is asked
/// by an export working from a plan, and this is asked by somebody who believes
/// the name exists.
fn delete_name(
    base: &Path,
    rest: Vec<String>,
    shaping: &[String],
    fields: bool,
) -> Result<u8, Failure> {
    if let Some(flag) = shaping.first() {
        return Err(Failure::usage(format!(
            "`{flag}` shapes what a bookmark points at, and `--delete` is the \
             bookmark going: there is nothing left for it to say"
        )));
    }
    let mut rest = rest.into_iter();
    let bookmark = rest
        .next()
        .ok_or_else(|| Failure::usage("`name --delete` wants a bookmark"))?;
    if let Some(extra) = rest.next() {
        return Err(Failure::usage(format!(
            "`name --delete` takes one bookmark, and `{extra}` is a second: a \
             deletion names what it is deleting"
        )));
    }

    let mut store = open(base)?;
    let Some(stated) = store.bookmark(&bookmark) else {
        return Err(Failure::error(format!(
            "there is no bookmark `{bookmark}` here; `names` lists the ones \
             there are"
        )));
    };
    store.remove_name(&bookmark)?;
    if fields {
        // `unname`, decision 0073's kind: the label went and nothing recorded
        // did, so there is no `gone` here.
        let statement: Statement = [Line::Unname(bookmark.clone())].into_iter().collect();
        return printing(|out| render::wrote(out, &statement));
    }
    printing(|out| {
        // What it pointed at, because a deletion a person did not mean is
        // undone by typing it back, and this is the line that says how.
        writeln!(out, "deleted {bookmark}, which was {stated}")?;
        // Decision 0054's rule, said where a person would otherwise find out
        // by syncing: `receive` fills in every name the receiver lacks, so a
        // deletion is this store's and travels nowhere.
        writeln!(
            out,
            "note: a replica that still holds `{bookmark}` will bring it back \
             on the next receive"
        )?;
        Ok(())
    })
}

/// `skip [--private] <path>... [--name <name>] [--glob <pattern> [--except
/// <pattern>]...]` — what history does not take.
///
/// The file is four keys and a value, so this command is a convenience and
/// says so by refusing to be anything more: it appends the line a person
/// would have typed, and every rule it writes is one `Skipped::rule_in` reads
/// back. What it adds over an editor is the refusal — decision 0011's rule
/// that a rule may not cover a file the tree already holds, checked here
/// before the file is written rather than at the next `record`, because the
/// person is standing in front of the answer now.
///
/// `--private` is decision 0051's travel axis, and it applies to the whole
/// invocation rather than to the argument after it: a person writing one
/// command means one thing by it, and a flag that moved rule by rule would be
/// a precedence to read, which is what the rule file exists not to have.
///
/// `--except` is the one flag that belongs to another: decision 0087 makes an
/// exception part of its glob's rule, so it narrows the `--glob` before it and
/// is refused where there is none.
///
/// With no arguments it prints the rules, as `names` prints the bookmarks.
fn skip(base: &Path, arguments: Vec<String>) -> Result<u8, Failure> {
    let mut scopes: Vec<Scope> = Vec::new();
    let mut globs: Vec<(String, Vec<String>)> = Vec::new();
    let mut private = false;
    let mut arguments = arguments.into_iter();
    while let Some(argument) = arguments.next() {
        match argument.as_str() {
            "--private" => private = true,
            "--name" => {
                let name = arguments
                    .next()
                    .ok_or_else(|| Failure::usage("`--name` wants a name to match"))?;
                scopes.push(name_scope(&name)?);
            }
            "--glob" => {
                let pattern = arguments
                    .next()
                    .ok_or_else(|| Failure::usage("`--glob` wants a pattern to match"))?;
                globs.push((pattern, Vec::new()));
            }
            "--except" => {
                let pattern = arguments
                    .next()
                    .ok_or_else(|| Failure::usage("`--except` wants a pattern to leave"))?;
                globs
                    .last_mut()
                    .ok_or_else(|| {
                        Failure::usage(
                            "`--except` narrows the `--glob` before it, and there is none",
                        )
                    })?
                    .1
                    .push(pattern);
            }
            // Decision 0051 retires the key, so the flag that wrote it goes
            // with it, and says what to type instead rather than what it is
            // not.
            "--suffix" => {
                return Err(Failure::usage(
                    "`--suffix` is retired: an ending is `--name` and `*` and the \
                     ending, matched against a file's own name",
                ));
            }
            other if other.starts_with("--") => {
                return Err(Failure::usage(format!(
                    "`{other}` is not an argument `skip` takes"
                )));
            }
            path => scopes.push(path_scope(base, path)?),
        }
    }
    let mut wanted: Vec<Rule> = scopes
        .into_iter()
        .map(|scope| match private {
            true => Rule::private(scope),
            false => Rule::shared(scope),
        })
        .collect();
    for (pattern, except) in &globs {
        let except: Vec<&str> = except.iter().map(String::as_str).collect();
        wanted.push(Rule::glob(private, pattern, &except).map_err(|because| {
            Failure::usage(format!("`{pattern}` cannot be a glob: {because}"))
        })?);
    }

    let mut store = open(base)?;
    if wanted.is_empty() {
        // The rules, each with the file stating it, since decision 0045 makes
        // that file the whole of what deleting a rule means. `cat` was the
        // preview 0016 asked for while there was one file to cat.
        //
        // Decision 0051 puts the kind on the second line: `export` treats the
        // two differently and the word is what makes that visible without the
        // reader having to know which of four keys travels.
        let rules: Vec<(String, &'static str, String)> = store
            .skipped()
            .stating()
            .map(|(rule, file)| {
                let kind = match rule.travels() {
                    true => "shared",
                    false => "private",
                };
                (rule.to_string(), kind, file.unwrap_or_default().to_owned())
            })
            .collect();
        return printing(|out| {
            for (rule, kind, file) in &rules {
                writeln!(out, "{rule}\n  {kind}  {STORE_DIR}/{SKIPPED_DIR}/{file}")?;
            }
            Ok(())
        });
    }

    // Decision 0011, checked against every head rather than one: a rule is a
    // fact about the repository, so a path any line of work holds is a path
    // this cannot cover — and refusing here means never asking for `--onto`
    // to answer a question that has the same answer at both heads anyway.
    let mut covered: Vec<String> = Vec::new();
    for head in store.graph().childless() {
        let tree = store
            .merged_tree_of(&[head])
            .map_err(|error| Failure::error(error.to_string()))?;
        for (_, path) in tree.tree.files() {
            if wanted.iter().any(|rule| rule.covers(path)) && !covered.iter().any(|had| had == path)
            {
                covered.push(path.to_owned());
            }
        }
    }
    if !covered.is_empty() {
        covered.sort();
        return Err(Failure::error(format!(
            "history already holds {}, and a rule cannot take back what is \
             recorded; delete the {} and record that, which is what removing a \
             file from the tree means, and `forget` is what removes recorded \
             content:{}",
            if covered.len() == 1 {
                "a file this would skip".to_owned()
            } else {
                format!("{} files this would skip", covered.len())
            },
            if covered.len() == 1 { "file" } else { "files" },
            covered
                .iter()
                .map(|path| format!("\n  {path}"))
                .collect::<String>()
        )));
    }

    // A rule the file already states is said so rather than written twice:
    // two identical lines mean what one does, and the person asking has
    // already got what they asked for.
    let mut fresh: Vec<Rule> = Vec::new();
    let mut already: Vec<String> = Vec::new();
    for rule in wanted {
        if store.skipped().rules().any(|had| *had == rule) || fresh.contains(&rule) {
            already.push(rule.to_string());
        } else {
            fresh.push(rule);
        }
    }
    let written = store.add_skipped(&fresh)?;

    printing(|out| {
        for (rule, label) in fresh.iter().zip(&written) {
            writeln!(out, "{rule}\n  {STORE_DIR}/{SKIPPED_DIR}/{label}")?;
        }
        for line in &already {
            writeln!(out, "already there: {line}")?;
        }
        Ok(())
    })
}

/// What a path on the command line matches.
///
/// A directory is spelled with the trailing slash the parser wants, which is
/// the one thing a person is likely to leave off and the one place leaving it
/// off changes the meaning — `skip target` matches a file called `target` and
/// nothing beneath it.
fn path_scope(base: &Path, path: &str) -> Result<Scope, Failure> {
    let root = locate(base)?
        .parent()
        .ok_or_else(|| Failure::error("this store has no repository around it"))?
        .to_path_buf();
    let trimmed = path.trim_end_matches('/');
    let relative = relative_to(&root, trimmed)?;
    let directory = trimmed != path || root.join(&relative).is_dir();
    let value = usable(&relative)?;
    Ok(if directory {
        Scope::Under(value)
    } else {
        Scope::Path(value)
    })
}

/// What a `--name` on the command line matches.
///
/// The same parting the paths make: without the trailing slash the value is a
/// file's own name, with it a directory's and everything beneath. Refused here
/// rather than written and re-read, so the message names the argument the
/// person typed.
fn name_scope(name: &str) -> Result<Scope, Failure> {
    let trimmed = name.strip_suffix('/');
    let value = usable(trimmed.unwrap_or(name))?;
    let pattern = Pattern::parse(&value).map_err(|because| {
        Failure::usage(format!("`{name}` cannot be a name to match: {because}"))
    })?;
    Ok(match trimmed.is_some() {
        true => Scope::NameUnder(pattern),
        false => Scope::Name(pattern),
    })
}

/// Where a path a person typed sits, relative to the repository root.
fn relative_to(root: &Path, path: &str) -> Result<String, Failure> {
    let given = Path::new(path);
    let full = if given.is_absolute() {
        given.to_path_buf()
    } else {
        root.join(given)
    };
    // Only canonicalised where it exists: a rule may name what is not there
    // yet, which is most of what a person writes one for.
    let settled = full.canonicalize().unwrap_or(full);
    let root = root.canonicalize().unwrap_or_else(|_| root.to_path_buf());
    let inside = settled.strip_prefix(&root).map_err(|_| {
        Failure::error(format!(
            "`{path}` is not inside this repository, and a rule names what \
             history would otherwise take"
        ))
    })?;
    let spelled = inside
        .components()
        .map(|part| part.as_os_str().to_string_lossy().into_owned())
        .collect::<Vec<_>>()
        .join("/");
    if spelled.is_empty() {
        return Err(Failure::error(
            "that is the repository itself, and skipping all of it would leave \
             history nothing to hold",
        ));
    }
    Ok(spelled)
}

/// A value the file can hold, refused here rather than written and re-read.
fn usable(value: &str) -> Result<String, Failure> {
    if value.is_empty() || value != value.trim() {
        return Err(Failure::usage(format!(
            "`{value}` cannot be a rule: a value is not empty and carries no \
             leading or trailing space"
        )));
    }
    if value.contains('\n') {
        return Err(Failure::usage(
            "a rule is one line, and this value holds a line break",
        ));
    }
    Ok(value.to_owned())
}

/// Open the store containing `base`.
fn open(base: &Path) -> Result<Store, Failure> {
    Ok(cache::open(&locate(base)?)?)
}

/// The store a person pointed `check` at.
///
/// Either the store directory itself or the repository holding one: pointing
/// at `history` and pointing at what contains it are both things a person
/// means, and the difference is not worth an error message.
fn named(base: &Path, path: &str) -> PathBuf {
    let given = base.join(path);
    if given.join(HEADER_FILE).is_file() || given.file_name().is_some_and(|name| name == STORE_DIR)
    {
        given
    } else {
        given.join(STORE_DIR)
    }
}

/// The store directory containing `base`, found by walking up.
///
/// Decision 0006's rule, the one [`Store::discover`] keeps: a `history`
/// directory is a store when it holds `historica.txt`, so a folder that is
/// only called `history` is passed over rather than opened and refused. The
/// file is looked for, not read, which leaves a header from a future version
/// to [`Store::open`] to say so in those words.
pub(crate) fn locate(base: &Path) -> Result<PathBuf, Failure> {
    let start = canonical(base)?;
    for directory in start.ancestors() {
        let candidate = directory.join(STORE_DIR);
        if candidate.join(HEADER_FILE).is_file() {
            return Ok(candidate);
        }
    }
    Err(Failure::error(format!(
        "no `{STORE_DIR}/{HEADER_FILE}` here or above {}; `historica init` makes one",
        start.display()
    )))
}

/// Leave the host's records as the command after this one will want them.
///
/// A revision just landed, so the graph the host kept names one document
/// too few (decision 0101) and no file set is kept for the new head (0100).
/// Whichever command came next found both out and wrote both, which made the
/// first `status` after a `record` cost twice what the second did. A command
/// that has just flushed a revision and its documents to disk is the one
/// with time for two more small files, so it opens the store as that next
/// command would and asks what `status` asks first. Nothing here can fail
/// the command: what was recorded is recorded, and a host that keeps nothing
/// more only leaves the work where it was.
fn settle(base: &Path) {
    let Ok(root) = locate(base) else {
        return;
    };
    let Ok(store) = cache::open(&root) else {
        return;
    };
    let Ok(parents) = target::parents(&store, None, &[]) else {
        return;
    };
    let _ = store.text_elsewhere(&parents, None);
}

/// The store `check` describes when it is not pointed at one.
///
/// A `history` directory right here, header or not, and failing that
/// [`locate`]'s: `check` exists to describe a store whose header is missing,
/// and it cannot describe what it refuses to find. Only here, never further
/// up, because a person standing beside the folder means it, and a folder
/// above them may be anything.
fn located_for_check(base: &Path) -> Result<PathBuf, Failure> {
    let here = canonical(base)?.join(STORE_DIR);
    if here.is_dir() {
        Ok(here)
    } else {
        locate(base)
    }
}

fn canonical(base: &Path) -> Result<PathBuf, Failure> {
    base.canonicalize()
        .map_err(|error| Failure::error(format!("{}: {error}", base.display())))
}

/// Print, to a stdout that may be a pipe somebody closed.
///
/// Everything a command says goes through here rather than through `println!`,
/// which panics when the reader has gone: `historica log | head` is an
/// ordinary thing to type and an ordinary thing to stop reading.
pub(crate) fn printing(
    render: impl FnOnce(&mut io::StdoutLock<'static>) -> io::Result<()>,
) -> Result<u8, Failure> {
    let mut out = io::stdout().lock();
    match render(&mut out).and_then(|()| out.flush()) {
        Ok(()) => Ok(0),
        Err(error) if error.kind() == io::ErrorKind::BrokenPipe => Ok(0),
        Err(error) => Err(Failure::error(format!("stdout: {error}"))),
    }
}
