//! `cargo xtask bench`: what the commands cost, on a store built to order.
//!
//! Not a CI job. A timing that fails a build on a shared runner is a timing
//! nobody trusts, and these numbers exist to be compared against each other —
//! before a change and after it, on one machine — rather than against a
//! threshold. So this is a task beside the CI jobs rather than one of them in
//! `.config/ship.figl`.
//!
//! The store is synthetic and stated in one line: so many files, so many
//! revisions, so many lines each, one line of each file rewritten per
//! revision. That shape is the one the reading commands are linear in — a
//! history is walked per file, and a file is replayed per revision — so it is
//! the shape a change to materialising has to be measured against. It is
//! deliberately *not* a real repository: real ones differ from each other more
//! than they differ from this, and a number that moves for reasons the flags
//! do not name is not a measurement.
//!
//! Every command is run several times and the fastest run is reported, which
//! is the usual way to read a timing that has a machine's other work mixed
//! into it: the noise only ever adds.
//!
//! Recording is timed too, on its way to building the store: the first
//! capture — every file a payload, into a store that holds nothing — and a
//! capture of one edit to every file. Those are the two shapes a record
//! takes, and the first is the one a person waits through on the day they
//! start; decision 0075 is what made it worth a number. `files=2000
//! revisions=1 lines=3` is the shape that task was measured against.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use crate::{Result, Sh};

/// How big a store to build, and how hard to time it.
struct Shape {
    files: usize,
    revisions: usize,
    lines: usize,
    runs: usize,
    /// How many files each round edits, `None` for every one of them.
    ///
    /// Every file every round is the shape the reading commands were first
    /// measured against, and it never makes a walk go past the head: every
    /// file was edited there. A few files a round, recorded with the paths
    /// named, is a writer that records every few seconds, and there a file
    /// untouched since the import is found only by walking every revision
    /// back to it — the shape *The state at a revision without the walk* is
    /// about.
    edits: Option<usize>,
}

impl Default for Shape {
    /// Big enough that the walk dominates process startup, small enough that
    /// the whole job is under a minute.
    fn default() -> Self {
        Shape {
            files: 30,
            revisions: 120,
            lines: 400,
            runs: 5,
            edits: None,
        }
    }
}

impl Shape {
    /// Read `files=30 revisions=120 lines=400 runs=5`, in any order, any
    /// subset. Named rather than positional because four bare numbers on a
    /// command line are four chances to mean the wrong one.
    fn parse(args: &[&str]) -> Result<Self> {
        let mut shape = Shape::default();
        for arg in args {
            let (key, value) = arg
                .split_once('=')
                .ok_or_else(|| format!("`{arg}` is not `<setting>=<number>`\n\n{}", usage()))?;
            let number: usize = value
                .parse()
                .map_err(|_| format!("`{value}` is not a number\n\n{}", usage()))?;
            if number == 0 {
                return Err(format!("`{key}` must be more than zero"));
            }
            match key {
                "files" => shape.files = number,
                "revisions" => shape.revisions = number,
                "lines" => shape.lines = number,
                "runs" => shape.runs = number,
                "edits" => shape.edits = Some(number),
                _ => return Err(format!("unknown setting `{key}`\n\n{}", usage())),
            }
        }
        Ok(shape)
    }

    /// How many revisions the store ends up holding: the import, and one per
    /// round of edits.
    fn recorded(&self) -> usize {
        self.revisions + 1
    }

    /// The files one round edits, by number from one.
    ///
    /// Every file, or a run of `edits` of them that moves on each round and
    /// wraps, so that each file is edited as rarely as the shape allows.
    fn edited(&self, revision: usize) -> Vec<usize> {
        match self.edits {
            None => (1..=self.files).collect(),
            Some(edits) => (0..edits.min(self.files))
                .map(|at| ((revision - 1) * edits + at) % self.files + 1)
                .collect(),
        }
    }

    /// The file edited longest ago, which is the one a walk goes deepest for.
    fn stalest(&self) -> usize {
        match self.edits {
            None => 1,
            Some(edits) => (self.revisions * edits) % self.files + 1,
        }
    }
}

pub fn usage() -> String {
    "usage: cargo xtask bench [--git] [--no-cache] [files=N] [revisions=N] [lines=N] [runs=N]\n\n  \
     --no-cache      disable Historica cache reads and writes throughout\n  \
     --git           compare with Git on the same generated history\n  \
     files=30        how many files the store holds\n  \
     revisions=120   how many rounds of edits to record\n  \
     lines=400       how many lines each file starts with\n  \
     runs=5          how many times to time each command\n  \
     edits=N         how many files each revision edits, recording those\n                  \
     paths alone; every file when not given\n"
        .to_owned()
}

/// Build the binary, build a store with it, and time the reading commands.
pub fn bench(sh: &Sh, args: &[&str]) -> Result<()> {
    let disabled = args.contains(&"--no-cache");
    let compare = args.contains(&"--git");
    let settings: Vec<_> = args
        .iter()
        .copied()
        .filter(|arg| !matches!(*arg, "--git" | "--no-cache"))
        .collect();
    let shape = Shape::parse(&settings)?;

    // Release, because a debug build measures the borrow checker's opinion of
    // the code rather than the code. The package is named because the
    // workspace root is the library: a bare `cargo build` here builds that
    // and leaves whatever binary is already at the path below standing, and
    // a bench that times a stale binary reports the change before last.
    sh.cargo(&["build", "--release", "--package", "historica-cli"])?;
    let binary = sh.root.join("target/release/historica");
    if !binary.exists() {
        return Err(format!("no binary at {}", binary.display()));
    }

    let mut store = Bench::new(&binary, &shape)?;
    store.disabled = disabled;
    println!(
        "\n\x1b[1m━━ a store of {} files × {} revisions × {} lines{} ━━\x1b[0m",
        shape.files,
        shape.recorded(),
        shape.lines,
        match shape.edits {
            Some(edits) => format!(", {edits} edited a revision"),
            None => String::new(),
        }
    );
    let recording = store.build()?;

    let head = store.head()?;
    let stalest = format!("f{}.txt", shape.stalest());
    let path = stalest.as_str();
    let cat = format!("cat <head> {path}");
    let commands: [(&str, Vec<&str>); 8] = [
        ("startup", vec!["--version"]),
        ("log", vec!["log"]),
        ("log --limit 1", vec!["log", "--limit", "1"]),
        ("files <head>", vec!["files", &head]),
        (cat.as_str(), vec!["cat", &head, path]),
        ("status", vec!["status"]),
        ("update --dry-run", vec!["update", "--dry-run"]),
        ("check", vec!["check"]),
    ];

    // Disabled runs never read or populate a cache, even while recording.
    let mut uncached = Vec::new();
    store.disabled = true;
    for (label, args) in &commands {
        uncached.push(store.time(label, args, shape.runs, Cache::Kept)?);
    }
    store.disabled = disabled;
    let mut cold = Vec::new();
    let mut warm = Vec::new();
    if !disabled {
        for (label, args) in &commands {
            cold.push(store.time(label, args, shape.runs, Cache::Cleared)?);
        }
        for (label, args) in &commands {
            store.run(args)?;
            warm.push(store.time(label, args, shape.runs, Cache::Kept)?);
        }
    } else if store.cache.exists() {
        return Err("disabled run created a cache".into());
    }
    println!("  {:<24}{}", "store on disk", store.size()?);
    if !disabled {
        println!("  {:<24}{}", "cache after one pass", store.cache_size()?);
    }
    println!("  {:<24}{}\n", "fastest of", shape.runs);
    println!(
        "  {:<28}{:>9.1} ms  ({:.2} ms per file)",
        format!("first capture, {} files", shape.files),
        recording.first.as_secs_f64() * 1000.0,
        recording.first.as_secs_f64() * 1000.0 / shape.files as f64
    );
    println!(
        "  {:<28}{:>9.1} ms  (fastest of {})\n",
        format!("a capture of {} edits", shape.edits.unwrap_or(shape.files)),
        recording.edits.as_secs_f64() * 1000.0,
        shape.revisions
    );
    let mode = if disabled { "disabled" } else { "warm" };
    println!(
        "  {:<24}{:>12}{}",
        "reads (ms)",
        "disabled",
        if disabled {
            ""
        } else {
            "       empty        warm"
        }
    );
    for (i, (label, elapsed)) in uncached.iter().enumerate() {
        print!("  {label:<24}{:>12.2}", elapsed.as_secs_f64() * 1000.);
        if !disabled {
            print!(
                "{:>12.2}{:>12.2}",
                cold[i].1.as_secs_f64() * 1000.,
                warm[i].1.as_secs_f64() * 1000.
            );
        }
        println!();
    }
    if compare {
        let git = Bench::git(&shape)?;
        let captures = git.build()?;
        println!("\n  Fastest captures and {mode} reads (ms). Git import includes git add.");
        println!("  {:<24}{:>12}{:>12}  Git command", "", "Historica", "Git");
        let row = |label: &str, h: Duration, g: Duration, cmd: &str| {
            println!(
                "  {label:<24}{:>12.2}{:>12.2}  {cmd}",
                h.as_secs_f64() * 1000.,
                g.as_secs_f64() * 1000.
            );
        };
        row(
            "first capture",
            recording.first,
            captures.first,
            "add . + commit",
        );
        row(
            "edit capture",
            recording.edits,
            captures.edits,
            if shape.edits.is_some() {
                "commit -- <paths>"
            } else {
                "commit -a"
            },
        );
        let object = format!("HEAD:{path}");
        for (label, args) in [
            ("startup", vec!["--version"]),
            ("status", vec!["status"]),
            ("log", vec!["log"]),
            ("log --limit 1", vec!["log", "-1"]),
            ("files <head>", vec!["ls-tree", "-r", "--name-only", "HEAD"]),
            (cat.as_str(), vec!["show", object.as_str()]),
        ] {
            let (_, historica) = (if disabled { &uncached } else { &warm })
                .iter()
                .find(|(name, _)| *name == label)
                .expect("matching Historica command");
            git.run(&args)?;
            let (_, elapsed) = git.time(label, &args, shape.runs, Cache::Kept)?;
            row(label, *historica, elapsed, &args.join(" "));
        }
    }
    println!();
    Ok(())
}

/// Whether a run gets to keep what the run before it cached.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Cache {
    /// Emptied before every run: what a first reader pays.
    Cleared,
    /// Left alone: what every reader after the first pays.
    Kept,
}

/// What recording cost while the store was built.
struct Recording {
    /// The fastest first capture: every file a payload, into an empty store.
    first: Duration,
    /// The fastest round of edits: every file an operation document.
    edits: Duration,
}

/// A generated store, and the binary that reads it.
struct Bench<'a> {
    disabled: bool,
    git: bool,
    binary: &'a Path,
    root: PathBuf,
    /// Where the binary keeps what it reads, beside the store rather than in
    /// it (decision 0078), and this run's own rather than the machine's.
    cache: PathBuf,
    shape: &'a Shape,
}

impl<'a> Bench<'a> {
    fn new(binary: &'a Path, shape: &'a Shape) -> Result<Self> {
        // Under the temp directory rather than the workspace: nothing here is
        // a build artifact, and a 15 MB store under `target/` is one `cargo
        // clean` away from being a surprise either way.
        let root = std::env::temp_dir().join("historica-bench");
        let cache = std::env::temp_dir().join("historica-bench-cache");
        for directory in [&root, &cache] {
            if directory.exists() {
                std::fs::remove_dir_all(directory)
                    .map_err(|e| format!("could not clear {}: {e}", directory.display()))?;
            }
        }
        std::fs::create_dir_all(&root)
            .map_err(|e| format!("could not create {}: {e}", root.display()))?;
        Ok(Bench {
            disabled: false,
            git: false,
            binary,
            root,
            cache,
            shape,
        })
    }

    fn git(shape: &'a Shape) -> Result<Self> {
        let root = std::env::temp_dir().join(format!("historica-bench-git-{}", std::process::id()));
        std::fs::create_dir(&root)
            .map_err(|e| format!("could not create {}: {e}", root.display()))?;
        Ok(Self {
            disabled: false,
            git: true,
            binary: Path::new("git"),
            root,
            cache: PathBuf::new(),
            shape,
        })
    }

    /// Write the files, then record them once per round of edits — timing
    /// the captures on the way.
    ///
    /// The first capture is made `runs` times over, into a store emptied each
    /// time, because there is no other way to run it twice; the rounds of
    /// edits are each timed and the fastest kept, since a round is the same
    /// work whichever revision it records. Recording is the slow half by a
    /// wide margin, so it prints its progress: a job that looks hung for a
    /// minute is a job people stop running.
    fn build(&self) -> Result<Recording> {
        for file in 1..=self.shape.files {
            self.write(file, |line| format!("file {file} line {line}\n"))?;
        }
        let mut first = Duration::MAX;
        for _ in 0..self.shape.runs {
            let history = self.root.join(if self.git { ".git" } else { "history" });
            if history.exists() {
                std::fs::remove_dir_all(&history)
                    .map_err(|e| format!("could not clear {}: {e}", history.display()))?;
            }
            self.run(&["init"])?;
            let start = Instant::now();
            if self.git {
                self.run(&["add", "."])?;
                self.run(&["commit", "-m", "the import"])?;
            } else {
                self.run(&["record", "-m", "the import"])?;
            }
            first = first.min(start.elapsed());
        }

        let mut edits = Duration::MAX;
        let mut done = 0;
        for revision in 1..=self.shape.revisions {
            let edited = self.shape.edited(revision);
            for &file in &edited {
                // One line per file per revision, at a position that moves, so
                // the operation documents are small and spread through the
                // file rather than piling up at one end.
                let touched = (revision * 7) % self.shape.lines + 1;
                self.write(file, |line| {
                    if line == touched {
                        format!("file {file} line {line} rewritten at {revision}\n")
                    } else {
                        format!("file {file} line {line}\n")
                    }
                })?;
            }
            let message = format!("revision {revision}");
            let mut arguments = if self.git {
                vec![
                    "commit",
                    "-m",
                    message.as_str(),
                    if self.shape.edits.is_some() {
                        "--"
                    } else {
                        "-a"
                    },
                ]
            } else {
                vec!["record", "-m", message.as_str()]
            };
            // Named where a round edits a few, as a writer that knows what it
            // changed does: the rest of the folder is left unlooked at.
            let named: Vec<String> = edited.iter().map(|file| format!("f{file}.txt")).collect();
            if self.shape.edits.is_some() {
                arguments.extend(named.iter().map(String::as_str));
            }
            let start = Instant::now();
            self.run(&arguments)?;
            edits = edits.min(start.elapsed());
            done += 1;
            if done % 20 == 0 && done != self.shape.revisions {
                print!("\r  recorded {done}/{} revisions", self.shape.revisions);
                use std::io::Write as _;
                let _ = std::io::stdout().flush();
            }
        }
        println!(
            "\r  recorded {done}/{} revisions        ",
            self.shape.revisions
        );
        Ok(Recording { first, edits })
    }

    fn write(&self, file: usize, line: impl Fn(usize) -> String) -> Result<()> {
        let mut text = String::new();
        for number in 1..=self.shape.lines {
            text.push_str(&line(number));
        }
        let path = self.root.join(format!("f{file}.txt"));
        std::fs::write(&path, text).map_err(|e| format!("could not write {}: {e}", path.display()))
    }

    /// Empty the cache, as a person is entitled to.
    fn clear_cache(&self) -> Result<()> {
        match std::fs::remove_dir_all(&self.cache) {
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => {
                Err(format!("could not clear {}: {e}", self.cache.display()))
            }
            _ => Ok(()),
        }
    }

    /// How much disk the cache is using.
    fn cache_size(&self) -> Result<String> {
        Self::shown(Self::bytes_under(&self.cache)?)
    }

    /// The store's size, as `du -sh` would say it. The cache is reported
    /// beside this, and is not in the store to fold into it.
    fn size(&self) -> Result<String> {
        Self::shown(Self::bytes_under(&self.root.join("history"))?)
    }

    /// Every byte of every file under one directory, at any depth.
    fn bytes_under(directory: &Path) -> Result<u64> {
        let Ok(entries) = std::fs::read_dir(directory) else {
            return Ok(0);
        };
        let mut total = 0;
        for entry in entries {
            let entry = entry.map_err(|e| format!("could not read an entry: {e}"))?;
            let kind = entry
                .file_type()
                .map_err(|e| format!("could not stat {}: {e}", entry.path().display()))?;
            if kind.is_dir() {
                total += Self::bytes_under(&entry.path())?;
            } else if kind.is_file() {
                total += entry.metadata().map(|m| m.len()).unwrap_or(0);
            }
        }
        Ok(total)
    }

    fn shown(bytes: u64) -> Result<String> {
        Ok(if bytes >= 1 << 20 {
            format!("{:.1} MB", bytes as f64 / (1u64 << 20) as f64)
        } else {
            format!("{:.1} kB", bytes as f64 / 1024.0)
        })
    }

    /// The head revision's name, which is the first word `log` prints.
    fn head(&self) -> Result<String> {
        let output = self.output(&["log"])?;
        output
            .split_whitespace()
            .next()
            .map(str::to_owned)
            .ok_or_else(|| "`log` said nothing, so there is no head to ask about".to_owned())
    }

    /// The fastest of `runs` runs of one command.
    ///
    /// Emptying the cache between runs rather than once before them is the
    /// whole of what makes the cold column cold: the first run fills it, and
    /// the fastest of the rest would otherwise be a cached run wearing the
    /// other column's label.
    fn time<'l>(
        &self,
        label: &'l str,
        args: &[&str],
        runs: usize,
        cache: Cache,
    ) -> Result<(&'l str, Duration)> {
        let mut best = Duration::MAX;
        for _ in 0..runs {
            if cache == Cache::Cleared {
                self.clear_cache()?;
            }
            let start = Instant::now();
            self.run(args)?;
            best = best.min(start.elapsed());
        }
        Ok((label, best))
    }

    fn run(&self, args: &[&str]) -> Result<()> {
        self.output(args).map(|_| ())
    }

    /// Run the binary in the store and hand back its stdout.
    ///
    /// Output is captured rather than inherited so that writing a page of
    /// `status` to a terminal is not part of what is being timed.
    fn output(&self, args: &[&str]) -> Result<String> {
        let mut command = Command::new(self.binary);
        if self.git {
            // Keep the caller's repository, hooks and signing configuration out of the fixture.
            for (name, _) in std::env::vars_os() {
                if name.to_string_lossy().starts_with("GIT_") {
                    command.env_remove(name);
                }
            }
            command
                .env("GIT_CONFIG_NOSYSTEM", "1")
                .env(
                    "GIT_CONFIG_GLOBAL",
                    if cfg!(windows) { "NUL" } else { "/dev/null" },
                )
                .env("GIT_AUTHOR_NAME", "Bench")
                .env("GIT_COMMITTER_NAME", "Bench")
                .env("GIT_AUTHOR_EMAIL", "bench@example.com")
                .env("GIT_COMMITTER_EMAIL", "bench@example.com");
        } else {
            if self.disabled {
                command.arg("--no-cache");
            }
            command
                .env("HISTORICA_CACHE_DIR", &self.cache)
                .env("HISTORICA_AUTHOR", "Bench <bench@example.com>");
        }
        let output = command
            .args(args)
            .current_dir(&self.root)
            .output()
            .map_err(|e| format!("could not run the binary: {e}"))?;
        if !output.status.success() {
            return Err(format!(
                "`{} {}` failed ({})\n{}",
                self.binary.display(),
                args.join(" "),
                output.status,
                String::from_utf8_lossy(&output.stderr).trim()
            ));
        }
        Ok(String::from_utf8_lossy(&output.stdout).into_owned())
    }
}

impl Drop for Bench<'_> {
    fn drop(&mut self) {
        if self.git {
            let _ = std::fs::remove_dir_all(&self.root);
        }
    }
}
