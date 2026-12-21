//! `write --wrote` on the command line — decision 0009's cheap case and its
//! refusal, which are decided before any store or repository is looked for.

use std::io::Write;
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

/// Run `historica-git write --wrote -` in an empty directory, with `input` on
/// standard input. The directory is this call's own: tests run at once, and
/// one that shared it would have it removed from under it.
fn run(input: &str) -> Output {
    static CALLS: AtomicUsize = AtomicUsize::new(0);
    let call = CALLS.fetch_add(1, Ordering::Relaxed);
    let nowhere =
        std::path::PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("run-cli-{call}"));
    let _ = std::fs::remove_dir_all(&nowhere);
    std::fs::create_dir_all(&nowhere).expect("a scratch directory");
    let mut child = Command::new(env!("CARGO_BIN_EXE_historica-git"))
        .args(["write", "--wrote", "-"])
        .current_dir(&nowhere)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("the binary runs");
    child
        .stdin
        .take()
        .expect("stdin was piped")
        .write_all(input.as_bytes())
        .expect("the statement is sent");
    child.wait_with_output().expect("the binary finishes")
}

#[test]
fn wrote_nothing_is_silent_and_succeeds_with_no_store_anywhere() {
    for input in ["historica-wrote-1\n", ""] {
        let out = run(input);
        assert!(out.status.success(), "{input:?}: {out:?}");
        assert!(out.stdout.is_empty(), "{input:?}: {out:?}");
        assert!(out.stderr.is_empty(), "{input:?}: {out:?}");
    }
}

#[test]
fn a_statement_this_build_does_not_read_is_refused_whole() {
    for input in [
        "historica-log-1\n",
        "historica-wrote-2\nrevision 00\n",
        "historica-wrote-1\nmoved main\n",
    ] {
        let out = run(input);
        assert!(!out.status.success(), "{input:?}: {out:?}");
        let said = String::from_utf8_lossy(&out.stderr);
        assert!(said.contains("nothing was written to git"), "{said}");
    }
}

/// `run` with a program standing in for `historica`: one that writes down
/// the arguments it was given, prints a statement that says nothing was
/// written, and exits as it is told.
#[cfg(unix)]
fn run_through(name: &str, exit: u8, arguments: &[&str]) -> (Output, String) {
    use std::os::unix::fs::PermissionsExt as _;

    let at = std::path::PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("run-{name}"));
    let _ = std::fs::remove_dir_all(&at);
    std::fs::create_dir_all(&at).expect("a scratch directory");
    let stand_in = at.join("stand-in");
    let asked = at.join("asked");
    let written = at.join("stand-in.sh");
    std::fs::write(
        &written,
        format!(
            "#!/bin/sh\nprintf '%s\\n' \"$@\" > '{}'\nprintf 'historica-wrote-1\\n'\nexit {exit}\n",
            asked.display()
        ),
    )
    .expect("a script");
    std::fs::set_permissions(&written, std::fs::Permissions::from_mode(0o755)).expect("a mode");
    // What is run is a copy another process made. A file this one has written
    // can still be open for writing in a child a test beside this one is
    // starting, and Linux refuses to run it while it is.
    let copied = Command::new("cp")
        .arg("-p")
        .args([&written, &stand_in])
        .status()
        .expect("cp runs");
    assert!(copied.success(), "a copy of the script");
    let out = Command::new(env!("CARGO_BIN_EXE_historica-git"))
        .arg("run")
        .args(arguments)
        .env("HISTORICA", &stand_in)
        .current_dir(&at)
        .stdin(Stdio::null())
        .output()
        .expect("the binary runs");
    let asked = std::fs::read_to_string(asked).expect("the stand-in was run");
    (out, asked)
}

/// Decision 0009's wrapper as a command: a command that writes is asked for
/// `--fields` and what it states is read here, so nothing of it reaches the
/// terminal; anything else is run as it was typed and its output is its own.
#[cfg(unix)]
#[test]
fn run_asks_a_writing_command_what_it_wrote_and_no_other() {
    let (out, asked) = run_through("writes", 0, &["record", "-m", "a note"]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(asked, "record\n-m\na note\n--fields\n");
    assert!(
        out.stdout.is_empty(),
        "wrote nothing, says nothing: {out:?}"
    );

    // The command is found past historica's own options.
    let (_, asked) = run_through(
        "options",
        0,
        &["-C", ".", "--no-cache", "name", "x", "head"],
    );
    assert!(asked.ends_with("head\n--fields\n"), "{asked}");

    for plain in [
        &["status"][..],
        &["record", "--dry-run"],
        &["record", "--fields"],
        &["log", "record"],
    ] {
        let (out, asked) = run_through("reads", 0, plain);
        assert_eq!(asked, format!("{}\n", plain.join("\n")), "{plain:?}");
        assert_eq!(out.stdout, b"historica-wrote-1\n", "its output is its own");
    }
}

/// A command that failed exits as it did, whichever kind it was.
#[cfg(unix)]
#[test]
fn run_exits_as_historica_did() {
    for arguments in [&["record"][..], &["status"]] {
        let (out, _) = run_through("fails", 3, arguments);
        assert_eq!(out.status.code(), Some(3), "{arguments:?}: {out:?}");
    }
}
