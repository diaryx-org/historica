//! Decision 0099: `historica` links no transport and starts `historica-fetch`.
//!
//! `tests/fetch.rs` and `tests/elsewhere.rs` are what check that a fetch
//! still fetches, since every one of them now crosses this boundary. What is
//! checked here is the boundary: which program is started, what it is handed,
//! and what is said when there is none.
#![cfg(all(unix, feature = "http"))]

use std::fs;
use std::os::unix::fs::PermissionsExt as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// A fresh directory for one test, inside the target directory.
fn scratch(test: &str) -> PathBuf {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("sibling-{test}"));
    let _ = fs::remove_dir_all(&path);
    fs::create_dir_all(&path).expect("a scratch directory");
    path
}

/// `historica` in a directory of its own, with nothing beside it.
///
/// A hard link rather than a copy. A copy is written through a descriptor,
/// and a test on another thread that starts a program while it is open
/// hands the child that descriptor, after which running the copy is refused
/// as a file still being written.
fn alone(at: &Path) -> PathBuf {
    fs::create_dir_all(at).expect("a directory for the program");
    let path = at.join("historica");
    fs::hard_link(env!("CARGO_BIN_EXE_historica"), &path).expect("linking the binary");
    path
}

/// A shell script standing in for `historica-fetch`.
fn stand_in(at: &Path, body: &str) {
    fs::create_dir_all(at).expect("a directory for the program");
    let path = at.join("historica-fetch");
    fs::write(&path, format!("#!/bin/sh\n{body}\n")).expect("the program");
    fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).expect("it to be runnable");
}

/// Run `program` in `directory`, with `path` as the whole of `PATH`.
fn run(program: &Path, directory: &Path, path: &Path, arguments: &[&str]) -> Output {
    Command::new(program)
        .env("HISTORICA_CACHE_DIR", directory.join("caches"))
        .env("PATH", path)
        .arg("-C")
        .arg(directory)
        .args(arguments)
        .current_dir(directory)
        .output()
        .expect("the binary this test crate builds")
}

#[test]
fn the_program_beside_this_one_is_started_before_one_on_the_path() {
    let base = scratch("beside");
    let program = alone(&base.join("bin"));
    stand_in(&base.join("bin"), "echo \"beside: $*\"");
    stand_in(&base.join("path"), "echo \"path: $*\"");

    let output = run(
        &program,
        &base,
        &base.join("path"),
        &["fetch", "u", "--history"],
    );
    assert!(output.status.success());
    assert_eq!(
        String::from_utf8_lossy(&output.stdout),
        format!(
            "beside: --cache-dir {} -C {} fetch u --history\n",
            base.join("caches").display(),
            base.display()
        ),
        "the cache directory, the folder, the command, and its arguments as given"
    );
}

#[test]
fn the_path_is_asked_where_nothing_is_beside() {
    let base = scratch("path");
    let program = alone(&base.join("bin"));
    stand_in(&base.join("path"), "echo \"path: $2 $3 $4\"; exit 7");

    let output = run(
        &program,
        &base,
        &base.join("path"),
        &["evict", "u", "a.bin"],
    );
    assert_eq!(
        String::from_utf8_lossy(&output.stdout),
        format!(
            "path: {} -C {}\n",
            base.join("caches").display(),
            base.display()
        ),
    );
    assert_eq!(
        output.status.code(),
        Some(7),
        "the other program's code is this one's"
    );
}

#[test]
fn a_fetch_with_no_program_to_make_it_says_which_is_missing() {
    let base = scratch("missing");
    let program = alone(&base.join("bin"));
    fs::create_dir_all(base.join("empty")).expect("an empty directory");

    let output = run(&program, &base, &base.join("empty"), &["fetch", "u"]);
    assert_eq!(output.status.code(), Some(1));
    let said = String::from_utf8_lossy(&output.stderr);
    assert!(said.starts_with("historica: "), "{said}");
    assert!(said.contains("`historica-fetch`"), "{said}");
    assert!(output.stdout.is_empty(), "nothing was fetched");
}

/// Every other command answers with no such program anywhere, which is the
/// point: none of them has a transport to load.
#[test]
fn a_command_that_fetches_nothing_needs_no_other_program() {
    let base = scratch("needless");
    let program = alone(&base.join("bin"));
    fs::create_dir_all(base.join("empty")).expect("an empty directory");

    let made = run(&program, &base, &base.join("empty"), &["init"]);
    assert!(made.status.success(), "{made:?}");
    let listed = run(&program, &base, &base.join("empty"), &["names"]);
    assert!(listed.status.success(), "{listed:?}");
}
