//! A comment that names a source file by its path names one that exists.
//!
//! rustdoc resolves the code a comment links to (the `doc` job); this reads
//! the paths, which rustdoc does not.

use crate::Sh;
use std::collections::BTreeSet;
use std::process::Command;

/// Not `.md`, `.txt` or `.css`: those a comment names are mostly a made-up
/// repository's, or addresses the hub serves.
const EXTENSIONS: &[&str] = &["rs", "ts", "mjs", "sql", "sh", "toml", "json", "jsonc"];

/// The source paths a comment line names; none for a line of code. A `*`
/// begins a line inside a TypeScript `/** */`, and one of code in Rust.
fn paths(line: &str, typescript: bool) -> Vec<&str> {
    let line = line.trim_start();
    if !(line.starts_with("//") || typescript && line.starts_with(['*', '/'])) {
        return Vec::new();
    }
    line.trim_start_matches(['/', '!', '*'])
        .split(|c: char| !(c.is_ascii_alphanumeric() || "_-./:~@<>$*{}".contains(c)))
        .map(|word| word.split("::").next().unwrap_or(word))
        .map(|word| word.trim_end_matches(['.', ':']))
        // `file.rs:12` is a line of the file.
        .map(|word| match word.rsplit_once(':') {
            Some((path, line)) if line.bytes().all(|b| b.is_ascii_digit()) => path,
            _ => word,
        })
        .filter(|word| word.contains('/') && !word.contains([':', '~', '@', '<', '$', '*', '{']))
        .filter(|word| {
            word.rsplit_once('.')
                .is_some_and(|(stem, ext)| !stem.ends_with('/') && EXTENSIONS.contains(&ext))
        })
        .collect()
}

/// Whether `path` is a file here, given whole or from any directory down.
fn exists(path: &str, files: &BTreeSet<String>) -> bool {
    let tail = path.trim_start_matches("../").trim_start_matches("./");
    files.contains(tail) || files.iter().any(|f| f.ends_with(&format!("/{tail}")))
}

#[test]
fn every_file_a_comment_names_exists() {
    let sh = Sh::new();
    let listed = Command::new("git")
        .current_dir(&sh.root)
        .args(["ls-files", "--cached", "--others", "--exclude-standard"])
        .output()
        .expect("git runs");
    assert!(listed.status.success(), "git ls-files failed");
    let files: BTreeSet<String> = String::from_utf8_lossy(&listed.stdout)
        .lines()
        .filter(|path| sh.root.join(path).is_file())
        .map(str::to_owned)
        .collect();
    let mut dangling = Vec::new();
    for file in &files {
        let typescript = file.ends_with(".ts");
        if !(typescript || file.ends_with(".rs")) {
            continue;
        }
        let text = sh.read(file).unwrap();
        for (number, line) in text.lines().enumerate() {
            for path in paths(line, typescript) {
                if !exists(path, &files) {
                    dangling.push(format!("{file}:{}: {path}", number + 1));
                }
            }
        }
    }
    assert!(
        dangling.is_empty(),
        "comments name files that do not exist:\n  {}",
        dangling.join("\n  ")
    );
}

#[test]
fn a_path_is_read_out_of_the_prose_around_it() {
    let rust = |line| paths(line, false);
    assert_eq!(rust("//! See (`a/b.rs`)."), ["a/b.rs"]);
    assert_eq!(
        rust("/// a/b.rs:12, and ../c/d.ts::name"),
        ["a/b.rs", "../c/d.ts"]
    );
    assert!(rust("/// https://example.com/a.json and ~/x/y.rs and <root>/z.toml").is_empty());
    assert!(rust("let a = \"b/c.rs\";").is_empty());
    assert!(rust("*a = b/c.rs").is_empty());
    assert_eq!(paths(" * as `../a/b.rs` does", true), ["../a/b.rs"]);
}
