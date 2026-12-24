//! A pointer to a filesystem or a cache answers as what it points at does.
//!
//! Both traits have methods with defaults, and the default says "this cannot":
//! no modes, no links, no ordering, nothing kept. A `forwarding!` that leaves
//! one out compiles, and an `Arc<Disk>` then answers for less than a `Disk`.

use std::collections::BTreeSet;

/// The methods declared one level in, between `start` and `end`.
fn methods<'a>(source: &'a str, start: &str, end: &str, indent: &str) -> BTreeSet<&'a str> {
    let block = source.split(start).nth(1).expect(start);
    let block = block.split(end).next().expect(end);
    let found: BTreeSet<&str> = block
        .lines()
        .filter_map(|line| line.strip_prefix(indent)?.strip_prefix("fn "))
        .filter_map(|line| line.split(['(', '<']).next())
        .collect();
    assert!(!found.is_empty(), "no methods after {start:?}");
    found
}

#[test]
fn every_method_is_forwarded() {
    for (file, declared, source) in [
        (
            "src/fs.rs",
            "\npub trait Filesystem {",
            include_str!("../src/fs.rs"),
        ),
        (
            "src/cache.rs",
            "\npub trait Cache {",
            include_str!("../src/cache.rs"),
        ),
    ] {
        let declared = methods(source, declared, "\n}\n", "    ");
        let forwarded = methods(
            source,
            "\nmacro_rules! forwarding {",
            "\n}\n",
            "            ",
        );
        assert_eq!(declared, forwarded, "{file}");
    }
}
