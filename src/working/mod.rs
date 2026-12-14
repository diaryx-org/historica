//! The folder beside the store, and what it does not take.
//!
//! Specified by `docs/decisions/0011-working-copy.md`. The working copy is the
//! directory holding `history/`, everything in it is tracked, and
//! `history/skipped/` names the exceptions. Nothing here is remembered between
//! commands: reading a working copy is a walk of the filesystem, every time.
//!
//! Decision 0043 leaves that sentence standing and makes it cheaper to keep.
//! [`Working::digest`] is what a comparison against the store actually asks
//! for, and a catalogue a host keeps ([`crate::cache`], decision 0078) says
//! what each path hashed to last time — believed only where the directory
//! still reports the size and the modification time that digest was taken
//! at, and only where that time is
//! strictly older than when the host kept it. It is not an index and holds no
//! content: delete it and every command says exactly what it said before,
//! having read the folder, which is what it would have done anyway.

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};
use std::fmt;
use std::io;
use std::path::{Path, PathBuf};

use crate::cache::{Cache, NoCache};
use crate::core::RevisionId;
use crate::format::check_path;
use crate::fs::{Disk, Entry, Filesystem, Stamp, read_to_string};
use crate::store::{HEADER_FILE, STORE_DIR};

mod catalogue;
mod glob;

pub use glob::{Glob, GlobPattern};

/// The directory in the store that says what history does not take.
///
/// Decision 0045: one rule to a file. What a single `skipped.txt` held was
/// always a set — [`Skipped::skips`] is `any(covers)`, so there is no order to
/// lose, a rule stated twice means what one means, and no rule can cancel
/// another because 0011 refused negation. Only the container was a sequence,
/// and a sequence is the thing two writers cannot both append to.
pub const SKIPPED_DIR: &str = "skipped";

/// What a rule file is called, after the label.
pub const RULE_SUFFIX: &str = ".txt";

/// The file `init` writes there: the grammar, and no rule.
///
/// It needs no special case in the reader. A file of comments states nothing,
/// which is exactly what decision 0027 asked the default to say.
pub const SKIPPED_NOTE_FILE: &str = "README.txt";

/// The name a directory rule takes inside the directory it names.
///
/// `skip target/` is `skipped/target/all.txt`, which parts it from
/// `skip target` at `skipped/target.txt` without either label having to spell
/// a trailing slash a filename cannot hold.
pub const UNDER_FILE: &str = "all.txt";

/// Label components longer than this are a name a filesystem may refuse.
///
/// Every filesystem in use allows 255 bytes; the margin is for the collision
/// suffix, and for the fact that a path component here is a path component
/// there.
const LABEL_BYTES: usize = 200;

/// What `history/skipped/` says.
///
/// Six keys on two axes, and the set closes there: decision 0051 makes what a
/// rule matches orthogonal to whether it travels, so `skip`, `skip-name` and
/// decision 0087's `skip-glob` each have a `private` spelling and no
/// combination is missing. The glob is the case a name cannot say, and it says
/// it in git's own pattern language, anchored and with one spelling to a
/// meaning; what follows is the argument for the two readable kinds. The matching
/// side stops at a path component — decision 0011 argues that the part people
/// get wrong about gitignore is never the pattern but which of five files won,
/// and 0045 found that precedence lived in the container. A star inside one
/// component introduces no order and no negation; a `/` inside a pattern would
/// introduce the whole dialect quarrel, so a value holds none.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Skipped {
    /// Each rule, with the file of `skipped/` that states it where one does.
    rules: Vec<(Rule, Option<String>)>,
}

/// One rule, which is one file of `history/skipped/`.
///
/// Public because writing the file is a thing a command does, and a rule that
/// renders itself is what keeps the writer from spelling a line the reader
/// would refuse.
///
/// Decision 0051: the travel axis is a second key rather than a bit on a rule,
/// because a bit is a second fact per rule and a second fact has to merge —
/// one rule held private on the laptop and shared on the desktop would leave
/// the union either leaking or holding a precedence rule, in the one container
/// 0045 spent a whole decision making order-free. The flag is part of the
/// rule's identity instead, so `skip x` and `private x` are two rules that
/// union like any other two, and both being present is a contradiction a
/// person wrote rather than an ambiguity a reader has to resolve.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Rule {
    /// What the rule matches.
    pub scope: Scope,
    /// Whether the rule's own text stays out of an export.
    pub private: bool,
}

/// What a rule matches, which is the grammar's two values times its two forms.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Scope {
    /// One exact path.
    Path(String),
    /// A directory and everything beneath it. Held without its trailing `/`.
    Under(String),
    /// A file's own name, at any depth.
    Name(Pattern),
    /// A directory's name at any depth, and everything beneath it.
    NameUnder(Pattern),
    /// Decision 0087: a file whose whole path a glob admits.
    Glob(Glob),
    /// Decision 0087: everything beneath a directory whose path a glob admits.
    GlobUnder(Glob),
}

impl Rule {
    /// A rule whose text an export carries.
    pub fn shared(scope: Scope) -> Self {
        Self {
            scope,
            private: false,
        }
    }

    /// A rule that keeps a file out of history and its own text out of a copy.
    pub fn private(scope: Scope) -> Self {
        Self {
            scope,
            private: true,
        }
    }

    /// Whether `export` writes this rule into the copy.
    pub fn travels(&self) -> bool {
        !self.private
    }

    /// Read one stated rule: a line, and for a glob, the `except` lines that
    /// follow it.
    ///
    /// An unknown key is an error rather than something to ignore. Decision
    /// 0011: a reader that ignored a key it had not heard of would record
    /// files somebody asked it to keep out, into a history that is
    /// append-only, and refusing to record is the recoverable half of that.
    pub fn parse(text: &str) -> Result<Self, MalformedSkip> {
        let mut lines = text.lines().enumerate();
        let Some((_, first)) = lines.next() else {
            return Err(MalformedSkip {
                at: 1,
                because: "a line is a key, a space, and a value",
            });
        };
        let mut reading = Self::parse_at(first, 1)?;
        for (index, line) in lines {
            reading.except_at(line, index + 1)?;
        }
        reading.finish()
    }

    /// The same, saying which line of its file the rule was on.
    fn parse_at(line: &str, at: usize) -> Result<Reading, MalformedSkip> {
        let (key, value) = line.split_once(' ').ok_or(MalformedSkip {
            at,
            because: "a line is a key, a space, and a value",
        })?;
        let (private, matching) = match key {
            "skip" => (false, Matching::Path),
            "private" => (true, Matching::Path),
            "skip-name" => (false, Matching::Name),
            "private-name" => (true, Matching::Name),
            "skip-glob" => (false, Matching::Glob),
            "private-glob" => (true, Matching::Glob),
            // Decision 0051 retires it: `skip-suffix .tmp` is `skip-name
            // *.tmp` with the meaning it always had, since the old rule was
            // already a match against the last component.
            "skip-suffix" => {
                return Err(MalformedSkip {
                    at,
                    because: "`skip-suffix` is retired: an ending is now \
                              `skip-name *` and the ending, matched against a \
                              file's own name",
                });
            }
            "except" => {
                return Err(MalformedSkip {
                    at,
                    because: "an `except` line follows the `skip-glob` or \
                              `private-glob` rule it narrows",
                });
            }
            _ => {
                return Err(MalformedSkip {
                    at,
                    because: "the keys are `skip`, `skip-name`, `skip-glob`, \
                              `private`, `private-name` and `private-glob`",
                });
            }
        };
        // A glob may end in an escaped space, which is how a name ending in
        // one is spelled; its own parser says what else it refuses.
        let spaced = value != value.trim() && matching != Matching::Glob;
        if value.is_empty() || spaced {
            return Err(MalformedSkip {
                at,
                because: "a value is not empty and carries no leading or trailing space",
            });
        }
        let under = value.ends_with('/');
        let value = match under {
            true => value.trim_end_matches('/'),
            false => value,
        };
        // The trailing slash is the whole of the parting, so a value that was
        // only slashes is a value that is now nothing.
        if value.is_empty() {
            return Err(MalformedSkip {
                at,
                because: "a value is not empty and carries no leading or trailing space",
            });
        }
        let refused = |because| MalformedSkip { at, because };
        let scope = match (matching, under) {
            (Matching::Path, false) => Scope::Path(crate::format::nfc(value).into_owned()),
            (Matching::Path, true) => Scope::Under(crate::format::nfc(value).into_owned()),
            (Matching::Name, false) => Scope::Name(Pattern::parse(value).map_err(refused)?),
            (Matching::Name, true) => Scope::NameUnder(Pattern::parse(value).map_err(refused)?),
            (Matching::Glob, under) => {
                let pattern = GlobPattern::parse(&crate::format::nfc(value)).map_err(refused)?;
                return Ok(Reading::Glob {
                    private,
                    under,
                    pattern,
                    except: Vec::new(),
                    at,
                });
            }
        };
        Ok(Reading::Done(Rule { scope, private }))
    }

    /// A glob rule from its value and its exceptions, each spelled as its
    /// line would spell it, trailing `/` and all.
    ///
    /// For the writers that are not a file, `skip --glob` and an import, so
    /// that what they build is refused for exactly what a file would be.
    pub fn glob(private: bool, value: &str, except: &[&str]) -> Result<Self, &'static str> {
        let text = std::iter::once(format!(
            "{} {value}",
            if private { "private-glob" } else { "skip-glob" }
        ))
        .chain(except.iter().map(|except| format!("except {except}")))
        .collect::<Vec<_>>()
        .join("\n");
        Self::parse(&text).map_err(|malformed| malformed.because)
    }

    /// The `skip` or `skip-name` rule that says exactly what this glob says.
    ///
    /// Decision 0087 keeps the readable kinds first, so a glob one of them can
    /// say is one `check` names, and an import writes as the readable rule.
    /// Only a glob with no exception: `**/` and a name holding no `?`, set or
    /// escape is `skip-name`, and a value with no wildcard at all is `skip`.
    pub fn readable(&self) -> Option<Rule> {
        let (glob, under) = match &self.scope {
            Scope::Glob(glob) => (glob, false),
            Scope::GlobUnder(glob) => (glob, true),
            _ => return None,
        };
        if !glob.except().is_empty() {
            return None;
        }
        let value = glob.pattern().as_str();
        let scope = if glob.pattern().is_literal() {
            match under {
                true => Scope::Under(value.to_owned()),
                false => Scope::Path(value.to_owned()),
            }
        } else {
            let name = value.strip_prefix("**/")?;
            if name.contains(['/', '?', '[', '\\']) {
                return None;
            }
            let pattern = Pattern::parse(name).ok()?;
            match under {
                true => Scope::NameUnder(pattern),
                false => Scope::Name(pattern),
            }
        };
        Some(Rule {
            scope,
            private: self.private,
        })
    }

    /// Where a writer files this rule, relative to `skipped/`.
    ///
    /// Decision 0045: the label is presentation and the content is the rule,
    /// which is 0003's sentence about every other file in the store. It has to
    /// be, because `skip docs/drafts/` holds a character no filename does — so
    /// the label mirrors the path into real directories instead, and the walk
    /// that reads them already recurses.
    ///
    /// A label the store cannot own falls back to the digest of the rule:
    /// 0018's collision suffix, arrived at from the rule alone rather than
    /// from what a directory already holds, so two replicas spelling one rule
    /// spell one filename. Decision 0051 adds two reasons to fall back — a
    /// pattern holding a `*`, which is a filename no Windows volume will carry
    /// and a shell will not leave alone, and the collision between a rule and
    /// its twin on the other axis, which `add_skipped` settles by writing the
    /// second under its digest.
    pub fn label(&self) -> String {
        let natural = match &self.scope {
            Scope::Path(path) => format!("{}{RULE_SUFFIX}", crate::naming::scrubbed(path)),
            Scope::Under(path) => format!("{}/{UNDER_FILE}", crate::naming::scrubbed(path)),
            Scope::Name(pattern) => {
                format!("name {}{RULE_SUFFIX}", crate::naming::scrubbed(&pattern.0))
            }
            Scope::NameUnder(pattern) => {
                format!("name {}/{UNDER_FILE}", crate::naming::scrubbed(&pattern.0))
            }
            // Decision 0087: a glob mirrors its value only where the value is
            // a path a folder can carry, and a rule with exceptions is more
            // than its value, so it takes the digest of all of it.
            Scope::Glob(glob) | Scope::GlobUnder(glob) => {
                let value = glob.pattern().as_str();
                let mirrorable = glob.except().is_empty()
                    && glob.pattern().is_literal()
                    && !value.split('/').any(crate::store::platform_name);
                if !mirrorable {
                    return self.digest_label();
                }
                match self.covers_everything_under() {
                    true => format!("glob {}/{UNDER_FILE}", crate::naming::scrubbed(value)),
                    false => format!("glob {}{RULE_SUFFIX}", crate::naming::scrubbed(value)),
                }
            }
        };
        match self.spellable(&natural) {
            true => natural,
            false => self.digest_label(),
        }
    }

    /// The label a rule takes where the natural one is somebody else's.
    ///
    /// Derived from the rule and nothing else, so two replicas that both have
    /// to fall back fall back to one name. The rendered line carries the key,
    /// so a private rule and its shared twin derive two names.
    pub fn digest_label(&self) -> String {
        format!(
            "{}{RULE_SUFFIX}",
            crate::format::digest(self.to_string().as_bytes())
                .abbreviate(crate::naming::DIGEST_CHARS)
        )
    }

    /// Whether the natural label is one this directory can carry.
    ///
    /// Five ways it is not, and each would lose a rule silently rather than
    /// loudly: a name the reader skips as the platform's (0022), a name
    /// already meaning something else here, a component no filesystem will
    /// take, and — decision 0051 — a value holding a `*`, which is a character
    /// `naming::scrubbed` passes through untouched and no Windows volume will
    /// carry.
    fn spellable(&self, natural: &str) -> bool {
        let last = natural.rsplit('/').next().unwrap_or(natural);
        if crate::store::platform_name(last) || natural == SKIPPED_NOTE_FILE {
            return false;
        }
        if last == UNDER_FILE && !self.covers_everything_under() {
            return false;
        }
        if natural.contains('*') {
            return false;
        }
        natural
            .split('/')
            .all(|component| !component.is_empty() && component.len() <= LABEL_BYTES)
    }

    /// Whether this rule's scope is a directory and what hangs beneath it.
    fn covers_everything_under(&self) -> bool {
        matches!(
            self.scope,
            Scope::Under(_) | Scope::NameUnder(_) | Scope::GlobUnder(_)
        )
    }

    /// Whether this rule covers a path.
    pub fn covers(&self, path: &str) -> bool {
        match &self.scope {
            Scope::Path(exact) => path == exact,
            Scope::Under(prefix) => path
                .strip_prefix(prefix.as_str())
                .is_some_and(|rest| rest.starts_with('/')),
            Scope::Name(pattern) => pattern.matches(last_component(path)),
            // Every component but the last, because a name-and-under rule
            // names a directory: `skip-name build/` does not cover a file
            // called `build`, exactly as `skip target/` does not.
            Scope::NameUnder(pattern) => {
                let mut components: Vec<&str> = path.split('/').collect();
                components.pop();
                components.iter().any(|name| pattern.matches(name))
            }
            Scope::Glob(glob) => glob.admits(&path.split('/').collect::<Vec<_>>()),
            // Decision 0087: each directory above the file, tested whole, and
            // an exception tested against the same directory. That is what
            // keeps a file beneath an excluded directory excluded, as git does.
            Scope::GlobUnder(glob) => {
                let components: Vec<&str> = path.split('/').collect();
                (1..components.len()).any(|depth| glob.admits(&components[..depth]))
            }
        }
    }
}

/// Which of decision 0087's three kinds of matching a key names.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Matching {
    Path,
    Name,
    Glob,
}

/// A rule part way through being read: whole, or a glob still taking the
/// `except` lines that follow it.
enum Reading {
    Done(Rule),
    Glob {
        private: bool,
        under: bool,
        pattern: GlobPattern,
        except: Vec<GlobPattern>,
        /// The rule's own line, which a refusal of the whole rule names.
        at: usize,
    },
}

impl Reading {
    /// Take one more line of the rule's file.
    fn except_at(&mut self, line: &str, at: usize) -> Result<(), MalformedSkip> {
        let Some(value) = line.strip_prefix("except ") else {
            return Err(MalformedSkip {
                at,
                because: "a file states one rule, and this is a second",
            });
        };
        let Reading::Glob { under, except, .. } = self else {
            return Err(MalformedSkip {
                at,
                because: "an `except` line narrows a `skip-glob` or `private-glob` \
                          rule, and this file states another kind",
            });
        };
        let value = match (value.strip_suffix('/'), *under) {
            (Some(value), true) => value,
            (None, false) => value,
            (Some(_), false) => {
                return Err(MalformedSkip {
                    at,
                    because: "an exception to a file rule names files, so it ends \
                              without `/`, or it could never apply",
                });
            }
            (None, true) => {
                return Err(MalformedSkip {
                    at,
                    because: "an exception to a directory rule names directories, so \
                              it ends in `/`, or it could never apply",
                });
            }
        };
        let pattern = GlobPattern::parse(&crate::format::nfc(value))
            .map_err(|because| MalformedSkip { at, because })?;
        except.push(pattern);
        Ok(())
    }

    /// The rule, once every line is read.
    fn finish(self) -> Result<Rule, MalformedSkip> {
        match self {
            Reading::Done(rule) => Ok(rule),
            Reading::Glob {
                private,
                under,
                pattern,
                except,
                at,
            } => {
                let glob =
                    Glob::new(pattern, except).map_err(|because| MalformedSkip { at, because })?;
                Ok(Rule {
                    scope: match under {
                        true => Scope::GlobUnder(glob),
                        false => Scope::Glob(glob),
                    },
                    private,
                })
            }
        }
    }
}

impl fmt::Display for Rule {
    /// The line the file holds, which [`Skipped::rule_in`] reads back.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let key = match (&self.scope, self.private) {
            (Scope::Path(_) | Scope::Under(_), false) => "skip",
            (Scope::Path(_) | Scope::Under(_), true) => "private",
            (Scope::Name(_) | Scope::NameUnder(_), false) => "skip-name",
            (Scope::Name(_) | Scope::NameUnder(_), true) => "private-name",
            (Scope::Glob(_) | Scope::GlobUnder(_), false) => "skip-glob",
            (Scope::Glob(_) | Scope::GlobUnder(_), true) => "private-glob",
        };
        write!(f, "{key} {}", self.scope)
    }
}

impl fmt::Display for Scope {
    /// The value half of a rule's line, which is what a message about two
    /// rules covering one thing has to be able to name without the key.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Scope::Path(value) => f.write_str(value),
            Scope::Under(value) => write!(f, "{value}/"),
            Scope::Name(pattern) => write!(f, "{pattern}"),
            Scope::NameUnder(pattern) => write!(f, "{pattern}/"),
            // The exceptions are part of the value, one line each, which is
            // what makes the rule's text its file and its digest.
            Scope::Glob(glob) => {
                write!(f, "{}", glob.pattern())?;
                for except in glob.except() {
                    write!(f, "\nexcept {except}")?;
                }
                Ok(())
            }
            Scope::GlobUnder(glob) => {
                write!(f, "{}/", glob.pattern())?;
                for except in glob.except() {
                    write!(f, "\nexcept {except}/")?;
                }
                Ok(())
            }
        }
    }
}

/// A value matched against one path component, in which `*` is the only
/// metacharacter.
///
/// Decision 0051: any run of characters, including an empty one and including
/// a leading dot, so `*.tmp` covers `.tmp` and `*` needs no companion rule for
/// dotfiles. No `?`, no character classes, no `**`, no negation, and no
/// escaping — a name that genuinely holds a star is spelled with `skip
/// <path>`, which is exact, so the pattern never has to express a literal one.
///
/// The value holds no `/`. Every dialect quarrel worth having is about
/// separators, and forbidding one stops all of them existing: what remains is
/// a matcher a stranger writes in ten lines and gets right, which is the
/// standard decision 0004 holds every other part of this format to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pattern(String);

impl Pattern {
    /// Read a pattern, refusing the two values that are not one.
    ///
    /// A value holding a `/` is refused, naming `skip <path>` as what spells a
    /// path. A value that is only stars is refused because it says *the whole
    /// folder*, which is a request `skip` already refuses when it is spelled
    /// as the repository root, and rules exist to name the exceptions.
    pub fn parse(value: &str) -> Result<Self, &'static str> {
        if value.is_empty() {
            return Err("a pattern is not empty");
        }
        if value.contains('/') {
            return Err(
                "a pattern is one path component and holds no `/`: a path is \
                        spelled with `skip`",
            );
        }
        if value.chars().all(|character| character == '*') {
            return Err(
                "a pattern of nothing but `*` is the whole folder, which rules \
                        exist to name the exceptions to",
            );
        }
        Ok(Self(crate::format::nfc(value).into_owned()))
    }

    /// Whether this pattern matches one path component.
    ///
    /// Case-sensitive, as everything else here is. Leftmost-first for the
    /// runs between stars, which is exact rather than approximate: consuming a
    /// run as early as possible leaves the most for whatever follows it, so no
    /// backtracking can succeed where this fails.
    pub fn matches(&self, component: &str) -> bool {
        let mut runs = self.0.split('*');
        let first = runs.next().unwrap_or_default();
        let Some(mut rest) = component.strip_prefix(first) else {
            return false;
        };
        let runs: Vec<&str> = runs.collect();
        let Some((last, between)) = runs.split_last() else {
            // No star at all, so the pattern is the whole component.
            return rest.is_empty();
        };
        for run in between {
            match rest.find(run) {
                Some(at) => rest = &rest[at + run.len()..],
                None => return false,
            }
        }
        rest.len() >= last.len() && rest.ends_with(last)
    }

    /// The value as it was written, which [`Pattern::parse`] reads back.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for Pattern {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// A path's own name, which is what a `skip-name` rule is matched against.
fn last_component(path: &str) -> &str {
    path.rsplit('/').next().unwrap_or(path)
}

/// What `init` writes into `history/skipped/README.txt`.
///
/// Decision 0027: the file explains the rule syntax and states no rules.
/// Defaults belong to a host or project that knows what its files mean; the
/// history library does not silently leave anything out.
pub const SKIPPED_NOTE: &str = "\
# What recording does not take: one rule to a file, and this file states none.
# A rule is a key, a space, and a value. `skip <path>` names one file and
# `skip <path>/` everything under a directory; `skip-name <name>` matches a
# file's own name at any depth and `skip-name <name>/` a directory's, where
# `*` stands for any run of characters within the one name. A `#` line says
# nothing.
#
# What a name cannot say, `skip-glob <pattern>` says in gitignore's pattern
# language, always matched from the top of this folder: `**/` is any depth,
# so git's `*.log` is `skip-glob **/*.log`, and a trailing `/` names a
# directory and everything beneath it. `except <pattern>` lines after it, in
# the same file, narrow that rule and no other.
#
# `private`, `private-name` and `private-glob` say the same things and are not written into an
# `export`, which is the only copy this design builds smaller than the store.
# A path covered both privately and shared is named in the copy anyway, and
# `check` reports it.
#
# The filename is a label for whoever opens this folder; the rule is what the
# file holds. Delete a file to drop its rule, and note that a store you receive
# from can hand it back, because a copy cannot tell a rule you deleted from a
# rule it has not seen yet.
";

impl Skipped {
    /// Skip nothing, which is what a store with an empty directory says.
    pub fn none() -> Self {
        Self::default()
    }

    /// Every rule these files state, with a rule stated twice counted once.
    ///
    /// The order is the order they were found in, which is the order the
    /// directory sorts — and it means nothing, because [`Skipped::skips`] asks
    /// every rule.
    pub fn from_rules(rules: impl IntoIterator<Item = Rule>) -> Self {
        Self::stated(rules.into_iter().map(|rule| (rule, None)))
    }

    /// The same, each rule with the file of `skipped/` that states it.
    ///
    /// The file is what deleting a rule means, so it is what a message about
    /// a rule has to be able to name.
    pub fn stated(rules: impl IntoIterator<Item = (Rule, Option<String>)>) -> Self {
        let mut held: Vec<(Rule, Option<String>)> = Vec::new();
        for (rule, file) in rules {
            if !held.iter().any(|(had, _)| *had == rule) {
                held.push((rule, file));
            }
        }
        Self { rules: held }
    }

    /// The rule one file states, or none where it states only comments.
    ///
    /// A file stating two rules is refused, and the error names the file
    /// rather than a line inside it — which is the better half of the trade
    /// decision 0045 makes, since the fix is now to split one file in two.
    pub fn rule_in(text: &str) -> Result<Option<Rule>, MalformedSkip> {
        let mut found: Option<Reading> = None;
        for (index, line) in text.lines().enumerate() {
            let at = index + 1;
            if line.is_empty() {
                continue;
            }
            // Decision 0022: a comment states nothing, so 0011's reason for
            // refusing an unknown key — that a reader which ignored one would
            // record files somebody asked it to keep out — does not reach it.
            if line.starts_with('#') {
                continue;
            }
            match &mut found {
                Some(reading) => reading.except_at(line, at)?,
                None => found = Some(Rule::parse_at(line, at)?),
            }
        }
        found.map(Reading::finish).transpose()
    }

    /// The spelling that replaces a retired key this file still states.
    ///
    /// Decision 0051 refuses `skip-suffix` by name, and the refusal is worth
    /// more than "unknown key" because there is an exact replacement and the
    /// reader can spell it. `check` reports it; the loader stops at it, as it
    /// stops at anything it cannot read.
    pub fn retired_in(text: &str) -> Option<String> {
        text.lines()
            .filter(|line| !line.is_empty() && !line.starts_with('#'))
            .find_map(|line| {
                let value = line.strip_prefix("skip-suffix ")?.trim();
                match value.is_empty() {
                    true => None,
                    false => Some(format!("skip-name *{value}")),
                }
            })
    }

    /// Whether history takes this path.
    pub fn skips(&self, path: &str) -> bool {
        self.rules.iter().any(|(rule, _)| rule.covers(path))
    }

    /// Whether a directory is skipped whole, so that walking it is pointless.
    ///
    /// Public because a path a person typed may name the directory rather than
    /// a file in it, and a command that could not tell "no such path" from
    /// "a rule keeps that path out" would say the wrong one of the two.
    pub fn skips_directory(&self, path: &str) -> bool {
        self.rules.iter().any(|(rule, _)| match &rule.scope {
            Scope::Under(prefix) | Scope::Path(prefix) => path == prefix,
            // Decision 0051: the directory's own name, which is what keeps
            // 0039 able to tell "no such path" from "a rule keeps that path
            // out" now that a rule can name a directory without spelling one.
            Scope::NameUnder(pattern) => pattern.matches(last_component(path)),
            Scope::GlobUnder(glob) => glob.admits(&path.split('/').collect::<Vec<_>>()),
            Scope::Name(_) | Scope::Glob(_) => false,
        })
    }

    /// Every rule, in the order the directory states them.
    pub fn rules(&self) -> impl Iterator<Item = &Rule> {
        self.rules.iter().map(|(rule, _)| rule)
    }

    /// Every rule with the file of `skipped/` that states it, where the rules
    /// were read from a store rather than assembled.
    pub fn stating(&self) -> impl Iterator<Item = (&Rule, Option<&str>)> {
        self.rules
            .iter()
            .map(|(rule, file)| (rule, file.as_deref()))
    }

    /// Every rule an `export` carries, in the order the directory states them.
    ///
    /// Decision 0051 supersedes the half of 0042 that named rules: a copy that
    /// silently dropped `skip target/` is a copy whose first `record` offers
    /// to record the recipient's build output, which is the failure 0011 wrote
    /// rules to prevent, arriving because the rules did not.
    pub fn travelling(&self) -> impl Iterator<Item = &Rule> {
        self.rules
            .iter()
            .map(|(rule, _)| rule)
            .filter(|rule| rule.travels())
    }

    /// How many rules an `export` holds back.
    pub fn withheld(&self) -> usize {
        self.rules.iter().filter(|(rule, _)| rule.private).count()
    }

    /// Which file of `skipped/` states this rule.
    pub fn file_of(&self, rule: &Rule) -> Option<&str> {
        self.rules
            .iter()
            .find(|(had, _)| had == rule)
            .and_then(|(_, file)| file.as_deref())
    }

    /// How many rules the directory states.
    pub fn len(&self) -> usize {
        self.rules.len()
    }

    /// Whether the directory states no rules.
    pub fn is_empty(&self) -> bool {
        self.rules.is_empty()
    }
}

/// A file of `history/skipped/` that was not one rule.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub struct MalformedSkip {
    /// The line, counted from one.
    pub at: usize,
    /// What was wanted there.
    pub because: &'static str,
}

impl fmt::Display for MalformedSkip {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "line {}: {}", self.at, self.because)
    }
}

impl std::error::Error for MalformedSkip {}

/// The tracked files, by path, as the folder stands.
///
/// Holds the filesystem it was read from, so that [`Working::text`] and
/// [`Working::bytes`] read the same folder the walk saw. A working copy read
/// from one filesystem and read back through another would be describing a
/// folder it had never looked at — and because the filesystem is a type
/// parameter, [`crate::record::record`] can insist that a working copy and the
/// store it is recorded into are the same kind of folder.
#[derive(Debug, Clone)]
pub struct Working<F = Disk> {
    filesystem: F,
    /// The folder this is.
    root: PathBuf,
    files: BTreeMap<String, PathBuf>,
    /// Which tracked paths are links, and what each points at.
    ///
    /// Decision 0040: read during the walk, with the walk's own promise that
    /// nothing is followed. `None` against a path is the filesystem saying it
    /// cannot read the target — 0034's answer, doing 0034's work — and a
    /// recorder that gets it states nothing about that link.
    links: BTreeMap<String, Option<String>>,
    /// What the directory said about each tracked regular file, where it says
    /// anything at all.
    ///
    /// Decision 0043. Empty on a filesystem that reports no
    /// [`Stamp`](crate::fs::Stamp), which is the whole of what such a
    /// filesystem loses: every digest below is worked out by reading.
    stamps: HashMap<String, Stamp>,
    modes: HashMap<String, bool>,
    /// The digest of each tracked file, once anything has asked for it.
    ///
    /// Seeded from what a host kept of the folder with the entries the
    /// stamps above allow, and filled in by reading for everything else. Behind a
    /// cell because a working copy is read through a shared reference while it
    /// answers questions about itself — the same reason the store's own reads
    /// are.
    known: RefCell<Known>,
    refused: Vec<(String, String)>,
    /// Every directory below the root that is another working copy's store.
    ///
    /// Decision 0084: found by the walk, never descended, and never tracked,
    /// for the reason this folder's own `history/` is not.
    stores: Vec<String>,
}

/// What this pass knows about the folder's content, and whether it learned any
/// of it the expensive way.
#[derive(Debug, Clone, Default)]
struct Known {
    digests: HashMap<String, RevisionId>,
    /// Whether anything here was worked out rather than taken from the
    /// catalogue. A folder nobody has touched learns nothing, and rewriting
    /// the file for it would be the whole catalogue's bytes for no change at
    /// all, on every command.
    learned: bool,
}

#[cfg(feature = "disk")]
impl Working<Disk> {
    /// Walk `root` on disk, taking every file the rules leave.
    pub fn read(root: &Path, skipped: &Skipped) -> Result<Self, WorkingError> {
        Self::read_on(Disk, root, skipped)
    }

    /// The same, believing what `cache` kept of the folder where it still
    /// stands.
    ///
    /// [`Working::read_caching_on`] says what that means.
    pub fn read_caching<C: Cache + ?Sized>(
        root: &Path,
        skipped: &Skipped,
        cache: &C,
    ) -> Result<Self, WorkingError> {
        Self::read_caching_on(Disk, root, skipped, cache)
    }

    /// A folder nothing walked, for the acts that do not consult one.
    ///
    /// Decision 0059's reword restates every fact its predecessor stated and
    /// asks the folder nothing, so a caller performing one has no walk to
    /// hand in — and reading one to ignore it would let a file the walk
    /// refuses turn a message into a failure.
    pub fn unread(root: &Path) -> Self {
        Self::unread_on(Disk, root)
    }
}

impl<F: Filesystem> Working<F> {
    /// The same, for a caller with its own filesystem.
    pub fn unread_on(filesystem: F, root: &Path) -> Self {
        Self {
            filesystem,
            root: root.to_path_buf(),
            files: BTreeMap::new(),
            links: BTreeMap::new(),
            stamps: HashMap::new(),
            modes: HashMap::new(),
            known: RefCell::new(Known::default()),
            refused: Vec::new(),
            stores: Vec::new(),
        }
    }

    /// Walk `root` on `filesystem`, taking every file the rules leave.
    ///
    /// `history/` is never tracked and needs no rule. A name that is not UTF-8,
    /// or anything that is neither a regular file nor a link, is refused by
    /// name rather than skipped quietly: decision 0011 puts the difference
    /// between losing work and not at one error message.
    ///
    /// Decision 0040 takes symbolic links off that list. A link is a thing a
    /// folder holds, so the walk *reads* it — with
    /// [`Filesystem::link_target`], which follows nothing — and takes it as a
    /// tracked path whose content is a target rather than bytes.
    ///
    /// Decision 0015: the refusals are collected rather than raised one at a
    /// time, so that `status` can list a folder's whole set and a person can
    /// write the `skip` rules in one pass. `record` raises the collection,
    /// which is the same refusal on the same files. What still returns here is
    /// [`WorkingError::Io`] — a directory that cannot be read is not a fact
    /// about the folder, it is not knowing, and a walk that collected it would
    /// describe a folder while quietly missing part of it.
    ///
    /// Every file is hashed where a question needs its digest, since nothing
    /// is kept from one walk to the next: [`Working::read_caching_on`] takes
    /// what a host kept.
    pub fn read_on(filesystem: F, root: &Path, skipped: &Skipped) -> Result<Self, WorkingError> {
        Self::read_with(filesystem, root, skipped, None::<&NoCache>)
    }

    /// The same, believing what `cache` kept of the folder where it still
    /// stands.
    ///
    /// Decision 0043, and [`crate::cache`] for the whole of what a host owes.
    /// An entry the host kept is believed only where the filesystem still
    /// reports the size and modification time it was kept with, and only if
    /// that time is older than when the host kept it; every other file is
    /// hashed where a question needs it. [`Working::remember`] hands the host
    /// what this walk worked out, so the next one need not.
    ///
    /// The host keeps it outside the folder and outside the store: a cache
    /// inside either is walked, or carried by a sync to devices whose copy of
    /// the folder it says nothing true about.
    pub fn read_caching_on<C: Cache + ?Sized>(
        filesystem: F,
        root: &Path,
        skipped: &Skipped,
        cache: &C,
    ) -> Result<Self, WorkingError> {
        Self::read_with(filesystem, root, skipped, Some(cache))
    }

    fn read_with<C: Cache + ?Sized>(
        filesystem: F,
        root: &Path,
        skipped: &Skipped,
        cache: Option<&C>,
    ) -> Result<Self, WorkingError> {
        let mut found = Found::default();
        walk(&filesystem, root, "", skipped, &mut found)?;
        found.stores.sort();
        // Decision 0043: what the last command hashed, kept only where the
        // directory still reports the size and the time it hashed it at. A
        // filesystem that reports neither hands back nothing here, and every
        // digest below is worked out by reading — which is what every command
        // did before this existed.
        let digests = match cache {
            Some(cache) => catalogue::believed(cache, &found.stamps),
            None => HashMap::new(),
        };
        Ok(Self {
            filesystem,
            root: root.to_path_buf(),
            files: found.files,
            links: found.links,
            stamps: found.stamps,
            modes: found.modes,
            known: RefCell::new(Known {
                digests,
                learned: false,
            }),
            refused: found.refused,
            stores: found.stores,
        })
    }

    /// The filesystem this working copy was read from.
    pub fn filesystem(&self) -> &F {
        &self.filesystem
    }

    /// Every path the walk would not take, with the short reason.
    pub fn refused(&self) -> &[(String, String)] {
        &self.refused
    }

    /// Every directory below the root holding a store of its own, in order.
    ///
    /// Decision 0084: the folder that store sits in is another working copy,
    /// and its files are this one's too, since this folder holds them. The
    /// store is not: the walk did not go into it, and nothing here tracks,
    /// writes or skips anything beneath it.
    pub fn stores(&self) -> &[String] {
        &self.stores
    }

    /// The store below the root that holds this path, if one does.
    pub fn store_holding(&self, path: &str) -> Option<&str> {
        self.stores
            .iter()
            .find(|store| {
                path.strip_prefix(store.as_str())
                    .is_some_and(|rest| rest.is_empty() || rest.starts_with('/'))
            })
            .map(String::as_str)
    }

    /// Hash missing regular files together where supported. Leave
    /// failures to the ordinary lookup to report in survey order.
    pub(crate) fn prepare_digests(&self, wants: impl Fn(&str) -> bool) {
        if self
            .files
            .len()
            .saturating_sub(self.known.borrow().digests.len())
            < 64
        {
            return;
        }
        let (names, paths): (Vec<_>, Vec<_>) = {
            let known = self.known.borrow();
            self.files
                .iter()
                .filter(|(name, _)| {
                    !known.digests.contains_key(*name) && !self.is_link(name) && wants(name)
                })
                .map(|(name, path)| (name, path.as_path()))
                .unzip()
        };
        if let Some(results) = self.filesystem.digest_batch(&paths) {
            let mut known = self.known.borrow_mut();
            for (name, result) in names.into_iter().zip(results) {
                if let Ok(id) = result {
                    known.digests.insert(name.clone(), id);
                    known.learned = true;
                }
            }
        }
    }

    /// Every tracked path, in order, with where it is on disk.
    pub fn iter(&self) -> impl Iterator<Item = (&String, &PathBuf)> {
        self.files.iter()
    }

    /// Where one tracked path is on disk.
    pub fn get(&self, path: &str) -> Option<&PathBuf> {
        self.files.get(path)
    }

    /// Where a path is on disk, whether or not the walk found it.
    ///
    /// Decision 0033: a folder may spell a name decomposed where the tree
    /// spells it in normal form C, so a path the walk *did* find is opened
    /// under the spelling the folder actually uses, and only a path it did not
    /// is joined onto the root as given.
    pub fn on_disk(&self, path: &str) -> PathBuf {
        self.files
            .get(path)
            .cloned()
            .unwrap_or_else(|| self.root.join(path))
    }

    /// Whether the folder holds this path.
    pub fn holds(&self, path: &str) -> bool {
        self.files.contains_key(path)
    }

    /// How many files are tracked.
    pub fn len(&self) -> usize {
        self.files.len()
    }

    /// Whether nothing is tracked.
    pub fn is_empty(&self) -> bool {
        self.files.is_empty()
    }

    /// One file's text, refused if it is not UTF-8.
    ///
    /// 0007's items are lines of text, so this is the boundary a file already
    /// recorded as lines is held to. A file nobody has recorded yet is offered
    /// to [`sniff`](Self::sniff) instead, which decides what kind it is rather
    /// than refusing it.
    pub fn text(&self, path: &str) -> Result<String, WorkingError> {
        let on_disk = self.regular(path)?;
        match read_to_string(&self.filesystem, on_disk) {
            Ok(text) => Ok(text),
            Err(error) if error.kind() == io::ErrorKind::InvalidData => {
                Err(WorkingError::NotText {
                    path: path.to_owned(),
                })
            }
            Err(error) => Err(WorkingError::io(on_disk, error)),
        }
    }

    /// One file's bytes, whatever they are.
    ///
    /// Decision 0017: a file that is not text is content that arrives whole
    /// rather than content this format cannot hold.
    pub fn bytes(&self, path: &str) -> Result<Vec<u8>, WorkingError> {
        let on_disk = self.regular(path)?;
        self.filesystem
            .read(on_disk)
            .map_err(|error| WorkingError::io(on_disk, error))
    }

    /// What one tracked file's bytes hash to.
    ///
    /// Decision 0043, and the question `status` and `record` ask before they
    /// ask for a file's content: identity comes from content, so *has this
    /// changed* is a comparison of digests, and the digest the store already
    /// states is on the other side of it.
    ///
    /// Answered from the catalogue a host kept where the directory
    /// says the file has not been written to since that digest was taken, and
    /// by reading the file otherwise — in pieces where the filesystem offers
    /// them, so a photograph costs a buffer rather than its own size. Which of
    /// the two happened changes how long this took and nothing else.
    pub fn digest(&self, path: &str) -> Result<RevisionId, WorkingError> {
        // Only regular files from this walk can populate the digest map.
        if !self.is_link(path)
            && let Some(known) = self.known.borrow().digests.get(path).copied()
        {
            return Ok(known);
        }
        let on_disk = self.regular(path)?;
        let digest = crate::fs::digest_of(&self.filesystem, on_disk)
            .map_err(|error| WorkingError::io(on_disk, error))?;
        let mut known = self.known.borrow_mut();
        known.digests.insert(path.to_owned(), digest);
        known.learned = true;
        Ok(digest)
    }

    /// One file's bytes, and the digest this read found them to have.
    ///
    /// Decision 0036's rule, applied one level up: *a lookup hashes what it
    /// reads before believing it*. The catalogue says where to look and never
    /// what is there, so whatever it said about this path, these bytes are
    /// what the path holds — and a catalogue that was wrong about a file is
    /// corrected by the read it caused rather than costing that read on every
    /// command afterwards.
    pub fn bytes_and_digest(&self, path: &str) -> Result<(Vec<u8>, RevisionId), WorkingError> {
        let bytes = self.bytes(path)?;
        let found = crate::format::digest(&bytes);
        self.correct(path, found);
        Ok((bytes, found))
    }

    /// One file's digest, taken by reading it whatever the catalogue thinks.
    ///
    /// [`Working::digest`] answers from what a host kept where the
    /// directory allows it; this is the same number worked out afresh, in
    /// pieces, and written back over whatever was believed. Decision 0036's
    /// rule for a caller that is about to act on the answer: a catalogue that
    /// was wrong about a file is corrected by the read it caused.
    pub fn reread_digest(&self, path: &str) -> Result<RevisionId, WorkingError> {
        self.reread_measured(path).map(|(found, _)| found)
    }

    /// [`Working::reread_digest`], and how many bytes the read found.
    ///
    /// Decision 0083: what `record` states on a `bytes` line, both numbers
    /// taken from the one pass so they describe the same bytes.
    pub fn reread_measured(&self, path: &str) -> Result<(RevisionId, u64), WorkingError> {
        let on_disk = self.regular(path)?;
        let (found, size) = crate::fs::measure_of(&self.filesystem, on_disk)
            .map_err(|error| WorkingError::io(on_disk, error))?;
        self.correct(path, found);
        Ok((found, size))
    }

    /// What kind of file this is and what it hashes to, in one pass.
    ///
    /// Decision 0017 sniffs a file's kind from its own bytes exactly once, when
    /// it is added, and decision 0043 wants its digest at the same moment. This
    /// is both, taken over the pieces the filesystem hands over — and decision
    /// 0067 is the third thing it is: the bytes are accumulated only while the
    /// file still looks like text, and dropped the instant it does not, so a
    /// photograph being added costs the buffer its first few hundred bytes
    /// filled and never the photograph.
    ///
    /// `Some(bytes)` is a file of lines, with its content; `None` is a file of
    /// bytes, whose content is on disk and stays there.
    pub fn sniff(&self, path: &str) -> Result<(RevisionId, Option<Vec<u8>>), WorkingError> {
        self.sniff_measured(path)
            .map(|(found, _, text)| (found, text))
    }

    /// [`Working::sniff`], and how many bytes the pass found.
    ///
    /// Decision 0083: a file that turns out to be bytes is stated with its
    /// size, counted in the same pass as the digest it is stated beside.
    pub fn sniff_measured(
        &self,
        path: &str,
    ) -> Result<(RevisionId, u64, Option<Vec<u8>>), WorkingError> {
        let on_disk = self.regular(path)?;
        let mut hasher = crate::format::Hasher::new();
        let mut sniff = TextSniff::default();
        let mut size = 0u64;
        let streamed = self
            .filesystem
            .read_in_pieces(on_disk, &mut |piece| {
                hasher.update(piece);
                sniff.take(piece);
                size += piece.len() as u64;
            })
            .map_err(|error| WorkingError::io(on_disk, error))?;
        if streamed.is_none() {
            let held = self
                .filesystem
                .read(on_disk)
                .map_err(|error| WorkingError::io(on_disk, error))?;
            hasher.update(&held);
            sniff.take(&held);
            size = held.len() as u64;
        }
        let found = hasher.finish();
        self.correct(path, found);
        Ok((found, size, sniff.finish()))
    }

    /// One file's text, and the digest this read found its bytes to have.
    ///
    /// [`Working::bytes_and_digest`] for the files that are lines.
    pub fn text_and_digest(&self, path: &str) -> Result<(String, RevisionId), WorkingError> {
        let text = self.text(path)?;
        let found = crate::format::digest(text.as_bytes());
        self.correct(path, found);
        Ok((text, found))
    }

    /// Replace what is known about a path with what a read of it found.
    fn correct(&self, path: &str, found: RevisionId) {
        let mut known = self.known.borrow_mut();
        if known.digests.insert(path.to_owned(), found) != Some(found) {
            known.learned = true;
        }
    }

    /// Hand `cache` what this pass worked out, so the next one need not.
    ///
    /// Called once, by whatever has finished asking — the catalogue is handed
    /// over whole, and a caller that handed it over after every question
    /// would be quadratic in the size of the folder. Nothing is reported: a
    /// host that could not keep it costs the next command time, and nothing
    /// was lost, because nothing here was information.
    ///
    /// A folder that learned nothing hands over nothing, so a `status` on a
    /// folder nobody has touched leaves the host's catalogue as it was.
    pub fn remember<C: Cache + ?Sized>(&self, cache: &C) {
        let known = self.known.borrow();
        if !known.learned || self.stamps.is_empty() {
            return;
        }
        cache.keep_folder(&catalogue::entries(&known.digests, &self.stamps));
    }

    /// Whether one tracked file can be run, or `None` where this filesystem
    /// has no such bit.
    ///
    /// Decision 0034: `None` is not `false`. A recorder that cannot see the
    /// bit states nothing about it and leaves the recorded value standing,
    /// which is what stops two machines flipping it at each other.
    pub fn executable(&self, path: &str) -> Result<Option<bool>, WorkingError> {
        if !self.is_link(path)
            && let Some(&mode) = self.modes.get(path)
        {
            return Ok(Some(mode));
        }
        let on_disk = self.files.get(path).ok_or_else(|| WorkingError::Missing {
            path: path.to_owned(),
        })?;
        self.filesystem
            .executable(on_disk)
            .map_err(|error| WorkingError::io(on_disk, error))
    }

    /// Whether one tracked path is a symbolic link.
    pub fn is_link(&self, path: &str) -> bool {
        self.links.contains_key(path)
    }

    /// What one tracked link points at, as the folder spells it.
    ///
    /// `None` for a path that is not a link, and for a link on a filesystem
    /// that reports links and cannot read one — which a caller tells apart
    /// with [`Working::is_link`], and which decision 0040 makes the same
    /// answer either way: state nothing.
    pub fn link_target(&self, path: &str) -> Option<&str> {
        self.links.get(path)?.as_deref()
    }

    /// Every tracked link, with what it points at.
    pub fn links(&self) -> impl Iterator<Item = (&String, Option<&str>)> {
        self.links
            .iter()
            .map(|(path, target)| (path, target.as_deref()))
    }

    /// Where a tracked *regular* file is on disk.
    ///
    /// The one guard that keeps decision 0040's standing rule true by
    /// construction: a link is tracked now, and reading its path through
    /// `read` would open what it points at rather than the link. A caller that
    /// wants a link asks for its target.
    fn regular(&self, path: &str) -> Result<&PathBuf, WorkingError> {
        if self.links.contains_key(path) {
            return Err(WorkingError::IsALink {
                path: path.to_owned(),
            });
        }
        self.files.get(path).ok_or_else(|| WorkingError::Missing {
            path: path.to_owned(),
        })
    }
}

/// Which kind of file a person has just put in the folder.
///
/// Decision 0017 puts this rule in the tool rather than in the format: text is
/// valid UTF-8 with no NUL byte, and everything else is bytes. The format's
/// own rule is narrower — a `text` payload is valid UTF-8, because a later
/// `edit` has to quote its items — and NUL is the oldest and most reliable
/// signal that a person did not write this file as prose. A recorder is
/// allowed signals the format may not use.
///
/// Sniffed once, when a file is added, and never again: after that the kind
/// belongs to the file's identity and changing it is `drop` and `add`.
pub fn is_text(bytes: &[u8]) -> bool {
    !bytes.contains(&0) && std::str::from_utf8(bytes).is_ok()
}

/// [`is_text`] asked of a file arriving in pieces, holding on to the bytes
/// only while the answer might still be yes.
///
/// Decision 0067. The whole of what this saves is that a file which is *not*
/// text stops being accumulated at the piece that settles it, and every format
/// worth streaming settles it early — a PNG's signature carries a NUL in its
/// first dozen bytes, a JPEG's first three are not UTF-8 at all. A file that
/// turns out to be text was going to be held in memory anyway, because decision
/// 0007's items are lines and the recorder is about to name every one of them.
///
/// UTF-8 is validated across the seam: a piece may end mid-character, and the
/// three bytes at most that can be pending are carried into the next one.
#[derive(Default)]
struct TextSniff {
    /// The bytes so far, while this may still be text.
    held: Option<Vec<u8>>,
    /// An incomplete character at the end of the last piece.
    carry: Vec<u8>,
    /// Whether something has already settled it as not text.
    settled: bool,
}

impl TextSniff {
    /// Take the next run of bytes.
    fn take(&mut self, piece: &[u8]) {
        if self.settled {
            return;
        }
        if piece.contains(&0) {
            return self.refuse();
        }
        let held = self.held.get_or_insert_with(Vec::new);
        held.extend_from_slice(piece);
        // Validate from wherever the last piece left off, which is the start
        // of the character it ended in the middle of.
        let from = held.len() - piece.len() - self.carry.len();
        match std::str::from_utf8(&held[from..]) {
            Ok(_) => self.carry.clear(),
            // No length means the bytes at the end are the start of a
            // character whose remainder has not arrived; anything else is a
            // sequence that is wrong however the file continues.
            Err(error) if error.error_len().is_none() => {
                self.carry = held[from + error.valid_up_to()..].to_vec();
            }
            Err(_) => self.refuse(),
        }
    }

    /// Settle it as not text, and let go of everything held for the other
    /// answer.
    fn refuse(&mut self) {
        self.settled = true;
        self.held = None;
        self.carry = Vec::new();
    }

    /// The bytes, where this was text all the way to the end.
    ///
    /// A file ending mid-character is not text: the carry never completed. A
    /// file with nothing in it is text with nothing in it, which is what
    /// decision 0017 says by never naming an empty payload.
    fn finish(self) -> Option<Vec<u8>> {
        if self.settled || !self.carry.is_empty() {
            return None;
        }
        Some(self.held.unwrap_or_default())
    }
}

/// What one walk of the folder turned up.
#[derive(Default)]
struct Found {
    files: BTreeMap<String, PathBuf>,
    links: BTreeMap<String, Option<String>>,
    stamps: HashMap<String, Stamp>,
    modes: HashMap<String, bool>,
    refused: Vec<(String, String)>,
    stores: Vec<String>,
}

/// One directory, then its subdirectories, in name order.
fn walk<F: Filesystem + ?Sized>(
    filesystem: &F,
    directory: &Path,
    prefix: &str,
    skipped: &Skipped,
    found: &mut Found,
) -> Result<(), WorkingError> {
    let mut entries = filesystem
        .entries(directory)
        .map_err(|error| WorkingError::io(directory, error))?;
    // The trait promises no order, and this walk's order is the order a
    // refusal list is printed in.
    entries.sort();

    for Entry {
        path: on_disk,
        kind,
    } in entries
    {
        let Some(name) = on_disk.file_name().and_then(|name| name.to_str()) else {
            // A name that cannot be spelled cannot be walked into either, so a
            // directory refused here is one refusal rather than one per file
            // beneath it.
            let path = on_disk.to_string_lossy().into_owned();
            let because = WorkingError::NotUtf8 { path: path.clone() }.because();
            found.refused.push((path, because));
            continue;
        };
        // Decision 0033: the store spells a path in normal form C, and this
        // is where a name the filesystem handed back decomposed becomes the
        // path it was recorded as. `on_disk` keeps the spelling the folder
        // actually uses, because that is what has to be opened.
        let name = crate::format::nfc(name).into_owned();
        let path = if prefix.is_empty() {
            name
        } else {
            format!("{prefix}/{name}")
        };

        // The store is not tracked, and says so without a rule.
        if prefix.is_empty() && path == STORE_DIR {
            continue;
        }

        if kind.is_directory() {
            // Decision 0084: a store further down is another working copy's,
            // and is not tracked here either. Its `historica.txt` is what
            // makes it one, as it is for `discover`, so a folder that is only
            // called `history` is walked like any other.
            if !prefix.is_empty() && name_is_store(&path) {
                let header = on_disk.join(HEADER_FILE);
                let held = crate::fs::is_file(filesystem, &header)
                    .map_err(|error| WorkingError::io(&header, error))?;
                if held {
                    found.stores.push(path);
                    continue;
                }
            }
            if !skipped.skips_directory(&path) {
                walk(filesystem, &on_disk, &path, skipped, found)?;
            }
            continue;
        }
        if skipped.skips(&path) {
            continue;
        }
        if !kind.is_file() && !kind.is_symlink() {
            let because = WorkingError::NotAFile { path: path.clone() }.because();
            found.refused.push((path, because));
            continue;
        }
        if let Err(unusable) = check_path(&path) {
            let because = WorkingError::Unusable {
                path: path.clone(),
                because: unusable.to_string(),
            }
            .because();
            found.refused.push((path, because));
            continue;
        }
        // Decision 0040: read here, once, with the walk — because this is
        // where the entry is known to be a link, and asking later would mean
        // asking a folder that has moved on. A filesystem that reports a link
        // and cannot say where it points answers `None`, and the recorder
        // leaves whatever is recorded standing.
        if kind.is_symlink() {
            let target = match filesystem.link_target(&on_disk) {
                Ok(target) => target,
                Err(error) if error.kind() == io::ErrorKind::InvalidData => {
                    let because = WorkingError::LinkNotUtf8 { path: path.clone() }.because();
                    found.refused.push((path, because));
                    continue;
                }
                Err(error) => return Err(WorkingError::io(&on_disk, error)),
            };
            found.links.insert(path.clone(), target);
        } else if let Ok((stamp, mode)) = filesystem.stamp_with_mode(&on_disk) {
            if let Some(mode) = mode {
                found.modes.insert(path.clone(), mode);
            }
            if let Some(stamp) = stamp {
                // Decision 0043: taken here, with the walk, because this is where
                // the entry is known to be a regular file and because a stamp
                // taken later would be a stamp of a folder that has moved on.
                // A filesystem with no such thing to report, and a file that
                // vanished between the listing and the question, are the same
                // answer: nothing is remembered about it and the next command that
                // wants its digest reads it.
                found.stamps.insert(path.clone(), stamp);
            }
        }
        found.files.insert(path, on_disk);
    }
    Ok(())
}

/// Whether the last component of a path spells the store's directory.
fn name_is_store(path: &str) -> bool {
    path.rsplit('/').next() == Some(STORE_DIR)
}

/// Why a working copy could not be read.
#[derive(Debug)]
#[non_exhaustive]
pub enum WorkingError {
    /// A filename whose bytes are not UTF-8, which 0008 refuses.
    NotUtf8 {
        /// The name, rendered as best it can be.
        path: String,
    },
    /// A path the format cannot hold, for a reason it can state.
    Unusable {
        /// The path.
        path: String,
        /// What is wrong with it.
        because: String,
    },
    /// A device, a socket, or anything else that is neither a file nor a link.
    NotAFile {
        /// The path.
        path: String,
    },
    /// A link whose target is not UTF-8, which this store cannot write down.
    LinkNotUtf8 {
        /// The path.
        path: String,
    },
    /// A link asked for as though it held bytes.
    ///
    /// Decision 0040's standing rule, made structural: reading a link's path
    /// would open what it points at, so nothing here does.
    IsALink {
        /// The path.
        path: String,
    },
    /// A file recorded as lines whose bytes are no longer UTF-8.
    NotText {
        /// The path.
        path: String,
    },
    /// A path asked for that the folder does not hold.
    Missing {
        /// The path.
        path: String,
    },
    /// The filesystem refused.
    Io {
        /// What was being read.
        path: PathBuf,
        /// The underlying failure.
        error: io::Error,
    },
}

impl WorkingError {
    fn io(path: impl AsRef<Path>, error: io::Error) -> Self {
        Self::Io {
            path: path.as_ref().to_path_buf(),
            error,
        }
    }

    /// The reason alone, for a list of refusals rather than a single failure.
    ///
    /// [`fmt::Display`] says the reason and then what to do about it, which is
    /// right when one file stops a command and repetitive when twelve are
    /// listed together. The caller listing them says the fix once.
    pub fn because(&self) -> String {
        match self {
            WorkingError::NotUtf8 { .. } => "not a name this format can hold".to_owned(),
            WorkingError::Unusable { because, .. } => because.clone(),
            WorkingError::NotAFile { .. } => "not a regular file".to_owned(),
            WorkingError::LinkNotUtf8 { .. } => {
                "a link pointing at a name that is not UTF-8".to_owned()
            }
            WorkingError::IsALink { .. } => {
                "a link, which holds a target rather than bytes".to_owned()
            }
            WorkingError::NotText { .. } => {
                "recorded as lines and no longer UTF-8 text; drop it and add it again".to_owned()
            }
            WorkingError::Missing { .. } => "not in the working copy".to_owned(),
            WorkingError::Io { error, .. } => error.to_string(),
        }
    }
}

impl fmt::Display for WorkingError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            WorkingError::NotUtf8 { path } => write!(
                f,
                "{path} is not a name this format can hold: a path is UTF-8; \
                 rename it, or `skip` it in `{STORE_DIR}/{SKIPPED_DIR}/`"
            ),
            WorkingError::Unusable { path, because } => write!(
                f,
                "`{path}` cannot be a path here: {because}; rename it, or `skip` \
                 it in `{STORE_DIR}/{SKIPPED_DIR}/`"
            ),
            WorkingError::NotAFile { path } => write!(
                f,
                "`{path}` is neither a regular file nor a link, and this format \
                 spells nothing else; `skip` it in `{STORE_DIR}/{SKIPPED_DIR}/`"
            ),
            WorkingError::LinkNotUtf8 { path } => write!(
                f,
                "`{path}` points at a name that is not UTF-8, and this store is \
                 UTF-8 text; point it somewhere spellable, or `skip` it in \
                 `{STORE_DIR}/{SKIPPED_DIR}/`"
            ),
            WorkingError::IsALink { path } => write!(
                f,
                "`{path}` is a link, which holds a target rather than bytes; \
                 nothing reads through a link, so ask it where it points"
            ),
            WorkingError::NotText { path } => write!(
                f,
                "`{path}` was recorded as lines and is no longer UTF-8 text; \
                 a file's kind is fixed when it is added, so this is a `drop` \
                 and an `add` rather than an edit"
            ),
            WorkingError::Missing { path } => {
                write!(f, "`{path}` is not in the working copy")
            }
            WorkingError::Io { path, error } => write!(f, "{}: {error}", path.display()),
        }
    }
}

impl std::error::Error for WorkingError {}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(all(unix, feature = "disk"))]
    #[test]
    fn executable_uses_the_mode_from_the_walk() {
        use std::os::unix::fs::PermissionsExt as _;
        let root = std::env::temp_dir().join(format!("historica-mode-{}", std::process::id()));
        std::fs::create_dir(&root).unwrap();
        let file = root.join("script");
        std::fs::write(&file, b"run").unwrap();
        std::fs::set_permissions(&file, std::fs::Permissions::from_mode(0o755)).unwrap();
        let before = Working::read_on(&Disk, &root, &skipped("")).unwrap();
        std::fs::set_permissions(&file, std::fs::Permissions::from_mode(0o644)).unwrap();
        let after = Working::read(&root, &skipped("")).unwrap();
        std::fs::remove_dir_all(root).unwrap();
        assert_eq!(before.executable("script").unwrap(), Some(true));
        assert_eq!(after.executable("script").unwrap(), Some(false));
    }

    fn skipped(text: &str) -> Skipped {
        Skipped::from_rules(text.lines().filter(|line| !line.is_empty()).map(|line| {
            Skipped::rule_in(line)
                .expect("a rule the reader accepts")
                .expect("a line that states one")
        }))
    }

    /// Feed a sniffer one byte sequence in runs of `piece`, as a filesystem
    /// handing a file over would.
    fn sniffed(bytes: &[u8], piece: usize) -> Option<Vec<u8>> {
        let mut sniff = TextSniff::default();
        for run in bytes.chunks(piece) {
            sniff.take(run);
        }
        sniff.finish()
    }

    #[test]
    fn a_character_split_across_two_pieces_is_still_text() {
        // Decision 0067: the seam is the whole risk in reading a file in
        // pieces, and `é` is two bytes, so every offset in this string puts
        // one of them across a boundary at some piece size.
        let text = "café au lait — and a dash".as_bytes();
        for piece in 1..=text.len() {
            assert_eq!(
                sniffed(text, piece).as_deref(),
                Some(text),
                "in pieces of {piece}"
            );
        }
        // Whole, which is what a filesystem taking the default hands over.
        assert_eq!(sniffed(text, text.len() * 2).as_deref(), Some(text));
    }

    #[test]
    fn what_is_not_text_is_refused_however_it_arrives() {
        // Decision 0017's two signals, and what makes a photograph settle in
        // its first piece: a NUL, and a byte sequence UTF-8 has no reading of.
        for bytes in [
            b"\x89PNG\r\n\x1a\n\x00\x00\x00\rIHDR".as_slice(),
            b"\xff\xd8\xff\xe0 JFIF".as_slice(),
            // A file that ends in the middle of a character is not text
            // either: the character never completed.
            "caf\u{e9}".as_bytes().split_last().expect("bytes").1,
        ] {
            for piece in 1..=bytes.len().max(1) {
                assert_eq!(sniffed(bytes, piece), None, "in pieces of {piece}");
            }
        }
    }

    #[test]
    fn nothing_at_all_is_text_with_nothing_in_it() {
        assert_eq!(sniffed(b"", 8).as_deref(), Some(b"".as_slice()));
    }

    #[test]
    fn a_path_rule_names_one_file_and_a_slash_names_a_directory() {
        let rules = skipped("skip target/\nskip .DS_Store\n");
        assert!(rules.skips("target/debug/notes.md"));
        assert!(!rules.skips("targets.md"));
        assert!(!rules.skips("target"), "the directory itself is not a file");
        assert!(rules.skips(".DS_Store"));
        assert!(!rules.skips("docs/.DS_Store"), "an exact path is exact");
    }

    #[test]
    fn a_name_rule_matches_a_files_own_name_at_any_depth() {
        let rules = skipped("skip-name *.tmp\n");
        assert!(rules.skips("docs/draft.tmp"));
        assert!(rules.skips("draft.tmp"));
        assert!(!rules.skips("docs.tmp/draft.md"));
        // Decision 0051: any run, including an empty one, so `*.tmp` is the
        // whole of what `skip-suffix .tmp` said and reaches `.tmp` besides.
        assert!(rules.skips("docs/.tmp"));
    }

    #[test]
    fn a_name_and_under_rule_matches_a_directorys_name() {
        let rules = skipped("skip-name node_modules/\n");
        assert!(rules.skips("app/node_modules/left-pad/index.js"));
        assert!(rules.skips("node_modules/x"));
        assert!(
            !rules.skips("node_modules"),
            "a directory rule does not cover a file of that name"
        );
        assert!(rules.skips_directory("app/node_modules"));
        assert!(!rules.skips_directory("app/node"));
    }

    #[test]
    fn a_star_stands_for_any_run_within_one_component() {
        let pattern = |value: &str| Pattern::parse(value).expect("a pattern");
        assert!(pattern("draft-*.md").matches("draft-two.md"));
        assert!(pattern("draft-*.md").matches("draft-.md"));
        assert!(!pattern("draft-*.md").matches("drafts.md"));
        assert!(pattern("~$*.docx").matches("~$report.docx"));
        assert!(
            pattern("*den").matches(".hidden"),
            "a run may begin with a dot, so dotfiles need no companion rule"
        );
        assert!(pattern("*.tmp").matches(".tmp"), "and may be empty");
        assert!(pattern("*a*ab").matches("aab"), "runs are found in order");
        assert!(!pattern("a*b").matches("ab/c"), "a component holds no `/`");
    }

    #[test]
    fn a_pattern_refuses_a_separator_and_refuses_being_only_stars() {
        assert!(Pattern::parse("docs/*.tmp").is_err());
        assert!(Pattern::parse("*").is_err());
        assert!(Pattern::parse("**").is_err());
        assert!(Pattern::parse("").is_err());
        assert!(Skipped::rule_in("skip-name */\n").is_err());
    }

    #[test]
    fn an_unknown_key_is_an_error_naming_the_line() {
        let refused = Skipped::rule_in("# a note\nignore secrets\n").expect_err("refused");
        assert_eq!(refused.at, 2);
        assert!(refused.to_string().contains("`skip-name`"));
        assert!(refused.to_string().contains("`private-name`"));
    }

    #[test]
    fn skip_suffix_is_refused_by_name_and_says_what_replaces_it() {
        let refused = Skipped::rule_in("skip-suffix .tmp\n").expect_err("refused");
        assert!(refused.to_string().contains("`skip-suffix` is retired"));
        assert_eq!(
            Skipped::retired_in("skip-suffix .tmp\n").as_deref(),
            Some("skip-name *.tmp")
        );
        assert_eq!(Skipped::retired_in("skip target/\n"), None);
    }

    #[test]
    fn a_line_that_is_not_a_rule_is_an_error() {
        assert!(Skipped::rule_in("skip\n").is_err());
        assert!(Skipped::rule_in("skip \n").is_err());
        assert!(Skipped::rule_in("skip  padded\n").is_err());
        assert!(Skipped::rule_in("skip /\n").is_err());
    }

    #[test]
    fn a_file_states_one_rule() {
        // Decision 0045: the second rule is refused where a line number used
        // to be reported, because the fix is now to split the file in two.
        let refused = Skipped::rule_in("skip target/\nskip-name *.tmp\n").expect_err("refused");
        assert_eq!(refused.at, 2);
        assert!(refused.to_string().contains("one rule"));
    }

    fn glob(text: &str) -> Rule {
        Skipped::rule_in(text)
            .expect("a rule the reader accepts")
            .expect("a file that states one")
    }

    #[test]
    fn a_glob_is_matched_against_the_whole_path() {
        // Decision 0087: anchored, with any depth spelled `**/`.
        let anchored = glob("skip-glob src/*.rs\n");
        assert!(anchored.covers("src/main.rs"));
        assert!(!anchored.covers("lib/src/main.rs"));
        assert!(!anchored.covers("src/a/main.rs"));

        let anywhere = glob("skip-glob **/.claude/settings.local.json\n");
        assert!(anywhere.covers(".claude/settings.local.json"));
        assert!(anywhere.covers("apps/web/.claude/settings.local.json"));
        assert!(!anywhere.covers(".claude/settings.json"));
        assert!(!anywhere.covers("settings.local.json"));
    }

    #[test]
    fn a_glob_without_a_slash_is_a_file_and_with_one_a_directory() {
        let file = glob("skip-glob **/out\n");
        assert!(file.covers("a/out"));
        assert!(!file.covers("a/out/x"));

        let directory = glob("skip-glob **/out/\n");
        assert!(directory.covers("a/out/x"));
        assert!(!directory.covers("a/out"));
        let rules = Skipped::from_rules([directory]);
        assert!(rules.skips_directory("a/out"));
        assert!(!rules.skips_directory("a/outer"));
    }

    #[test]
    fn an_exception_narrows_its_own_rule() {
        let rule = glob("skip-glob **/*.tmp\nexcept **/keep.tmp\n");
        assert!(rule.covers("a.tmp"));
        assert!(!rule.covers("x/keep.tmp"));
        // Rules still union: another rule is not narrowed by this one.
        let rules = Skipped::from_rules([rule, glob("skip-glob keep.tmp\n")]);
        assert!(rules.skips("keep.tmp"));
        assert!(!rules.skips("x/keep.tmp"));
    }

    #[test]
    fn a_file_beneath_an_excluded_directory_stays_excluded() {
        // git's `build/` then `!build/keep.txt`, which does not re-include.
        let rule = glob("skip-glob build/\n");
        assert!(rule.covers("build/keep.txt"));
        // The allowlist: every top-level directory but `docs/`.
        let allow = glob("skip-glob */\nexcept docs/\n");
        assert!(allow.covers("src/a"));
        assert!(!allow.covers("docs/a/b"));
        assert!(!allow.covers("README.md"));
    }

    #[test]
    fn a_glob_rule_reads_back_as_written_with_its_exceptions_sorted() {
        let rule = glob("private-glob */\nexcept www/\nexcept docs/\nexcept docs/\n");
        assert_eq!(
            rule.to_string(),
            "private-glob */\nexcept docs/\nexcept www/"
        );
        assert_eq!(Rule::parse(&rule.to_string()), Ok(rule.clone()));
        assert_eq!(
            Rule::glob(true, "*/", &["www/", "docs/"]).as_ref(),
            Ok(&rule)
        );
    }

    #[test]
    fn what_a_glob_rule_refuses() {
        for text in [
            "skip-glob /src/*.rs\n",
            "skip-glob **\n",
            "skip-glob **/*\n",
            "skip-glob **/\n",
            "skip-glob a**b\n",
            "skip-glob *.tmp\nexcept keep/\n",
            "skip-glob tmp/\nexcept keep\n",
            "skip-name *.tmp\nexcept keep.tmp\n",
            "except keep.tmp\n",
            "skip-glob *.tmp\nskip-glob *.log\n",
        ] {
            assert!(Skipped::rule_in(text).is_err(), "{text}");
        }
        // Everything, with an exception, is the allowlist and is a rule.
        assert!(Skipped::rule_in("skip-glob **\nexcept docs/**\n").is_ok());
        assert!(Skipped::rule_in("skip-glob *\n").is_ok());
        // A trailing space is spelled escaped.
        assert!(glob("skip-glob trail\\ \n").covers("trail "));
    }

    #[test]
    fn a_glob_a_name_can_say_reads_as_the_name() {
        let readable = |text: &str| glob(text).readable().map(|rule| rule.to_string());
        assert_eq!(
            readable("skip-glob **/*.log\n").as_deref(),
            Some("skip-name *.log")
        );
        assert_eq!(
            readable("skip-glob **/target/\n").as_deref(),
            Some("skip-name target/")
        );
        assert_eq!(
            readable("private-glob docs/a\n").as_deref(),
            Some("private docs/a")
        );
        assert_eq!(
            readable("skip-glob build/\n").as_deref(),
            Some("skip build/")
        );
        assert_eq!(readable("skip-glob **/a/*.log\n"), None);
        assert_eq!(readable("skip-glob **/?.log\n"), None);
        assert_eq!(readable("skip-glob **/*.tmp\nexcept **/keep.tmp\n"), None);
    }

    #[test]
    fn a_glob_label_mirrors_only_a_plain_value() {
        assert_eq!(glob("skip-glob docs/a\n").label(), "glob docs/a.txt");
        assert_eq!(glob("skip-glob build/\n").label(), "glob build/all.txt");
        let starred = glob("skip-glob src/*.rs\n");
        assert_eq!(starred.label(), starred.digest_label());
        let narrowed = glob("skip-glob build/\nexcept build/keep/\n");
        assert_eq!(narrowed.label(), narrowed.digest_label());
    }

    #[test]
    fn a_file_of_comments_states_nothing() {
        assert_eq!(Skipped::rule_in(SKIPPED_NOTE), Ok(None));
    }

    #[test]
    fn a_rule_stated_twice_is_stated_once() {
        let rules = skipped("skip target/\nskip target/\nskip-name *.tmp\n");
        assert_eq!(rules.len(), 2);
    }

    #[test]
    fn a_private_rule_and_its_shared_twin_are_two_rules() {
        // Decision 0051: the flag is part of the rule's identity, which is
        // what lets a union take both rather than tie-break between them.
        let rules = skipped("skip docs/\nprivate docs/\n");
        assert_eq!(rules.len(), 2);
        assert_eq!(rules.travelling().count(), 1);
        assert_eq!(rules.withheld(), 1);
        assert_ne!(
            Rule::shared(Scope::Under("docs".into())),
            Rule::private(Scope::Under("docs".into()))
        );
    }

    #[test]
    fn a_label_mirrors_the_path() {
        assert_eq!(
            Rule::shared(Scope::Path("docs/notes.md".into())).label(),
            "docs/notes.md.txt"
        );
        assert_eq!(
            Rule::shared(Scope::Under("target".into())).label(),
            "target/all.txt"
        );
        assert_eq!(
            Rule::shared(Scope::Name(Pattern::parse("notes.md").expect("a pattern"))).label(),
            "name notes.md.txt"
        );
        assert_eq!(
            Rule::shared(Scope::NameUnder(
                Pattern::parse("drafts").expect("a pattern")
            ))
            .label(),
            "name drafts/all.txt"
        );
        // The two rules that would otherwise want one name.
        assert_ne!(
            Rule::shared(Scope::Path("target".into())).label(),
            Rule::shared(Scope::Under("target".into())).label()
        );
    }

    #[test]
    fn a_label_the_store_cannot_own_is_the_rules_digest() {
        // A name the reader would skip as the platform's (0022), the name
        // `init` writes, the name a directory rule takes, and — decision
        // 0051 — a value holding a star.
        for rule in [
            Rule::shared(Scope::Path("._resources".into())),
            Rule::shared(Scope::Path("README".into())),
            Rule::shared(Scope::Path("docs/all".into())),
            Rule::shared(Scope::Name(Pattern::parse("*.tmp").expect("a pattern"))),
        ] {
            assert_eq!(rule.label(), rule.digest_label(), "{rule}");
        }
        // And the digest is the rule's, so two replicas agree on it.
        assert_eq!(
            Rule::shared(Scope::Path("._resources".into())).label(),
            Rule::shared(Scope::Path("._resources".into())).digest_label()
        );
        // A private rule and its shared twin derive two names, because the
        // rendered line carries the key.
        assert_ne!(
            Rule::shared(Scope::Path("._resources".into())).digest_label(),
            Rule::private(Scope::Path("._resources".into())).digest_label()
        );
    }

    #[test]
    fn a_label_is_read_back_as_the_rule_it_states() {
        for rule in [
            Rule::shared(Scope::Path("docs/notes.md".into())),
            Rule::shared(Scope::Under("target".into())),
            Rule::shared(Scope::Name(Pattern::parse("*.tmp").expect("a pattern"))),
            Rule::shared(Scope::NameUnder(
                Pattern::parse("node_modules").expect("a pattern"),
            )),
            Rule::private(Scope::Path("clients/acme".into())),
            Rule::private(Scope::Under("therapy".into())),
            Rule::private(Scope::Name(Pattern::parse("*.key").expect("a pattern"))),
            Rule::private(Scope::NameUnder(
                Pattern::parse("draft-*").expect("a pattern"),
            )),
            Rule::shared(Scope::Path("._resources".into())),
        ] {
            let stated = format!("{rule}\n");
            assert_eq!(Skipped::rule_in(&stated), Ok(Some(rule)));
        }
    }
}
