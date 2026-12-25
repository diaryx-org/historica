//! A signature made here, over the commit a revision recorded here became.
//!
//! Decisions 0015 and 0017. [`crate::carried`] moves a signature git already
//! made: an import finds it in the commit and keeps it as a header of the
//! revision. A revision recorded by historica has no commit yet when its
//! document is written, and the document cannot be given a header afterwards,
//! so a signature over its commit has nowhere in it to go. It goes in a file
//! of its own under `history/claims/git/`, which historica's `export`,
//! `receive` and `fetch` carry. A write that finds one states it in the
//! commit, on any machine, so the commit is the same commit wherever the
//! store is written out.
//!
//! A file is named for the revision and for its own bytes, so that two
//! signatures over one revision are two files, and it says which commit it
//! was made over, since a commit names its parents and a parent signed
//! differently is a different commit.
//!
//! This crate makes no signature. `git commit-tree -S` does, with whatever
//! key and format the repository is configured to sign with, and what it
//! made is taken out of the commit it made.

use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use historica::core::RevisionId;
use historica::format::digest;

use crate::plumbing::{Error, Repository};
use crate::stream::Signature;

/// The directory under `history/` these are filed in: this tool's part of the
/// one directory historica carries between stores unread (its decision 0104).
pub const DIRECTORY: &str = "claims/git";

/// The first line of every file here.
const HEADER: &str = "historica-git-signature-1";

/// What a file here is named after the two digests.
const SUFFIX: &str = ".sig.txt";

/// One signature filed for a revision.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Filed {
    /// The digest of the file, which is half of its name.
    pub id: RevisionId,
    /// The digest of the commit it was made over: [`over`].
    pub over: RevisionId,
    /// The signature.
    pub signature: Signature,
}

/// What a signature says it was made over: the SHA-256 of the commit's bytes
/// with no signature in them, which are the bytes git signs.
pub fn over(unsigned: &[u8]) -> RevisionId {
    digest(unsigned)
}

/// Every signature filed in a store, by the revision each names, found from
/// one listing. A file is read when its revision is asked about.
#[derive(Clone, Default, Debug)]
pub struct Shelf(BTreeMap<RevisionId, BTreeMap<RevisionId, PathBuf>>);

impl Shelf {
    /// List what is filed in the store at `store`, which may be nothing.
    pub fn read(store: &Path) -> io::Result<Self> {
        listed(store, SUFFIX).map(Self)
    }

    /// The signatures filed for `revision`, lowest file digest first.
    ///
    /// A file that does not read, or is not the bytes its name says, is no
    /// signature, and the commit is written as though it were not there.
    pub fn of(&self, revision: &RevisionId) -> Vec<Filed> {
        self.0
            .get(revision)
            .into_iter()
            .flatten()
            .filter_map(|(id, path)| {
                let bytes = fs::read(path).ok()?;
                (digest(&bytes) == *id).then_some(())?;
                let (over, signature) = parse(&bytes, revision)?;
                Some(Filed {
                    id: *id,
                    over,
                    signature,
                })
            })
            .collect()
    }
}

/// Every file in [`DIRECTORY`] whose name ends in `suffix`, by the revision
/// and then the file digest its name states.
pub(crate) fn listed(
    store: &Path,
    suffix: &str,
) -> io::Result<BTreeMap<RevisionId, BTreeMap<RevisionId, PathBuf>>> {
    let mut found: BTreeMap<_, BTreeMap<_, _>> = BTreeMap::new();
    let entries = match fs::read_dir(store.join(DIRECTORY)) {
        Ok(entries) => entries,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(found),
        Err(error) => return Err(error),
    };
    for entry in entries {
        let entry = entry?;
        let name = entry.file_name();
        let Some((revision, id)) = name.to_str().and_then(|name| named(name, suffix)) else {
            continue;
        };
        found.entry(revision).or_default().insert(id, entry.path());
    }
    Ok(found)
}

/// The revision and the file digest a name states.
fn named(name: &str, suffix: &str) -> Option<(RevisionId, RevisionId)> {
    let (revision, id) = name.strip_suffix(suffix)?.split_once('.')?;
    Some((revision.parse().ok()?, id.parse().ok()?))
}

fn parse(bytes: &[u8], revision: &RevisionId) -> Option<(RevisionId, Signature)> {
    let split = bytes.windows(2).position(|pair| pair == b"\n\n")?;
    let head = std::str::from_utf8(&bytes[..split]).ok()?;
    let mut lines = head.split('\n');
    if lines.next()? != HEADER {
        return None;
    }
    if lines.next()?.strip_prefix("revision ")? != revision.to_string() {
        return None;
    }
    let over = lines.next()?.strip_prefix("over ")?.parse().ok()?;
    let kind = lines.next()?.strip_prefix("kind ")?;
    // How long the signature is, so that a file cut short at the end of a
    // line is not read as a shorter one.
    let stated: usize = lines.next()?.strip_prefix("bytes ")?.parse().ok()?;
    if lines.next().is_some() || kind.is_empty() {
        return None;
    }
    let data = bytes[split + 2..].strip_suffix(b"\n")?;
    if data.is_empty() || data.len() != stated {
        return None;
    }
    Some((
        over,
        Signature {
            kind: kind.as_bytes().to_vec(),
            data: data.to_vec(),
        },
    ))
}

fn render(revision: &RevisionId, over: &RevisionId, signature: &Signature) -> Option<Vec<u8>> {
    let kind = std::str::from_utf8(&signature.kind).ok()?;
    if kind.is_empty() || kind.contains('\n') || signature.data.is_empty() {
        return None;
    }
    let mut out = format!(
        "{HEADER}\nrevision {revision}\nover {over}\nkind {kind}\nbytes {}\n\n",
        signature.data.len()
    )
    .into_bytes();
    out.extend_from_slice(&signature.data);
    out.push(b'\n');
    Some(out)
}

/// File `signature`, made over the commit `over` names, for `revision`.
pub fn write(
    store: &Path,
    revision: &RevisionId,
    over: &RevisionId,
    signature: &Signature,
) -> io::Result<()> {
    let bytes = render(revision, over, signature).ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            "a signature that is not what a file here can say",
        )
    })?;
    file(
        store,
        &format!("{revision}.{}{SUFFIX}", digest(&bytes)),
        &bytes,
    )
}

/// Put `bytes` in [`DIRECTORY`] under `name`.
///
/// Written at the store's root and renamed into place, so that a file here is
/// whole or absent, and an `export` running meanwhile carries no half of one:
/// what is loose at the root travels nowhere.
pub(crate) fn file(store: &Path, name: &str, bytes: &[u8]) -> io::Result<()> {
    let directory = store.join(DIRECTORY);
    fs::create_dir_all(&directory)?;
    let beside = store.join(format!(".{name}.tmp"));
    fs::write(&beside, bytes)?;
    fs::rename(&beside, directory.join(name))
}

/// A commit's bytes without its signature, and the signature, where it has
/// one.
///
/// The header is `gpgsig` in a repository of SHA-1 objects and
/// `gpgsig-sha256` in one of SHA-256, its value folded over lines that each
/// begin with a space. The stream says the same thing as `sha1 ssh` and the
/// armour unfolded, which is what a [`Signature`] holds.
pub fn taken(commit: &[u8]) -> Option<(Vec<u8>, Signature)> {
    let end = commit.windows(2).position(|pair| pair == b"\n\n")? + 1;
    let mut unsigned = Vec::with_capacity(commit.len());
    let mut found: Option<(&str, Vec<u8>)> = None;
    let mut inside = false;
    for line in commit[..end].split_inclusive(|byte| *byte == b'\n') {
        let hash = if line.starts_with(b"gpgsig ") {
            Some(("sha1", &line[b"gpgsig ".len()..]))
        } else if line.starts_with(b"gpgsig-sha256 ") {
            Some(("sha256", &line[b"gpgsig-sha256 ".len()..]))
        } else {
            None
        };
        match hash {
            Some((hash, rest)) if found.is_none() => {
                found = Some((hash, rest.to_vec()));
                inside = true;
            }
            // A second signature is a commit this does not take apart.
            Some(_) => return None,
            None if inside && line.starts_with(b" ") => {
                found.as_mut()?.1.extend_from_slice(&line[1..]);
            }
            None => {
                inside = false;
                unsigned.extend_from_slice(line);
            }
        }
    }
    unsigned.extend_from_slice(&commit[end..]);
    let (hash, mut data) = found?;
    if data.last() == Some(&b'\n') {
        data.pop();
    }
    let armour = data.split(|byte| *byte == b'\n').next()?;
    let has = |word: &[u8]| armour.windows(word.len()).any(|window| window == word);
    let format = if has(b"SSH SIGNATURE") {
        "ssh"
    } else if has(b"PGP ") {
        "openpgp"
    } else if has(b"SIGNED MESSAGE") {
        "x509"
    } else {
        return None;
    };
    Some((
        unsigned,
        Signature {
            kind: format!("{hash} {format}").into_bytes(),
            data,
        },
    ))
}

/// What git made when it was asked to sign a commit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Made {
    /// The signature.
    pub signature: Signature,
    /// What it was made over: [`over`].
    pub over: RevisionId,
    /// The commit git made with the signature in it.
    pub oid: String,
}

/// Have git sign the commit `oid` again, and hand back the signature and
/// the commit git made with it.
///
/// `git commit-tree -S` is given the tree, the parents, both people and the
/// message of the commit that is there, and makes one with a signature in
/// it. That one with its signature taken out must be the commit that was
/// there, byte for byte, or the signature is over something else and is not
/// handed back: `None`. `None` too for a commit already signed.
///
/// What git signs with is git's to say: `user.signingkey`, `gpg.format` and
/// the rest, as `git commit -S` reads them.
pub fn sign(repository: &Repository, oid: &str) -> Result<Option<Made>, Error> {
    let commit = repository.commit_bytes(oid)?;
    if taken(&commit).is_some() {
        return Ok(None);
    }
    let Some(signed) = repository.commit_signed_as(&commit)? else {
        return Ok(None);
    };
    let again = repository.commit_bytes(&signed)?;
    Ok(match taken(&again) {
        Some((unsigned, signature)) if unsigned == commit => Some(Made {
            signature,
            over: over(&unsigned),
            oid: signed,
        }),
        _ => None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    const ARMOUR: &str =
        "-----BEGIN SSH SIGNATURE-----\nU1NIU0lH\nAAAA\n-----END SSH SIGNATURE-----";

    fn revision() -> RevisionId {
        historica::format::digest(b"a revision")
    }

    #[test]
    fn a_signature_is_taken_out_of_the_commit_it_is_in() {
        let unsigned = "tree 4b825dc642cb6eb9a060e54bf8d69288fbee4904\n\
                        author Ada <ada@example.com> 1767348245 -0700\n\
                        committer Ada <ada@example.com> 1767348245 -0700\n\
                        \n\
                        Start\n\n gpgsig not a header\n";
        let folded = ARMOUR.replace('\n', "\n ");
        let signed = unsigned.replacen("\n\n", &format!("\ngpgsig {folded}\n\n"), 1);
        let (left, signature) = taken(signed.as_bytes()).expect("a signature");
        assert_eq!(left, unsigned.as_bytes());
        assert_eq!(signature.kind, b"sha1 ssh");
        assert_eq!(signature.data, ARMOUR.as_bytes());
        assert!(taken(unsigned.as_bytes()).is_none(), "none to take");
    }

    #[test]
    fn a_file_comes_back_as_the_signature_it_was_written_from() {
        let signature = Signature {
            kind: b"sha1 ssh".to_vec(),
            data: ARMOUR.as_bytes().to_vec(),
        };
        let over = over(b"a commit");
        let bytes = render(&revision(), &over, &signature).expect("a file");
        assert_eq!(parse(&bytes, &revision()), Some((over, signature)));
        // For this revision and no other, and whole or not at all.
        let other = historica::format::digest(b"another");
        assert_eq!(parse(&bytes, &other), None);
        for cut in 0..bytes.len() {
            assert_eq!(parse(&bytes[..cut], &revision()), None, "cut at {cut}");
        }
    }
}
