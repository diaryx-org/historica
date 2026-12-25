//! An annotated tag, filed beside the revision it is on.
//!
//! Decision 0018. A tag that is an object has a tagger, a message and often a
//! signature, and historica has a word for none of them. What it does have is
//! a bookmark on a revision, which says where the tag points, and
//! `history/claims/git/`, which carries a tool's files between stores unread.
//! So the bookmark crosses as a lightweight tag's does, and the object goes in
//! a file here, byte for byte as git had it.
//!
//! The object names the commit it is on, so it is that commit's tag and no
//! other's. A write puts it back only where the revision became that commit.
//!
//! The file is named for the revision and for its own bytes, as a
//! [signature](crate::signed)'s is, and for the same reason: two stores that
//! hold one name hold one file.

use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use historica::core::RevisionId;
use historica::format::digest;

use crate::signed::DIRECTORY;

/// The first line of every file here.
const HEADER: &str = "historica-git-tag-1";

/// What a file here is named after the two digests.
const SUFFIX: &str = ".tag.txt";

/// One annotated tag, as git has it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tag {
    /// What the ref is called below `refs/tags/`, which is the bookmark's
    /// name. The object states a name too, and a ref can be given another.
    pub name: String,
    /// What the ref names, and where that is a tag on another tag, that one
    /// after it, and so on to the one on a commit. Never empty.
    pub objects: Vec<Object>,
}

/// One tag object.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Object {
    /// Its object ID.
    pub oid: String,
    /// Its bytes, as git hashes them.
    pub bytes: Vec<u8>,
}

impl Object {
    /// The object the tag is on, and what kind that is.
    pub fn on(&self) -> Option<(&str, &str)> {
        let mut lines = self.bytes.split(|byte| *byte == b'\n');
        let on = lines.next()?.strip_prefix(b"object ")?;
        let kind = lines.next()?.strip_prefix(b"type ")?;
        Some((
            std::str::from_utf8(on).ok()?,
            std::str::from_utf8(kind).ok()?,
        ))
    }
}

impl Tag {
    /// The object ID the ref has.
    pub fn oid(&self) -> &str {
        self.objects.first().map_or("", |object| &object.oid)
    }

    /// The commit the tag is on, through the tags between, or `None` where it
    /// is on a tree or a blob, neither of which is a revision.
    pub fn commit(&self) -> Option<&str> {
        for pair in self.objects.windows(2) {
            (pair[0].on()? == (pair[1].oid.as_str(), "tag")).then_some(())?;
        }
        let (on, kind) = self.objects.last()?.on()?;
        (kind == "commit").then_some(on)
    }

    /// When it was tagged, in seconds, where the object says.
    fn when(&self) -> Option<i64> {
        let object = &self.objects.first()?.bytes;
        let end = object.windows(2).position(|pair| pair == b"\n\n")?;
        let tagger = object[..end]
            .split(|byte| *byte == b'\n')
            .find_map(|line| line.strip_prefix(b"tagger "))?;
        let after = tagger.iter().rposition(|byte| *byte == b'>')? + 1;
        let when = std::str::from_utf8(&tagger[after..]).ok()?;
        when.split_whitespace().next()?.parse().ok()
    }
}

/// Every annotated tag filed in a store, by the revision each is on, found
/// from one listing. A file is read when its revision is asked about.
#[derive(Clone, Default, Debug)]
pub struct Shelf(BTreeMap<RevisionId, BTreeMap<RevisionId, PathBuf>>);

impl Shelf {
    /// List what is filed in the store at `store`, which may be nothing.
    pub fn read(store: &Path) -> io::Result<Self> {
        crate::signed::listed(store, SUFFIX).map(Self)
    }

    /// The tag called `name` on `revision`.
    ///
    /// Where a tag was made again on the same commit there are two, and it is
    /// the one tagged last: `git tag -f` says the earlier one no longer is.
    /// Two of one second are settled by the digest, so that every copy of the
    /// store settles them the same way. A file that does not read, or is not
    /// the bytes its name says, is no tag.
    pub fn of(&self, revision: &RevisionId, name: &str) -> Option<Tag> {
        self.0
            .get(revision)?
            .iter()
            .filter_map(|(id, path)| {
                let bytes = fs::read(path).ok()?;
                (digest(&bytes) == *id).then_some(())?;
                let tag = parse(&bytes, revision)?;
                (tag.name == name).then_some((tag.when(), *id, tag))
            })
            .max_by_key(|(when, id, _)| (*when, *id))
            .map(|(_, _, tag)| tag)
    }
}

fn parse(bytes: &[u8], revision: &RevisionId) -> Option<Tag> {
    let split = bytes.windows(2).position(|pair| pair == b"\n\n")?;
    let head = std::str::from_utf8(&bytes[..split]).ok()?;
    let mut lines = head.split('\n');
    if lines.next()? != HEADER {
        return None;
    }
    if lines.next()?.strip_prefix("revision ")? != revision.to_string() {
        return None;
    }
    let name = lines.next()?.strip_prefix("name ")?;
    let mut rest = bytes[split + 2..].strip_suffix(b"\n")?;
    let mut objects = Vec::new();
    for line in lines {
        // How long each is, so that a file cut short is not read as a shorter
        // one, and so that one ends where the next begins.
        let (oid, length) = line.strip_prefix("tag ")?.split_once(' ')?;
        let (object, after) = rest.split_at_checked(length.parse().ok()?)?;
        rest = after;
        objects.push(Object {
            oid: oid.to_owned(),
            bytes: object.to_vec(),
        });
    }
    (rest.is_empty() && !objects.is_empty()).then(|| Tag {
        name: name.to_owned(),
        objects,
    })
}

fn render(revision: &RevisionId, tag: &Tag) -> Vec<u8> {
    let mut head = format!("{HEADER}\nrevision {revision}\nname {}\n", tag.name);
    for object in &tag.objects {
        head.push_str(&format!("tag {} {}\n", object.oid, object.bytes.len()));
    }
    let mut out = head.into_bytes();
    out.push(b'\n');
    for object in &tag.objects {
        out.extend_from_slice(&object.bytes);
    }
    out.push(b'\n');
    out
}

/// File `tag`, which is on the commit `revision` came from, in the store at
/// `store`. One already filed is left as it is.
pub fn write(store: &Path, revision: &RevisionId, tag: &Tag) -> io::Result<()> {
    let bytes = render(revision, tag);
    let name = format!("{revision}.{}{SUFFIX}", digest(&bytes));
    if store.join(DIRECTORY).join(&name).exists() {
        return Ok(());
    }
    crate::signed::file(store, &name, &bytes)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn revision() -> RevisionId {
        digest(b"a revision")
    }

    fn tag(when: i64) -> Tag {
        Tag {
            name: "v1.0".to_owned(),
            objects: vec![object(
                "5c1f0b7e",
                &format!(
                    "object 4b825dc6\ntype commit\ntag v1.0\n\
                     tagger Ada <ada@example.com> {when} -0700\n\n\
                     The first\r\n\n-----BEGIN SSH SIGNATURE-----\n"
                ),
            )],
        }
    }

    fn object(oid: &str, bytes: &str) -> Object {
        Object {
            oid: oid.to_owned(),
            bytes: bytes.as_bytes().to_vec(),
        }
    }

    /// `tag`, with one more tag on it.
    fn on_a_tag(on: &str) -> Tag {
        let mut tag = tag(20);
        let outer = format!("object {on}\ntype tag\ntag v1.0\n\nAgain\n");
        tag.objects.insert(0, object("9c5c5772", &outer));
        tag
    }

    #[test]
    fn a_file_comes_back_as_the_tag_it_was_written_from() {
        for tag in [tag(1767348245), on_a_tag("5c1f0b7e")] {
            let bytes = render(&revision(), &tag);
            assert_eq!(parse(&bytes, &revision()), Some(tag));
            // For this revision and no other, and whole or not at all.
            assert_eq!(parse(&bytes, &digest(b"another")), None);
            for cut in 0..bytes.len() {
                assert_eq!(parse(&bytes[..cut], &revision()), None, "cut at {cut}");
            }
        }
    }

    #[test]
    fn a_tag_says_the_commit_it_is_on_and_when() {
        let tag = tag(1767348245);
        assert_eq!(tag.commit(), Some("4b825dc6"));
        assert_eq!(tag.when(), Some(1767348245));
        // Through a tag, where that is the tag it says it is on.
        assert_eq!(on_a_tag("5c1f0b7e").commit(), Some("4b825dc6"));
        assert_eq!(on_a_tag("4b825dc6").commit(), None);
        let on_a_tree = Tag {
            objects: vec![object(
                "5c1f0b7e",
                "object 4b825dc6\ntype tree\ntag v1.0\n\nA tree\n",
            )],
            ..tag
        };
        assert_eq!(on_a_tree.commit(), None);
        assert_eq!(on_a_tree.when(), None);
    }

    #[test]
    fn of_two_tags_of_one_name_the_later_is_the_tag() {
        let store =
            std::env::temp_dir().join(format!("agent-historica-git-tagged-{}", std::process::id()));
        let _ = fs::remove_dir_all(&store);
        fs::create_dir_all(&store).expect("a directory");
        for when in [20, 30, 10] {
            write(&store, &revision(), &tag(when)).expect("a file");
        }
        let shelf = Shelf::read(&store).expect("a listing");
        assert_eq!(shelf.of(&revision(), "v1.0"), Some(tag(30)));
        assert_eq!(shelf.of(&revision(), "v2.0"), None);
        fs::remove_dir_all(&store).expect("it goes");
    }
}
