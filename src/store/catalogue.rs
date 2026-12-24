//! Where each file in `operations/` is, so that reading one costs one read.
//!
//! Decision 0036. 0003 puts identity in content and makes filenames
//! presentation, which is what lets a person file a history however they
//! please — and what leaves a store on its own no way to find a digest except
//! to read every file in the directory and hash it.
//!
//! A catalogue is the other half. It says, for every file under
//! `operations/`, the digest of its bytes and — for a forgetting document —
//! the digest it forgets. The store builds one with a pass over the directory
//! the first time a command asks a question about content, and keeps it for
//! the rest of the command. Between commands the library keeps nothing: a
//! host that wants the next command to skip the pass keeps the catalogue
//! through [`Cache`] (decision 0078), as a list of [`Filing`]s.
//!
//! A kept catalogue saves the pass's reads, not its checks. A path the
//! catalogue does not account for is new and is read and hashed; a path it
//! names that is gone is dropped. So a `record` that wrote three documents
//! costs three reads rather than the whole directory.
//!
//! What is believed and what is checked are worth separating. The digest of a
//! *file* is never believed: a lookup goes to the path the catalogue names,
//! reads it, and hashes it before parsing, so an entry left by an older
//! version or edited by a person is refused exactly where 0035 refuses a
//! stale state. What is believed is that a path the catalogue called an
//! ordinary document has not since become a forgetting one. That inference is
//! the store's own rule — documents are immutable, written with `create_new`,
//! and never overwritten — and `check`, which builds its catalogue by reading
//! the directory and never takes one from a host, is the command that holds a
//! store to it.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ffi::OsString;
use std::path::{Path, PathBuf};

use crate::cache::{Cache, Filing};
use crate::core::RevisionId;
use crate::format::{self, OperationDocument, ResolutionDocument, digest};
use crate::fs::Filesystem;

use super::{OPERATION_SUFFIXES, OPERATIONS_DIR, StoreError, claims, platform_file, walk};

/// One file under `operations/`, as the catalogue holds it.
///
/// Not `arrange`'s `Filed`, which is about the name a person reads. This is
/// about where the bytes are.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Located {
    /// Where it is, relative to the store root.
    pub(super) path: PathBuf,
    /// The digest it forgets, for a forgetting document (decision 0014).
    pub(super) forgets: Option<RevisionId>,
    /// Whether its name claims it is a document rather than a payload.
    pub(super) document: bool,
}

/// Every file in `operations/`, by the digest of its bytes.
#[derive(Debug, Clone, Default)]
pub(super) struct Catalogue {
    /// Digest to the file holding those bytes.
    ///
    /// A duplicate resolves to the first path in walk order, which is sorted,
    /// so two replicas holding one store answer alike.
    at: BTreeMap<RevisionId, Located>,
    /// Which held documents forget which digest, by the digest forgotten.
    ///
    /// Decision 0014 makes a forgetting document the thing a reader consumes,
    /// so every materialised operation asks this question. Derived from `at`
    /// and maintained with it, so the two cannot disagree.
    forgetting: BTreeMap<RevisionId, Vec<RevisionId>>,
    /// Whether this came from a host rather than from a pass.
    ///
    /// A kept catalogue is believed about where a digest is and what forgets
    /// what, and never about what the whole of the directory holds: that is
    /// the question a pass answers.
    kept: bool,
    /// The digests a hint placed and nothing has read ([`read_hinted`]).
    unread: BTreeSet<RevisionId>,
}

impl Catalogue {
    /// Where the payloads a name alone placed are, by digest.
    pub(super) fn unread(&self) -> impl Iterator<Item = (&RevisionId, &Path)> {
        self.unread
            .iter()
            .filter_map(|id| Some((id, self.at.get(id)?.path.as_path())))
    }

    /// Whether this digest was placed by a name alone.
    pub(super) fn is_unread(&self, id: &RevisionId) -> bool {
        self.unread.contains(id)
    }

    /// Where the bytes with this digest are, if this store holds them.
    pub(super) fn at(&self, id: &RevisionId) -> Option<Located> {
        self.at.get(id).cloned()
    }

    pub(super) fn contains(&self, id: &RevisionId) -> bool {
        self.at.contains_key(id)
    }

    /// A number that differs wherever the digests catalogued do, as nearly
    /// as sixty-four bits can say: what each comes to ([`Catalogue::folded`]),
    /// added together.
    ///
    /// What a kept file set states its `placed` against (decision 0100). It
    /// is cheap because it is asked on every command that compares a folder,
    /// and it need not be more than this because a digest's bytes are
    /// already evenly spread. A sum, so that a catalogue which gained some
    /// digests comes to what it came to before and those: the file set at a
    /// new revision carries its parent's answer forward on that, without
    /// asking every revision again.
    pub(super) fn fold(&self) -> u64 {
        self.at
            .keys()
            .fold(0, |folded, id| folded.wrapping_add(Self::folded(id)))
    }

    /// What one digest adds to [`Catalogue::fold`]: its first eight bytes,
    /// and a constant so that how many digests there are is counted too.
    pub(super) fn folded(id: &RevisionId) -> u64 {
        let mut word = [0u8; 8];
        word.copy_from_slice(&id.as_bytes()[..8]);
        u64::from_le_bytes(word).wrapping_add(0x9e37_79b9_7f4a_7c15)
    }

    /// Every digest catalogued, with where it is.
    ///
    /// Only ever asked of a catalogue a pass built. What the whole of a
    /// directory holds is the one question a held catalogue is not believed
    /// about — it is believed about where a digest is, and a reader checks
    /// that by hashing — so a caller wanting all of them asks for the pass
    /// first. [`Store::payloads`](super::Store::payloads) is the caller, and the assertion is here so
    /// that the next one cannot arrive quietly.
    pub(super) fn iter(&self) -> impl Iterator<Item = (&RevisionId, &Located)> {
        debug_assert!(
            !self.kept,
            "a kept catalogue cannot say what the directory holds"
        );
        self.at.iter()
    }

    /// Whether any document this catalogue knows of forgets anything.
    pub(super) fn forgets_anything(&self) -> bool {
        !self.forgetting.is_empty()
    }

    /// The documents standing in for a destroyed digest.
    pub(super) fn forgetting(&self, target: &RevisionId) -> &[RevisionId] {
        self.forgetting.get(target).map_or(&[], Vec::as_slice)
    }

    /// Hold one more file, as a writer that has just written it knows it.
    ///
    /// A writer knows the path, the digest and what the document forgets
    /// without reading anything, so recording does not fall back to a pass
    /// over the directory to learn what it just did.
    pub(super) fn insert(&mut self, id: RevisionId, filed: Located) {
        if let Some(target) = filed.forgets {
            let standing = self.forgetting.entry(target).or_default();
            if !standing.contains(&id) {
                standing.push(id);
            }
        }
        self.unread.remove(&id);
        self.at.insert(id, filed);
    }

    /// Let go of one file, and of the index entry standing for it.
    pub(super) fn remove(&mut self, id: &RevisionId) -> Option<Located> {
        self.unread.remove(id);
        let filed = self.at.remove(id)?;
        if let Some(target) = filed.forgets
            && let Some(standing) = self.forgetting.get_mut(&target)
        {
            standing.retain(|held| held != id);
            if standing.is_empty() {
                self.forgetting.remove(&target);
            }
        }
        Some(filed)
    }

    /// Say that the files at `from` are now at `to`, by path, as a writer
    /// that renamed them knows it.
    ///
    /// Only ever asked of a catalogue a pass built, which holds every path:
    /// `arrange` is the caller, and it moves files onto names another file
    /// may have held a moment before.
    pub(super) fn relocate(&mut self, moved: &BTreeMap<PathBuf, PathBuf>) {
        debug_assert!(!self.kept, "a kept catalogue relocated");
        for filed in self.at.values_mut() {
            if let Some(to) = moved.get(&filed.path) {
                filed.path = to.clone();
            }
        }
    }

    /// Every entry, as a host keeps it: by digest, which is a stable order, so
    /// two stores holding one history hand over one list.
    pub(super) fn filings(&self) -> Vec<Filing> {
        self.at
            .iter()
            .map(|(id, filed)| Filing {
                digest: *id,
                path: filed.path.clone(),
                forgets: filed.forgets,
            })
            .collect()
    }

    /// Rebuild `forgetting` from `at`, after loading or reconciling.
    fn index(&mut self) {
        self.forgetting.clear();
        for (id, filed) in &self.at {
            if let Some(target) = filed.forgets {
                self.forgetting.entry(target).or_default().push(*id);
            }
        }
    }
}

/// What the host kept, with nothing asked of the directory.
///
/// The pass below proves a held catalogue by walking the directory and
/// comparing path sets, which is what makes it safe to believe about what
/// forgets what. This asks for less and pays for less: it believes the file
/// about *where a digest is*, which is a claim every reader already checks by
/// hashing what it finds there, and about which documents forget which, which
/// is the one claim the store cannot check without reading.
///
/// The difference between the two is a window rather than a hole. A digest
/// this cannot place is not an absence — the caller falls back to the
/// directory, once, exactly as it does for a catalogue that is missing — and
/// a digest it places wrongly is caught by the hash. What it cannot see is a
/// forgetting document that arrived after it was written *while the original
/// it destroys is still here*, and complying with a forgetting document is
/// what destroys the original: `forget` deletes those bytes, `receive`
/// complies before it writes, and a store holding both at once is the state
/// `check` reports as `Resurrected` — with `check` itself refusing every
/// cached answer there is. A sync is the one way to reach that state without
/// a hand in it, and decision 0079 narrows the window to what a sync cannot
/// produce: the store looks where `forget` files a stand-in before it
/// believes this.
pub(super) fn cached<C: Cache + ?Sized>(cache: &C) -> Option<Catalogue> {
    let filings = cache.catalogue()?;
    if filings.is_empty() {
        return None;
    }
    let mut catalogue = Catalogue {
        kept: true,
        ..Catalogue::default()
    };
    for filing in filings {
        let document = claims(&filing.path, &OPERATION_SUFFIXES);
        // Only duplicate digests need path comparison. Keep the first in walk
        // order, just as a stable sort by path followed by insertion would.
        let located = Located {
            path: filing.path,
            forgets: filing.forgets,
            document,
        };
        catalogue
            .at
            .entry(filing.digest)
            .and_modify(|held| {
                if located.path < held.path {
                    *held = located.clone();
                }
            })
            .or_insert(located);
    }
    catalogue.index();
    Some(catalogue)
}

/// What one pass over `operations/` produced.
///
/// Three things, because the pass is the expensive part and every caller wants
/// a different half of what it learned.
pub(super) struct Pass {
    /// Where each digest is, which is what the store looks a document up by.
    pub(super) catalogue: Catalogue,
    /// What this pass had to parse in order to learn what a document forgets.
    ///
    /// Handed back rather than dropped: the store is about to be asked for
    /// some of it, and parsing one file twice in one command is the cost this
    /// whole module exists to remove.
    pub(super) parsed: BTreeMap<RevisionId, OperationDocument>,
    /// The resolutions it parsed for the same reason, kept for the same one.
    pub(super) resolutions: BTreeMap<RevisionId, ResolutionDocument>,
    /// How many bytes of files those were parsed out of.
    pub(super) width: usize,
    /// One entry per **file**, in walk order.
    ///
    /// [`Catalogue::at`] is keyed by digest, so two files holding one set of
    /// bytes collapse there to whichever path sorts first — harmless for a
    /// lookup, which wants an address and takes any of them, and wrong for a
    /// caller whose question is what the directory holds. Decision 0048's
    /// listing is that caller: an offer names every file at the path it is
    /// actually at, because the path is the only address a fetcher has.
    pub(super) filings: Vec<(RevisionId, Located)>,
}

/// Catalogue `operations/`, taking what the host kept where it can.
///
/// `cache` is what the host gave the store, and `None` where it gave nothing —
/// and for the one caller that must not take anything:
/// `check` exists to do the work rather than to have the answer, and a
/// catalogue is an answer.
///
/// `most` is how many bytes of documents may be handed back parsed, where the
/// store has a bound ([`super::Store::holding`]): past it they are read for
/// what they forget and put down.
pub(super) fn read<F: Filesystem + ?Sized, C: Cache + ?Sized>(
    files: &F,
    root: &Path,
    cache: Option<&C>,
    most: Option<usize>,
) -> Result<Pass, StoreError> {
    pass(files, root, cache, None, most)
}

/// Catalogue `operations/` with nothing kept, reading the documents and
/// placing each payload where its writer filed it.
///
/// `hints` is that filing: for a path under `operations/`, relative to the
/// store, the digest the revision filed beside it states for the payload
/// there (decisions 0016 and 0041). A payload at a hinted path is placed by
/// its name and not read. That is the claim a held catalogue makes, *where a
/// digest is*, and every reader already checks it by hashing what it finds
/// (0049): a path that holds other bytes costs the search a misplaced digest
/// always costs, never an answer. A payload no hint names is hashed here, so
/// every file is placed, and every document is read and parsed as [`read`]
/// reads it, because what forgets what is the claim nothing can check without
/// reading.
///
/// One caller takes a placement without reading the file it names:
/// `status`'s comparison of digests ([`super::Store::stated_digest`]), which
/// asks only that the payload is placed. A name is not enough for that, so
/// the digests placed by one are handed back ([`Catalogue::unread`]) and that
/// caller hashes them first.
///
/// What comes back is a catalogue to look digests up in. It is marked as a
/// held one is, since it cannot say what the whole of the directory holds,
/// and it lists no `filings`.
pub(super) fn read_hinted<F: Filesystem + ?Sized>(
    files: &F,
    root: &Path,
    hints: &HashMap<OsString, RevisionId>,
    most: Option<usize>,
) -> Result<Pass, StoreError> {
    pass(
        files,
        root,
        None::<&crate::cache::NoCache>,
        Some(hints),
        most,
    )
}

fn pass<F: Filesystem + ?Sized, C: Cache + ?Sized>(
    files: &F,
    root: &Path,
    cache: Option<&C>,
    hints: Option<&HashMap<OsString, RevisionId>>,
    most: Option<usize>,
) -> Result<Pass, StoreError> {
    debug_assert!(
        cache.is_none() || hints.is_none(),
        "a placement nothing hashed is not kept"
    );
    // The directory as it stands, which is names and no contents. This is the
    // walk the store performs anyway, and it is what every belief below is
    // checked against.
    let mut here: Vec<PathBuf> = walk(files, root, OPERATIONS_DIR)?.files;
    // Decision 0022: a file the platform wrote into our folder is not content
    // and not a fault. Nothing reads it, so nothing catalogues it.
    here.retain(|path| !platform_file(path));

    // Keyed by the path as it is spelled, which compares as bytes. A path
    // spelled another way is one this pass reads, which is what a path the
    // catalogue never held costs.
    let held: BTreeMap<OsString, (RevisionId, Option<RevisionId>)> = cache
        .and_then(|cache| cache.catalogue())
        .into_iter()
        .flatten()
        .map(|filing| {
            (
                filing.path.into_os_string(),
                (filing.digest, filing.forgets),
            )
        })
        .collect();
    // Whether this pass learned anything the held catalogue did not already
    // say. A store nobody has written to since the last read is the common
    // case, and rewriting the file for it would be the whole catalogue's
    // bytes for no change at all — on every command.
    let mut accounted = 0usize;
    // Whether it read a forgetting document the held catalogue did not name,
    // which is what makes the states a host kept suspect: below.
    let mut arrived = false;

    let mut catalogue = Catalogue::default();
    let mut parsed: BTreeMap<RevisionId, OperationDocument> = BTreeMap::new();
    let mut resolutions: BTreeMap<RevisionId, ResolutionDocument> = BTreeMap::new();
    let mut width = 0usize;
    // Whether there is room to hand back what a file of this many bytes
    // parsed to, taking it where there is.
    let mut room = |bytes: usize| {
        let fits = most.is_none_or(|most| width + bytes <= most);
        width += if fits { bytes } else { 0 };
        fits
    };
    let mut filings: Vec<(RevisionId, Located)> = Vec::new();
    // The digest a hint places at a path, which is believed and not read.
    let hinted = |path: &Path| {
        let relative = path.strip_prefix(root).ok()?;
        hints?.get(relative.as_os_str()).copied()
    };
    // The digests placed by a hint alone, so that a file hashed to the same
    // digest is the one a lookup is sent to.
    let mut unread: BTreeSet<RevisionId> = BTreeSet::new();
    // Reconciliation skips known paths. Only batch a fresh pass.
    let mut batch = if held.is_empty() {
        let payloads: Vec<_> = here
            .iter()
            .filter(|p| !claims(p, &OPERATION_SUFFIXES) && hinted(p).is_none())
            .map(PathBuf::as_path)
            .collect();
        files.digest_batch(&payloads).map(Vec::into_iter)
    } else {
        None
    };
    for path in here {
        let relative = match path.strip_prefix(root) {
            Ok(relative) => relative.to_path_buf(),
            Err(_) => path.clone(),
        };
        let document = claims(&path, &OPERATION_SUFFIXES);
        let hint = match document {
            true => None,
            false => hints.and_then(|hints| hints.get(relative.as_os_str()).copied()),
        };
        // A path the catalogue already accounted for is taken as it stands.
        // A path it did not is read: it is new to this store, or the
        // catalogue is one this version does not understand, and either way
        // the directory is the authority.
        let (id, forgets) = match held.get(relative.as_os_str()) {
            Some((id, forgets)) => {
                accounted += 1;
                (*id, *forgets)
            }
            // A payload has no grammar to read: what this pass wants of it is
            // its digest, and decision 0043 takes that in pieces rather than
            // holding a photograph to hash it.
            None if !document && hint.is_some() => {
                let id = hint.expect("just asked");
                if !catalogue.at.contains_key(&id) {
                    unread.insert(id);
                }
                (id, None)
            }
            None if !document => {
                let id = batch
                    .as_mut()
                    .and_then(Iterator::next)
                    .unwrap_or_else(|| crate::fs::digest_of(files, &path))
                    .map_err(|error| StoreError::io(&path, error))?;
                (id, None)
            }
            None => {
                let bytes = files
                    .read(&path)
                    .map_err(|error| StoreError::io(&path, error))?;
                let id = digest(&bytes);
                // Only a document can forget, and only a parse can say what
                // it forgets. Decision 0066's grammar is asked first: it is
                // two headers, it forgets by definition, and it is what a
                // reader looking for destroyed bytes will come here for.
                let forgets = if format::is_forgotten_payload(&bytes) {
                    format::ForgottenPayload::parse(&bytes)
                        .ok()
                        .map(|document| document.forgets)
                } else if format::is_resolution(&bytes) {
                    // Decision 0050 gives a resolution stand-ins of its own,
                    // and a sync can bring one in beside the resolution it
                    // forgets. Catalogued as forgetting nothing, it would be
                    // found only by a scan, so whether a reader applied it
                    // would depend on what the same command had read before.
                    match ResolutionDocument::parse(&bytes) {
                        Ok(document) => {
                            let forgets = document.forgets;
                            if room(bytes.len()) {
                                resolutions.insert(id, document);
                            }
                            forgets
                        }
                        Err(_) => None,
                    }
                } else {
                    match OperationDocument::parse(&bytes) {
                        Ok(document) => {
                            let forgets = document.forgets;
                            if room(bytes.len()) {
                                parsed.insert(id, document);
                            }
                            forgets
                        }
                        // Unparsable here is `check`'s finding, not a reason
                        // to refuse to catalogue where the file is.
                        Err(_) => None,
                    }
                };
                arrived |= forgets.is_some();
                (id, forgets)
            }
        };
        let filed = Located {
            path: relative,
            forgets,
            document,
        };
        // Every file, at the path it is at. What is lost below is only lost to
        // the lookup, which wants one address per digest and is right to.
        // A hinted pass is a lookup's alone, and lists nothing.
        if hints.is_none() {
            filings.push((id, filed.clone()));
        }
        // Sorted by `walk`, so a duplicate resolves to the same path on every
        // replica: the first one found keeps the entry. A file that was read
        // takes the entry from one a hint placed, since only one of the two
        // is known to hold the digest.
        if hint.is_none() && unread.remove(&id) {
            catalogue.at.insert(id, filed);
        } else {
            catalogue.at.entry(id).or_insert(filed);
        }
    }
    catalogue.index();
    catalogue.kept = hints.is_some();
    catalogue.unread = unread;

    // A kept state is named by the digest of the file it holds, which
    // is the digest the unredacted document states, so a reader takes it
    // before asking whether anything forgets what produced it. `forget`,
    // `receive` and `fetch` clear the states when they destroy an original.
    // A forgetting document that arrived some other way — a sync that copies
    // files and deletes nothing, which 0003 and 0014 both allow for — is
    // first seen here, so the states go here, and before the catalogue that
    // would stop the next pass seeing it arrive. With no catalogue held,
    // every forgetting document is one it did not name.
    if let Some(cache) = cache
        && arrived
    {
        cache.forget_states();
    }

    // Written when the directory and the held catalogue disagreed: a path
    // this pass had to read, or one the catalogue named and the directory has
    // since lost. Writers keep it too, once per revision rather than once per
    // document — a `record` that rewrote the whole catalogue per document
    // would be quadratic in the size of the store — which is decision 0077;
    // this is where a store written by something else is caught up.
    if let Some(cache) = cache
        && (accounted != held.len() || accounted != catalogue.at.len())
    {
        cache.keep_catalogue(&catalogue.filings());
    }
    Ok(Pass {
        catalogue,
        parsed,
        resolutions,
        width,
        filings,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn duplicate_filings_keep_the_first_in_path_order() {
        struct Copies;
        impl Cache for Copies {
            fn catalogue(&self) -> Option<Vec<Filing>> {
                Some(
                    ["a.txt", "a/b.ops.txt", "z"]
                        .into_iter()
                        .map(|name| Filing {
                            digest: digest(b"copy"),
                            path: PathBuf::from(name),
                            forgets: (name == "a/b.ops.txt").then(|| digest(b"old")),
                        })
                        .collect(),
                )
            }
        }
        let catalogue = cached(&Copies).unwrap();
        let located = catalogue.at(&digest(b"copy")).unwrap();
        assert_eq!(located.path, PathBuf::from("a/b.ops.txt"));
        assert!(located.document);
        assert_eq!(catalogue.forgetting(&digest(b"old")), [digest(b"copy")]);
    }

    fn filed(path: &str, forgets: Option<RevisionId>) -> Located {
        Located {
            path: PathBuf::from(path),
            forgets,
            document: true,
        }
    }

    /// Forgetting is indexed by what is forgotten, and two documents may
    /// forget one digest — 0014's union, which arrives in either order.
    #[test]
    fn two_documents_forgetting_one_digest_both_stand_in() {
        let target = digest(b"destroyed");
        let mut catalogue = Catalogue::default();
        catalogue.insert(
            digest(b"first"),
            filed("operations/a.ops.txt", Some(target)),
        );
        catalogue.insert(
            digest(b"second"),
            filed("operations/b.ops.txt", Some(target)),
        );
        assert_eq!(catalogue.forgetting(&target).len(), 2);

        catalogue.remove(&digest(b"first"));
        assert_eq!(catalogue.forgetting(&target), [digest(b"second")]);
        catalogue.remove(&digest(b"second"));
        assert!(catalogue.forgetting(&target).is_empty());
    }

    /// Rebuilding the index from the entries is what loading does, and it has
    /// to agree with what inserting one at a time builds.
    #[test]
    fn the_index_rebuilt_agrees_with_the_index_maintained() {
        let target = digest(b"destroyed");
        let mut maintained = Catalogue::default();
        maintained.insert(
            digest(b"first"),
            filed("operations/a.ops.txt", Some(target)),
        );
        maintained.insert(digest(b"second"), filed("operations/b.ops.txt", None));

        let mut rebuilt = maintained.clone();
        rebuilt.forgetting.clear();
        rebuilt.index();
        assert_eq!(rebuilt.forgetting, maintained.forgetting);
    }
}
