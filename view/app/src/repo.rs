//! A repository read from its folder, and its pages by their addresses.

use std::env;
use std::fs;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::io;
use std::path::{Path, PathBuf};
use std::time::Duration;

use base64::Engine;
use base64::engine::general_purpose::STANDARD;
use futures_channel::mpsc::{UnboundedReceiver, unbounded};
use historica_hub_app::address::{self, bytes_href};
use historica_hub_app::answer::{Pictures, answer};
use historica_hub_app::{Answer, Content, LOCAL, Page, Repo};
use historica_view::memory::Memory;
use historica_view::pages::{Body, FilesPage, Place, image_type};
use historica_view::view::{Bytes, ROOT, View};

/// The directory a folder's store is in.
const STORE: &str = "history";

/// How often the folder is looked at for a change.
const LOOK: Duration = Duration::from_secs(2);

/// A repository, as its folder had it when it was read.
pub struct Repository {
    folder: PathBuf,
    view: View,
}

impl Repository {
    /// The repository in `folder`, or in the nearest folder above it.
    pub fn open(folder: &Path) -> Result<Self, String> {
        let folder = store_above(folder)?;
        Self::read(folder)
    }

    fn read(folder: PathBuf) -> Result<Self, String> {
        let mut memory = Memory::new();
        let store = folder.join(STORE);
        let unread = |error: io::Error| format!("{}: {error}", store.display());
        each(&store, &mut |path, _| {
            let within = path.strip_prefix(&store).unwrap_or(path);
            memory.insert(Path::new(ROOT).join(within), fs::read(path)?);
            Ok(())
        })
        .map_err(unread)?;
        let view = View::open_holding(memory, HOLDING)
            .map_err(|failure| format!("{}: {}", store.display(), failure.0))?;
        Ok(Self { folder, view })
    }

    pub fn folder(&self) -> &Path {
        &self.folder
    }

    /// The page at `address`, which is under [`LOCAL`].
    pub fn page(&self, address: &str) -> Page {
        let missing = |why: String| Page::Missing { why };
        let Some(ask) = address::read(LOCAL, address) else {
            return missing("There is nothing at that address.".to_owned());
        };
        let mut shown = match answer(&self.view, LOCAL, ask, Pictures::History) {
            Answer::Shown(shown) => shown,
            Answer::Missing(why) => return missing(why),
        };
        match &mut shown {
            Content::Overview { overview, .. } => {
                if let Some(readme) = overview.readme.as_mut() {
                    readme.html = self.pictured(&readme.html);
                }
            }
            Content::Files(FilesPage::File(file)) => {
                if let Body::Document(html) = &mut file.body {
                    *html = self.pictured(html);
                }
            }
            _ => {}
        }
        Page::Repository {
            repo: self.named(),
            shown,
        }
    }

    /// The folder's own name.
    pub fn name(&self) -> String {
        match self.folder.file_name() {
            Some(name) => name.to_string_lossy().into_owned(),
            None => self.folder.display().to_string(),
        }
    }

    fn named(&self) -> Repo {
        let slug = self.name();
        Repo {
            owner: String::new(),
            slug,
            private: false,
            forked_from: None,
            origin: String::new(),
            signed_in: false,
            mine: false,
            folder: Some(self.folder.display().to_string()),
        }
    }

    /// The picture at `place` at the revision `at`, as a `data:` address; or
    /// the address it has as a page, where it is not a picture the history
    /// holds, which nothing can be read from.
    pub fn picture(&self, at: &str, place: &Place) -> String {
        match self.view.bytes_at(at, place) {
            Ok(Some((path, Bytes::Here(bytes)))) => match image_type(&path) {
                Some(kind) => format!("data:{kind};base64,{}", STANDARD.encode(bytes)),
                None => bytes_href(LOCAL, at, place),
            },
            _ => bytes_href(LOCAL, at, place),
        }
    }

    /// `html`, sanitised and so with every attribute in double quotes, with
    /// the pictures it takes from the history in it.
    fn pictured(&self, html: &str) -> String {
        let opening = format!("src=\"{LOCAL}/files/");
        let mut done = String::with_capacity(html.len());
        let mut rest = html;
        while let Some(at) = rest.find(&opening) {
            let (before, from) = rest.split_at(at + "src=\"".len());
            done.push_str(before);
            let end = from.find('"').unwrap_or(from.len());
            let (address, after) = from.split_at(end);
            match picture_at(address) {
                Some((at, place)) => done.push_str(&self.picture(&at, &place)),
                None => done.push_str(address),
            }
            rest = after;
        }
        done.push_str(rest);
        done
    }
}

/// How many bytes of the documents it has read a store keeps between one page
/// and the next.
const HOLDING: usize = 64 * 1024 * 1024;

/// The revision and the place a [`bytes_href`] names.
fn picture_at(address: &str) -> Option<(String, Place)> {
    let rest = address.strip_prefix(LOCAL)?.strip_prefix("/files/")?;
    let (at, query) = rest.split_once("/bytes?")?;
    let path = query.strip_prefix("path=")?;
    Some((at.to_owned(), Place::Path(address::decode(path))))
}

/// The nearest folder, `here` or above, with a store in `history/`.
fn store_above(here: &Path) -> Result<PathBuf, String> {
    let asked = match here.as_os_str().is_empty() {
        true => env::current_dir(),
        false => fs::canonicalize(here),
    }
    .map_err(|error| format!("{}: {error}", here.display()))?;
    // The store itself, rather than the folder it is in.
    let asked = match asked.file_name() == Some(STORE.as_ref()) && is_store(&asked) {
        true => asked.parent().unwrap_or(&asked).to_path_buf(),
        false => asked,
    };
    asked
        .ancestors()
        .find(|folder| is_store(&folder.join(STORE)))
        .map(Path::to_path_buf)
        .ok_or_else(|| {
            format!(
                "no `{STORE}` directory in {} or above it; `historica init` makes one",
                asked.display()
            )
        })
}

fn is_store(at: &Path) -> bool {
    at.join("historica.txt").is_file()
}

/// Call `f` with each file under `directory`. A file that goes while this
/// looks is passed over: a store's temporary files do.
fn each(
    directory: &Path,
    f: &mut dyn FnMut(&Path, &fs::Metadata) -> io::Result<()>,
) -> io::Result<()> {
    for entry in fs::read_dir(directory)? {
        let entry = entry?;
        let path = entry.path();
        let found = entry.metadata().and_then(|about| match about.is_dir() {
            true => each(&path, f),
            false if about.is_file() => f(&path, &about),
            false => Ok(()),
        });
        match found {
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            found => found?,
        }
    }
    Ok(())
}

/// What the store's files are, without reading them: their names, sizes and
/// times. It differs once anything is recorded.
fn mark(folder: &Path) -> io::Result<u64> {
    let mut files = Vec::new();
    each(&folder.join(STORE), &mut |path, about| {
        files.push((path.to_path_buf(), about.len(), about.modified().ok()));
        Ok(())
    })?;
    files.sort();
    let mut hasher = DefaultHasher::new();
    files.hash(&mut hasher);
    Ok(hasher.finish())
}

/// The repository in `folder`, read again each time it has changed and held
/// still, until the receiver goes. A store read half way through a recording
/// does not open, and is tried again at the next look.
pub fn watch(folder: PathBuf) -> UnboundedReceiver<Repository> {
    let (sender, receiver) = unbounded();
    let look = move || {
        let mut read = mark(&folder).ok();
        let mut last = read;
        while !sender.is_closed() {
            std::thread::sleep(LOOK);
            let Ok(now) = mark(&folder) else { continue };
            let still = last == Some(now);
            last = Some(now);
            if still
                && read != Some(now)
                && let Ok(repository) = Repository::read(folder.clone())
            {
                read = Some(now);
                if sender.unbounded_send(repository).is_err() {
                    return;
                }
            }
        }
    };
    // Without a thread to look from, the page is as it was opened, and `r`
    // still reads it again.
    let _ = std::thread::Builder::new()
        .name("historica-watch".to_owned())
        .spawn(look);
    receiver
}
