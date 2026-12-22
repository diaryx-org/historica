//! A repository's archive, read a window at a time.
//!
//! `history.tar` is a store's every file, and a Durable Object has 128 MB. To
//! hold the archive and then what was taken out of it is to need twice what
//! the history is, and a worker's memory grows and never shrinks. So it is
//! asked of R2 in runs of [`WINDOW`] bytes, and each run gives up the files it
//! holds whole; the next begins where the last of those ended.

use std::io;

/// How much of an archive is asked for at a time.
pub const WINDOW: u64 = 4 << 20;

/// A tar archive's block: every header, and every file's end, is on one.
const BLOCK: usize = 512;

/// Hand `each` every file `window` holds whole, by its path in the archive,
/// and return how many bytes were gone through: where the next window
/// begins. `window` begins at an entry, and `last` is whether it runs to the
/// archive's end.
///
/// Nothing gone through means an entry wider than the window, which is to be
/// asked for again with a wider one. A window that runs to the end is gone
/// through whole, and an entry it cuts short is an error.
pub fn files<E: From<io::Error>>(
    window: &[u8],
    last: bool,
    mut each: impl FnMut(&str, &[u8]) -> Result<(), E>,
) -> Result<usize, E> {
    let mut through = 0;
    let mut archive = tar::Archive::new(window);
    for entry in archive.entries()? {
        // A window cut in a header reads as a broken archive, and only at
        // the end of one is it.
        let entry = match entry {
            Ok(entry) => entry,
            Err(error) if last => return Err(error.into()),
            Err(_) => return Ok(through),
        };
        let start = usize::try_from(entry.raw_file_position()).map_err(io::Error::other)?;
        let size = usize::try_from(entry.size()).map_err(io::Error::other)?;
        let end = start.saturating_add(size);
        // To the end of its last block, since the next window has to begin on
        // one. Only the archive's own end may come before that.
        let next = end.next_multiple_of(BLOCK);
        let whole = next <= window.len() || last;
        let Some(bytes) = window.get(start..end).filter(|_| whole) else {
            return match last {
                true => Err(io::Error::from(io::ErrorKind::UnexpectedEof).into()),
                false => Ok(through),
            };
        };
        if entry.header().entry_type().is_file() {
            let path = entry.path()?;
            let path = path.to_string_lossy();
            each(path.trim_start_matches("./"), bytes)?;
        }
        through = next;
    }
    Ok(if last { window.len() } else { through })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An archive of `files`, as the hub's CLI writes one.
    fn archive(files: &[(String, Vec<u8>)]) -> Vec<u8> {
        let mut builder = tar::Builder::new(Vec::new());
        for (path, bytes) in files {
            let mut header = tar::Header::new_ustar();
            header.set_size(bytes.len() as u64);
            header.set_entry_type(tar::EntryType::Regular);
            builder
                .append_data(&mut header, path, bytes.as_slice())
                .unwrap();
        }
        builder.into_inner().unwrap()
    }

    /// Every file of `archive`, read `window` bytes at a time as the Durable
    /// Object reads it.
    fn read(archive: &[u8], window: usize) -> io::Result<Vec<(String, Vec<u8>)>> {
        let mut found = Vec::new();
        let (mut at, mut width) = (0, window);
        while at < archive.len() {
            let end = (at + width).min(archive.len());
            let through = files(&archive[at..end], end == archive.len(), |path, bytes| {
                found.push((path.to_owned(), bytes.to_vec()));
                io::Result::Ok(())
            })?;
            at += through;
            width = if through == 0 { width * 2 } else { window };
        }
        Ok(found)
    }

    #[test]
    fn every_window_gives_the_same_files() {
        // Sizes on and off a block, a path too long for a header, an empty
        // file, and one wider than the narrow windows.
        let files: Vec<(String, Vec<u8>)> = [0, 1, 511, 512, 513, 5000, 3]
            .iter()
            .enumerate()
            .map(|(at, size)| {
                let folder = if at % 2 == 0 { "a/" } else { "a/long/" };
                let path = format!("{}{at}.txt", folder.repeat(1 + at * 8));
                (path, vec![at as u8 + 1; *size])
            })
            .collect();
        let archive = archive(&files);
        for window in [512, 700, 1024, 4096, 1 << 20] {
            assert_eq!(read(&archive, window).unwrap(), files, "{window}");
        }
    }

    #[test]
    fn an_archive_cut_short_is_refused() {
        let archive = archive(&[("a.txt".into(), vec![7; 2000])]);
        for window in [512, 1 << 20] {
            assert!(read(&archive[..1500], window).is_err());
        }
    }
}
