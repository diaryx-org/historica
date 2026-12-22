//! A repository's archive, read a window at a time.
//!
//! `history.tar.gz` is a store's every file, and a Durable Object has 128 MB.
//! To hold the archive and then what was taken out of it is to need twice what
//! the history is, and a worker's memory grows and never shrinks. So a
//! [`Reader`] takes it as it arrives from R2, inflates it, and each time it
//! has [`WINDOW`] bytes gives up the files they hold whole; the next window
//! begins where the last of those ended.

use std::io::{self, Write as _};

use flate2::write::GzDecoder;

/// How much of an archive, inflated, is gone through at a time.
const WINDOW: usize = 4 << 20;

/// The widest window a file wider than [`WINDOW`] is waited for in.
const WIDEST: usize = 64 << 20;

/// How much is inflated at a time. Deflate makes at most about a thousand
/// bytes of one, so what a hostile archive makes of this is a window's worth.
const PIECE: usize = 4 << 10;

/// An archive, read as it arrives.
pub struct Reader {
    /// What inflates it, where it is compressed.
    inflate: Option<GzDecoder<Vec<u8>>>,
    /// What has arrived and is not gone through, from an entry's start.
    held: Vec<u8>,
    /// How much to hold before going through it.
    want: usize,
}

impl Reader {
    /// A reader of an archive, `gzipped` or as it is.
    pub fn new(gzipped: bool) -> Self {
        Self {
            inflate: gzipped.then(|| GzDecoder::new(Vec::new())),
            held: Vec::new(),
            want: WINDOW,
        }
    }

    /// Take the archive's next bytes, and hand `each` the files now whole,
    /// as [`files`] does.
    pub fn take<E: From<io::Error>>(
        &mut self,
        bytes: &[u8],
        mut each: impl FnMut(&str, &[u8]) -> Result<(), E>,
    ) -> Result<(), E> {
        for piece in bytes.chunks(PIECE) {
            match &mut self.inflate {
                Some(inflate) => {
                    inflate.write_all(piece)?;
                    self.held.append(inflate.get_mut());
                }
                None => self.held.extend_from_slice(piece),
            }
            if self.held.len() < self.want {
                continue;
            }
            let through = files(&self.held, false, &mut each)?;
            self.held.drain(..through);
            self.want = match through {
                0 if self.want >= WIDEST => {
                    return Err(io::Error::other("a file in the archive is too large").into());
                }
                0 => self.want * 2,
                _ => WINDOW,
            };
        }
        Ok(())
    }

    /// The archive has ended: hand `each` the files left. One cut short is
    /// an error.
    pub fn finish<E: From<io::Error>>(
        mut self,
        each: impl FnMut(&str, &[u8]) -> Result<(), E>,
    ) -> Result<(), E> {
        if let Some(inflate) = &mut self.inflate {
            inflate.try_finish()?;
            self.held.append(inflate.get_mut());
        }
        files(&self.held, true, each).map(|_| ())
    }
}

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

    /// Every file of `archive`, read `window` bytes at a time.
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

    /// Every file of `archive`, taken `chunk` bytes at a time by a
    /// [`Reader`].
    fn taken(archive: &[u8], gzipped: bool, chunk: usize) -> io::Result<Vec<(String, Vec<u8>)>> {
        let mut found = Vec::new();
        let mut each = |path: &str, bytes: &[u8]| {
            found.push((path.to_owned(), bytes.to_vec()));
            io::Result::Ok(())
        };
        let mut reader = Reader::new(gzipped);
        for bytes in archive.chunks(chunk) {
            reader.take(bytes, &mut each)?;
        }
        reader.finish(&mut each)?;
        Ok(found)
    }

    fn gzipped(bytes: &[u8]) -> Vec<u8> {
        let mut gzip = flate2::write::GzEncoder::new(Vec::new(), flate2::Compression::default());
        gzip.write_all(bytes).unwrap();
        gzip.finish().unwrap()
    }

    #[test]
    fn a_reader_gives_the_same_files_compressed_or_not() {
        // Several windows' worth, and one file wider than a window.
        let files: Vec<(String, Vec<u8>)> = [3 << 20, 10, 9 << 20, 0, 3 << 20, 700]
            .iter()
            .enumerate()
            .map(|(at, size)| (format!("{at}.txt"), vec![at as u8 + 1; *size]))
            .collect();
        let plain = archive(&files);
        let packed = gzipped(&plain);
        for chunk in [1000, 1 << 20, usize::MAX] {
            assert!(taken(&plain, false, chunk).unwrap() == files, "{chunk}");
            assert!(taken(&packed, true, chunk).unwrap() == files, "{chunk}");
        }
    }

    #[test]
    fn a_compressed_archive_cut_short_or_too_wide_is_refused() {
        let packed = gzipped(&archive(&[("a.txt".into(), vec![7; 2000])]));
        for end in [5, packed.len() / 2, packed.len() - 1] {
            assert!(taken(&packed[..end], true, 1000).is_err(), "{end}");
        }
        let wide = gzipped(&archive(&[("a.txt".into(), vec![7; WIDEST + 1])]));
        assert!(taken(&wide, true, 1000).is_err());
    }

    #[test]
    fn an_archive_cut_short_is_refused() {
        let archive = archive(&[("a.txt".into(), vec![7; 2000])]);
        for window in [512, 1 << 20] {
            assert!(read(&archive[..1500], window).is_err());
        }
    }
}
