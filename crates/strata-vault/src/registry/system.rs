use std::ffi::OsStr;
use std::fs;
use std::io;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};

use super::folder::{FileId, cannot_exist};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Resolved {
    pub path: PathBuf,
    pub stale: bool,
}

#[derive(Debug, thiserror::Error)]
pub enum BookmarkError {
    #[error("bookmark data is malformed")]
    Malformed,
    #[error("{path}: {source}")]
    Io { path: PathBuf, source: io::Error },
}

pub trait Bookmarks {
    fn create(&self, folder: &Path) -> Result<Vec<u8>, BookmarkError>;
    fn resolve(&self, data: &[u8]) -> Result<Option<Resolved>, BookmarkError>;
    fn start_access(&self, folder: &Path) -> bool;
    fn stop_access(&self, folder: &Path);
}

pub trait Volume {
    fn is_local(&self, folder: &Path) -> io::Result<bool>;
    fn is_case_sensitive(&self, folder: &Path) -> io::Result<bool>;
}

const PATH_BOOKMARK_MAGIC: &[u8] = b"strata-path-bookmark-1\0";

#[derive(Debug, Clone, Copy, Default)]
pub struct PathBookmarks;

impl Bookmarks for PathBookmarks {
    fn create(&self, folder: &Path) -> Result<Vec<u8>, BookmarkError> {
        let meta = fs::metadata(folder).map_err(|source| BookmarkError::Io {
            path: folder.to_owned(),
            source,
        })?;
        let mut data = PATH_BOOKMARK_MAGIC.to_vec();
        data.extend_from_slice(&meta.dev().to_le_bytes());
        data.extend_from_slice(&meta.ino().to_le_bytes());
        data.extend_from_slice(folder.as_os_str().as_bytes());
        Ok(data)
    }

    fn resolve(&self, data: &[u8]) -> Result<Option<Resolved>, BookmarkError> {
        let rest = data
            .strip_prefix(PATH_BOOKMARK_MAGIC)
            .ok_or(BookmarkError::Malformed)?;
        if rest.len() <= 16 {
            return Err(BookmarkError::Malformed);
        }
        let (numbers, path) = rest.split_at(16);
        let word = |range: std::ops::Range<usize>| {
            u64::from_le_bytes(
                numbers[range]
                    .try_into()
                    .expect("the range is exactly eight bytes"),
            )
        };
        let stored = FileId {
            dev: word(0..8),
            ino: word(8..16),
        };
        resolve_stored(PathBuf::from(OsStr::from_bytes(path)), stored, |path| {
            fs::canonicalize(path)
        })
    }

    fn start_access(&self, _folder: &Path) -> bool {
        true
    }

    fn stop_access(&self, _folder: &Path) {}
}

fn resolve_stored(
    path: PathBuf,
    stored: FileId,
    canonicalize: impl FnOnce(&Path) -> io::Result<PathBuf>,
) -> Result<Option<Resolved>, BookmarkError> {
    let found = fs::metadata(&path).and_then(|meta| {
        if meta.is_dir() && FileId::of(&meta) == stored {
            canonicalize(&path).map(Some)
        } else {
            Ok(None)
        }
    });
    match found {
        Ok(Some(real)) => {
            let stale = real != path;
            Ok(Some(Resolved { path: real, stale }))
        }
        Ok(None) => Ok(None),
        Err(error) if cannot_exist(&error) => Ok(None),
        Err(source) => Err(BookmarkError::Io { path, source }),
    }
}

#[derive(Debug, Clone, Copy, Default)]
pub struct SystemVolume;

fn swap_first_ascii_letter(name: &str) -> Option<String> {
    let at = name.find(|c: char| c.is_ascii_alphabetic())?;
    let mut swapped = name.to_owned();
    let byte = name.as_bytes()[at];
    let other = if byte.is_ascii_uppercase() {
        byte.to_ascii_lowercase()
    } else {
        byte.to_ascii_uppercase()
    };
    swapped.replace_range(at..=at, char::from(other).encode_utf8(&mut [0; 4]));
    Some(swapped)
}

fn case_probe(entry: &Path, dev: u64) -> io::Result<Option<bool>> {
    let Some(name) = entry.file_name().and_then(|n| n.to_str()) else {
        return Ok(None);
    };
    let (Some(parent), Some(swapped)) = (entry.parent(), swap_first_ascii_letter(name)) else {
        return Ok(None);
    };
    let original = fs::symlink_metadata(entry)?;
    if original.dev() != dev || fs::symlink_metadata(parent)?.dev() != dev {
        return Ok(None);
    }
    match fs::symlink_metadata(parent.join(swapped)) {
        Ok(other) => Ok(Some(
            other.dev() != original.dev() || other.ino() != original.ino(),
        )),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(Some(true)),
        Err(error) => Err(error),
    }
}

pub fn is_local_mount(statfs_flags: u32) -> bool {
    statfs_flags & libc::MNT_LOCAL as u32 != 0
}

impl Volume for SystemVolume {
    fn is_local(&self, folder: &Path) -> io::Result<bool> {
        Ok(is_local_mount(rustix::fs::statfs(folder)?.f_flags))
    }

    fn is_case_sensitive(&self, folder: &Path) -> io::Result<bool> {
        let folder = fs::canonicalize(folder)?;
        let dev = fs::metadata(&folder)?.dev();
        for ancestor in folder.ancestors() {
            if fs::symlink_metadata(ancestor)?.dev() != dev {
                break;
            }
            if let Some(answer) = case_probe(ancestor, dev)? {
                return Ok(answer);
            }
        }
        let mut stack = vec![folder];
        while let Some(dir) = stack.pop() {
            for entry in fs::read_dir(&dir)? {
                let entry = entry?;
                if let Some(answer) = case_probe(&entry.path(), dev)? {
                    return Ok(answer);
                }
                if entry.file_type()?.is_dir() {
                    stack.push(entry.path());
                }
            }
        }
        Ok(false)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn stored_id(path: &Path) -> FileId {
        FileId::of(&fs::metadata(path).expect("the test folder exists"))
    }

    #[test]
    fn folder_vanishing_before_canonicalize_is_missing() {
        let root = tempfile::tempdir().expect("a temp dir can be created");
        let folder = root.path().join("vault");
        fs::create_dir(&folder).expect("the vault folder can be created");
        let stored = stored_id(&folder);
        let resolved = resolve_stored(folder.clone(), stored, |path| {
            fs::remove_dir(path).expect("the vault folder can be removed");
            fs::canonicalize(path)
        });
        assert!(matches!(resolved, Ok(None)), "{resolved:?}");
    }

    #[test]
    fn canonicalize_errors_are_classified_like_metadata_errors() {
        let root = tempfile::tempdir().expect("a temp dir can be created");
        let folder = root.path().join("vault");
        fs::create_dir(&folder).expect("the vault folder can be created");
        let stored = stored_id(&folder);
        for errno in [libc::ENOENT, libc::ENOTDIR, libc::ELOOP] {
            let resolved = resolve_stored(folder.clone(), stored, |_| {
                Err(io::Error::from_raw_os_error(errno))
            });
            assert!(matches!(resolved, Ok(None)), "{errno}: {resolved:?}");
        }
        for errno in [libc::EACCES, libc::EIO] {
            let resolved = resolve_stored(folder.clone(), stored, |_| {
                Err(io::Error::from_raw_os_error(errno))
            });
            assert!(
                matches!(
                    &resolved,
                    Err(BookmarkError::Io { path, source })
                        if path == &folder && source.raw_os_error() == Some(errno)
                ),
                "{errno}: {resolved:?}"
            );
        }
        let real = fs::canonicalize(&folder).expect("the vault folder exists");
        let resolved = resolve_stored(folder.clone(), stored, |_| Ok(real.clone()))
            .expect("a present folder resolves");
        assert_eq!(
            resolved,
            Some(Resolved {
                stale: real != folder,
                path: real,
            })
        );
    }
}
