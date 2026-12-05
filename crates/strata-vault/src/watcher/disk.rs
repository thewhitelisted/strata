use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::ffi::{OsStr, OsString};
use std::fs::{self, File, OpenOptions};
use std::io;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::rc::Rc;

use rustix::fs::{AtFlags, CWD, Dir, FileType, Stat, statat};

use super::normalise::{Fail, FsView, Observed};
use super::{Kind, Meta, WatchError};
use crate::registry::overlap::path_key;
use crate::registry::system::{SystemVolume, Volume as _};

const AT_SYMLINK_NOFOLLOW_ANY: u32 = 0x0800;
const DIR_FLAGS: i32 = libc::O_EVTONLY | libc::O_DIRECTORY | libc::O_CLOEXEC | libc::O_NOFOLLOW_ANY;
const VOLFS_FLAGS: i32 = libc::O_EVTONLY | libc::O_SYMLINK | libc::O_NONBLOCK | libc::O_CLOEXEC;

pub trait Volume {
    fn lstat(&self, rel: &Path) -> Result<Meta, Fail>;
    fn names(&self, dir: &Path) -> Result<Vec<OsString>, Fail>;
    fn by_ino(&self, ino: u64) -> Option<PathBuf>;
    fn fold(&self, rel: &Path) -> String;
}

#[derive(Debug)]
struct Listing {
    names: HashSet<OsString>,
    folded: HashMap<String, Vec<OsString>>,
}

#[derive(Debug)]
pub struct Spelled<'a, V> {
    volume: &'a V,
    listings: RefCell<HashMap<PathBuf, Result<Rc<Listing>, Fail>>>,
}

impl<'a, V: Volume> Spelled<'a, V> {
    pub fn new(volume: &'a V) -> Spelled<'a, V> {
        Spelled {
            volume,
            listings: RefCell::new(HashMap::new()),
        }
    }

    fn listing(&self, dir: &Path) -> Result<Rc<Listing>, Fail> {
        if let Some(known) = self.listings.borrow().get(dir) {
            return known.clone();
        }
        let listing = self.volume.names(dir).map(|names| {
            let mut folded: HashMap<String, Vec<OsString>> = HashMap::new();
            for name in &names {
                folded
                    .entry(self.volume.fold(Path::new(name)))
                    .or_default()
                    .push(name.clone());
            }
            Rc::new(Listing {
                names: names.into_iter().collect(),
                folded,
            })
        });
        self.listings
            .borrow_mut()
            .insert(dir.to_path_buf(), listing.clone());
        listing
    }

    pub fn list_root(&self) -> Result<(), Fail> {
        self.listing(Path::new("")).map(|_| ())
    }

    fn exact(&self, rel: &Path) -> Result<PathBuf, Fail> {
        let mut exact = PathBuf::new();
        for part in rel.components() {
            let name = part.as_os_str();
            let listing = self.listing(&exact)?;
            if listing.names.contains(name) {
                exact.push(name);
                continue;
            }
            match listing
                .folded
                .get(&self.volume.fold(Path::new(name)))
                .map(Vec::as_slice)
            {
                Some([only]) => exact.push(only),
                _ => return Err(Fail::Absent),
            }
        }
        Ok(exact)
    }
}

impl<V: Volume> FsView for Spelled<'_, V> {
    fn observe(&self, rel: &Path) -> Observed {
        let found = self
            .volume
            .lstat(rel)
            .and_then(|meta| Ok((self.exact(rel)?, meta)));
        match found {
            Ok((exact, meta)) => Observed::Present { exact, meta },
            Err(Fail::Absent) => Observed::Absent,
            Err(Fail::Unreadable(kind)) => Observed::Unreadable(kind),
        }
    }

    fn list(&self, dir: &Path) -> Result<Vec<(PathBuf, Meta)>, Fail> {
        if self.exact(dir)? != dir {
            return Err(Fail::Absent);
        }
        let mut entries = Vec::new();
        for name in &self.listing(dir)?.names {
            let path = dir.join(name);
            match self.volume.lstat(&path) {
                Ok(meta) => entries.push((path, meta)),
                Err(Fail::Absent) => {}
                Err(unreadable @ Fail::Unreadable(_)) => return Err(unreadable),
            }
        }
        Ok(entries)
    }

    fn fold(&self, rel: &Path) -> String {
        self.volume.fold(rel)
    }

    fn locate(&self, ino: u64) -> Option<PathBuf> {
        let found = self.volume.by_ino(ino)?;
        match self.observe(&found) {
            Observed::Present { exact, meta } if meta.ino == ino => Some(exact),
            _ => None,
        }
    }
}

fn nanos(sec: i64, nsec: i64) -> i128 {
    i128::from(sec) * 1_000_000_000 + i128::from(nsec)
}

fn meta_of(stat: &Stat) -> Option<Meta> {
    let kind = match FileType::from_raw_mode(stat.st_mode as rustix::fs::RawMode) {
        FileType::RegularFile => Kind::File,
        FileType::Directory => Kind::Dir,
        FileType::Symlink => Kind::Symlink,
        _ => return None,
    };
    Some(Meta {
        ino: stat.st_ino,
        kind,
        size: u64::try_from(stat.st_size).ok()?,
        mtime_ns: nanos(stat.st_mtime, stat.st_mtime_nsec),
        ctime_ns: nanos(stat.st_ctime, stat.st_ctime_nsec),
    })
}

fn fail(error: &io::Error) -> Fail {
    match error.raw_os_error() {
        Some(libc::ENOENT | libc::ENOTDIR | libc::ELOOP) => Fail::Absent,
        _ => Fail::Unreadable(error.kind()),
    }
}

fn unreadable(error: rustix::io::Errno) -> Fail {
    Fail::Unreadable(io::Error::from(error).kind())
}

fn open(path: &Path, flags: i32) -> io::Result<File> {
    OpenOptions::new().read(true).custom_flags(flags).open(path)
}

fn getpath(file: &File) -> io::Result<PathBuf> {
    let raw = rustix::fs::getpath(file)?;
    Ok(PathBuf::from(OsStr::from_bytes(raw.as_bytes())))
}

#[derive(Debug, Clone)]
pub struct Host {
    root: PathBuf,
    dev: u64,
    volfs: bool,
    case_sensitive: bool,
}

impl Host {
    fn relative(&self, absolute: &Path) -> Option<PathBuf> {
        absolute
            .strip_prefix(&self.root)
            .ok()
            .map(Path::to_path_buf)
    }
}

impl Volume for Host {
    fn lstat(&self, rel: &Path) -> Result<Meta, Fail> {
        let flags = AtFlags::SYMLINK_NOFOLLOW | AtFlags::from_bits_retain(AT_SYMLINK_NOFOLLOW_ANY);
        match statat(CWD, self.root.join(rel), flags) {
            Ok(stat) => meta_of(&stat).ok_or(Fail::Absent),
            Err(error) => Err(fail(&error.into())),
        }
    }

    fn names(&self, dir: &Path) -> Result<Vec<OsString>, Fail> {
        let file = open(&self.root.join(dir), DIR_FLAGS).map_err(|e| fail(&e))?;
        let mut names = Vec::new();
        for entry in Dir::read_from(&file).map_err(unreadable)? {
            let entry = entry.map_err(unreadable)?;
            let name = entry.file_name().to_bytes();
            if name != b"." && name != b".." {
                names.push(OsStr::from_bytes(name).to_os_string());
            }
        }
        Ok(names)
    }

    fn by_ino(&self, ino: u64) -> Option<PathBuf> {
        if !self.volfs {
            return None;
        }
        let path = PathBuf::from(format!("/.vol/{}/{}", self.dev, ino));
        self.relative(&getpath(&open(&path, VOLFS_FLAGS).ok()?).ok()?)
    }

    fn fold(&self, rel: &Path) -> String {
        path_key(&rel.to_string_lossy(), self.case_sensitive)
    }
}

#[derive(Debug, Clone)]
pub struct DiskView {
    host: Host,
}

impl DiskView {
    pub fn new(root: &Path) -> Result<DiskView, WatchError> {
        let io_err = |source| WatchError::Io {
            path: root.to_path_buf(),
            source,
        };
        let real = fs::canonicalize(root).map_err(io_err)?;
        let file = open(&real, DIR_FLAGS).map_err(|source| {
            if source.raw_os_error() == Some(libc::ENOTDIR) {
                WatchError::NotAFolder(root.to_path_buf())
            } else {
                io_err(source)
            }
        })?;
        let meta = file.metadata().map_err(io_err)?;
        let canonical = getpath(&file).map_err(io_err)?;
        let probe = PathBuf::from(format!("/.vol/{}/{}", meta.dev(), meta.ino()));
        let volfs = open(&probe, DIR_FLAGS)
            .and_then(|f| getpath(&f))
            .is_ok_and(|p| p == canonical);
        let case_sensitive = SystemVolume.is_case_sensitive(&canonical).map_err(io_err)?;
        Ok(DiskView {
            host: Host {
                root: canonical,
                dev: meta.dev(),
                volfs,
                case_sensitive,
            },
        })
    }

    pub fn pass(&self) -> Spelled<'_, Host> {
        Spelled::new(&self.host)
    }

    pub fn host(&self) -> &Host {
        &self.host
    }

    pub fn root(&self) -> &Path {
        &self.host.root
    }

    pub fn has_volfs(&self) -> bool {
        self.host.volfs
    }

    pub fn relative(&self, absolute: &Path) -> Option<PathBuf> {
        self.host.relative(absolute)
    }
}
