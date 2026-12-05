pub mod disk;
pub mod normalise;
pub mod run;
pub mod shadow;

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::io;
use std::path::{Component, Path, PathBuf};

use thiserror::Error;

pub use normalise::{Fail, FsView, Observed, Touched, normalise, walk_roots};
pub use run::{OwnWrites, Recorder, Watcher, normalise_under_root};
pub use shadow::Shadow;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Kind {
    File,
    Dir,
    Symlink,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Meta {
    pub ino: u64,
    pub kind: Kind,
    pub size: u64,
    pub mtime_ns: i128,
    pub ctime_ns: i128,
}

impl Meta {
    pub fn same_object(&self, other: &Meta) -> bool {
        self.ino == other.ino && self.kind == other.kind
    }

    pub fn content_differs(&self, other: &Meta) -> bool {
        self.size != other.size || self.mtime_ns != other.mtime_ns
    }

    pub fn differs(&self, other: &Meta) -> bool {
        self.content_differs(other) || self.ctime_ns != other.ctime_ns
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Item {
    pub path: PathBuf,
    pub kind: Kind,
    pub hidden: bool,
}

impl Item {
    pub fn new(path: &Path, kind: Kind) -> Item {
        Item {
            path: path.to_path_buf(),
            kind,
            hidden: is_hidden(path),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WatchEvent {
    Removed {
        was: Item,
    },
    Renamed {
        from: Item,
        to: Item,
        content_changed: bool,
    },
    Created {
        now: Item,
    },
    Changed {
        now: Item,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct WatchBatch {
    pub events: Vec<WatchEvent>,
    pub rescanned: Vec<PathBuf>,
    pub unreadable: Vec<(PathBuf, io::ErrorKind)>,
}

impl WatchBatch {
    pub fn is_empty(&self) -> bool {
        self.events.is_empty() && self.rescanned.is_empty() && self.unreadable.is_empty()
    }

    pub fn apply<V>(
        &self,
        map: &mut BTreeMap<PathBuf, V>,
        mut fresh: impl FnMut(&Item) -> V,
    ) -> Result<(), WatchError> {
        let mut leaving: Vec<&Path> = Vec::new();
        let mut arriving: Vec<(&Item, Option<&Path>)> = Vec::new();
        let mut changed: Vec<&Item> = Vec::new();
        for event in &self.events {
            match event {
                WatchEvent::Removed { was } => leaving.push(&was.path),
                WatchEvent::Renamed { from, to, .. } => {
                    leaving.push(&from.path);
                    arriving.push((to, Some(&from.path)));
                }
                WatchEvent::Created { now } => arriving.push((now, None)),
                WatchEvent::Changed { now } => changed.push(now),
            }
        }
        let unfit = |path: &Path| Err(WatchError::NotApplicable(path.to_path_buf()));
        let mut gone = BTreeSet::new();
        for &path in &leaving {
            if !map.contains_key(path) || !gone.insert(path) {
                return unfit(path);
            }
        }
        let mut landed = BTreeSet::new();
        for (item, _) in &arriving {
            let path = item.path.as_path();
            if (map.contains_key(path) && !gone.contains(path)) || !landed.insert(path) {
                return unfit(path);
            }
        }
        let mut touched = BTreeSet::new();
        for item in &changed {
            let path = item.path.as_path();
            let present = landed.contains(path) || (map.contains_key(path) && !gone.contains(path));
            if !present || !touched.insert(path) {
                return unfit(path);
            }
        }
        let mut moving = BTreeMap::new();
        for path in leaving {
            if let Some(value) = map.remove(path) {
                moving.insert(path, value);
            }
        }
        for (item, from) in arriving {
            let value = match from.and_then(|from| moving.remove(from)) {
                Some(value) => value,
                None => fresh(item),
            };
            map.insert(item.path.clone(), value);
        }
        for item in changed {
            map.insert(item.path.clone(), fresh(item));
        }
        Ok(())
    }
}

#[derive(Debug)]
pub enum WatchMessage {
    Batch(WatchBatch),
    RootLost,
    Stopped(WatchError),
}

#[derive(Debug, Error)]
pub enum WatchError {
    #[error("{path}: {source}")]
    Io { path: PathBuf, source: io::Error },
    #[error("{0} is not a folder")]
    NotAFolder(PathBuf),
    #[error("{0} is not a relative path inside the vault")]
    NotInVault(PathBuf),
    #[error("FSEvents watch on {path} failed: {source}")]
    Notify {
        path: PathBuf,
        source: notify::Error,
    },
    #[error("the watcher's shadow table was poisoned by a panic while it was locked")]
    Poisoned,
    #[error("the watcher's event channel closed")]
    Disconnected,
    #[error("the shadow table holds more than one spelling of {0}")]
    AmbiguousSpelling(PathBuf),
    #[error("{0} does not fit the map this batch was applied to")]
    NotApplicable(PathBuf),
}

pub fn is_ignored(rel: &Path) -> bool {
    rel.components()
        .any(|c| matches!(c, Component::Normal(name) if name == OsStr::new(".git")))
}

pub fn is_hidden(rel: &Path) -> bool {
    rel.components().any(
        |c| matches!(c, Component::Normal(name) if name.as_encoded_bytes().first() == Some(&b'.')),
    )
}

pub fn is_vault_relative(rel: &Path) -> bool {
    rel.components().all(|c| matches!(c, Component::Normal(_)))
}
