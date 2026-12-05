use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ops::Bound;
use std::path::{Path, PathBuf};

use super::Meta;
use crate::registry::overlap::path_key;

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Shadow {
    entries: BTreeMap<PathBuf, Meta>,
    by_ino: HashMap<u64, BTreeSet<PathBuf>>,
    by_caseless: BTreeMap<String, BTreeSet<PathBuf>>,
}

fn caseless(rel: &Path) -> String {
    path_key(&rel.to_string_lossy(), false)
}

impl Shadow {
    pub fn new() -> Shadow {
        Shadow::default()
    }

    pub fn get(&self, rel: &Path) -> Option<&Meta> {
        self.entries.get(rel)
    }

    pub fn paths_with(&self, ino: u64) -> impl Iterator<Item = &PathBuf> {
        self.by_ino.get(&ino).into_iter().flatten()
    }

    pub fn caseless_spellings(&self, rel: &Path) -> impl Iterator<Item = &PathBuf> {
        self.by_caseless.get(&caseless(rel)).into_iter().flatten()
    }

    pub fn caseless_under(&self, rel: &Path) -> impl Iterator<Item = &PathBuf> {
        let below = format!("{}/", caseless(rel));
        self.caseless_spellings(rel).chain(
            self.by_caseless
                .range::<str, _>((Bound::Included(below.as_str()), Bound::Unbounded))
                .take_while(move |(key, _)| key.starts_with(&below))
                .flat_map(|(_, paths)| paths),
        )
    }

    pub fn insert(&mut self, rel: PathBuf, meta: Meta) {
        match self.entries.insert(rel.clone(), meta) {
            Some(previous) => self.unlink(previous.ino, &rel),
            None => {
                self.by_caseless
                    .entry(caseless(&rel))
                    .or_default()
                    .insert(rel.clone());
            }
        }
        self.by_ino.entry(meta.ino).or_default().insert(rel);
    }

    pub fn remove(&mut self, rel: &Path) -> Option<Meta> {
        let meta = self.entries.remove(rel)?;
        self.unlink(meta.ino, rel);
        let key = caseless(rel);
        if let Some(paths) = self.by_caseless.get_mut(&key) {
            paths.remove(rel);
            if paths.is_empty() {
                self.by_caseless.remove(&key);
            }
        }
        Some(meta)
    }

    fn unlink(&mut self, ino: u64, rel: &Path) {
        if let Some(paths) = self.by_ino.get_mut(&ino) {
            paths.remove(rel);
            if paths.is_empty() {
                self.by_ino.remove(&ino);
            }
        }
    }

    pub fn iter(&self) -> impl Iterator<Item = (&PathBuf, &Meta)> {
        self.entries.iter()
    }

    pub fn descendants(&self, dir: &Path) -> Vec<PathBuf> {
        self.entries
            .range::<Path, _>((Bound::Excluded(dir), Bound::Unbounded))
            .map(|(path, _)| path)
            .take_while(|path| path.starts_with(dir))
            .cloned()
            .collect()
    }
}

impl FromIterator<(PathBuf, Meta)> for Shadow {
    fn from_iter<I: IntoIterator<Item = (PathBuf, Meta)>>(iter: I) -> Shadow {
        let mut shadow = Shadow::new();
        for (path, meta) in iter {
            shadow.insert(path, meta);
        }
        shadow
    }
}
