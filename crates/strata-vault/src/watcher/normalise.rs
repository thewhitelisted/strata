use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::io;
use std::path::{Path, PathBuf};

use super::{Item, Kind, Meta, Shadow, WatchBatch, WatchEvent, is_ignored, is_vault_relative};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Observed {
    Absent,
    Present { exact: PathBuf, meta: Meta },
    Unreadable(io::ErrorKind),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fail {
    Absent,
    Unreadable(io::ErrorKind),
}

pub trait FsView {
    fn observe(&self, rel: &Path) -> Observed;
    fn list(&self, dir: &Path) -> Result<Vec<(PathBuf, Meta)>, Fail>;
    fn locate(&self, ino: u64) -> Option<PathBuf>;
    fn fold(&self, rel: &Path) -> String;

    fn same_name(&self, a: &Path, b: &Path) -> bool {
        self.fold(a) == self.fold(b)
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Touched {
    pub paths: BTreeSet<PathBuf>,
    pub rescan: BTreeSet<PathBuf>,
}

fn wanted(rel: &Path) -> bool {
    !rel.as_os_str().is_empty() && is_vault_relative(rel) && !is_ignored(rel)
}

fn same_object(old: Option<&Meta>, new: Option<&Meta>) -> bool {
    matches!((old, new), (Some(o), Some(n)) if o.same_object(n))
}

fn is_dir(meta: Option<&Meta>) -> bool {
    meta.is_some_and(|m| m.kind == Kind::Dir)
}

pub(super) fn folded_under<F: FsView>(fs: &F, root: &Path, path: &Path) -> bool {
    let depth = root.components().count();
    path.components().count() >= depth
        && fs.same_name(root, &path.components().take(depth).collect::<PathBuf>())
}

struct Disk<'a, F: FsView> {
    fs: &'a F,
    seen: BTreeMap<PathBuf, Option<Meta>>,
    unreadable: BTreeMap<PathBuf, io::ErrorKind>,
    opaque: BTreeSet<PathBuf>,
    walked: BTreeSet<PathBuf>,
    spellings: BTreeSet<PathBuf>,
    respelled: BTreeMap<PathBuf, PathBuf>,
    located: HashMap<u64, Option<PathBuf>>,
}

impl<F: FsView> Disk<'_, F> {
    fn observe(&mut self, path: &Path) {
        if self.seen.contains_key(path) {
            return;
        }
        let meta = match self.fs.observe(path) {
            Observed::Absent => None,
            Observed::Present { exact, meta } if exact == path => Some(meta),
            Observed::Present { exact, .. } => {
                self.respelled.insert(path.to_path_buf(), exact.clone());
                self.spellings.insert(exact);
                None
            }
            Observed::Unreadable(kind) => {
                self.unreadable.insert(path.to_path_buf(), kind);
                None
            }
        };
        self.seen.insert(path.to_path_buf(), meta);
    }

    fn get(&self, path: &Path) -> Option<&Meta> {
        self.seen.get(path).and_then(Option::as_ref)
    }

    fn exact(&mut self, path: &Path) -> Option<PathBuf> {
        self.observe(path);
        if self.get(path).is_some() {
            return Some(path.to_path_buf());
        }
        let exact = self.respelled.get(path)?.clone();
        self.observe(&exact);
        Some(exact)
    }

    fn readable(&self, path: &Path) -> bool {
        !self.unreadable.contains_key(path)
    }

    fn descendants(&mut self, dir: &Path, out: &mut BTreeSet<PathBuf>) {
        if !self.walked.insert(dir.to_path_buf()) {
            return;
        }
        match self.fs.list(dir) {
            Ok(children) => {
                for (child, meta) in children {
                    if !wanted(&child) {
                        continue;
                    }
                    self.seen.entry(child.clone()).or_insert(Some(meta));
                    out.insert(child.clone());
                    if meta.kind == Kind::Dir {
                        self.descendants(&child, out);
                    }
                }
            }
            Err(Fail::Absent) if !dir.as_os_str().is_empty() => {
                self.seen.insert(dir.to_path_buf(), None);
            }
            Err(Fail::Absent) => self.seal(dir, io::ErrorKind::NotFound),
            Err(Fail::Unreadable(kind)) => self.seal(dir, kind),
        }
    }

    fn seal(&mut self, dir: &Path, kind: io::ErrorKind) {
        self.unreadable.insert(dir.to_path_buf(), kind);
        self.opaque.insert(dir.to_path_buf());
    }

    fn locate(&mut self, ino: u64) -> Option<PathBuf> {
        let fs = self.fs;
        self.located
            .entry(ino)
            .or_insert_with(|| fs.locate(ino))
            .clone()
    }

    fn excluded(&self, path: &Path) -> bool {
        path.ancestors().any(|a| {
            (self.unreadable.contains_key(a) && !self.opaque.contains(a))
                || (a != path && self.opaque.contains(a))
        })
    }
}

pub fn walk_roots(touched: &Touched) -> BTreeSet<PathBuf> {
    let candidates: BTreeSet<&PathBuf> = touched
        .rescan
        .iter()
        .filter(|r| r.as_os_str().is_empty() || wanted(r))
        .chain(touched.paths.iter().filter(|p| wanted(p)))
        .collect();
    candidates
        .iter()
        .filter(|root| {
            !candidates
                .iter()
                .any(|other| other != *root && root.starts_with(other))
        })
        .map(|root| (*root).clone())
        .collect()
}

fn seeds<F: FsView>(
    shadow: &Shadow,
    touched: &Touched,
    disk: &mut Disk<'_, F>,
) -> BTreeSet<PathBuf> {
    let mut out: BTreeSet<PathBuf> = touched
        .paths
        .iter()
        .chain(&touched.rescan)
        .cloned()
        .collect();
    for root in walk_roots(touched) {
        if root.as_os_str().is_empty() {
            out.extend(shadow.iter().map(|(path, _)| path.clone()));
            disk.descendants(&root, &mut out);
            continue;
        }
        out.extend(
            shadow
                .caseless_under(&root)
                .filter(|path| folded_under(disk.fs, &root, path))
                .cloned(),
        );
        if let Some(exact) = disk.exact(&root) {
            if is_dir(disk.get(&exact)) {
                disk.descendants(&exact, &mut out);
            }
            out.insert(exact);
        }
    }
    out.retain(|p| wanted(p));
    out
}

fn grow<F: FsView>(
    shadow: &Shadow,
    disk: &mut Disk<'_, F>,
    scope: &BTreeSet<PathBuf>,
    frontier: &[PathBuf],
) -> BTreeSet<PathBuf> {
    for path in frontier {
        disk.observe(path);
    }
    let held: HashSet<u64> = scope
        .iter()
        .filter_map(|p| disk.get(p))
        .map(|m| m.ino)
        .collect();
    let mut add = BTreeSet::new();
    for path in frontier {
        add.extend(path.ancestors().skip(1).map(Path::to_path_buf));
        let old = shadow.get(path).copied();
        let new = disk.get(path).copied();
        if disk.readable(path) && !same_object(old.as_ref(), new.as_ref()) {
            if is_dir(new.as_ref()) {
                disk.descendants(path, &mut add);
            }
            if is_dir(old.as_ref()) {
                add.extend(shadow.descendants(path));
            }
        }
        if let Some(o) = old
            && !held.contains(&o.ino)
            && let Some(found) = disk.locate(o.ino)
        {
            add.insert(found);
        }
        for meta in [old, new].into_iter().flatten() {
            add.extend(shadow.paths_with(meta.ino).cloned());
        }
        add.extend(
            shadow
                .caseless_spellings(path)
                .filter(|spelling| disk.fs.same_name(spelling, path))
                .cloned(),
        );
    }
    add.append(&mut disk.spellings);
    add.retain(|p| wanted(p) && !scope.contains(p));
    add
}

#[derive(Clone, Copy)]
struct Move<'p> {
    from: &'p Path,
    to: &'p Path,
}

fn accepted_moves<'p>(
    old: &'p BTreeMap<PathBuf, Meta>,
    new: &'p BTreeMap<PathBuf, Meta>,
) -> Vec<Move<'p>> {
    let mut gone: HashMap<u64, Vec<&Path>> = HashMap::new();
    for (path, meta) in old {
        if new.get(path).map(|n| n.ino) != Some(meta.ino) {
            gone.entry(meta.ino).or_default().push(path);
        }
    }
    let mut arrived: HashMap<u64, Vec<&Path>> = HashMap::new();
    for (path, meta) in new {
        if old.get(path).map(|o| o.ino) != Some(meta.ino) {
            arrived.entry(meta.ino).or_default().push(path);
        }
    }
    let mut moves: BTreeMap<&Path, Move<'p>> = BTreeMap::new();
    for (ino, froms) in &gone {
        if let ([from], Some([to])) = (froms.as_slice(), arrived.get(ino).map(Vec::as_slice))
            && old.get(*from).map(|m| m.kind) == new.get(*to).map(|m| m.kind)
        {
            moves.insert(from, Move { from, to });
        }
    }
    loop {
        let rejected: Vec<&Path> = moves
            .values()
            .filter(|m| old.contains_key(m.to) && !moves.contains_key(m.to))
            .map(|m| m.from)
            .collect();
        if rejected.is_empty() {
            break;
        }
        for from in rejected {
            moves.remove(from);
        }
    }
    moves.into_values().collect()
}

pub fn normalise<F: FsView>(shadow: &mut Shadow, touched: &Touched, fs: &F) -> WatchBatch {
    let mut disk = Disk {
        fs,
        seen: BTreeMap::new(),
        unreadable: BTreeMap::new(),
        opaque: BTreeSet::new(),
        walked: BTreeSet::new(),
        spellings: BTreeSet::new(),
        respelled: BTreeMap::new(),
        located: HashMap::new(),
    };
    let mut scope = seeds(shadow, touched, &mut disk);
    let mut frontier: Vec<PathBuf> = scope.iter().cloned().collect();
    while !frontier.is_empty() {
        let add = grow(shadow, &mut disk, &scope, &frontier);
        scope.extend(add.iter().cloned());
        frontier = add.into_iter().collect();
    }

    let scope: Vec<PathBuf> = scope.into_iter().filter(|p| !disk.excluded(p)).collect();
    let old: BTreeMap<PathBuf, Meta> = scope
        .iter()
        .filter_map(|p| shadow.get(p).map(|m| (p.clone(), *m)))
        .collect();
    let new: BTreeMap<PathBuf, Meta> = scope
        .iter()
        .filter_map(|p| disk.get(p).map(|m| (p.clone(), *m)))
        .collect();
    let moves = accepted_moves(&old, &new);
    let sources: BTreeSet<&Path> = moves.iter().map(|m| m.from).collect();
    let targets: BTreeSet<&Path> = moves.iter().map(|m| m.to).collect();

    let mut removed = Vec::new();
    let mut renamed = Vec::new();
    let mut created = Vec::new();
    let mut changed = Vec::new();
    for mv in &moves {
        if let (Some(o), Some(n)) = (old.get(mv.from), new.get(mv.to)) {
            renamed.push(WatchEvent::Renamed {
                from: Item::new(mv.from, o.kind),
                to: Item::new(mv.to, n.kind),
                content_changed: n.kind != Kind::Dir && o.content_differs(n),
            });
        }
    }
    for path in &scope {
        let src = sources.contains(path.as_path());
        let dst = targets.contains(path.as_path());
        match (old.get(path), new.get(path)) {
            (Some(o), Some(n)) if o.same_object(n) => {
                if n.kind != Kind::Dir && o.differs(n) {
                    changed.push(WatchEvent::Changed {
                        now: Item::new(path, n.kind),
                    });
                }
            }
            (Some(_), Some(_)) if dst => {}
            (Some(_), Some(n)) if src => created.push(WatchEvent::Created {
                now: Item::new(path, n.kind),
            }),
            (Some(_), Some(n)) => changed.push(WatchEvent::Changed {
                now: Item::new(path, n.kind),
            }),
            (Some(o), None) => {
                if !src {
                    removed.push(WatchEvent::Removed {
                        was: Item::new(path, o.kind),
                    });
                }
            }
            (None, Some(n)) => {
                if !dst {
                    created.push(WatchEvent::Created {
                        now: Item::new(path, n.kind),
                    });
                }
            }
            (None, None) => {}
        }
    }

    for path in &scope {
        match new.get(path) {
            Some(meta) => shadow.insert(path.clone(), *meta),
            None => {
                shadow.remove(path);
            }
        }
    }

    let mut events = removed;
    events.extend(renamed);
    events.extend(created);
    events.extend(changed);
    WatchBatch {
        events,
        rescanned: touched.rescan.iter().cloned().collect(),
        unreadable: disk.unreadable.into_iter().collect(),
    }
}
