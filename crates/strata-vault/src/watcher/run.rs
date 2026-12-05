use std::collections::BTreeSet;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, Sender};
use std::sync::{Arc, Mutex, MutexGuard};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use notify::{Config, Event, FsEventWatcher, RecursiveMode, Watcher as _};

use super::disk::{DiskView, Spelled, Volume};
use super::normalise::{Fail, FsView, Observed, Touched, folded_under, normalise};
use super::{Meta, Shadow, WatchBatch, WatchError, WatchMessage, is_ignored, is_vault_relative};

pub const QUIET: Duration = Duration::from_millis(20);
pub const MAX_WAIT: Duration = Duration::from_millis(250);
pub const ROOT_CHANGED_INFO: &str = "root changed";

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Raw {
    Touched(PathBuf),
    Rescan(PathBuf),
    RootChanged,
    Stop,
}

pub fn classify(root: &Path, event: notify::Result<Event>) -> Vec<Raw> {
    let Ok(event) = event else {
        return vec![Raw::Rescan(PathBuf::new())];
    };
    if event.info() == Some(ROOT_CHANGED_INFO) {
        return vec![Raw::RootChanged];
    }
    let relative = |p: &PathBuf| p.strip_prefix(root).ok().map(Path::to_path_buf);
    if event.need_rescan() {
        let mut out: Vec<Raw> = event
            .paths
            .iter()
            .map(|p| Raw::Rescan(relative(p).unwrap_or_default()))
            .collect();
        if out.is_empty() {
            out.push(Raw::Rescan(PathBuf::new()));
        }
        return out;
    }
    event
        .paths
        .iter()
        .filter_map(relative)
        .filter(|rel| !rel.as_os_str().is_empty())
        .map(Raw::Touched)
        .collect()
}

struct Shared {
    view: DiskView,
    shadow: Mutex<Shadow>,
}

pub struct Watcher {
    shared: Arc<Shared>,
    stop: Sender<Raw>,
    notify: Option<FsEventWatcher>,
    worker: Option<JoinHandle<()>>,
}

pub struct OwnWrites<'a> {
    shadow: MutexGuard<'a, Shadow>,
    view: &'a DiskView,
}

fn checked(rel: &Path) -> Result<&Path, WatchError> {
    if rel.as_os_str().is_empty() || !is_vault_relative(rel) || is_ignored(rel) {
        Err(WatchError::NotInVault(rel.to_path_buf()))
    } else {
        Ok(rel)
    }
}

impl OwnWrites<'_> {
    pub fn wrote(&mut self, rel: &Path) -> Result<(), WatchError> {
        Recorder::new(&mut self.shadow, &self.view.pass()).wrote(rel)
    }

    pub fn renamed(&mut self, from: &Path, to: &Path) -> Result<(), WatchError> {
        Recorder::new(&mut self.shadow, &self.view.pass()).renamed(from, to)
    }

    pub fn removed(&mut self, rel: &Path) -> Result<(), WatchError> {
        Recorder::new(&mut self.shadow, &self.view.pass()).removed(rel)
    }
}

pub struct Recorder<'a, F> {
    shadow: &'a mut Shadow,
    fs: &'a F,
}

impl<'a, F: FsView> Recorder<'a, F> {
    pub fn new(shadow: &'a mut Shadow, fs: &'a F) -> Recorder<'a, F> {
        Recorder { shadow, fs }
    }

    pub fn wrote(&mut self, rel: &Path) -> Result<(), WatchError> {
        let (listed, meta) = self.current(rel)?;
        let key = self.stored(&listed, None)?.unwrap_or(listed);
        let before = self.shadow.get(&key).map(|m| m.ino);
        self.shadow.insert(key, meta);
        self.refresh_links(before.into_iter().chain([meta.ino]));
        Ok(())
    }

    pub fn renamed(&mut self, from: &Path, to: &Path) -> Result<(), WatchError> {
        let from = checked(from)?;
        self.stored(from, None)?;
        let (listed, meta) = self.current(to)?;
        let to = self.stored(&listed, Some(from))?.unwrap_or(listed);
        let moving: BTreeSet<PathBuf> = self.under(from).into_iter().collect();
        let displaced: Vec<PathBuf> = self
            .under(&to)
            .into_iter()
            .filter(|p| !moving.contains(p))
            .collect();
        let depth = from.components().count();
        let moved: Vec<(PathBuf, Meta)> = moving
            .iter()
            .filter_map(|p| {
                let mut target = to.clone();
                target.extend(p.components().skip(depth));
                Some((target, *self.shadow.get(p)?))
            })
            .collect();
        let gone = self.inos(&displaced);
        for p in moving.iter().chain(&displaced) {
            self.shadow.remove(p);
        }
        for (p, m) in moved {
            self.shadow.insert(p, m);
        }
        self.shadow.insert(to, meta);
        self.refresh_links(gone.into_iter().chain([meta.ino]));
        Ok(())
    }

    pub fn removed(&mut self, rel: &Path) -> Result<(), WatchError> {
        let rel = checked(rel)?;
        self.stored(rel, None)?;
        let gone = self.under(rel);
        let inos = self.inos(&gone);
        for p in &gone {
            self.shadow.remove(p);
        }
        self.refresh_links(inos);
        Ok(())
    }

    fn stored(&self, rel: &Path, moving: Option<&Path>) -> Result<Option<PathBuf>, WatchError> {
        let spellings: Vec<&PathBuf> = self
            .shadow
            .caseless_spellings(rel)
            .filter(|s| self.fs.same_name(s, rel))
            .filter(|s| !moving.is_some_and(|from| folded_under(self.fs, from, s)))
            .collect();
        match spellings.as_slice() {
            [] => Ok(None),
            [only] => Ok(Some((*only).clone())),
            _ => Err(WatchError::AmbiguousSpelling(rel.to_path_buf())),
        }
    }

    fn under(&self, rel: &Path) -> Vec<PathBuf> {
        self.shadow
            .caseless_under(rel)
            .filter(|p| folded_under(self.fs, rel, p))
            .cloned()
            .collect()
    }

    fn inos(&self, paths: &[PathBuf]) -> Vec<u64> {
        paths
            .iter()
            .filter_map(|p| self.shadow.get(p).map(|m| m.ino))
            .collect()
    }

    fn current(&self, rel: &Path) -> Result<(PathBuf, Meta), WatchError> {
        let source = match self.fs.observe(checked(rel)?) {
            Observed::Present { exact, meta } => {
                checked(&exact)?;
                return Ok((exact, meta));
            }
            Observed::Absent => io::ErrorKind::NotFound.into(),
            Observed::Unreadable(kind) => kind.into(),
        };
        Err(WatchError::Io {
            path: rel.to_path_buf(),
            source,
        })
    }

    fn refresh_links(&mut self, inos: impl IntoIterator<Item = u64>) {
        for ino in inos {
            let links: Vec<PathBuf> = self.shadow.paths_with(ino).cloned().collect();
            for link in links {
                if let Observed::Present { exact, meta } = self.fs.observe(&link)
                    && exact == link
                {
                    self.shadow.insert(link, meta);
                }
            }
        }
    }
}

impl Watcher {
    pub fn start(root: &Path) -> Result<(Watcher, Receiver<WatchMessage>), WatchError> {
        Watcher::launch(root, Shadow::new(), false)
    }

    pub fn resume(
        root: &Path,
        shadow: Shadow,
    ) -> Result<(Watcher, Receiver<WatchMessage>), WatchError> {
        Watcher::launch(root, shadow, true)
    }

    fn launch(
        root: &Path,
        mut shadow: Shadow,
        report_events: bool,
    ) -> Result<(Watcher, Receiver<WatchMessage>), WatchError> {
        let view = DiskView::new(root)?;
        let (raw_tx, raw_rx) = mpsc::channel::<Raw>();
        let (out_tx, out_rx) = mpsc::channel::<WatchMessage>();
        let notify_err = |source| WatchError::Notify {
            path: view.root().to_path_buf(),
            source,
        };
        let handler_root = view.root().to_path_buf();
        let handler_tx = raw_tx.clone();
        let mut notify = FsEventWatcher::new(
            move |event| {
                for raw in classify(&handler_root, event) {
                    if handler_tx.send(raw).is_err() {
                        return;
                    }
                }
            },
            Config::default(),
        )
        .map_err(notify_err)?;
        notify
            .watch(view.root(), RecursiveMode::Recursive)
            .map_err(notify_err)?;

        let initial = normalise(
            &mut shadow,
            &Touched {
                rescan: [PathBuf::new()].into(),
                ..Touched::default()
            },
            &view.pass(),
        );
        let report = if report_events {
            initial
        } else {
            WatchBatch {
                unreadable: initial.unreadable,
                ..WatchBatch::default()
            }
        };
        if !report.is_empty() {
            out_tx
                .send(WatchMessage::Batch(report))
                .map_err(|_| WatchError::Disconnected)?;
        }
        let shared = Arc::new(Shared {
            view,
            shadow: Mutex::new(shadow),
        });
        let worker_shared = Arc::clone(&shared);
        let worker = thread::Builder::new()
            .name("strata-watcher".into())
            .spawn(move || work(&worker_shared, &raw_rx, &out_tx))
            .map_err(|source| WatchError::Io {
                path: shared.view.root().to_path_buf(),
                source,
            })?;
        Ok((
            Watcher {
                shared,
                stop: raw_tx,
                notify: Some(notify),
                worker: Some(worker),
            },
            out_rx,
        ))
    }

    pub fn root(&self) -> &Path {
        self.shared.view.root()
    }

    pub fn relative(&self, absolute: &Path) -> Option<PathBuf> {
        self.shared.view.relative(absolute)
    }

    pub fn has_volfs(&self) -> bool {
        self.shared.view.has_volfs()
    }

    pub fn own_writes(&self) -> Result<OwnWrites<'_>, WatchError> {
        let shadow = self
            .shared
            .shadow
            .lock()
            .map_err(|_| WatchError::Poisoned)?;
        Ok(OwnWrites {
            shadow,
            view: &self.shared.view,
        })
    }

    pub fn shadow_snapshot(&self) -> Result<Shadow, WatchError> {
        Ok(self
            .shared
            .shadow
            .lock()
            .map_err(|_| WatchError::Poisoned)?
            .clone())
    }
}

impl Drop for Watcher {
    fn drop(&mut self) {
        drop(self.notify.take());
        let _worker_gone = self.stop.send(Raw::Stop);
        if let Some(worker) = self.worker.take() {
            let _joined = worker.join();
        }
    }
}

#[derive(Default)]
struct Pending {
    touched: Touched,
    root_lost: bool,
    stop: bool,
}

impl Pending {
    fn absorb(&mut self, raw: Raw) {
        match raw {
            Raw::Touched(path) => {
                self.touched.paths.insert(path);
            }
            Raw::Rescan(path) => {
                self.touched.rescan.insert(path);
            }
            Raw::RootChanged => self.root_lost = true,
            Raw::Stop => self.stop = true,
        }
    }

    fn carry(&mut self, carried: Touched) {
        self.touched.paths.extend(carried.paths);
        self.touched.rescan.extend(carried.rescan);
    }
}

fn collect(raw_rx: &Receiver<Raw>) -> Option<Pending> {
    let first = raw_rx.recv().ok()?;
    let mut pending = Pending::default();
    pending.absorb(first);
    let deadline = Instant::now() + MAX_WAIT;
    while !pending.stop && !pending.root_lost {
        let left = deadline.saturating_duration_since(Instant::now());
        if left.is_zero() {
            break;
        }
        match raw_rx.recv_timeout(QUIET.min(left)) {
            Ok(raw) => pending.absorb(raw),
            Err(RecvTimeoutError::Timeout) => break,
            Err(RecvTimeoutError::Disconnected) => pending.stop = true,
        }
    }
    Some(pending)
}

pub fn normalise_under_root<V: Volume>(
    shadow: &mut Shadow,
    touched: &Touched,
    fs: &Spelled<'_, V>,
) -> Result<WatchBatch, Fail> {
    fs.list_root()?;
    Ok(normalise(shadow, touched, fs))
}

fn work(shared: &Shared, raw_rx: &Receiver<Raw>, out_tx: &Sender<WatchMessage>) {
    let mut carried = Touched::default();
    while let Some(mut pending) = collect(raw_rx) {
        if pending.stop {
            return;
        }
        if pending.root_lost {
            let _receiver_gone = out_tx.send(WatchMessage::RootLost);
            return;
        }
        pending.carry(std::mem::take(&mut carried));
        let settled = match shared.shadow.lock() {
            Ok(mut shadow) => {
                normalise_under_root(&mut shadow, &pending.touched, &shared.view.pass())
            }
            Err(_) => {
                let _receiver_gone = out_tx.send(WatchMessage::Stopped(WatchError::Poisoned));
                return;
            }
        };
        let batch = match settled {
            Ok(batch) => batch,
            Err(Fail::Absent) => {
                let _receiver_gone = out_tx.send(WatchMessage::RootLost);
                return;
            }
            Err(Fail::Unreadable(kind)) => {
                carried = pending.touched;
                WatchBatch {
                    unreadable: vec![(PathBuf::new(), kind)],
                    ..WatchBatch::default()
                }
            }
        };
        if !batch.is_empty() && out_tx.send(WatchMessage::Batch(batch)).is_err() {
            return;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn queued(raws: Vec<Raw>) -> (Sender<Raw>, Receiver<Raw>) {
        let (tx, rx) = mpsc::channel();
        for raw in raws {
            tx.send(raw).expect("the receiver is alive");
        }
        (tx, rx)
    }

    #[test]
    fn queued_touches_are_collected_into_one_batch() {
        let (_tx, rx) = queued(vec![
            Raw::Touched(PathBuf::from("a.md")),
            Raw::Rescan(PathBuf::from("d")),
            Raw::Touched(PathBuf::from("b.md")),
        ]);
        let pending = collect(&rx).expect("a raw event is queued");
        assert_eq!(
            pending.touched.paths,
            [PathBuf::from("a.md"), PathBuf::from("b.md")].into()
        );
        assert_eq!(pending.touched.rescan, [PathBuf::from("d")].into());
        assert!(!pending.root_lost && !pending.stop);
    }

    #[test]
    fn carried_touches_and_rescans_join_the_next_batch() {
        let (_tx, rx) = queued(vec![
            Raw::Touched(PathBuf::from("a.md")),
            Raw::Rescan(PathBuf::from("d")),
        ]);
        let mut pending = collect(&rx).expect("a raw event is queued");
        pending.carry(Touched {
            paths: [PathBuf::from("a.md"), PathBuf::from("b.md")].into(),
            rescan: [PathBuf::new()].into(),
        });
        assert_eq!(
            pending.touched,
            Touched {
                paths: [PathBuf::from("a.md"), PathBuf::from("b.md")].into(),
                rescan: [PathBuf::new(), PathBuf::from("d")].into(),
            }
        );
    }

    #[test]
    fn root_changed_ends_collection_at_once() {
        let (_tx, rx) = queued(vec![
            Raw::Touched(PathBuf::from("a.md")),
            Raw::RootChanged,
            Raw::Touched(PathBuf::from("b.md")),
        ]);
        let pending = collect(&rx).expect("a raw event is queued");
        assert!(pending.root_lost);
        assert_eq!(pending.touched.paths, [PathBuf::from("a.md")].into());
    }

    #[test]
    fn stop_ends_collection_at_once() {
        let (_tx, rx) = queued(vec![Raw::Stop, Raw::Touched(PathBuf::from("a.md"))]);
        let pending = collect(&rx).expect("a raw event is queued");
        assert!(pending.stop);
        assert!(pending.touched.paths.is_empty());
    }

    #[test]
    fn a_closed_channel_stops_the_worker() {
        let (tx, rx) = queued(vec![Raw::Touched(PathBuf::from("a.md"))]);
        drop(tx);
        let pending = collect(&rx).expect("a raw event is queued");
        assert!(pending.stop);
        assert!(collect(&rx).is_none());
    }

    #[test]
    fn a_steady_stream_is_cut_at_max_wait() {
        let (tx, rx) = mpsc::channel();
        let feeder = thread::spawn(move || {
            for i in 0..200 {
                if tx
                    .send(Raw::Touched(PathBuf::from(format!("{i}.md"))))
                    .is_err()
                {
                    return;
                }
                thread::sleep(QUIET / 4);
            }
        });
        let pending = collect(&rx).expect("the feeder sends");
        drop(rx);
        let _fed = feeder.join();
        assert!(pending.touched.paths.len() > 1);
        assert!(pending.touched.paths.len() < 200);
    }
}
