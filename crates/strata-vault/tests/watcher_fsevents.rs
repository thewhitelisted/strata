use std::collections::BTreeSet;
use std::fs;
use std::os::unix::fs::{MetadataExt, symlink};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::mpsc::{Receiver, RecvTimeoutError};
use std::time::{Duration, Instant};

use notify::event::{EventKind, Flag};
use strata_vault::watcher::disk::{DiskView, Volume};
use strata_vault::watcher::run::{Raw, classify};
use strata_vault::watcher::{
    Fail, FsView, Kind, Observed, Shadow, Touched, WatchError, WatchEvent, WatchMessage, Watcher,
    normalise,
};

#[path = "support/image.rs"]
mod image;

use image::Image;

const DEADLINE: Duration = Duration::from_secs(20);

fn scratch() -> tempfile::TempDir {
    let base = std::env::var_os("STRATA_TEST_TMP").map_or_else(std::env::temp_dir, PathBuf::from);
    fs::create_dir_all(&base).expect("scratch base");
    tempfile::Builder::new()
        .prefix("strata-watch-")
        .tempdir_in(base)
        .expect("temp dir")
}

fn path_of(event: &WatchEvent) -> &Path {
    match event {
        WatchEvent::Removed { was } => &was.path,
        WatchEvent::Created { now } | WatchEvent::Changed { now } => &now.path,
        WatchEvent::Renamed { to, .. } => &to.path,
    }
}

fn collect_until(
    rx: &Receiver<WatchMessage>,
    done: impl Fn(&[WatchEvent]) -> bool,
) -> Vec<WatchEvent> {
    let deadline = Instant::now() + DEADLINE;
    let mut seen = Vec::new();
    while !done(&seen) {
        let left = deadline.saturating_duration_since(Instant::now());
        match rx.recv_timeout(left) {
            Ok(WatchMessage::Batch(batch)) => {
                assert!(
                    !(batch.events.is_empty()
                        && batch.rescanned.is_empty()
                        && batch.unreadable.is_empty()),
                    "the watcher sent an empty batch after {seen:?}"
                );
                seen.extend(batch.events);
            }
            Ok(other) => panic!("unexpected message {other:?} after {seen:?}"),
            Err(RecvTimeoutError::Timeout) => panic!("deadline passed; saw {seen:?}"),
            Err(RecvTimeoutError::Disconnected) => panic!("watcher stopped; saw {seen:?}"),
        }
    }
    seen
}

fn created(rel: &str, kind: Kind) -> impl Fn(&WatchEvent) -> bool + '_ {
    move |e| matches!(e, WatchEvent::Created { now } if now.path == Path::new(rel) && now.kind == kind)
}

#[test]
fn own_atomic_save_is_silent_and_a_later_external_edit_is_changed() {
    let dir = scratch();
    fs::write(dir.path().join("a.md"), "one").expect("seed");
    let (watcher, rx) = Watcher::start(dir.path()).expect("watch");
    let root = watcher.root().to_path_buf();
    {
        let mut own = watcher.own_writes().expect("lock");
        let tmp = root.join(".a.md.strata-save");
        fs::write(&tmp, "two, saved by Strata").expect("temp write");
        fs::rename(&tmp, root.join("a.md")).expect("atomic rename");
        for outside in ["../outside.md", ".git/config", ""] {
            assert!(
                matches!(
                    own.wrote(Path::new(outside)),
                    Err(WatchError::NotInVault(_))
                ),
                "{outside:?} was accepted as an own write"
            );
        }
        own.wrote(Path::new("a.md")).expect("record own write");
    }
    assert!(
        matches!(
            rx.recv_timeout(Duration::from_secs(2)),
            Err(RecvTimeoutError::Timeout)
        ),
        "own save produced a message"
    );
    fs::write(root.join("marker.md"), "m").expect("marker");
    let seen = collect_until(&rx, |s| s.iter().any(created("marker.md", Kind::File)));
    assert!(
        seen.iter().all(|e| path_of(e) == Path::new("marker.md")),
        "own save leaked events: {seen:?}"
    );

    fs::write(root.join("a.md"), "three, edited elsewhere").expect("external edit");
    let seen = collect_until(&rx, |s| !s.is_empty());
    assert_eq!(
        seen,
        [WatchEvent::Changed {
            now: strata_vault::watcher::Item::new(Path::new("a.md"), Kind::File)
        }]
    );
}

#[test]
fn own_renames_and_removals_are_silent() {
    let dir = scratch();
    fs::create_dir(dir.path().join("d")).expect("seed dir");
    fs::write(dir.path().join("d/a.md"), "one").expect("seed a");
    fs::write(dir.path().join("b.md"), "two").expect("seed b");
    let (watcher, rx) = Watcher::start(dir.path()).expect("watch");
    let root = watcher.root().to_path_buf();
    assert!(watcher.has_volfs());
    assert_eq!(
        watcher.relative(&root.join("d/a.md")),
        Some(PathBuf::from("d/a.md"))
    );
    assert_eq!(watcher.relative(Path::new("/elsewhere/a.md")), None);
    {
        let mut own = watcher.own_writes().expect("lock");
        fs::rename(root.join("d"), root.join("e")).expect("own rename");
        own.renamed(Path::new("d"), Path::new("e"))
            .expect("record own rename");
        fs::remove_file(root.join("b.md")).expect("own remove");
        own.removed(Path::new("b.md")).expect("record own remove");
    }
    assert!(
        matches!(
            rx.recv_timeout(Duration::from_secs(2)),
            Err(RecvTimeoutError::Timeout)
        ),
        "own rename or removal produced a message"
    );
    fs::write(root.join("marker.md"), "m").expect("marker");
    let seen = collect_until(&rx, |s| s.iter().any(created("marker.md", Kind::File)));
    assert!(
        seen.iter().all(|e| path_of(e) == Path::new("marker.md")),
        "own changes leaked events: {seen:?}"
    );
    drop(watcher);
    assert!(
        matches!(
            rx.try_recv(),
            Err(std::sync::mpsc::TryRecvError::Disconnected)
        ),
        "the worker outlived the watcher"
    );
}

#[test]
fn an_unreadable_folder_at_start_is_reported() {
    use std::os::unix::fs::PermissionsExt;
    let dir = scratch();
    let locked = dir.path().join("locked");
    fs::create_dir(&locked).expect("locked dir");
    fs::write(locked.join("a.md"), "hidden").expect("seed");
    fs::set_permissions(&locked, fs::Permissions::from_mode(0o000)).expect("lock");
    let started = Watcher::start(dir.path());
    fs::set_permissions(&locked, fs::Permissions::from_mode(0o755)).expect("unlock");
    let (_watcher, rx) = started.expect("watch");
    match rx.recv_timeout(DEADLINE) {
        Ok(WatchMessage::Batch(batch)) => {
            assert!(batch.events.is_empty(), "{batch:?}");
            assert!(
                batch
                    .unreadable
                    .iter()
                    .any(|(p, _)| p == Path::new("locked")),
                "{batch:?}"
            );
        }
        other => panic!("expected the unreadable report, got {other:?}"),
    }
}

#[test]
fn broken_and_circular_symlinks_are_reported_as_symlinks() {
    let dir = scratch();
    let (watcher, rx) = Watcher::start(dir.path()).expect("watch");
    let root = watcher.root().to_path_buf();
    symlink("missing.md", root.join("broken.md")).expect("broken link");
    symlink("loop2", root.join("loop1")).expect("loop1");
    symlink("loop1", root.join("loop2")).expect("loop2");
    let seen = collect_until(&rx, |s| {
        ["broken.md", "loop1", "loop2"]
            .iter()
            .all(|n| s.iter().any(created(n, Kind::Symlink)))
    });
    assert_eq!(seen.len(), 3, "{seen:?}");
}

#[test]
fn a_markdown_file_that_becomes_a_symlink_is_one_change_carrying_the_new_kind() {
    let dir = scratch();
    fs::write(dir.path().join("a.md"), "text").expect("seed");
    fs::write(dir.path().join("b.md"), "other").expect("seed");
    let (watcher, rx) = Watcher::start(dir.path()).expect("watch");
    let root = watcher.root().to_path_buf();
    fs::remove_file(root.join("a.md")).expect("remove");
    symlink("b.md", root.join("a.md")).expect("link");
    let seen = collect_until(&rx, |s| {
        s.iter()
            .any(|e| matches!(e, WatchEvent::Changed { now } if now.kind == Kind::Symlink))
    });
    assert_eq!(
        seen,
        [WatchEvent::Changed {
            now: strata_vault::watcher::Item::new(Path::new("a.md"), Kind::Symlink)
        }]
    );
}

fn wait_for_root_lost(rx: &Receiver<WatchMessage>) {
    let deadline = Instant::now() + DEADLINE;
    loop {
        let left = deadline.saturating_duration_since(Instant::now());
        match rx.recv_timeout(left) {
            Ok(WatchMessage::RootLost) => return,
            Ok(WatchMessage::Batch(_)) => {}
            Ok(other) => panic!("unexpected {other:?}"),
            Err(e) => panic!("no RootLost before the deadline: {e:?}"),
        }
    }
}

fn render(event: &WatchEvent) -> String {
    match event {
        WatchEvent::Removed { was } => format!("removed {}", was.path.display()),
        WatchEvent::Created { now } => format!("created {}", now.path.display()),
        WatchEvent::Changed { now } => format!("changed {}", now.path.display()),
        WatchEvent::Renamed { from, to, .. } => {
            format!("renamed {} -> {}", from.path.display(), to.path.display())
        }
    }
}

#[test]
fn root_lost_is_final_and_the_watcher_drops_cleanly() {
    let dir = scratch();
    let vault = dir.path().join("vault");
    fs::create_dir(&vault).expect("vault");
    let (watcher, rx) = Watcher::start(&vault).expect("watch");
    let moved = dir.path().join("moved");
    fs::rename(&vault, &moved).expect("rename root");
    wait_for_root_lost(&rx);
    fs::write(moved.join("late.md"), "after the root moved").expect("late write");
    assert!(
        matches!(
            rx.recv_timeout(Duration::from_secs(2)),
            Err(RecvTimeoutError::Disconnected)
        ),
        "the watcher spoke after RootLost"
    );
    let (done_tx, done_rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        drop(watcher);
        let _main_gone = done_tx.send(());
    });
    done_rx
        .recv_timeout(DEADLINE)
        .expect("dropping the watcher after RootLost returns");
}

#[test]
fn resuming_on_the_moved_root_with_the_old_shadow_reports_edits_made_while_blind() {
    let dir = scratch();
    let vault = dir.path().join("vault");
    fs::create_dir_all(vault.join("sub")).expect("vault");
    fs::write(vault.join("a.md"), "one").expect("seed a");
    fs::write(vault.join("b.md"), "two").expect("seed b");
    fs::write(vault.join("sub/c.md"), "three").expect("seed c");
    let (watcher, rx) = Watcher::start(&vault).expect("watch");
    let moved = dir.path().join("moved");
    fs::rename(&vault, &moved).expect("rename root");
    wait_for_root_lost(&rx);
    let shadow = watcher.shadow_snapshot().expect("shadow");
    drop(watcher);

    fs::write(moved.join("a.md"), "one, edited while blind").expect("edit a");
    fs::remove_file(moved.join("b.md")).expect("remove b");
    fs::write(moved.join("sub/d.md"), "new").expect("create d");
    fs::rename(moved.join("sub/c.md"), moved.join("sub/e.md")).expect("rename c");

    let (resumed, rx) = Watcher::resume(&moved, shadow).expect("resume");
    let first = match rx.recv_timeout(DEADLINE) {
        Ok(WatchMessage::Batch(batch)) => batch,
        other => panic!("expected the reconcile batch, got {other:?}"),
    };
    assert_eq!(first.rescanned, [PathBuf::new()]);
    let mut seen: Vec<String> = first.events.iter().map(render).collect();
    seen.sort();
    assert_eq!(
        seen,
        [
            "changed a.md",
            "created sub/d.md",
            "removed b.md",
            "renamed sub/c.md -> sub/e.md",
        ]
    );

    fs::write(resumed.root().join("a.md"), "edited live").expect("live edit");
    let live = collect_until(&rx, |s| !s.is_empty());
    assert_eq!(
        live.iter().map(render).collect::<Vec<_>>(),
        ["changed a.md"]
    );
}

#[test]
fn notify_rescan_and_root_changed_events_are_classified() {
    let root = Path::new("/v");
    let inside = notify::Event::new(EventKind::Other)
        .set_flag(Flag::Rescan)
        .add_path(PathBuf::from("/v/d"));
    assert_eq!(
        classify(root, Ok(inside)),
        [Raw::Rescan(PathBuf::from("d"))]
    );
    let ancestor = notify::Event::new(EventKind::Other)
        .set_flag(Flag::Rescan)
        .set_info("rescan: kernel dropped")
        .add_path(PathBuf::from("/"));
    assert_eq!(classify(root, Ok(ancestor)), [Raw::Rescan(PathBuf::new())]);
    let bare = notify::Event::new(EventKind::Other).set_flag(Flag::Rescan);
    assert_eq!(classify(root, Ok(bare)), [Raw::Rescan(PathBuf::new())]);
    let lost = notify::Event::new(EventKind::Any).set_info("root changed");
    assert_eq!(classify(root, Ok(lost)), [Raw::RootChanged]);
    let failed = Err(notify::Error::generic("stream failed"));
    assert_eq!(classify(root, failed), [Raw::Rescan(PathBuf::new())]);
    let plain = notify::Event::new(EventKind::Any)
        .add_path(PathBuf::from("/v"))
        .add_path(PathBuf::from("/v/a.md"))
        .add_path(PathBuf::from("/elsewhere/b.md"));
    assert_eq!(
        classify(root, Ok(plain)),
        [Raw::Touched(PathBuf::from("a.md"))]
    );
}

fn assert_only_marker_follows(rx: &Receiver<WatchMessage>, root: &Path, what: &str) {
    assert!(
        matches!(
            rx.recv_timeout(Duration::from_secs(2)),
            Err(RecvTimeoutError::Timeout)
        ),
        "{what} produced a message"
    );
    let marker = format!("marker-{}.md", what.replace(' ', "-"));
    fs::write(root.join(&marker), "m").expect("marker");
    let seen = collect_until(rx, |s| s.iter().any(created(&marker, Kind::File)));
    assert!(
        seen.iter().all(|e| path_of(e) == Path::new(&marker)),
        "{what} leaked events: {seen:?}"
    );
}

#[test]
fn own_file_rename_is_silent_although_the_rename_bumps_ctime() {
    let dir = scratch();
    fs::write(dir.path().join("a.md"), "one").expect("seed");
    let (watcher, rx) = Watcher::start(dir.path()).expect("watch");
    let root = watcher.root().to_path_buf();
    let before = fs::symlink_metadata(root.join("a.md")).expect("lstat");
    {
        let mut own = watcher.own_writes().expect("lock");
        fs::rename(root.join("a.md"), root.join("b.md")).expect("own rename");
        own.renamed(Path::new("a.md"), Path::new("b.md"))
            .expect("record own rename");
    }
    let after = fs::symlink_metadata(root.join("b.md")).expect("lstat");
    assert_ne!(
        (before.ctime(), before.ctime_nsec()),
        (after.ctime(), after.ctime_nsec()),
        "APFS no longer bumps ctime on rename; this test no longer covers the stale-metadata case"
    );
    assert_only_marker_follows(&rx, &root, "own file rename");
    let shadow = watcher.shadow_snapshot().expect("shadow");
    assert_eq!(
        shadow.get(Path::new("b.md")).map(|m| m.ctime_ns),
        Some(i128::from(after.ctime()) * 1_000_000_000 + i128::from(after.ctime_nsec()))
    );
    assert!(shadow.get(Path::new("a.md")).is_none());
}

#[test]
fn own_writes_to_a_hard_linked_file_are_silent_on_every_link() {
    let dir = scratch();
    fs::create_dir(dir.path().join("d")).expect("seed dir");
    fs::write(dir.path().join("a.md"), "one").expect("seed");
    fs::hard_link(dir.path().join("a.md"), dir.path().join("d/b.md")).expect("link");
    fs::hard_link(dir.path().join("a.md"), dir.path().join("c.md")).expect("link");
    let (watcher, rx) = Watcher::start(dir.path()).expect("watch");
    let root = watcher.root().to_path_buf();
    {
        let mut own = watcher.own_writes().expect("lock");
        fs::write(root.join("a.md"), "two, in place").expect("in-place write");
        own.wrote(Path::new("a.md")).expect("record in-place write");
    }
    assert_only_marker_follows(&rx, &root, "own in-place write to a hard link");
    {
        let mut own = watcher.own_writes().expect("lock");
        let tmp = root.join(".a.md.strata-save");
        fs::write(&tmp, "three, saved atomically").expect("temp write");
        fs::rename(&tmp, root.join("a.md")).expect("atomic rename");
        own.wrote(Path::new("a.md")).expect("record atomic save");
    }
    assert_only_marker_follows(&rx, &root, "own atomic save over a hard link");
    {
        let mut own = watcher.own_writes().expect("lock");
        fs::remove_file(root.join("c.md")).expect("own remove of one link");
        own.removed(Path::new("c.md")).expect("record own removal");
    }
    assert_only_marker_follows(&rx, &root, "own removal of one hard link");
    fs::write(root.join("d/b.md"), "four, edited elsewhere").expect("external edit");
    let seen = collect_until(&rx, |s| !s.is_empty());
    assert_eq!(
        seen.iter().map(render).collect::<Vec<_>>(),
        ["changed d/b.md"]
    );
}

fn assert_shadow_is_current(watcher: &Watcher, what: &str) {
    let nanos = |s: i64, ns: i64| i128::from(s) * 1_000_000_000 + i128::from(ns);
    for (path, meta) in watcher.shadow_snapshot().expect("shadow").iter() {
        let disk = fs::symlink_metadata(watcher.root().join(path)).expect("lstat");
        assert_eq!(
            (meta.ino, meta.size, meta.mtime_ns, meta.ctime_ns),
            (
                disk.ino(),
                disk.size(),
                nanos(disk.mtime(), disk.mtime_nsec()),
                nanos(disk.ctime(), disk.ctime_nsec())
            ),
            "after {what}, the shadow entry for {} is stale",
            path.display()
        );
    }
}

#[test]
fn own_rename_over_a_link_and_own_removal_of_a_link_refresh_the_other_links() {
    let dir = scratch();
    fs::write(dir.path().join("a.md"), "one").expect("seed");
    fs::hard_link(dir.path().join("a.md"), dir.path().join("b.md")).expect("link");
    fs::hard_link(dir.path().join("a.md"), dir.path().join("c.md")).expect("link");
    fs::write(dir.path().join("x.md"), "other").expect("seed");
    let (watcher, rx) = Watcher::start(dir.path()).expect("watch");
    let root = watcher.root().to_path_buf();
    {
        let mut own = watcher.own_writes().expect("lock");
        fs::rename(root.join("x.md"), root.join("b.md")).expect("own rename over a link");
        own.renamed(Path::new("x.md"), Path::new("b.md"))
            .expect("record own rename");
    }
    assert_shadow_is_current(&watcher, "an own rename over a hard link");
    assert_only_marker_follows(&rx, &root, "own rename over a hard link");
    {
        let mut own = watcher.own_writes().expect("lock");
        fs::remove_file(root.join("c.md")).expect("own remove of one link");
        own.removed(Path::new("c.md")).expect("record own removal");
    }
    assert_shadow_is_current(&watcher, "an own removal of a hard link");
    assert_only_marker_follows(&rx, &root, "own removal of a hard link");
}

#[test]
fn own_rename_onto_another_spelling_of_a_note_on_apfs_is_silent() {
    let dir = scratch();
    fs::write(dir.path().join("x.md"), "x").expect("note");
    fs::write(dir.path().join(".H.md"), "h").expect("occupant");
    fs::create_dir(dir.path().join("d")).expect("folder");
    fs::write(dir.path().join("d/a.md"), "a").expect("nested note");
    let (watcher, rx) = Watcher::start(dir.path()).expect("watch");
    let root = watcher.root().to_path_buf();
    {
        let mut own = watcher.own_writes().expect("lock");
        fs::rename(root.join("x.md"), root.join(".h.md")).expect("own rename over .H.md");
        assert_eq!(listing(&root), [".H.md".to_owned(), "d".to_owned()].into());
        own.renamed(Path::new("x.md"), Path::new(".h.md"))
            .expect("record own rename");
        fs::write(root.join("d/a.md"), "a, saved by Strata").expect("own write");
        own.wrote(Path::new("D/A.md")).expect("record own write");
    }
    assert_eq!(shadow_paths(&watcher), [".H.md", "d", "d/a.md"]);
    assert_shadow_is_current(&watcher, "an own rename onto another spelling");
    assert_only_marker_follows(&rx, &root, "own rename onto another spelling");
}

#[test]
fn own_writes_must_name_an_existing_vault_path() {
    let dir = scratch();
    fs::write(dir.path().join("a.md"), "one").expect("seed");
    let (watcher, _rx) = Watcher::start(dir.path()).expect("watch");
    let mut own = watcher.own_writes().expect("lock");
    assert!(matches!(
        own.wrote(Path::new("missing.md")),
        Err(WatchError::Io { .. })
    ));
    assert!(matches!(
        own.renamed(Path::new("a.md"), Path::new("missing.md")),
        Err(WatchError::Io { .. })
    ));
    own.wrote(Path::new("A.md"))
        .expect("another spelling of a.md is recorded as a.md");
    own.renamed(Path::new("a.md"), Path::new("A.md"))
        .expect("a rename onto another spelling of itself is recorded as a.md");
    for outside in ["../outside.md", ".git/config", ""] {
        assert!(matches!(
            own.renamed(Path::new("a.md"), Path::new(outside)),
            Err(WatchError::NotInVault(_))
        ));
        assert!(matches!(
            own.removed(Path::new(outside)),
            Err(WatchError::NotInVault(_))
        ));
    }
    drop(own);
    assert_eq!(shadow_paths(&watcher), ["a.md"]);
}

fn shadow_paths(watcher: &Watcher) -> Vec<String> {
    watcher
        .shadow_snapshot()
        .expect("shadow")
        .iter()
        .map(|(p, _)| p.display().to_string())
        .collect()
}

fn respell_folder_on_apfs(old: &str, new: &str) {
    let dir = scratch();
    fs::create_dir(dir.path().join(old)).expect("seed dir");
    fs::write(dir.path().join(old).join("x.md"), "x").expect("seed file");
    let (watcher, rx) = Watcher::start(dir.path()).expect("watch");
    let root = watcher.root().to_path_buf();
    fs::rename(root.join(old), root.join(new)).expect("respell");
    let names: Vec<String> = fs::read_dir(&root)
        .expect("list")
        .map(|e| e.expect("entry").file_name().to_string_lossy().into_owned())
        .collect();
    assert_eq!(names, [new], "the volume did not store the new spelling");
    let inner = format!("{new}/x.md");
    let seen = collect_until(&rx, |s| {
        s.iter()
            .any(|e| matches!(e, WatchEvent::Renamed { to, .. } if to.path == Path::new(&inner)))
    });
    let mut seen: Vec<String> = seen.iter().map(render).collect();
    seen.sort();
    assert_eq!(
        seen,
        [
            format!("renamed {old} -> {new}"),
            format!("renamed {old}/x.md -> {new}/x.md"),
        ]
    );
    assert_eq!(shadow_paths(&watcher), [new.to_owned(), inner.clone()]);

    let view = DiskView::new(&root).expect("view");
    let mut shadow = watcher.shadow_snapshot().expect("shadow");
    let rescan = Touched {
        paths: BTreeSet::new(),
        rescan: [PathBuf::new()].into(),
    };
    assert_eq!(normalise(&mut shadow, &rescan, &view.pass()).events, []);
    assert_eq!(
        view.pass().observe(&Path::new(old).join("x.md")),
        Observed::Present {
            exact: PathBuf::from(&inner),
            meta: *shadow.get(Path::new(&inner)).expect("inner entry")
        }
    );
}

#[test]
fn case_only_folder_rename_on_apfs_renames_every_entry() {
    respell_folder_on_apfs("D", "d");
}

#[test]
fn nfc_to_nfd_folder_rename_on_apfs_renames_every_entry() {
    respell_folder_on_apfs("Caf\u{e9}", "Cafe\u{301}");
}

#[test]
fn case_only_folder_rename_seen_only_under_the_old_spelling_is_a_rename() {
    let dir = scratch();
    fs::create_dir(dir.path().join("D")).expect("seed dir");
    fs::write(dir.path().join("D/x.md"), "x").expect("seed file");
    let view = DiskView::new(dir.path()).expect("view");
    let mut shadow = Shadow::new();
    let rescan = Touched {
        paths: BTreeSet::new(),
        rescan: [PathBuf::new()].into(),
    };
    normalise(&mut shadow, &rescan, &view.pass());
    fs::rename(view.root().join("D"), view.root().join("d")).expect("respell");
    let only_old = Touched {
        paths: [PathBuf::from("D")].into(),
        rescan: BTreeSet::new(),
    };
    let mut seen: Vec<String> = normalise(&mut shadow, &only_old, &view.pass())
        .events
        .iter()
        .map(render)
        .collect();
    seen.sort();
    assert_eq!(seen, ["renamed D -> d", "renamed D/x.md -> d/x.md"]);
    assert_eq!(
        shadow
            .iter()
            .map(|(p, _)| p.display().to_string())
            .collect::<Vec<_>>(),
        ["d", "d/x.md"]
    );
    assert_eq!(view.pass().list(Path::new("D")), Err(Fail::Absent));
}

#[test]
fn a_file_without_read_permission_is_present_however_it_is_reached() {
    use std::os::unix::fs::PermissionsExt;
    let dir = scratch();
    let (watcher, rx) = Watcher::start(dir.path()).expect("watch");
    let root = watcher.root().to_path_buf();
    fs::create_dir(root.join("d")).expect("dir");
    fs::write(root.join("d/sealed.md"), "secret").expect("file");
    fs::set_permissions(root.join("d/sealed.md"), fs::Permissions::from_mode(0o000))
        .expect("chmod 000");
    let seen = collect_until(&rx, |s| s.iter().any(created("d/sealed.md", Kind::File)));
    let view = DiskView::new(&root).expect("view");
    let observed = view.pass().observe(Path::new("d/sealed.md"));
    let listed = view.pass().list(Path::new("d")).expect("list");
    let rescan = normalise(
        &mut Shadow::new(),
        &Touched {
            paths: [PathBuf::from("d/sealed.md")].into(),
            rescan: BTreeSet::new(),
        },
        &view.pass(),
    );
    fs::set_permissions(root.join("d/sealed.md"), fs::Permissions::from_mode(0o644))
        .expect("restore");
    assert!(
        seen.iter()
            .all(|e| !matches!(e, WatchEvent::Removed { .. })),
        "{seen:?}"
    );
    let meta = match observed {
        Observed::Present { exact, meta } => {
            assert_eq!(exact, Path::new("d/sealed.md"));
            meta
        }
        other => panic!("a mode 000 file observed as {other:?}"),
    };
    assert_eq!(listed, [(PathBuf::from("d/sealed.md"), meta)]);
    assert_eq!(
        rescan.events.iter().map(render).collect::<Vec<_>>(),
        ["created d", "created d/sealed.md"]
    );
    assert!(rescan.unreadable.is_empty(), "{rescan:?}");
}

#[test]
fn on_exfat_there_is_no_volfs_and_a_split_rename_is_removed_then_created() {
    let base = scratch();
    let image = Image::attach(base.path(), "ExFAT", "mnt");
    fs::write(image.mount.join("a.md"), "one").expect("seed");
    let (watcher, _rx) = Watcher::start(&image.mount).expect("watch exFAT");
    assert!(!watcher.has_volfs());
    let view = DiskView::new(&image.mount).expect("view");
    assert!(!view.has_volfs());
    let mut shadow = Shadow::new();
    let rescan = Touched {
        paths: BTreeSet::new(),
        rescan: [PathBuf::new()].into(),
    };
    normalise(&mut shadow, &rescan, &view.pass());
    let ino = shadow.get(Path::new("a.md")).expect("seeded").ino;
    assert_eq!(view.pass().locate(ino), None);
    fs::rename(view.root().join("a.md"), view.root().join("b.md")).expect("rename");
    let only = |p: &str| Touched {
        paths: [PathBuf::from(p)].into(),
        rescan: BTreeSet::new(),
    };
    assert_eq!(
        normalise(&mut shadow, &only("a.md"), &view.pass())
            .events
            .iter()
            .map(render)
            .collect::<Vec<_>>(),
        ["removed a.md"]
    );
    assert_eq!(
        normalise(&mut shadow, &only("b.md"), &view.pass())
            .events
            .iter()
            .map(render)
            .collect::<Vec<_>>(),
        ["created b.md"]
    );
    drop(watcher);
}

fn vault_beside_an_outside_folder() -> (tempfile::TempDir, DiskView) {
    let dir = scratch();
    fs::create_dir(dir.path().join("vault")).expect("vault");
    fs::create_dir(dir.path().join("outside")).expect("outside");
    fs::write(dir.path().join("outside/y.md"), "y").expect("outside file");
    let view = DiskView::new(&dir.path().join("vault")).expect("view");
    let root = view.root();
    fs::create_dir(root.join("d")).expect("dir");
    fs::write(root.join("d/x.md"), "x").expect("file");
    symlink("d/x.md", root.join("link")).expect("file symlink");
    symlink("d", root.join("into")).expect("folder symlink");
    symlink("../outside", root.join("out")).expect("outside symlink");
    (dir, view)
}

fn ino(path: &Path) -> u64 {
    fs::symlink_metadata(path).expect("lstat").ino()
}

#[test]
fn the_host_resolves_no_path_through_a_symlink() {
    let (_dir, view) = vault_beside_an_outside_folder();
    let host = view.host();
    assert_eq!(host.names(Path::new("d")), Ok(vec!["x.md".into()]));
    assert_eq!(host.names(Path::new("into")), Err(Fail::Absent));
    assert_eq!(view.pass().list(Path::new("into")), Err(Fail::Absent));
    assert_eq!(host.names(Path::new("out")), Err(Fail::Absent));
    assert_eq!(host.lstat(Path::new("into/x.md")), Err(Fail::Absent));
    assert_eq!(
        host.lstat(Path::new("link")).map(|m| m.kind),
        Ok(Kind::Symlink)
    );
    assert_eq!(view.pass().list(Path::new("out")), Err(Fail::Absent));
    assert_eq!(
        view.pass().observe(Path::new("into/x.md")),
        Observed::Absent
    );
    assert_eq!(view.pass().observe(Path::new("out/y.md")), Observed::Absent);
    assert!(view.has_volfs());
    let link = ino(&view.root().join("link"));
    assert_eq!(host.by_ino(link), Some("link".into()));
    assert_eq!(view.pass().locate(link), Some("link".into()));
    let file = ino(&view.root().join("d/x.md"));
    assert_eq!(view.pass().locate(file), Some("d/x.md".into()));
}

#[test]
fn opening_a_fifo_by_path_or_by_inode_does_not_block() {
    let dir = scratch();
    let view = DiskView::new(dir.path()).expect("view");
    let status = Command::new("mkfifo")
        .arg(view.root().join("pipe"))
        .status()
        .expect("mkfifo runs");
    assert!(status.success());
    let pipe = ino(&view.root().join("pipe"));
    let (tx, rx) = std::sync::mpsc::channel();
    let probe = view.clone();
    std::thread::spawn(move || {
        let found = (
            probe.host().names(Path::new("")),
            probe.host().by_ino(pipe),
            probe.pass().observe(Path::new("pipe")),
        );
        let _receiver_gone = tx.send(found);
    });
    assert_eq!(
        rx.recv_timeout(Duration::from_secs(5))
            .expect("the probe returned"),
        (
            Ok(vec!["pipe".into()]),
            Some("pipe".into()),
            Observed::Absent
        )
    );
}

#[test]
fn a_file_is_not_a_vault_root() {
    let dir = scratch();
    let file = dir.path().join("a.md");
    fs::write(&file, "a").expect("file");
    assert!(matches!(DiskView::new(&file), Err(WatchError::NotAFolder(p)) if p == file));
    assert!(matches!(Watcher::start(&file), Err(WatchError::NotAFolder(p)) if p == file));
}

#[test]
fn a_rename_seen_only_at_its_source_on_apfs_is_paired_through_volfs() {
    let dir = scratch();
    let view = DiskView::new(dir.path()).expect("view");
    fs::write(view.root().join("x.md"), "x").expect("file");
    symlink("x.md", view.root().join("s")).expect("symlink");
    let mut shadow = Shadow::new();
    let rescan = Touched {
        paths: BTreeSet::new(),
        rescan: [PathBuf::new()].into(),
    };
    normalise(&mut shadow, &rescan, &view.pass());
    fs::rename(view.root().join("x.md"), view.root().join("y.md")).expect("rename file");
    fs::rename(view.root().join("s"), view.root().join("t")).expect("rename symlink");
    let sources = Touched {
        paths: [PathBuf::from("x.md"), PathBuf::from("s")].into(),
        rescan: BTreeSet::new(),
    };
    let mut seen: Vec<String> = normalise(&mut shadow, &sources, &view.pass())
        .events
        .iter()
        .map(render)
        .collect();
    seen.sort();
    assert_eq!(seen, ["renamed s -> t", "renamed x.md -> y.md"]);
}

fn split_folder_rename_on_apfs(
    notes: bool,
    occupied: bool,
) -> (Vec<String>, Vec<String>, Vec<String>) {
    let dir = scratch();
    let view = DiskView::new(dir.path()).expect("view");
    let root = view.root().to_path_buf();
    fs::create_dir_all(root.join("d/sub/deep")).expect("folders");
    fs::create_dir(root.join("d/empty")).expect("empty folder");
    if notes {
        fs::write(root.join("d/a.md"), "a").expect("note");
        fs::write(root.join("d/sub/b.md"), "b").expect("note");
        fs::write(root.join("d/sub/deep/c.md"), "c").expect("note");
    }
    symlink("a.md", root.join("d/link")).expect("symlink");
    if occupied {
        fs::create_dir(root.join("e")).expect("empty target");
    }
    let mut shadow = Shadow::new();
    let rescan = Touched {
        paths: BTreeSet::new(),
        rescan: [PathBuf::new()].into(),
    };
    normalise(&mut shadow, &rescan, &view.pass());
    fs::rename(root.join("d"), root.join("e")).expect("rename folder");
    let mut batches = Vec::new();
    for touched in ["e", "d"] {
        let batch = Touched {
            paths: [PathBuf::from(touched)].into(),
            rescan: BTreeSet::new(),
        };
        let mut seen: Vec<String> = normalise(&mut shadow, &batch, &view.pass())
            .events
            .iter()
            .map(render)
            .collect();
        seen.sort();
        batches.push(seen);
    }
    let mut paths: Vec<String> = shadow
        .iter()
        .map(|(p, _)| p.display().to_string())
        .collect();
    paths.sort();
    let second = batches.pop().expect("second batch");
    let first = batches.pop().expect("first batch");
    (first, second, paths)
}

const MOVED_TREE: [&str; 8] = [
    "e",
    "e/a.md",
    "e/empty",
    "e/link",
    "e/sub",
    "e/sub/b.md",
    "e/sub/deep",
    "e/sub/deep/c.md",
];

#[test]
fn a_folder_rename_seen_destination_first_on_apfs_renames_every_nested_note() {
    let (first, second, paths) = split_folder_rename_on_apfs(true, false);
    assert_eq!(
        first,
        [
            "renamed d -> e",
            "renamed d/a.md -> e/a.md",
            "renamed d/empty -> e/empty",
            "renamed d/link -> e/link",
            "renamed d/sub -> e/sub",
            "renamed d/sub/b.md -> e/sub/b.md",
            "renamed d/sub/deep -> e/sub/deep",
            "renamed d/sub/deep/c.md -> e/sub/deep/c.md",
        ]
    );
    assert!(second.is_empty(), "the source batch reported {second:?}");
    assert_eq!(paths, MOVED_TREE);
}

#[test]
fn a_folder_renamed_over_an_empty_folder_seen_destination_first_on_apfs_renames_every_nested_note()
{
    let (first, second, paths) = split_folder_rename_on_apfs(true, true);
    assert_eq!(
        first,
        [
            "changed e",
            "removed d",
            "renamed d/a.md -> e/a.md",
            "renamed d/empty -> e/empty",
            "renamed d/link -> e/link",
            "renamed d/sub -> e/sub",
            "renamed d/sub/b.md -> e/sub/b.md",
            "renamed d/sub/deep -> e/sub/deep",
            "renamed d/sub/deep/c.md -> e/sub/deep/c.md",
        ]
    );
    assert!(second.is_empty(), "the source batch reported {second:?}");
    assert_eq!(paths, MOVED_TREE);
}

#[test]
fn a_folder_holding_no_notes_renamed_and_seen_destination_first_on_apfs_is_a_rename() {
    let (first, second, paths) = split_folder_rename_on_apfs(false, false);
    assert_eq!(
        first,
        [
            "renamed d -> e",
            "renamed d/empty -> e/empty",
            "renamed d/link -> e/link",
            "renamed d/sub -> e/sub",
            "renamed d/sub/deep -> e/sub/deep",
        ]
    );
    assert!(second.is_empty(), "the source batch reported {second:?}");
    assert_eq!(paths, ["e", "e/empty", "e/link", "e/sub", "e/sub/deep"]);
}

#[test]
fn the_view_folds_names_exactly_as_the_volume_resolves_them() {
    let dir = scratch();
    let view = DiskView::new(dir.path()).expect("view");
    let pairs = [
        ("a.md", "A.md"),
        ("Caf\u{e9}", "Cafe\u{301}"),
        ("caf\u{e9}", "CAFE\u{301}"),
        ("\u{c5}ngstr\u{f6}m", "A\u{30a}ngstro\u{308}m"),
        ("\u{212b}.md", "\u{e5}.md"),
        ("e\u{301}\u{327}.md", "e\u{327}\u{301}.md"),
        ("\u{212a}.md", "k.md"),
        ("\u{df}.md", "ss.md"),
        ("\u{df}.md", "\u{1e9e}.md"),
        ("\u{fb01}.md", "fi.md"),
        ("\u{3a3}.md", "\u{3c2}.md"),
        ("\u{130}.md", "i\u{307}.md"),
        ("\u{130}.md", "i.md"),
        ("\u{2126}.md", "\u{3c9}.md"),
        ("\u{b5}.md", "\u{3bc}.md"),
        ("\u{ff21}.md", "a.md"),
        ("\u{2160}.md", "\u{2170}.md"),
        ("\u{10400}.md", "\u{10428}.md"),
        ("\u{1c5}.md", "\u{1c6}.md"),
        ("a.md", "b.md"),
    ];
    let mut volume_same = 0;
    for (i, (stored, asked)) in pairs.iter().enumerate() {
        let folder = view.root().join(i.to_string());
        fs::create_dir(&folder).expect("pair folder");
        fs::write(folder.join(stored), "x").expect("stored name");
        let same = fs::symlink_metadata(folder.join(asked))
            .is_ok_and(|m| m.ino() == ino(&folder.join(stored)));
        volume_same += usize::from(same);
        let rel = |name: &str| Path::new(&i.to_string()).join(name);
        assert_eq!(
            view.pass().same_name(&rel(stored), &rel(asked)),
            same,
            "{stored:?} and {asked:?}: the volume says same = {same}"
        );
    }
    assert!(
        volume_same > 0,
        "no pair resolved to one file on this volume"
    );
}

fn move_onto_another_spelling_of_a_removed_note_on_apfs(
    touched: &[&str],
) -> (BTreeSet<String>, Vec<String>, Vec<String>) {
    let dir = scratch();
    let view = DiskView::new(dir.path()).expect("view");
    let root = view.root().to_path_buf();
    fs::write(root.join("x.md"), "x").expect("note");
    fs::write(root.join(".H.md"), "h").expect("occupant");
    let mut shadow = Shadow::new();
    let rescan = Touched {
        paths: BTreeSet::new(),
        rescan: [PathBuf::new()].into(),
    };
    normalise(&mut shadow, &rescan, &view.pass());
    fs::remove_file(root.join(".H.md")).expect("remove occupant");
    fs::rename(root.join("x.md"), root.join(".h.md")).expect("move");
    let names = fs::read_dir(&root)
        .expect("list")
        .map(|e| e.expect("entry").file_name().to_string_lossy().into_owned())
        .collect();
    let batch = Touched {
        paths: touched.iter().map(PathBuf::from).collect(),
        rescan: BTreeSet::new(),
    };
    let mut seen: Vec<String> = normalise(&mut shadow, &batch, &view.pass())
        .events
        .iter()
        .map(render)
        .collect();
    seen.sort();
    let paths = shadow
        .iter()
        .map(|(p, _)| p.display().to_string())
        .collect();
    (names, seen, paths)
}

#[test]
fn a_note_moved_onto_another_spelling_of_a_removed_note_on_apfs_drops_the_old_spelling() {
    for touched in [&["x.md", ".h.md"][..], &["x.md"]] {
        let (names, seen, paths) = move_onto_another_spelling_of_a_removed_note_on_apfs(touched);
        assert_eq!(names, [".h.md".to_owned()].into(), "{touched:?}");
        assert_eq!(
            seen,
            ["removed .H.md", "renamed x.md -> .h.md"],
            "{touched:?}"
        );
        assert_eq!(paths, [".h.md"], "{touched:?}");
    }
}

#[test]
fn a_folder_touched_under_another_spelling_on_apfs_settles_the_notes_inside() {
    for spelling in ["A", "a"] {
        let dir = scratch();
        let view = DiskView::new(dir.path()).expect("view");
        let root = view.root().to_path_buf();
        fs::create_dir(root.join("a")).expect("folder");
        fs::write(root.join("a/b.md"), "b").expect("note");
        let mut shadow = Shadow::new();
        let rescan = Touched {
            paths: BTreeSet::new(),
            rescan: [PathBuf::new()].into(),
        };
        normalise(&mut shadow, &rescan, &view.pass());
        fs::write(root.join("a/b.md"), "edited").expect("edit");
        let batch = Touched {
            paths: [PathBuf::from(spelling)].into(),
            rescan: BTreeSet::new(),
        };
        let seen: Vec<String> = normalise(&mut shadow, &batch, &view.pass())
            .events
            .iter()
            .map(render)
            .collect();
        assert_eq!(seen, ["changed a/b.md"], "touched {spelling}");
        assert_eq!(
            view.pass().observe(Path::new("a/b.md")),
            Observed::Present {
                exact: PathBuf::from("a/b.md"),
                meta: *shadow.get(Path::new("a/b.md")).expect("note entry")
            },
            "touched {spelling}"
        );
    }
}

fn seeded_on_apfs() -> (tempfile::TempDir, DiskView, PathBuf) {
    let dir = scratch();
    let view = DiskView::new(dir.path()).expect("view");
    let root = view.root().to_path_buf();
    (dir, view, root)
}

fn listing(dir: &Path) -> BTreeSet<String> {
    fs::read_dir(dir)
        .expect("list")
        .map(|e| e.expect("entry").file_name().to_string_lossy().into_owned())
        .collect()
}

fn settle(shadow: &mut Shadow, view: &DiskView, touched: &[&str]) -> (Vec<String>, Vec<String>) {
    let batch = Touched {
        paths: touched.iter().map(PathBuf::from).collect(),
        rescan: BTreeSet::new(),
    };
    let mut seen: Vec<String> = normalise(shadow, &batch, &view.pass())
        .events
        .iter()
        .map(render)
        .collect();
    seen.sort();
    let paths = shadow
        .iter()
        .map(|(p, _)| p.display().to_string())
        .collect();
    (seen, paths)
}

fn rescanned(view: &DiskView) -> Shadow {
    let mut shadow = Shadow::new();
    let rescan = Touched {
        paths: BTreeSet::new(),
        rescan: [PathBuf::new()].into(),
    };
    normalise(&mut shadow, &rescan, &view.pass());
    shadow
}

#[test]
fn a_note_renamed_over_another_spelling_of_the_occupant_on_apfs_keeps_the_stored_spelling() {
    for touched in [
        &["x.md", ".h.md"][..],
        &["x.md", ".h.md", ".H.md"],
        &[".h.md", "x.md"],
    ] {
        let (_dir, view, root) = seeded_on_apfs();
        fs::write(root.join("x.md"), "x").expect("note");
        fs::write(root.join(".H.md"), "h").expect("occupant");
        let mut shadow = rescanned(&view);
        fs::rename(root.join("x.md"), root.join(".h.md")).expect("rename over");
        assert_eq!(listing(&root), [".H.md".to_owned()].into());
        let (seen, paths) = settle(&mut shadow, &view, touched);
        assert_eq!(seen, ["changed .H.md", "removed x.md"], "{touched:?}");
        assert_eq!(paths, [".H.md"], "{touched:?}");
        let moved = *shadow.get(Path::new(".H.md")).expect("occupant entry");
        for asked in [".h.md", ".H.md"] {
            assert_eq!(
                view.pass().observe(Path::new(asked)),
                Observed::Present {
                    exact: PathBuf::from(".H.md"),
                    meta: moved
                },
                "{touched:?} {asked}"
            );
        }
        assert_eq!(view.pass().locate(moved.ino), Some(PathBuf::from(".H.md")));
    }
}

#[test]
fn a_folder_renamed_over_another_spelling_of_an_empty_folder_on_apfs_keeps_the_stored_spelling() {
    for touched in [
        &["h"][..],
        &["h", "d1"],
        &["H", "d1", "h"],
        &["d1/a.md", "h/a.md"],
    ] {
        let (_dir, view, root) = seeded_on_apfs();
        fs::create_dir(root.join("d1")).expect("folder");
        fs::write(root.join("d1/a.md"), "a").expect("note");
        fs::create_dir(root.join("H")).expect("empty occupant");
        let mut shadow = rescanned(&view);
        fs::rename(root.join("d1"), root.join("h")).expect("rename over");
        assert_eq!(listing(&root), ["H".to_owned()].into());
        let (seen, paths) = settle(&mut shadow, &view, touched);
        assert_eq!(
            seen,
            ["changed H", "removed d1", "renamed d1/a.md -> H/a.md"],
            "{touched:?}"
        );
        assert_eq!(paths, ["H", "H/a.md"], "{touched:?}");
        let note = *shadow.get(Path::new("H/a.md")).expect("note entry");
        assert_eq!(
            view.pass().list(Path::new("H")),
            Ok(vec![(PathBuf::from("H/a.md"), note)])
        );
        assert_eq!(view.pass().list(Path::new("h")), Err(Fail::Absent));
        assert_eq!(
            view.pass().observe(Path::new("h/a.md")),
            Observed::Present {
                exact: PathBuf::from("H/a.md"),
                meta: note
            },
            "{touched:?}"
        );
        assert_eq!(view.pass().locate(note.ino), Some(PathBuf::from("H/a.md")));
    }
}

#[test]
fn an_own_write_through_a_stale_spelling_on_apfs_leaves_the_external_rename_to_the_next_batch() {
    for atomic in [false, true] {
        let dir = scratch();
        fs::write(dir.path().join("A.md"), "one").expect("seed");
        let (watcher, rx) = Watcher::start(dir.path()).expect("watch");
        let root = watcher.root().to_path_buf();
        {
            let mut own = watcher.own_writes().expect("lock");
            fs::rename(root.join("A.md"), root.join("a.md")).expect("external respelling");
            if atomic {
                let tmp = root.join(".A.md.strata-save");
                fs::write(&tmp, "two, saved by Strata").expect("temp write");
                fs::rename(&tmp, root.join("A.md")).expect("atomic rename");
            } else {
                fs::write(root.join("A.md"), "two, saved by Strata").expect("in-place write");
            }
            assert_eq!(listing(&root), ["a.md".to_owned()].into());
            own.wrote(Path::new("A.md")).expect("record own write");
        }
        assert_eq!(shadow_paths(&watcher), ["A.md"], "atomic: {atomic}");
        let seen = collect_until(&rx, |s| !s.is_empty());
        assert_eq!(
            seen.iter().map(render).collect::<Vec<_>>(),
            ["renamed A.md -> a.md"],
            "atomic: {atomic}"
        );
        assert!(
            matches!(
                &seen[0],
                WatchEvent::Renamed {
                    content_changed: false,
                    ..
                }
            ),
            "atomic: {atomic}: {seen:?}"
        );
        assert_eq!(shadow_paths(&watcher), ["a.md"], "atomic: {atomic}");
        assert_shadow_is_current(&watcher, "an own write through a stale spelling");
        assert_only_marker_follows(&rx, &root, "own write through a stale spelling");
    }
}

#[test]
fn a_root_renamed_while_a_batch_is_pending_reports_nothing_but_root_lost_and_resume_reconciles() {
    let dir = scratch();
    let vault = dir.path().join("vault");
    fs::create_dir(&vault).expect("vault");
    fs::write(vault.join("a.md"), "one").expect("seed a");
    fs::write(vault.join("b.md"), "two").expect("seed b");
    let (watcher, rx) = Watcher::start(&vault).expect("watch");
    let root = watcher.root().to_path_buf();
    let before = watcher.shadow_snapshot().expect("shadow");
    let moved = root.with_file_name("moved");
    {
        let _worker_waits = watcher.own_writes().expect("lock");
        fs::write(root.join("a.md"), "one, edited").expect("edit a");
        std::thread::sleep(Duration::from_secs(1));
        fs::rename(&root, &moved).expect("rename root");
    }
    match rx.recv_timeout(DEADLINE) {
        Ok(WatchMessage::RootLost) => {}
        other => panic!("expected RootLost before any batch, got {other:?}"),
    }
    let shadow = watcher.shadow_snapshot().expect("shadow");
    assert_eq!(shadow, before);
    drop(watcher);

    let (_resumed, rx) = Watcher::resume(&moved, shadow).expect("resume");
    let first = match rx.recv_timeout(DEADLINE) {
        Ok(WatchMessage::Batch(batch)) => batch,
        other => panic!("expected the reconcile batch, got {other:?}"),
    };
    assert_eq!(
        first.events.iter().map(render).collect::<Vec<_>>(),
        ["changed a.md"]
    );
}

#[test]
fn a_batch_under_an_unreadable_root_keeps_the_shadow_and_is_settled_once_the_root_is_readable() {
    use std::os::unix::fs::PermissionsExt;
    let dir = scratch();
    fs::write(dir.path().join("a.md"), "one").expect("seed a");
    fs::write(dir.path().join("b.md"), "two").expect("seed b");
    let (watcher, rx) = Watcher::start(dir.path()).expect("watch");
    let root = watcher.root().to_path_buf();
    fs::write(root.join("m.md"), "m").expect("marker");
    collect_until(&rx, |s| s.iter().any(created("m.md", Kind::File)));
    let before = watcher.shadow_snapshot().expect("shadow");
    {
        let _worker_waits = watcher.own_writes().expect("lock");
        fs::write(root.join("a.md"), "one, edited").expect("edit a");
        std::thread::sleep(Duration::from_secs(1));
        fs::set_permissions(&root, fs::Permissions::from_mode(0o000)).expect("seal root");
    }
    let sealed = rx.recv_timeout(DEADLINE);
    let quiet = rx.recv_timeout(Duration::from_secs(2));
    fs::set_permissions(&root, fs::Permissions::from_mode(0o755)).expect("unseal root");
    match sealed {
        Ok(WatchMessage::Batch(batch)) => {
            assert_eq!(batch.events, []);
            assert_eq!(
                batch.unreadable,
                [(PathBuf::new(), std::io::ErrorKind::PermissionDenied)]
            );
        }
        other => panic!("expected the unreadable root, got {other:?}"),
    }
    assert!(
        matches!(quiet, Err(RecvTimeoutError::Timeout)),
        "a second message while the root was unreadable: {quiet:?}"
    );
    assert_eq!(watcher.shadow_snapshot().expect("shadow"), before);
    fs::write(root.join("b.md"), "two, edited").expect("edit b");
    let mut seen: Vec<String> = collect_until(&rx, |s| s.len() >= 2)
        .iter()
        .map(render)
        .collect();
    seen.sort();
    assert_eq!(seen, ["changed a.md", "changed b.md"]);
}
