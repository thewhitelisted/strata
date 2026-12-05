use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use proptest::prelude::*;
use serde_json::Value;
use strata_vault::watcher::{
    Fail, FsView, Item, Kind, Meta, Observed, Shadow, Touched, WatchBatch, WatchEvent, is_hidden,
    is_ignored, is_vault_relative, normalise, normalise_under_root, walk_roots,
};

#[path = "support/model_fs.rs"]
mod model_fs;

use model_fs::{ModelFs, fold};
use strata_vault::watcher::Recorder;
use strata_vault::watcher::WatchError;
use strata_vault::watcher::disk::{Spelled, Volume};
use unicode_normalization::UnicodeNormalization;

fn render(event: &WatchEvent) -> String {
    let item = |i: &Item| {
        let kind = match i.kind {
            Kind::File => "file",
            Kind::Dir => "dir",
            Kind::Symlink => "symlink",
        };
        assert_eq!(i.hidden, is_hidden(&i.path));
        format!("{} {kind}", i.path.display())
    };
    match event {
        WatchEvent::Removed { was } => format!("removed {}", item(was)),
        WatchEvent::Created { now } => format!("created {}", item(now)),
        WatchEvent::Changed { now } => format!("changed {}", item(now)),
        WatchEvent::Renamed {
            from,
            to,
            content_changed,
        } => {
            assert_eq!(from.kind, to.kind);
            assert_eq!(from.hidden, is_hidden(&from.path));
            let mark = if *content_changed { " +content" } else { "" };
            format!("renamed {} -> {}{mark}", from.path.display(), item(to))
        }
    }
}

fn kinds(shadow: &Shadow) -> BTreeMap<PathBuf, Kind> {
    shadow.iter().map(|(p, m)| (p.clone(), m.kind)).collect()
}

fn subjects(event: &WatchEvent) -> (Option<&Path>, Option<&Path>) {
    match event {
        WatchEvent::Removed { was } => (Some(&was.path), None),
        WatchEvent::Renamed { from, to, .. } => (Some(&from.path), Some(&to.path)),
        WatchEvent::Created { now } => (None, Some(&now.path)),
        WatchEvent::Changed { now } => (Some(&now.path), Some(&now.path)),
    }
}

fn assert_net_effect(batch: &WatchBatch) {
    let mut pre = BTreeSet::new();
    let mut post = BTreeSet::new();
    for event in &batch.events {
        let (before, after) = subjects(event);
        if let Some(p) = before {
            assert!(
                pre.insert(p),
                "two events leave {}: {:?}",
                p.display(),
                batch.events
            );
        }
        if let Some(p) = after {
            assert!(
                post.insert(p),
                "two events arrive at {}: {:?}",
                p.display(),
                batch.events
            );
        }
    }
    for event in &batch.events {
        if let WatchEvent::Removed { was } = event {
            let recreated = batch
                .events
                .iter()
                .any(|e| matches!(e, WatchEvent::Created { now } if now.path == was.path));
            assert!(
                !recreated,
                "removed and created {}: {:?}",
                was.path.display(),
                batch.events
            );
        }
    }
}

fn apply(state: &BTreeMap<PathBuf, Kind>, batch: &WatchBatch) -> BTreeMap<PathBuf, Kind> {
    let mut leaving = Vec::new();
    let mut arriving = Vec::new();
    let mut changed = Vec::new();
    for event in &batch.events {
        match event {
            WatchEvent::Removed { was } => leaving.push(was),
            WatchEvent::Renamed { from, to, .. } => {
                leaving.push(from);
                arriving.push(to);
            }
            WatchEvent::Created { now } => arriving.push(now),
            WatchEvent::Changed { now } => changed.push(now),
        }
    }
    let mut next = state.clone();
    for item in leaving {
        assert_eq!(
            next.remove(&item.path),
            Some(item.kind),
            "{:?} leaves twice or was not there: {:?}",
            item,
            batch.events
        );
    }
    for item in arriving {
        assert!(
            next.insert(item.path.clone(), item.kind).is_none(),
            "{:?} arrives on an occupied path: {:?}",
            item,
            batch.events
        );
    }
    let mut seen = BTreeSet::new();
    for item in changed {
        assert!(
            seen.insert(&item.path),
            "{:?} changed twice: {:?}",
            item,
            batch.events
        );
        assert!(
            next.insert(item.path.clone(), item.kind).is_some(),
            "{:?} changed but absent: {:?}",
            item,
            batch.events
        );
    }
    next
}

fn run(shadow: &mut Shadow, touched: &Touched, fs: &ModelFs) -> WatchBatch {
    let before = kinds(shadow);
    let batch = normalise(shadow, touched, &Spelled::new(fs));
    assert_net_effect(&batch);
    assert_eq!(
        apply(&before, &batch),
        kinds(shadow),
        "events do not explain the shadow change: {:?}",
        batch.events
    );
    let mut applied = before.clone();
    batch
        .apply(&mut applied, |item| item.kind)
        .unwrap_or_else(|e| panic!("{e}: {:?}", batch.events));
    assert_eq!(applied, kinds(shadow), "WatchBatch::apply disagrees");
    batch
}

fn comparable(meta: &Meta) -> Meta {
    if meta.kind == Kind::Dir {
        Meta {
            size: 0,
            mtime_ns: 0,
            ctime_ns: 0,
            ..*meta
        }
    } else {
        *meta
    }
}

fn visible(fs: &ModelFs) -> BTreeMap<PathBuf, Meta> {
    fs.entries
        .iter()
        .filter(|(p, _)| !is_ignored(p))
        .map(|(p, m)| (p.clone(), comparable(m)))
        .collect()
}

fn shadow_map(shadow: &Shadow) -> BTreeMap<PathBuf, Meta> {
    shadow
        .iter()
        .map(|(p, m)| (p.clone(), comparable(m)))
        .collect()
}

mod fixtures {
    use super::*;

    fn meta(v: &Value) -> Option<(PathBuf, Meta)> {
        let kind = match v["kind"].as_str()? {
            "file" => Kind::File,
            "dir" => Kind::Dir,
            "symlink" => Kind::Symlink,
            _ => return None,
        };
        Some((
            PathBuf::from(v["path"].as_str()?),
            Meta {
                ino: v["ino"].as_u64()?,
                kind,
                size: v["size"].as_u64()?,
                mtime_ns: i128::from(v["mtime_ns"].as_i64()?),
                ctime_ns: i128::from(v["ctime_ns"].as_i64()?),
            },
        ))
    }

    struct Fixture {
        before: Shadow,
        after: ModelFs,
        batches: Vec<Touched>,
    }

    fn load(case: &str) -> Fixture {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/fixtures/watcher")
            .join(format!("{case}.json"));
        let text = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let v: Value = serde_json::from_str(&text).unwrap_or_else(|e| panic!("{case}: {e}"));
        let entries = |key: &str| -> Vec<(PathBuf, Meta)> {
            v[key]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(meta)
                .collect()
        };
        let batches = v["batches"]
            .as_array()
            .into_iter()
            .flatten()
            .map(|b| Touched {
                paths: b
                    .as_array()
                    .into_iter()
                    .flatten()
                    .filter_map(|e| e["path"].as_str().map(PathBuf::from))
                    .collect(),
                rescan: BTreeSet::new(),
            })
            .collect();
        Fixture {
            before: entries("before")
                .into_iter()
                .filter(|(p, _)| !is_ignored(p))
                .collect(),
            after: ModelFs {
                entries: entries("after").into_iter().collect(),
                ..ModelFs::default()
            },
            batches,
        }
    }

    fn replay(case: &str, expected: &[&str]) {
        let fixture = load(case);
        let mut expected: Vec<String> = expected.iter().map(|s| (*s).to_string()).collect();
        expected.sort();

        let mut shadow = fixture.before.clone();
        let mut seen = Vec::new();
        for touched in &fixture.batches {
            seen.extend(
                run(&mut shadow, touched, &fixture.after)
                    .events
                    .iter()
                    .map(render),
            );
        }
        seen.sort();
        assert_eq!(seen, expected, "{case}: batches as recorded");
        assert_eq!(
            shadow_map(&shadow),
            visible(&fixture.after),
            "{case}: shadow after recorded batches"
        );

        let mut merged = Touched::default();
        for touched in &fixture.batches {
            merged.paths.extend(touched.paths.iter().cloned());
        }
        let mut shadow = fixture.before.clone();
        let mut seen: Vec<String> = run(&mut shadow, &merged, &fixture.after)
            .events
            .iter()
            .map(render)
            .collect();
        seen.sort();
        assert_eq!(seen, expected, "{case}: one merged batch");
        assert_eq!(
            shadow_map(&shadow),
            visible(&fixture.after),
            "{case}: shadow after merged batch"
        );

        let mut shadow = fixture.before.clone();
        let rescan = Touched {
            paths: BTreeSet::new(),
            rescan: [PathBuf::new()].into(),
        };
        let batch = run(&mut shadow, &rescan, &fixture.after);
        assert_eq!(
            shadow_map(&shadow),
            visible(&fixture.after),
            "{case}: shadow after full rescan"
        );
        assert_eq!(batch.rescanned, vec![PathBuf::new()]);
    }

    #[test]
    fn rename_within_a_folder() {
        replay("rename_in_folder", &["renamed a.md -> b.md file"]);
    }

    #[test]
    fn move_across_folders() {
        replay("move_across", &["renamed d1/a.md -> d2/a.md file"]);
    }

    #[test]
    fn move_into_the_vault() {
        replay("move_in", &["created x.md file"]);
    }

    #[test]
    fn move_out_of_the_vault() {
        replay("move_out", &["removed x.md file"]);
    }

    #[test]
    fn folder_rename_expands_to_every_descendant() {
        replay(
            "rename_dir",
            &[
                "renamed d -> e dir",
                "renamed d/a.md -> e/a.md file",
                "renamed d/b.md -> e/b.md file",
                "renamed d/sub -> e/sub dir",
                "renamed d/sub/c.md -> e/sub/c.md file",
            ],
        );
    }

    #[test]
    fn folder_rename_then_child_rename() {
        replay(
            "dir_then_child",
            &["renamed d -> e dir", "renamed d/a.md -> e/b.md file"],
        );
    }

    #[test]
    fn folder_moved_in_is_walked() {
        replay(
            "dir_move_in",
            &[
                "created d dir",
                "created d/a.md file",
                "created d/s dir",
                "created d/s/b.md file",
            ],
        );
    }

    #[test]
    fn burst_of_two_hundred_renames() {
        let expected: Vec<String> = (1..=200)
            .map(|i| format!("renamed n{i}.md -> m{i}.md file"))
            .collect();
        let expected: Vec<&str> = expected.iter().map(String::as_str).collect();
        replay("burst200", &expected);
    }

    #[test]
    fn atomic_save_with_hidden_temp_is_a_change() {
        replay("save_tmp_rename", &["changed a.md file"]);
    }

    #[test]
    fn in_place_save_is_a_change() {
        replay("save_inplace", &["changed a.md file"]);
    }

    #[test]
    fn vim_save_is_a_change() {
        replay("save_vim", &["changed a.md file"]);
    }

    #[test]
    fn foundation_atomic_write_is_a_change() {
        replay("save_dataatomic", &["changed a.md file"]);
    }

    #[test]
    fn replace_item_save_is_a_change() {
        replay("save_replaceitem", &["changed a.md file"]);
    }

    #[test]
    fn delete_then_recreate_is_a_change() {
        replay("del_recreate", &["changed a.md file"]);
    }

    #[test]
    fn case_only_rename() {
        replay("case_only", &["renamed a.md -> A.md file"]);
    }

    #[test]
    fn nfc_and_nfd_spellings_are_one_file() {
        replay("nfc_nfd", &["created caf\u{e9}.md file"]);
    }

    #[test]
    fn nfd_to_nfc_rename() {
        replay(
            "nfd_rename",
            &["renamed cafe\u{301}.md -> caf\u{e9}.md file"],
        );
    }

    #[test]
    fn symlink_create_retarget_remove() {
        replay("symlink", &["created link.md symlink"]);
    }

    #[test]
    fn broken_and_circular_symlinks() {
        replay(
            "symlink_broken_loop",
            &[
                "created broken.md symlink",
                "created loop1 symlink",
                "created loop2 symlink",
            ],
        );
    }

    #[test]
    fn git_commit_reports_only_the_worktree_file() {
        replay("git_commit", &["changed a.md file"]);
    }

    #[test]
    fn swap_is_two_simultaneous_renames() {
        replay(
            "swap_rename",
            &["renamed a.md -> b.md file", "renamed b.md -> a.md file"],
        );
    }

    #[test]
    fn rename_chain_collapses() {
        replay("rename_chain", &["renamed a.md -> c.md file"]);
    }

    #[test]
    fn rename_and_back_is_only_a_metadata_change() {
        replay("rename_back", &["changed a.md file"]);
    }

    #[test]
    fn rename_then_edit() {
        replay("rename_then_edit", &["renamed a.md -> b.md file +content"]);
    }

    #[test]
    fn rename_over_existing_replaces_the_target() {
        replay(
            "rename_over_existing",
            &["removed a.md file", "changed b.md file"],
        );
    }

    #[test]
    fn hard_link_is_a_create_not_a_rename() {
        replay("hardlink", &["changed a.md file", "created b.md file"]);
    }
}

mod cases {
    use super::*;

    fn file(ino: u64, size: u64, t: i128) -> Meta {
        Meta {
            ino,
            kind: Kind::File,
            size,
            mtime_ns: t,
            ctime_ns: t,
        }
    }

    fn dir(ino: u64) -> Meta {
        Meta {
            ino,
            kind: Kind::Dir,
            size: 0,
            mtime_ns: 0,
            ctime_ns: 0,
        }
    }

    fn fs_of(entries: &[(&str, Meta)], volfs: bool) -> ModelFs {
        ModelFs {
            entries: entries
                .iter()
                .map(|(p, m)| (PathBuf::from(p), *m))
                .collect(),
            volfs,
            ..ModelFs::default()
        }
    }

    fn shadow_of(entries: &[(&str, Meta)]) -> Shadow {
        entries
            .iter()
            .map(|(p, m)| (PathBuf::from(p), *m))
            .collect()
    }

    fn touched(paths: &[&str]) -> Touched {
        Touched {
            paths: paths.iter().map(PathBuf::from).collect(),
            rescan: BTreeSet::new(),
        }
    }

    fn events(batch: &WatchBatch) -> Vec<String> {
        batch.events.iter().map(render).collect()
    }

    #[test]
    fn split_rename_is_paired_through_locate() {
        let mut shadow = shadow_of(&[("a.md", file(1, 1, 1))]);
        let disk = fs_of(&[("b.md", file(1, 1, 1))], true);
        let first = run(&mut shadow, &touched(&["a.md"]), &disk);
        assert_eq!(events(&first), ["renamed a.md -> b.md file"]);
        let second = run(&mut shadow, &touched(&["b.md"]), &disk);
        assert_eq!(events(&second), Vec::<String>::new());
    }

    #[test]
    fn split_rename_without_volfs_degrades_to_remove_and_create() {
        let mut shadow = shadow_of(&[("a.md", file(1, 1, 1))]);
        let disk = fs_of(&[("b.md", file(1, 1, 1))], false);
        assert_eq!(
            events(&run(&mut shadow, &touched(&["a.md"]), &disk)),
            ["removed a.md file"]
        );
        assert_eq!(
            events(&run(&mut shadow, &touched(&["b.md"]), &disk)),
            ["created b.md file"]
        );
    }

    #[test]
    fn locate_outside_the_scope_of_a_folder_move() {
        let mut shadow = shadow_of(&[("d", dir(5)), ("d/a.md", file(1, 1, 1))]);
        let disk = fs_of(&[("e", dir(5)), ("e/a.md", file(1, 1, 1))], true);
        assert_eq!(
            events(&run(&mut shadow, &touched(&["d"]), &disk)),
            ["renamed d -> e dir", "renamed d/a.md -> e/a.md file"]
        );
    }

    #[test]
    fn a_folder_found_through_locate_is_walked_for_new_entries() {
        let mut shadow = shadow_of(&[("d", dir(5)), ("d/a.md", file(1, 1, 1))]);
        let disk = fs_of(
            &[
                ("e", dir(5)),
                ("e/a.md", file(1, 1, 1)),
                ("e/new.md", file(9, 1, 1)),
            ],
            true,
        );
        assert_eq!(
            events(&run(&mut shadow, &touched(&["d"]), &disk)),
            [
                "renamed d -> e dir",
                "renamed d/a.md -> e/a.md file",
                "created e/new.md file"
            ]
        );
    }

    #[test]
    fn an_unchanged_ancestor_folder_is_not_walked() {
        let mut shadow = shadow_of(&[
            ("d", dir(5)),
            ("d/a.md", file(1, 1, 1)),
            ("d/b.md", file(2, 1, 1)),
        ]);
        let disk = fs_of(
            &[
                ("d", dir(5)),
                ("d/a.md", file(1, 2, 2)),
                ("d/b.md", file(2, 2, 2)),
            ],
            true,
        );
        assert_eq!(
            events(&run(&mut shadow, &touched(&["d/a.md"]), &disk)),
            ["changed d/a.md file"]
        );
    }

    #[test]
    fn hard_link_rename_only_when_old_path_is_gone() {
        let mut shadow = shadow_of(&[("a.md", file(1, 1, 1))]);
        let linked = fs_of(&[("a.md", file(1, 1, 2)), ("b.md", file(1, 1, 2))], true);
        assert_eq!(
            events(&run(&mut shadow, &touched(&["b.md"]), &linked)),
            ["created b.md file", "changed a.md file"]
        );
        let unlinked = fs_of(&[("b.md", file(1, 1, 3))], true);
        assert_eq!(
            events(&run(&mut shadow, &touched(&["a.md"]), &unlinked)),
            ["removed a.md file", "changed b.md file"]
        );

        let mut shadow = shadow_of(&[("a.md", file(1, 1, 1))]);
        let moved = fs_of(
            &[(
                "b.md",
                Meta {
                    ctime_ns: 2,
                    ..file(1, 1, 1)
                },
            )],
            true,
        );
        assert_eq!(
            events(&run(&mut shadow, &touched(&["a.md", "b.md"]), &moved)),
            ["renamed a.md -> b.md file"]
        );
    }

    #[test]
    fn rename_with_old_path_reoccupied_is_rename_plus_create() {
        let mut shadow = shadow_of(&[("a.md", file(1, 1, 1))]);
        let disk = fs_of(&[("a.md", file(2, 5, 9)), ("b.md", file(1, 1, 1))], false);
        assert_eq!(
            events(&run(&mut shadow, &touched(&["a.md", "b.md"]), &disk)),
            ["renamed a.md -> b.md file", "created a.md file"]
        );
    }

    #[test]
    fn write_through_one_hard_link_refreshes_the_others() {
        let mut shadow = shadow_of(&[("a.md", file(1, 1, 1)), ("b.md", file(1, 1, 1))]);
        let disk = fs_of(&[("a.md", file(1, 2, 2)), ("b.md", file(1, 2, 2))], false);
        assert_eq!(
            events(&run(&mut shadow, &touched(&["b.md"]), &disk)),
            ["changed a.md file", "changed b.md file"]
        );
    }

    #[test]
    fn file_replaced_by_symlink_is_one_change_carrying_the_new_kind() {
        let mut shadow = shadow_of(&[("a.md", file(1, 1, 1))]);
        let link = Meta {
            ino: 2,
            kind: Kind::Symlink,
            size: 4,
            mtime_ns: 2,
            ctime_ns: 2,
        };
        let disk = fs_of(&[("a.md", link)], false);
        let batch = run(&mut shadow, &touched(&["a.md"]), &disk);
        assert_eq!(
            batch.events,
            [WatchEvent::Changed {
                now: Item::new(Path::new("a.md"), Kind::Symlink)
            }]
        );
    }

    #[test]
    fn folder_renamed_away_filled_and_renamed_back_is_walked() {
        let mut shadow = shadow_of(&[("a", dir(5)), ("h.md", file(1, 1, 1))]);
        let disk = fs_of(
            &[
                ("a", dir(5)),
                ("a/b.md", file(1, 1, 2)),
                ("h.md", file(1, 1, 2)),
            ],
            false,
        );
        let batch = run(&mut shadow, &touched(&["a", "t", "t/b.md"]), &disk);
        assert_eq!(events(&batch), ["created a/b.md file", "changed h.md file"]);
        assert_eq!(shadow_map(&shadow), visible(&disk));
    }

    #[test]
    fn nested_addition_inside_a_folder_renamed_away_and_back_is_walked() {
        let mut shadow = shadow_of(&[("a", dir(5)), ("a/sub", dir(6))]);
        let disk = fs_of(
            &[
                ("a", dir(5)),
                ("a/sub", dir(6)),
                ("a/sub/n.md", file(7, 1, 1)),
            ],
            false,
        );
        let batch = run(&mut shadow, &touched(&["a", "t", "t/sub/n.md"]), &disk);
        assert_eq!(events(&batch), ["created a/sub/n.md file"]);
        assert_eq!(shadow_map(&shadow), visible(&disk));
    }

    #[test]
    fn nested_touched_folders_collapse_to_the_outermost_walk() {
        let roots = walk_roots(&Touched {
            paths: ["a", "a/b", "a/b/c.md", "x/y", ".git/z", ""]
                .iter()
                .map(PathBuf::from)
                .collect(),
            rescan: ["x"].iter().map(PathBuf::from).collect(),
        });
        assert_eq!(
            roots,
            ["a", "x"]
                .iter()
                .map(PathBuf::from)
                .collect::<BTreeSet<_>>()
        );
        let everything = walk_roots(&Touched {
            paths: ["a", "b/c"].iter().map(PathBuf::from).collect(),
            rescan: [PathBuf::new()].into(),
        });
        assert_eq!(everything, [PathBuf::new()].into());
    }

    #[test]
    fn folder_replaced_by_a_file_with_the_same_inode_is_a_different_object() {
        let mut shadow = shadow_of(&[("d", dir(5)), ("d/a.md", file(1, 1, 1))]);
        let disk = fs_of(&[("d", file(5, 3, 3))], false);
        let batch = run(&mut shadow, &touched(&["d"]), &disk);
        assert_eq!(events(&batch), ["removed d/a.md file", "changed d file"]);
        assert_eq!(shadow.get(Path::new("d/a.md")), None);
        assert_eq!(shadow.get(Path::new("d")), Some(&file(5, 3, 3)));
    }

    #[test]
    fn folder_replaced_by_new_folder_is_a_change_plus_both_trees() {
        let mut shadow = shadow_of(&[("d", dir(5)), ("d/a.md", file(1, 1, 1))]);
        let disk = fs_of(&[("d", dir(6)), ("d/b.md", file(2, 1, 1))], false);
        assert_eq!(
            events(&run(&mut shadow, &touched(&["d"]), &disk)),
            [
                "removed d/a.md file",
                "created d/b.md file",
                "changed d dir"
            ]
        );
    }

    #[test]
    fn paths_through_a_symlinked_folder_are_never_followed() {
        let link = Meta {
            ino: 9,
            kind: Kind::Symlink,
            size: 4,
            mtime_ns: 1,
            ctime_ns: 1,
        };
        let mut shadow = shadow_of(&[("real", dir(5)), ("real/a.md", file(1, 1, 1))]);
        let disk = fs_of(
            &[("real", dir(5)), ("real/a.md", file(1, 1, 1)), ("sl", link)],
            false,
        );
        let batch = run(&mut shadow, &touched(&["sl", "sl/a.md"]), &disk);
        assert_eq!(events(&batch), ["created sl symlink"]);
        assert!(shadow.get(Path::new("sl/a.md")).is_none());
    }

    #[test]
    fn git_paths_and_the_root_are_ignored() {
        let mut shadow = Shadow::new();
        let disk = fs_of(
            &[
                (".git", dir(2)),
                (".git/index", file(3, 1, 1)),
                ("x/.git", dir(4)),
                ("x", dir(5)),
            ],
            true,
        );
        let batch = run(
            &mut shadow,
            &touched(&["", ".git/index", ".git", "x/.git"]),
            &disk,
        );
        assert!(batch.events.is_empty(), "{:?}", batch.events);
        let batch = run(
            &mut shadow,
            &Touched {
                paths: BTreeSet::new(),
                rescan: [PathBuf::new()].into(),
            },
            &disk,
        );
        assert_eq!(events(&batch), ["created x dir"]);
    }

    #[test]
    fn hidden_paths_are_reported_and_flagged() {
        let mut shadow = Shadow::new();
        let disk = fs_of(
            &[
                (".obsidian", dir(2)),
                (".obsidian/app.json", file(3, 1, 1)),
                ("n.md", file(4, 1, 1)),
            ],
            false,
        );
        let batch = run(&mut shadow, &touched(&[".obsidian", "n.md"]), &disk);
        let hidden: Vec<bool> = batch
            .events
            .iter()
            .map(|e| match e {
                WatchEvent::Created { now } => now.hidden,
                other => panic!("unexpected {other:?}"),
            })
            .collect();
        assert_eq!(
            events(&batch),
            [
                "created .obsidian dir",
                "created .obsidian/app.json file",
                "created n.md file"
            ]
        );
        assert_eq!(hidden, [true, true, false]);
    }

    #[test]
    fn unchanged_metadata_emits_nothing() {
        let mut shadow = shadow_of(&[("a.md", file(1, 1, 1)), ("d", dir(5))]);
        let disk = fs_of(
            &[
                ("a.md", file(1, 1, 1)),
                (
                    "d",
                    Meta {
                        mtime_ns: 7,
                        ctime_ns: 7,
                        ..dir(5)
                    },
                ),
            ],
            false,
        );
        let batch = run(&mut shadow, &touched(&["a.md", "d"]), &disk);
        assert!(batch.events.is_empty());
        assert!(batch.is_empty());
    }

    #[test]
    fn only_plain_relative_paths_are_vault_relative() {
        assert!(is_vault_relative(Path::new("a.md")));
        assert!(is_vault_relative(Path::new("d/.h/a.md")));
        assert!(!is_vault_relative(Path::new("../a.md")));
        assert!(!is_vault_relative(Path::new("d/../a.md")));
        assert!(!is_vault_relative(Path::new("./a.md")));
        assert!(!is_vault_relative(Path::new("/a.md")));
    }

    #[test]
    fn a_batch_with_any_content_is_not_empty() {
        assert!(WatchBatch::default().is_empty());
        let rescanned = WatchBatch {
            rescanned: vec![PathBuf::new()],
            ..WatchBatch::default()
        };
        assert!(!rescanned.is_empty());
        let unreadable = WatchBatch {
            unreadable: vec![(PathBuf::from("a.md"), io::ErrorKind::PermissionDenied)],
            ..WatchBatch::default()
        };
        assert!(!unreadable.is_empty());
        let events = WatchBatch {
            events: vec![WatchEvent::Created {
                now: Item::new(Path::new("a.md"), Kind::File),
            }],
            ..WatchBatch::default()
        };
        assert!(!events.is_empty());
    }

    #[test]
    fn ctime_only_change_is_a_change() {
        let mut shadow = shadow_of(&[("a.md", file(1, 1, 1))]);
        let disk = fs_of(
            &[(
                "a.md",
                Meta {
                    ctime_ns: 2,
                    ..file(1, 1, 1)
                },
            )],
            false,
        );
        assert_eq!(
            events(&run(&mut shadow, &touched(&["a.md"]), &disk)),
            ["changed a.md file"]
        );
    }

    #[test]
    fn rename_with_only_ctime_change_is_not_a_content_change() {
        let mut shadow = shadow_of(&[("a.md", file(1, 1, 1))]);
        let disk = fs_of(
            &[(
                "b.md",
                Meta {
                    ctime_ns: 2,
                    ..file(1, 1, 1)
                },
            )],
            false,
        );
        assert_eq!(
            events(&run(&mut shadow, &touched(&["a.md", "b.md"]), &disk)),
            ["renamed a.md -> b.md file"]
        );
        let mut shadow = shadow_of(&[("a.md", file(1, 1, 1))]);
        let disk = fs_of(&[("b.md", file(1, 2, 1))], false);
        assert_eq!(
            events(&run(&mut shadow, &touched(&["a.md", "b.md"]), &disk)),
            ["renamed a.md -> b.md file +content"]
        );
    }

    #[test]
    fn three_way_rotation_is_accepted() {
        let mut shadow = shadow_of(&[
            ("a.md", file(1, 1, 1)),
            ("b.md", file(2, 1, 1)),
            ("c.md", file(3, 1, 1)),
        ]);
        let disk = fs_of(
            &[
                ("a.md", file(3, 1, 1)),
                ("b.md", file(1, 1, 1)),
                ("c.md", file(2, 1, 1)),
            ],
            false,
        );
        assert_eq!(
            events(&run(
                &mut shadow,
                &touched(&["a.md", "b.md", "c.md"]),
                &disk
            )),
            [
                "renamed a.md -> b.md file",
                "renamed b.md -> c.md file",
                "renamed c.md -> a.md file"
            ]
        );
    }

    #[test]
    fn rename_onto_a_target_whose_occupant_vanished_is_rejected_down_the_chain() {
        let mut shadow = shadow_of(&[
            ("a.md", file(1, 1, 1)),
            ("b.md", file(2, 1, 1)),
            ("c.md", file(3, 1, 1)),
        ]);
        let disk = fs_of(&[("b.md", file(1, 1, 1)), ("c.md", file(2, 1, 1))], false);
        assert_eq!(
            events(&run(
                &mut shadow,
                &touched(&["a.md", "b.md", "c.md"]),
                &disk
            )),
            [
                "removed a.md file",
                "changed b.md file",
                "changed c.md file"
            ]
        );
    }

    #[test]
    fn unreadable_paths_keep_their_shadow_and_are_reported() {
        struct Broken(ModelFs);
        impl FsView for Broken {
            fn fold(&self, rel: &Path) -> String {
                rel.to_string_lossy().into_owned()
            }

            fn observe(&self, rel: &Path) -> Observed {
                if rel == Path::new("a.md") {
                    Observed::Unreadable(io::ErrorKind::PermissionDenied)
                } else {
                    self.0.observe(rel)
                }
            }
            fn list(&self, dir: &Path) -> Result<Vec<(PathBuf, Meta)>, Fail> {
                if dir == Path::new("d") {
                    Err(Fail::Unreadable(io::ErrorKind::PermissionDenied))
                } else {
                    self.0.list(dir)
                }
            }
            fn locate(&self, ino: u64) -> Option<PathBuf> {
                self.0.locate(ino)
            }
        }
        let mut shadow = shadow_of(&[
            ("a.md", file(1, 1, 1)),
            ("d", dir(5)),
            ("d/x.md", file(2, 1, 1)),
        ]);
        let disk = Broken(fs_of(&[("e", dir(6))], false));
        let batch = normalise(
            &mut shadow,
            &Touched {
                paths: BTreeSet::new(),
                rescan: [PathBuf::new()].into(),
            },
            &disk,
        );
        assert_eq!(
            batch.events.iter().map(render).collect::<Vec<_>>(),
            ["removed d dir", "removed d/x.md file", "created e dir"]
        );
        assert_eq!(
            batch.unreadable,
            vec![(PathBuf::from("a.md"), io::ErrorKind::PermissionDenied)]
        );
        assert_eq!(shadow.get(Path::new("a.md")), Some(&file(1, 1, 1)));

        let mut shadow = shadow_of(&[
            ("a.md", file(1, 1, 1)),
            ("d", dir(5)),
            ("d/x.md", file(2, 1, 1)),
        ]);
        let disk = Broken(fs_of(
            &[
                ("a.md", file(1, 2, 2)),
                ("d", dir(7)),
                ("d/y.md", file(3, 1, 1)),
            ],
            false,
        ));
        let batch = normalise(&mut shadow, &touched(&["a.md", "d"]), &disk);
        assert_eq!(
            batch.events.iter().map(render).collect::<Vec<_>>(),
            ["changed d dir"]
        );
        assert_eq!(
            batch.unreadable,
            vec![
                (PathBuf::from("a.md"), io::ErrorKind::PermissionDenied),
                (PathBuf::from("d"), io::ErrorKind::PermissionDenied)
            ]
        );
        assert_eq!(shadow.get(Path::new("a.md")), Some(&file(1, 1, 1)));
        assert_eq!(shadow.get(Path::new("d/x.md")), Some(&file(2, 1, 1)));
    }
}

mod spelling {
    use super::*;

    fn file(ino: u64) -> Meta {
        Meta {
            ino,
            kind: Kind::File,
            size: 1,
            mtime_ns: 1,
            ctime_ns: 1,
        }
    }

    fn dir(ino: u64) -> Meta {
        Meta {
            ino,
            kind: Kind::Dir,
            size: 0,
            mtime_ns: 0,
            ctime_ns: 0,
        }
    }

    fn fs_of(entries: &[(&str, Meta)]) -> ModelFs {
        ModelFs {
            entries: entries
                .iter()
                .map(|(p, m)| (PathBuf::from(p), *m))
                .collect(),
            ..ModelFs::default()
        }
    }

    fn shadow_of(entries: &[(&str, Meta)]) -> Shadow {
        entries
            .iter()
            .map(|(p, m)| (PathBuf::from(p), *m))
            .collect()
    }

    fn touched(paths: &[&str]) -> Touched {
        Touched {
            paths: paths.iter().map(PathBuf::from).collect(),
            rescan: BTreeSet::new(),
        }
    }

    fn rescan() -> Touched {
        Touched {
            paths: BTreeSet::new(),
            rescan: [PathBuf::new()].into(),
        }
    }

    fn sorted_events(batch: &WatchBatch) -> Vec<String> {
        let mut out: Vec<String> = batch.events.iter().map(render).collect();
        out.sort();
        out
    }

    fn folder_respelled(old: &str, new: &str) {
        for batch in [vec![old, new], vec![old]] {
            let mut shadow = shadow_of(&[(old, dir(5)), (&format!("{old}/x.md"), file(1))]);
            let disk = fs_of(&[(new, dir(5)), (&format!("{new}/x.md"), file(1))]);
            let events = sorted_events(&run(&mut shadow, &touched(&batch), &disk));
            assert_eq!(
                events,
                [
                    format!("renamed {old} -> {new} dir"),
                    format!("renamed {old}/x.md -> {new}/x.md file"),
                ],
                "touched {batch:?}"
            );
            assert_eq!(shadow_map(&shadow), visible(&disk), "touched {batch:?}");
            assert!(run(&mut shadow, &rescan(), &disk).events.is_empty());
        }
    }

    #[test]
    fn a_move_onto_another_spelling_of_the_occupant_drops_the_old_spelling() {
        for (old, new) in [(".H.md", ".h.md"), ("Caf\u{e9}", "Cafe\u{301}")] {
            let mut shadow = shadow_of(&[("x.md", file(1)), (old, file(2))]);
            let disk = fs_of(&[(new, file(1))]);
            let events = sorted_events(&run(&mut shadow, &touched(&["x.md", new]), &disk));
            assert_eq!(
                events,
                [
                    format!("removed {old} file"),
                    format!("renamed x.md -> {new} file")
                ]
            );
            assert_eq!(shadow_map(&shadow), visible(&disk), "{old} -> {new}");
        }
    }

    fn sorted_paths<'a>(paths: impl Iterator<Item = &'a PathBuf>) -> Vec<String> {
        let mut out: Vec<String> = paths.map(|p| p.display().to_string()).collect();
        out.sort();
        out
    }

    #[test]
    fn the_shadow_index_offers_only_caseless_spellings_and_their_subtrees() {
        let mut shadow = shadow_of(&[
            ("A.md", file(1)),
            ("a.md", file(2)),
            ("b.md", file(3)),
            ("D", dir(4)),
            ("D/x.md", file(5)),
            ("d", dir(6)),
            ("d/y.md", file(7)),
            ("Dx.md", file(8)),
            ("D-1", file(9)),
            ("Caf\u{e9}", dir(10)),
            ("Caf\u{e9}/z.md", file(11)),
        ]);
        assert_eq!(
            sorted_paths(shadow.caseless_spellings(Path::new("a.MD"))),
            ["A.md", "a.md"]
        );
        assert_eq!(
            sorted_paths(shadow.caseless_under(Path::new("d"))),
            ["D", "D/x.md", "d", "d/y.md"]
        );
        assert_eq!(
            sorted_paths(shadow.caseless_under(Path::new("CAFE\u{301}"))),
            ["Caf\u{e9}", "Caf\u{e9}/z.md"]
        );
        assert_eq!(
            sorted_paths(shadow.caseless_under(Path::new("D/X.md"))),
            ["D/x.md"]
        );
        shadow.remove(Path::new("A.md"));
        assert_eq!(
            sorted_paths(shadow.caseless_spellings(Path::new("A.md"))),
            ["a.md"]
        );
        shadow.remove(Path::new("a.md"));
        assert_eq!(
            sorted_paths(shadow.caseless_spellings(Path::new("a.md"))),
            Vec::<String>::new()
        );
        shadow.insert(PathBuf::from("b.md"), file(12));
        assert_eq!(
            sorted_paths(shadow.caseless_spellings(Path::new("B.md"))),
            ["b.md"]
        );
        assert!(sorted_paths(shadow.paths_with(3)).is_empty());
        assert_eq!(sorted_paths(shadow.paths_with(12)), ["b.md"]);
        shadow.remove(Path::new("b.md"));
        assert!(sorted_paths(shadow.paths_with(12)).is_empty());
        assert!(sorted_paths(shadow.caseless_under(Path::new("e"))).is_empty());
    }

    #[test]
    fn a_folder_touched_or_rescanned_under_another_spelling_settles_the_entries_inside() {
        for root in ["A", "a"] {
            let walks = [
                touched(&[root]),
                Touched {
                    paths: BTreeSet::new(),
                    rescan: [PathBuf::from(root)].into(),
                },
            ];
            for batch in walks {
                let mut shadow = shadow_of(&[("a", dir(5)), ("a/b.md", file(1))]);
                let disk = fs_of(&[
                    ("a", dir(5)),
                    ("a/b.md", Meta { size: 2, ..file(1) }),
                    ("a/n.md", file(2)),
                ]);
                let events = sorted_events(&run(&mut shadow, &batch, &disk));
                assert_eq!(
                    events,
                    ["changed a/b.md file", "created a/n.md file"],
                    "{batch:?}"
                );
                assert_eq!(shadow_map(&shadow), visible(&disk), "{batch:?}");
            }
        }
    }

    #[test]
    fn on_a_case_sensitive_volume_another_case_is_another_folder() {
        let entries = |stamp: u64| {
            [
                ("a", dir(5)),
                ("a/b.md", file(1)),
                ("A", dir(6)),
                (
                    "A/c.md",
                    Meta {
                        size: stamp,
                        ..file(2)
                    },
                ),
                ("A.md", file(3)),
            ]
        };
        let mut disk = fs_of(&entries(2));
        disk.case_sensitive = true;
        for root in ["a", "a/b.md"] {
            let mut shadow = shadow_of(&entries(1));
            let quiet = Touched {
                paths: [PathBuf::from(root)].into(),
                rescan: [PathBuf::from(root)].into(),
            };
            assert!(run(&mut shadow, &quiet, &disk).events.is_empty(), "{root}");
            assert_eq!(
                shadow.get(Path::new("A/c.md")).map(|m| m.size),
                Some(1),
                "{root}"
            );
        }
        let mut shadow = shadow_of(&entries(1));
        let events = sorted_events(&run(&mut shadow, &touched(&["A"]), &disk));
        assert_eq!(events, ["changed A/c.md file"]);
        assert_eq!(shadow_map(&shadow), visible(&disk));
    }

    #[test]
    fn a_folder_touched_under_a_spelling_held_by_neither_table_walks_both_spellings() {
        let mut shadow = shadow_of(&[("Caf\u{e9}", dir(5)), ("Caf\u{e9}/b.md", file(1))]);
        let disk = fs_of(&[("cafe\u{301}", dir(5)), ("cafe\u{301}/b.md", file(1))]);
        let events = sorted_events(&run(&mut shadow, &touched(&["CAFE\u{301}"]), &disk));
        assert_eq!(
            events,
            [
                "renamed Caf\u{e9} -> cafe\u{301} dir",
                "renamed Caf\u{e9}/b.md -> cafe\u{301}/b.md file"
            ]
        );
        assert_eq!(shadow_map(&shadow), visible(&disk));
    }

    #[test]
    fn a_located_move_onto_another_spelling_of_the_occupant_drops_the_old_spelling() {
        let mut shadow = shadow_of(&[("x.md", file(1)), (".H.md", file(2))]);
        let mut disk = fs_of(&[(".h.md", file(1))]);
        disk.located = Some([(1, PathBuf::from(".h.md"))].into());
        let events = sorted_events(&run(&mut shadow, &touched(&["x.md"]), &disk));
        assert_eq!(events, ["removed .H.md file", "renamed x.md -> .h.md file"]);
        assert_eq!(shadow_map(&shadow), visible(&disk));
    }

    #[test]
    fn the_listed_spelling_of_a_touched_root_is_a_seed() {
        let nfd = "cafe\u{301}";
        let nfc = "caf\u{e9}";
        for (touched_paths, events) in [
            (
                vec!["e", nfd],
                vec!["created e dir", "renamed cafe\u{301} -> caf\u{e9} file"],
            ),
            (vec![nfd], vec!["renamed cafe\u{301} -> caf\u{e9} file"]),
        ] {
            let mut shadow = shadow_of(&[(nfd, file(11))]);
            let mut disk = fs_of(&[("e", dir(12)), ("A.md", file(11)), (nfc, file(11))]);
            disk.located = Some([(11, PathBuf::from("A.md")), (12, PathBuf::from("e"))].into());
            let batch = normalise(&mut shadow, &touched(&touched_paths), &Spelled::new(&disk));
            assert_eq!(sorted_events(&batch), events, "{touched_paths:?}");
            assert_eq!(shadow.get(Path::new(nfc)), Some(&file(11)));
            assert_eq!(shadow.get(Path::new("A.md")), None);
        }
    }

    #[test]
    fn a_folder_moved_onto_another_spelling_of_an_empty_folder_seen_destination_first() {
        let mut shadow = shadow_of(&[("d1", dir(1)), ("d1/a.md", file(3)), (".H.md", dir(2))]);
        let disk = fs_of(&[(".h.md", dir(1)), (".h.md/a.md", file(3))]);
        let events = sorted_events(&run(&mut shadow, &touched(&[".h.md"]), &disk));
        assert_eq!(
            events,
            [
                "removed .H.md dir",
                "renamed d1 -> .h.md dir",
                "renamed d1/a.md -> .h.md/a.md file"
            ]
        );
        assert_eq!(shadow_map(&shadow), visible(&disk));
    }

    #[test]
    fn case_only_folder_rename_moves_every_descendant() {
        folder_respelled("D", "d");
    }

    #[test]
    fn nfc_to_nfd_folder_rename_moves_every_descendant() {
        folder_respelled("Caf\u{e9}", "Cafe\u{301}");
        folder_respelled("Cafe\u{301}", "Caf\u{e9}");
    }

    #[test]
    fn a_path_through_a_misspelled_folder_reports_the_exact_spelling() {
        let disk = fs_of(&[("d", dir(5)), ("d/x.md", file(1))]);
        assert_eq!(
            disk.observe(Path::new("D/x.md")),
            Observed::Present {
                exact: PathBuf::from("d/x.md"),
                meta: file(1)
            }
        );
        assert_eq!(
            disk.observe(Path::new("d/X.md")),
            Observed::Present {
                exact: PathBuf::from("d/x.md"),
                meta: file(1)
            }
        );
        assert_eq!(disk.list(Path::new("D")), Err(Fail::Absent));
        assert_eq!(
            disk.list(Path::new("d")),
            Ok(vec![(PathBuf::from("d/x.md"), file(1))])
        );
    }

    #[test]
    fn a_hard_link_keeps_its_own_spelling() {
        let disk = fs_of(&[("a.md", file(1)), ("d", dir(5)), ("d/b.md", file(1))]);
        for exact in ["a.md", "d/b.md"] {
            assert_eq!(
                disk.observe(Path::new(exact)),
                Observed::Present {
                    exact: PathBuf::from(exact),
                    meta: file(1)
                }
            );
        }
        assert_eq!(
            disk.observe(Path::new("D/B.md")),
            Observed::Present {
                exact: PathBuf::from("d/b.md"),
                meta: file(1)
            }
        );
    }

    #[test]
    fn a_misspelling_resolves_to_the_one_listed_name_that_folds_alike() {
        let disk = fs_of(&[("a.md", file(1)), ("c.md", file(2)), ("e.md", file(2))]);
        for (asked, exact, meta) in [
            ("A.md", "a.md", file(1)),
            ("a.md", "a.md", file(1)),
            ("C.md", "c.md", file(2)),
            ("c.md", "c.md", file(2)),
            ("E.MD", "e.md", file(2)),
        ] {
            assert_eq!(
                disk.observe(Path::new(asked)),
                Observed::Present {
                    exact: PathBuf::from(exact),
                    meta
                },
                "{asked}"
            );
        }
        let clash = fs_of(&[("c.md", file(2)), ("C.md", file(3))]);
        for exact in ["c.md", "C.md"] {
            assert!(
                matches!(
                    clash.observe(Path::new(exact)),
                    Observed::Present { exact: e, .. } if e == Path::new(exact)
                ),
                "{exact}"
            );
        }
        assert_eq!(clash.observe(Path::new("C.MD")), Observed::Absent);
    }

    #[test]
    fn locate_answers_the_listed_spelling_of_a_path_that_holds_the_inode() {
        let mut disk = fs_of(&[
            ("a.md", file(1)),
            ("c.md", file(2)),
            ("d", dir(5)),
            ("d/x.md", file(3)),
        ]);
        for (ino, answer, located) in [
            (1, "a.md", Some("a.md")),
            (1, "A.md", Some("a.md")),
            (1, "c.md", None),
            (1, "b.md", None),
            (3, "D/X.md", Some("d/x.md")),
            (3, "d/x.md", Some("d/x.md")),
        ] {
            disk.located = Some([(ino, PathBuf::from(answer))].into());
            assert_eq!(
                disk.locate(ino),
                located.map(PathBuf::from),
                "by_ino answered {answer}"
            );
        }
        disk.located = Some(BTreeMap::new());
        assert_eq!(disk.locate(1), None);
    }

    #[test]
    fn an_entry_that_vanishes_between_lstat_and_the_listing_is_absent() {
        let entries = [
            ("a.md", file(1)),
            ("d", dir(5)),
            ("d/x.md", file(3)),
            ("d/y.md", file(4)),
        ];
        let mut disk = fs_of(&entries);
        disk.unlisted = [PathBuf::from("a.md"), PathBuf::from("d")].into();
        for gone in ["a.md", "A.md", "d", "D", "d/x.md", "D/x.md"] {
            assert_eq!(disk.observe(Path::new(gone)), Observed::Absent, "{gone}");
        }
        assert_eq!(disk.list(Path::new("d")), Err(Fail::Absent));
        assert_eq!(disk.list(Path::new("")), Ok(vec![]));
        disk.located = Some([(1, PathBuf::from("a.md"))].into());
        assert_eq!(disk.locate(1), None);
        disk.unlisted = [PathBuf::from("d/x.md")].into();
        assert_eq!(disk.observe(Path::new("d/x.md")), Observed::Absent);
        assert_eq!(
            disk.observe(Path::new("d/y.md")),
            Observed::Present {
                exact: PathBuf::from("d/y.md"),
                meta: file(4)
            }
        );
        let mut shadow = shadow_of(&entries);
        let batch = normalise(&mut shadow, &touched(&["d/x.md"]), &Spelled::new(&disk));
        assert_eq!(sorted_events(&batch), ["removed d/x.md file"]);
        assert!(batch.unreadable.is_empty(), "{batch:?}");
    }

    #[test]
    fn a_folder_that_vanishes_before_it_is_listed_is_absent() {
        use std::ffi::OsString;
        struct Gone(ModelFs);
        impl Volume for Gone {
            fn lstat(&self, rel: &Path) -> Result<Meta, Fail> {
                self.0.lstat(rel)
            }
            fn names(&self, dir: &Path) -> Result<Vec<OsString>, Fail> {
                if dir.as_os_str().is_empty() {
                    self.0.names(dir)
                } else {
                    Err(Fail::Absent)
                }
            }
            fn by_ino(&self, ino: u64) -> Option<PathBuf> {
                self.0.by_ino(ino)
            }
            fn fold(&self, rel: &Path) -> String {
                Volume::fold(&self.0, rel)
            }
        }
        let gone = Gone(fs_of(&[
            ("d", dir(5)),
            ("d/e", dir(6)),
            ("d/e/x.md", file(3)),
        ]));
        let pass = Spelled::new(&gone);
        assert_eq!(pass.observe(Path::new("d/e/x.md")), Observed::Absent);
        assert_eq!(pass.observe(Path::new("d/e")), Observed::Absent);
        assert_eq!(pass.list(Path::new("d/e")), Err(Fail::Absent));
        assert_eq!(pass.list(Path::new("d")), Err(Fail::Absent));
        assert_eq!(
            pass.observe(Path::new("d")),
            Observed::Present {
                exact: PathBuf::from("d"),
                meta: dir(5)
            }
        );
    }

    fn tree() -> Vec<(&'static str, Meta)> {
        vec![
            ("a.md", file(1)),
            ("d", dir(5)),
            ("d/b.md", file(2)),
            ("d/c.md", file(3)),
            ("d/e", dir(6)),
            ("d/e/f.md", file(4)),
            ("d/e/g.md", file(7)),
            ("h", dir(8)),
            ("h/i.md", file(9)),
        ]
    }

    fn listed_once(folders: &[&str]) -> BTreeMap<PathBuf, usize> {
        folders.iter().map(|f| (PathBuf::from(f), 1)).collect()
    }

    #[test]
    fn a_rescan_lists_each_folder_once() {
        let disk = fs_of(&tree());
        let mut shadow = Shadow::new();
        let batch = normalise(&mut shadow, &rescan(), &Spelled::new(&disk));
        assert_eq!(batch.events.len(), 9);
        assert_eq!(*disk.listings.borrow(), listed_once(&["", "d", "d/e", "h"]));
        let again = fs_of(&tree());
        let batch = normalise(&mut shadow, &rescan(), &Spelled::new(&again));
        assert_eq!(batch.events, []);
        assert_eq!(
            *again.listings.borrow(),
            listed_once(&["", "d", "d/e", "h"])
        );
    }

    #[test]
    fn a_batch_lists_each_folder_on_its_paths_once() {
        let disk = fs_of(&tree());
        let mut shadow = shadow_of(&tree());
        let paths = [
            "D/b.md",
            "d/C.md",
            "d/e/f.md",
            "D/E/g.md",
            "a.md",
            "d/e/zz.md",
        ];
        let batch = normalise(&mut shadow, &touched(&paths), &Spelled::new(&disk));
        assert_eq!(batch.events, []);
        assert_eq!(*disk.listings.borrow(), listed_once(&["", "d", "d/e"]));
    }

    #[test]
    fn each_pass_lists_afresh() {
        let mut disk = fs_of(&[("d", dir(5)), ("d/x.md", file(3))]);
        let mut shadow = shadow_of(&[("d", dir(5)), ("d/x.md", file(3))]);
        let first = normalise(&mut shadow, &touched(&["d/x.md"]), &Spelled::new(&disk));
        assert_eq!(first.events, []);
        disk.entries.remove(Path::new("d/x.md"));
        disk.entries.insert(PathBuf::from("d/X.md"), file(3));
        let second = normalise(&mut shadow, &touched(&["d/x.md"]), &Spelled::new(&disk));
        assert_eq!(sorted_events(&second), ["renamed d/x.md -> d/X.md file"]);
        assert_eq!(
            *disk.listings.borrow(),
            [(PathBuf::new(), 2), (PathBuf::from("d"), 2)].into()
        );
    }

    struct Vanishing {
        fs: ModelFs,
        gone: PathBuf,
    }

    impl Volume for Vanishing {
        fn lstat(&self, rel: &Path) -> Result<Meta, Fail> {
            self.fs.lstat(rel)
        }
        fn names(&self, dir: &Path) -> Result<Vec<std::ffi::OsString>, Fail> {
            if dir == self.gone {
                Err(Fail::Absent)
            } else {
                self.fs.names(dir)
            }
        }
        fn by_ino(&self, ino: u64) -> Option<PathBuf> {
            self.fs.by_ino(ino)
        }
        fn fold(&self, rel: &Path) -> String {
            Volume::fold(&self.fs, rel)
        }
    }

    #[test]
    fn a_vault_root_that_cannot_be_listed_keeps_the_shadow() {
        let entries = [("d", dir(5)), ("d/x.md", file(3))];
        let vanishing = Vanishing {
            fs: fs_of(&entries),
            gone: PathBuf::new(),
        };
        let mut shadow = shadow_of(&entries);
        let seen = normalise(&mut shadow, &rescan(), &Spelled::new(&vanishing));
        assert_eq!(seen.events, []);
        assert_eq!(seen.unreadable, [(PathBuf::new(), io::ErrorKind::NotFound)]);
        assert_eq!(shadow, shadow_of(&entries));
    }

    #[test]
    fn an_own_write_under_another_spelling_is_recorded_under_the_listed_spelling() {
        let disk = fs_of(&[(".H.md", file(3)), ("d", dir(5)), ("d/a.md", file(6))]);
        let mut shadow = shadow_of(&[
            ("x.md", file(3)),
            (".H.md", file(4)),
            ("d", dir(5)),
            ("d/a.md", file(6)),
        ]);
        let pass = Spelled::new(&disk);
        let mut own = Recorder::new(&mut shadow, &pass);
        own.renamed(Path::new("x.md"), Path::new(".h.md"))
            .expect("recorded under .H.md");
        own.wrote(Path::new("D/A.md"))
            .expect("recorded under d/a.md");
        assert_eq!(
            shadow,
            shadow_of(&[(".H.md", file(3)), ("d", dir(5)), ("d/a.md", file(6))])
        );
        let batch = normalise(
            &mut shadow,
            &touched(&["x.md", ".h.md", ".H.md", "D/A.md"]),
            &Spelled::new(&disk),
        );
        assert_eq!(batch.events, []);

        let disk = fs_of(&[("H", dir(5)), ("H/a.md", file(6))]);
        let mut shadow = shadow_of(&[("d1", dir(5)), ("d1/a.md", file(6)), ("H", dir(7))]);
        Recorder::new(&mut shadow, &Spelled::new(&disk))
            .renamed(Path::new("d1"), Path::new("h"))
            .expect("recorded under H");
        assert_eq!(shadow, shadow_of(&[("H", dir(5)), ("H/a.md", file(6))]));

        let disk = fs_of(&[
            (".git", dir(5)),
            (".git/config", file(6)),
            ("a.md", file(7)),
        ]);
        let mut shadow = shadow_of(&[("a.md", file(7))]);
        let pass = Spelled::new(&disk);
        let mut own = Recorder::new(&mut shadow, &pass);
        for spelled in [".GIT/config", ".Git/config"] {
            assert!(
                matches!(
                    own.wrote(Path::new(spelled)),
                    Err(WatchError::NotInVault(p)) if p == Path::new(".git/config")
                ),
                "{spelled}"
            );
            assert!(
                matches!(
                    own.renamed(Path::new("a.md"), Path::new(spelled)),
                    Err(WatchError::NotInVault(p)) if p == Path::new(".git/config")
                ),
                "{spelled}"
            );
        }
        assert_eq!(shadow, shadow_of(&[("a.md", file(7))]));
    }

    #[test]
    fn a_folder_that_vanishes_between_lstat_and_its_listing_is_gone_not_unreadable() {
        let entries = [("d", dir(5)), ("d/x.md", file(3))];
        let vanishing = Vanishing {
            fs: fs_of(&entries),
            gone: PathBuf::from("d"),
        };
        for batch in [
            touched(&["d"]),
            touched(&["d/x.md"]),
            touched(&["D"]),
            rescan(),
        ] {
            let mut shadow = Shadow::new();
            let seen = normalise(&mut shadow, &batch, &Spelled::new(&vanishing));
            assert!(seen.unreadable.is_empty(), "{batch:?} {seen:?}");
            assert_eq!(seen.events, [], "{batch:?}");
            assert_eq!(shadow, Shadow::new(), "{batch:?}");
        }
        for batch in [touched(&["d"]), touched(&["D"]), rescan()] {
            let mut shadow = shadow_of(&entries);
            let seen = normalise(&mut shadow, &batch, &Spelled::new(&vanishing));
            assert!(seen.unreadable.is_empty(), "{batch:?} {seen:?}");
            assert_eq!(
                sorted_events(&seen),
                ["removed d dir", "removed d/x.md file"],
                "{batch:?}"
            );
            assert_eq!(shadow, Shadow::new(), "{batch:?}");
        }
        let mut shadow = shadow_of(&entries);
        let seen = normalise(
            &mut shadow,
            &touched(&["d/x.md"]),
            &Spelled::new(&vanishing),
        );
        assert!(seen.unreadable.is_empty(), "{seen:?}");
        assert_eq!(sorted_events(&seen), ["removed d/x.md file"]);
        assert_eq!(shadow, shadow_of(&[("d", dir(5))]));
    }

    #[test]
    fn a_folder_walked_after_its_names_were_needed_is_listed_once() {
        let disk = fs_of(&[("d", dir(6)), ("d/x.md", file(3)), ("d/y.md", file(4))]);
        let mut shadow = shadow_of(&[("d", dir(5)), ("d/x.md", file(3))]);
        let batch = normalise(&mut shadow, &touched(&["d/x.md"]), &Spelled::new(&disk));
        assert_eq!(
            sorted_events(&batch),
            ["changed d dir", "created d/y.md file"]
        );
        assert_eq!(*disk.listings.borrow(), listed_once(&["", "d"]));
    }

    #[test]
    fn an_unreadable_folder_does_not_pull_its_old_subtree_into_scope() {
        struct Sealed;
        impl FsView for Sealed {
            fn fold(&self, rel: &Path) -> String {
                rel.to_string_lossy().into_owned()
            }

            fn observe(&self, rel: &Path) -> Observed {
                match rel.to_str() {
                    Some("X" | "X/f" | "X/g") => {
                        Observed::Unreadable(io::ErrorKind::PermissionDenied)
                    }
                    Some("Y") => Observed::Present {
                        exact: rel.into(),
                        meta: dir(2),
                    },
                    Some("Y/f") => Observed::Present {
                        exact: rel.into(),
                        meta: file(5),
                    },
                    _ => Observed::Absent,
                }
            }
            fn list(&self, _dir: &Path) -> Result<Vec<(PathBuf, Meta)>, Fail> {
                Err(Fail::Unreadable(io::ErrorKind::PermissionDenied))
            }
            fn locate(&self, ino: u64) -> Option<PathBuf> {
                (ino == 5).then(|| PathBuf::from("Y/f"))
            }
        }
        let before = shadow_of(&[("X", dir(1)), ("X/f", file(5)), ("Y", dir(2))]);
        let mut shadow = before.clone();
        let batch = normalise(&mut shadow, &touched(&["X/g"]), &Sealed);
        assert_eq!(batch.events, []);
        assert_eq!(
            batch.unreadable,
            vec![
                (PathBuf::from("X"), io::ErrorKind::PermissionDenied),
                (PathBuf::from("X/g"), io::ErrorKind::PermissionDenied)
            ]
        );
        assert_eq!(shadow, before);
    }
    #[test]
    fn an_own_write_through_a_stale_spelling_keeps_the_stored_spelling() {
        for now in [Meta { size: 9, ..file(3) }, Meta { size: 9, ..file(9) }] {
            for spelled in ["A.md", "a.md", "A.MD"] {
                let disk = fs_of(&[("a.md", now)]);
                let mut shadow = shadow_of(&[("A.md", file(3))]);
                Recorder::new(&mut shadow, &Spelled::new(&disk))
                    .wrote(Path::new(spelled))
                    .expect("recorded under A.md");
                assert_eq!(shadow, shadow_of(&[("A.md", now)]), "{spelled} {now:?}");
                let batch = normalise(
                    &mut shadow,
                    &touched(&["A.md", "a.md"]),
                    &Spelled::new(&disk),
                );
                assert_eq!(
                    sorted_events(&batch),
                    ["renamed A.md -> a.md file"],
                    "{spelled} {now:?}"
                );
                assert_eq!(shadow, shadow_of(&[("a.md", now)]));
            }
        }
    }

    #[test]
    fn an_own_rename_onto_a_stale_spelling_of_the_occupant_keeps_the_stored_spelling() {
        let disk = fs_of(&[("a.md", file(3))]);
        let mut shadow = shadow_of(&[("x.md", file(3)), ("A.md", file(4))]);
        Recorder::new(&mut shadow, &Spelled::new(&disk))
            .renamed(Path::new("x.md"), Path::new("A.md"))
            .expect("recorded under A.md");
        assert_eq!(shadow, shadow_of(&[("A.md", file(3))]));
        let batch = normalise(
            &mut shadow,
            &touched(&["x.md", "A.md", "a.md"]),
            &Spelled::new(&disk),
        );
        assert_eq!(sorted_events(&batch), ["renamed A.md -> a.md file"]);
    }

    #[test]
    fn an_own_rename_or_removal_through_a_misspelled_source_drops_the_stored_spelling() {
        let disk = fs_of(&[("y.md", file(3))]);
        let mut shadow = shadow_of(&[("x.md", file(3))]);
        Recorder::new(&mut shadow, &Spelled::new(&disk))
            .renamed(Path::new("X.md"), Path::new("y.md"))
            .expect("recorded");
        assert_eq!(shadow, shadow_of(&[("y.md", file(3))]));
        let batch = normalise(
            &mut shadow,
            &touched(&["x.md", "X.md", "y.md"]),
            &Spelled::new(&disk),
        );
        assert_eq!(batch.events, []);

        let disk = fs_of(&[("y.md", file(4))]);
        let mut shadow = shadow_of(&[("x.md", file(3)), ("y.md", file(4))]);
        Recorder::new(&mut shadow, &Spelled::new(&disk))
            .removed(Path::new("X.md"))
            .expect("recorded");
        assert_eq!(shadow, shadow_of(&[("y.md", file(4))]));
        let batch = normalise(
            &mut shadow,
            &touched(&["x.md", "X.md"]),
            &Spelled::new(&disk),
        );
        assert_eq!(batch.events, []);
    }

    #[test]
    fn own_writes_under_a_respelled_folder_keep_one_spelling_per_folded_path() {
        let disk = fs_of(&[("d", dir(5)), ("d/x.md", file(3)), ("d/y.md", file(4))]);
        let mut shadow = shadow_of(&[("D", dir(5)), ("D/x.md", file(3))]);
        Recorder::new(&mut shadow, &Spelled::new(&disk))
            .wrote(Path::new("D/y.md"))
            .expect("recorded under the listed spelling");
        let mixed = shadow_of(&[("D", dir(5)), ("D/x.md", file(3)), ("d/y.md", file(4))]);
        assert_eq!(shadow, mixed);

        let batch = normalise(
            &mut shadow,
            &touched(&["D", "d", "D/y.md", "d/y.md"]),
            &Spelled::new(&disk),
        );
        assert_eq!(
            sorted_events(&batch),
            ["renamed D -> d dir", "renamed D/x.md -> d/x.md file"]
        );
        assert_eq!(
            shadow,
            shadow_of(&[("d", dir(5)), ("d/x.md", file(3)), ("d/y.md", file(4))])
        );

        let disk = fs_of(&[]);
        let mut shadow = mixed.clone();
        Recorder::new(&mut shadow, &Spelled::new(&disk))
            .removed(Path::new("D"))
            .expect("recorded");
        assert_eq!(shadow, Shadow::new());
        let batch = normalise(
            &mut shadow,
            &touched(&["D", "d", "D/x.md", "d/x.md", "d/y.md"]),
            &Spelled::new(&disk),
        );
        assert_eq!(batch.events, []);

        let disk = fs_of(&[("e", dir(5)), ("e/x.md", file(3)), ("e/y.md", file(4))]);
        let mut shadow = mixed.clone();
        Recorder::new(&mut shadow, &Spelled::new(&disk))
            .renamed(Path::new("d"), Path::new("e"))
            .expect("recorded");
        assert_eq!(
            shadow,
            shadow_of(&[("e", dir(5)), ("e/x.md", file(3)), ("e/y.md", file(4))])
        );
        let batch = normalise(
            &mut shadow,
            &touched(&["D", "d", "e", "D/x.md", "d/y.md"]),
            &Spelled::new(&disk),
        );
        assert_eq!(batch.events, []);
    }

    #[test]
    fn own_writes_refuse_to_pick_between_two_stored_spellings_of_one_name() {
        let disk = fs_of(&[("a.md", file(3)), ("b.md", file(5))]);
        let ambiguous = shadow_of(&[("A.md", file(3)), ("a.md", file(4)), ("b.md", file(5))]);
        let mut shadow = ambiguous.clone();
        let pass = Spelled::new(&disk);
        let mut own = Recorder::new(&mut shadow, &pass);
        let refused = |result: Result<(), WatchError>, name: &str| {
            assert!(
                matches!(&result, Err(WatchError::AmbiguousSpelling(p)) if p == Path::new(name)),
                "{name}: {result:?}"
            );
        };
        refused(own.wrote(Path::new("a.md")), "a.md");
        refused(own.renamed(Path::new("A.md"), Path::new("b.md")), "A.md");
        refused(own.renamed(Path::new("b.md"), Path::new("A.MD")), "a.md");
        refused(own.removed(Path::new("a.MD")), "a.MD");
        assert_eq!(shadow, ambiguous);
    }

    struct SealedRoot(ModelFs);

    impl Volume for SealedRoot {
        fn lstat(&self, rel: &Path) -> Result<Meta, Fail> {
            self.0.lstat(rel)
        }
        fn names(&self, dir: &Path) -> Result<Vec<std::ffi::OsString>, Fail> {
            if dir.as_os_str().is_empty() {
                Err(Fail::Unreadable(io::ErrorKind::PermissionDenied))
            } else {
                self.0.names(dir)
            }
        }
        fn by_ino(&self, ino: u64) -> Option<PathBuf> {
            self.0.by_ino(ino)
        }
        fn fold(&self, rel: &Path) -> String {
            Volume::fold(&self.0, rel)
        }
    }

    #[test]
    fn a_batch_under_a_root_that_cannot_be_listed_reports_nothing_and_keeps_the_shadow() {
        let entries = [("a.md", file(3)), ("b.md", file(4)), ("d", dir(5))];
        let gone = Vanishing {
            fs: fs_of(&[]),
            gone: PathBuf::new(),
        };
        let sealed = SealedRoot(fs_of(&entries));
        let batches = [
            touched(&["a.md"]),
            touched(&["a.md", "b.md", "d"]),
            rescan(),
            Touched {
                paths: BTreeSet::new(),
                rescan: [PathBuf::from("d")].into(),
            },
        ];
        for batch in &batches {
            let mut shadow = shadow_of(&entries);
            assert_eq!(
                normalise_under_root(&mut shadow, batch, &Spelled::new(&gone)),
                Err(Fail::Absent),
                "{batch:?}"
            );
            assert_eq!(shadow, shadow_of(&entries), "{batch:?}");
            assert_eq!(
                normalise_under_root(&mut shadow, batch, &Spelled::new(&sealed)),
                Err(Fail::Unreadable(io::ErrorKind::PermissionDenied)),
                "{batch:?}"
            );
            assert_eq!(shadow, shadow_of(&entries), "{batch:?}");
        }
        let disk = fs_of(&[("b.md", file(4)), ("d", dir(5))]);
        for batch in &batches {
            let mut guarded = shadow_of(&entries);
            let mut plain = shadow_of(&entries);
            assert_eq!(
                normalise_under_root(&mut guarded, batch, &Spelled::new(&disk)),
                Ok(normalise(&mut plain, batch, &Spelled::new(&disk))),
                "{batch:?}"
            );
            assert_eq!(guarded, plain, "{batch:?}");
        }
        let mut shadow = shadow_of(&entries);
        let batch = normalise_under_root(&mut shadow, &touched(&["a.md"]), &Spelled::new(&disk));
        assert_eq!(
            batch.map(|b| sorted_events(&b)),
            Ok(vec!["removed a.md file".to_owned()])
        );
    }
}

mod apply {
    use super::*;

    fn item(path: &str) -> Item {
        Item::new(Path::new(path), Kind::File)
    }

    fn renamed(from: &str, to: &str) -> WatchEvent {
        WatchEvent::Renamed {
            from: item(from),
            to: item(to),
            content_changed: false,
        }
    }

    fn map(entries: &[(&str, u32)]) -> BTreeMap<PathBuf, u32> {
        entries
            .iter()
            .map(|(p, v)| (PathBuf::from(p), *v))
            .collect()
    }

    fn batch(events: Vec<WatchEvent>) -> WatchBatch {
        WatchBatch {
            events,
            ..WatchBatch::default()
        }
    }

    #[test]
    fn a_swap_moves_both_values_at_once() {
        let mut m = map(&[("a.md", 1), ("b.md", 2)]);
        batch(vec![renamed("a.md", "b.md"), renamed("b.md", "a.md")])
            .apply(&mut m, |_| 0)
            .expect("a swap applies");
        assert_eq!(m, map(&[("a.md", 2), ("b.md", 1)]));
    }

    #[test]
    fn a_chain_moves_every_value_one_step() {
        let mut m = map(&[("a.md", 1), ("b.md", 2)]);
        batch(vec![renamed("a.md", "b.md"), renamed("b.md", "c.md")])
            .apply(&mut m, |_| 0)
            .expect("a chain applies");
        assert_eq!(m, map(&[("b.md", 1), ("c.md", 2)]));
    }

    #[test]
    fn removed_created_and_changed_apply_after_the_moves() {
        let mut m = map(&[("a.md", 1), ("b.md", 2), ("c.md", 3)]);
        batch(vec![
            WatchEvent::Removed { was: item("a.md") },
            renamed("b.md", "a.md"),
            WatchEvent::Created { now: item("b.md") },
            WatchEvent::Changed { now: item("c.md") },
            WatchEvent::Changed { now: item("a.md") },
        ])
        .apply(&mut m, |i| if i.path == Path::new("b.md") { 7 } else { 9 })
        .expect("applies");
        assert_eq!(m, map(&[("a.md", 9), ("b.md", 7), ("c.md", 9)]));
    }

    #[test]
    fn a_batch_that_does_not_fit_is_rejected_and_leaves_the_map_alone() {
        let start = map(&[("a.md", 1), ("b.md", 2)]);
        let cases = [
            (vec![WatchEvent::Removed { was: item("z.md") }], "z.md"),
            (
                vec![
                    WatchEvent::Removed { was: item("a.md") },
                    renamed("a.md", "c.md"),
                ],
                "a.md",
            ),
            (vec![WatchEvent::Created { now: item("b.md") }], "b.md"),
            (vec![renamed("a.md", "b.md")], "b.md"),
            (
                vec![
                    WatchEvent::Created { now: item("c.md") },
                    renamed("a.md", "c.md"),
                ],
                "c.md",
            ),
            (vec![WatchEvent::Changed { now: item("z.md") }], "z.md"),
            (
                vec![
                    WatchEvent::Removed { was: item("a.md") },
                    WatchEvent::Changed { now: item("a.md") },
                ],
                "a.md",
            ),
            (
                vec![
                    WatchEvent::Changed { now: item("a.md") },
                    WatchEvent::Changed { now: item("a.md") },
                ],
                "a.md",
            ),
        ];
        for (events, bad) in cases {
            let mut m = start.clone();
            match batch(events.clone()).apply(&mut m, |_| 0) {
                Err(WatchError::NotApplicable(p)) => {
                    assert_eq!(p, Path::new(bad), "{events:?}")
                }
                other => panic!("{events:?} gave {other:?}"),
            }
            assert_eq!(m, start, "{events:?}");
        }
        let mut m = start.clone();
        batch(vec![
            WatchEvent::Removed { was: item("a.md") },
            WatchEvent::Created { now: item("a.md") },
        ])
        .apply(&mut m, |_| 5)
        .expect("a path may be removed and created in the same batch");
        assert_eq!(m, map(&[("a.md", 5), ("b.md", 2)]));
    }
}

mod model {
    use super::*;

    const NAMES: [&str; 7] = ["a.md", "b.md", "c.md", "d1", "d2", ".h.md", "caf\u{e9}"];

    #[derive(Debug, Clone)]
    pub enum Op {
        CreateFile(usize, usize),
        Write(usize),
        Remove(usize),
        Rename(usize, usize, usize),
        Mkdir(usize, usize),
        Symlink(usize, usize),
        HardLink(usize, usize, usize),
        MoveOut(usize),
        MoveIn(usize, usize),
        CaseRename(usize),
    }

    #[derive(Debug, Clone)]
    pub enum Step {
        Op(Op),
        Flush(usize),
        Overflow,
    }

    pub fn op() -> impl Strategy<Value = Op> {
        let i = || 0usize..64;
        let n = || 0usize..NAMES.len();
        prop_oneof![
            (i(), n()).prop_map(|(d, n)| Op::CreateFile(d, n)),
            i().prop_map(Op::Write),
            i().prop_map(Op::Remove),
            (i(), i(), n()).prop_map(|(p, d, n)| Op::Rename(p, d, n)),
            (i(), n()).prop_map(|(d, n)| Op::Mkdir(d, n)),
            (i(), n()).prop_map(|(d, n)| Op::Symlink(d, n)),
            (i(), i(), n()).prop_map(|(p, d, n)| Op::HardLink(p, d, n)),
            i().prop_map(Op::MoveOut),
            (i(), n()).prop_map(|(d, n)| Op::MoveIn(d, n)),
            i().prop_map(Op::CaseRename),
        ]
    }

    pub fn step() -> impl Strategy<Value = Step> {
        prop_oneof![
            6 => op().prop_map(Step::Op),
            2 => (0usize..6).prop_map(Step::Flush),
            1 => Just(Step::Overflow),
        ]
    }

    pub fn respelled(path: &Path) -> PathBuf {
        let name = path
            .file_name()
            .map(|s| s.to_string_lossy().into_owned())
            .unwrap_or_default();
        let composed: String = name.nfc().collect();
        let flipped: String = if !name.is_ascii() {
            if composed == name {
                name.nfd().collect()
            } else {
                composed
            }
        } else {
            name.chars()
                .enumerate()
                .map(|(i, c)| {
                    if i == 0 || (i == 1 && name.starts_with('.')) {
                        if c.is_lowercase() {
                            c.to_ascii_uppercase()
                        } else {
                            c.to_ascii_lowercase()
                        }
                    } else {
                        c
                    }
                })
                .collect()
        };
        path.with_file_name(flipped)
    }

    pub fn folder_world(volfs: bool, setup: &[Op]) -> World {
        let mut world = World::new(volfs);
        let fixture = [Op::MoveIn(0, 3), Op::Mkdir(1, 4), Op::Symlink(1, 2)];
        for op in fixture.iter().chain(setup) {
            world.apply(op);
        }
        if !world.fs.entries.values().any(|m| m.kind == Kind::Dir) {
            if let Some((exact, _)) = world.fs.find(Path::new(NAMES[3])) {
                let index = world.fs.entries.keys().position(|p| *p == exact);
                world.apply(&Op::Remove(index.expect("found entries are listed")));
            }
            for op in &fixture {
                world.apply(op);
            }
        }
        world.pending.clear();
        world
    }

    pub fn folder_renames(world: &World) -> Vec<(PathBuf, PathBuf)> {
        let dirs: Vec<(PathBuf, u64)> = world
            .fs
            .entries
            .iter()
            .filter(|(_, m)| m.kind == Kind::Dir)
            .map(|(p, m)| (p.clone(), m.ino))
            .collect();
        let parents: Vec<PathBuf> = std::iter::once(PathBuf::new())
            .chain(dirs.iter().map(|(p, _)| p.clone()))
            .collect();
        let mut out = BTreeSet::new();
        for (from, ino) in &dirs {
            let targets = parents
                .iter()
                .flat_map(|parent| NAMES[..6].iter().map(move |n| parent.join(n)))
                .flat_map(|to| [respelled(&to), to])
                .chain(std::iter::once(respelled(from)));
            for to in targets {
                let mut trial = world.clone();
                trial.rename(from, &to);
                let landed = trial
                    .fs
                    .entries
                    .iter()
                    .find(|(_, m)| m.ino == *ino)
                    .map(|(p, _)| p);
                if landed != Some(from) && !trial.pending.is_empty() {
                    out.insert((from.clone(), to));
                }
            }
        }
        out.into_iter().collect()
    }

    pub fn folder_rename() -> impl Strategy<Value = (bool, Vec<Op>, usize)> {
        (any::<bool>(), prop::collection::vec(op(), 0..16)).prop_flat_map(|(volfs, setup)| {
            let count = folder_renames(&folder_world(volfs, &setup)).len();
            assert!(count > 0, "every folder can be respelled in place");
            (Just(volfs), Just(setup), 0..count)
        })
    }

    #[derive(Clone)]
    pub struct World {
        pub fs: ModelFs,
        next_ino: u64,
        clock: i128,
        pub pending: Vec<PathBuf>,
        pub rescan: bool,
    }

    impl World {
        pub fn new(volfs: bool) -> World {
            World {
                fs: ModelFs {
                    volfs,
                    ..ModelFs::default()
                },
                next_ino: 100,
                clock: 1,
                pending: Vec::new(),
                rescan: false,
            }
        }

        fn tick(&mut self) -> i128 {
            self.clock += 1;
            self.clock
        }

        fn fresh(&mut self, kind: Kind) -> Meta {
            self.next_ino += 1;
            let t = self.tick();
            Meta {
                ino: self.next_ino,
                kind,
                size: 0,
                mtime_ns: t,
                ctime_ns: t,
            }
        }

        fn pick(&self, i: usize) -> Option<PathBuf> {
            let all: Vec<&PathBuf> = self.fs.entries.keys().collect();
            if all.is_empty() {
                None
            } else {
                Some(all[i % all.len()].clone())
            }
        }

        fn pick_dir(&self, i: usize) -> PathBuf {
            let dirs: Vec<PathBuf> = std::iter::once(PathBuf::new())
                .chain(
                    self.fs
                        .entries
                        .iter()
                        .filter(|(_, m)| m.kind == Kind::Dir)
                        .map(|(p, _)| p.clone()),
                )
                .collect();
            dirs[i % dirs.len()].clone()
        }

        fn touch(&mut self, path: &Path) {
            self.pending.push(path.to_path_buf());
        }

        fn subtree(&self, path: &Path) -> Vec<PathBuf> {
            self.fs
                .entries
                .keys()
                .filter(|p| p.starts_with(path))
                .cloned()
                .collect()
        }

        fn touch_ino(&mut self, ino: u64, meta: Meta) {
            for m in self.fs.entries.values_mut().filter(|m| m.ino == ino) {
                *m = meta;
            }
        }

        pub fn apply(&mut self, op: &Op) {
            match *op {
                Op::CreateFile(d, n) => {
                    let target = self.pick_dir(d).join(NAMES[n]);
                    match self.fs.find(&target) {
                        Some((exact, m)) if m.kind == Kind::File => {
                            let t = self.tick();
                            self.touch_ino(
                                m.ino,
                                Meta {
                                    size: m.size + 1,
                                    mtime_ns: t,
                                    ctime_ns: t,
                                    ..m
                                },
                            );
                            self.touch(&exact);
                        }
                        Some(_) => {}
                        None => {
                            let meta = self.fresh(Kind::File);
                            self.fs.entries.insert(target.clone(), meta);
                            self.touch(&target);
                        }
                    }
                }
                Op::Write(p) => {
                    if let Some(path) = self.pick(p)
                        && let Some(m) = self.fs.entries.get(&path).copied()
                        && m.kind == Kind::File
                    {
                        let t = self.tick();
                        self.touch_ino(
                            m.ino,
                            Meta {
                                size: m.size + 1,
                                mtime_ns: t,
                                ctime_ns: t,
                                ..m
                            },
                        );
                        self.touch(&path);
                    }
                }
                Op::Remove(p) => {
                    if let Some(path) = self.pick(p) {
                        for gone in self.subtree(&path).into_iter().rev() {
                            self.fs.entries.remove(&gone);
                            self.touch(&gone);
                        }
                    }
                }
                Op::MoveOut(p) => {
                    if let Some(path) = self.pick(p) {
                        for gone in self.subtree(&path) {
                            self.fs.entries.remove(&gone);
                        }
                        self.touch(&path);
                    }
                }
                Op::Rename(p, d, n) => {
                    if let Some(from) = self.pick(p) {
                        let to = self.pick_dir(d).join(NAMES[n]);
                        self.rename(&from, &to);
                    }
                }
                Op::CaseRename(p) => {
                    if let Some(from) = self.pick(p) {
                        let to = respelled(&from);
                        self.rename(&from, &to);
                    }
                }
                Op::Mkdir(d, n) => {
                    let target = self.pick_dir(d).join(NAMES[n]);
                    if self.fs.find(&target).is_none() {
                        let meta = self.fresh(Kind::Dir);
                        self.fs.entries.insert(target.clone(), meta);
                        self.touch(&target);
                    }
                }
                Op::Symlink(d, n) => {
                    let target = self.pick_dir(d).join(NAMES[n]);
                    if self.fs.find(&target).is_none() {
                        let meta = self.fresh(Kind::Symlink);
                        self.fs.entries.insert(target.clone(), meta);
                        self.touch(&target);
                    }
                }
                Op::HardLink(p, d, n) => {
                    let target = self.pick_dir(d).join(NAMES[n]);
                    if let Some(path) = self.pick(p)
                        && let Some(m) = self.fs.entries.get(&path).copied()
                        && m.kind == Kind::File
                        && self.fs.find(&target).is_none()
                    {
                        let t = self.tick();
                        let linked = Meta { ctime_ns: t, ..m };
                        let links: Vec<PathBuf> = self
                            .fs
                            .entries
                            .iter()
                            .filter(|(_, x)| x.ino == m.ino)
                            .map(|(p, _)| p.clone())
                            .collect();
                        self.touch_ino(m.ino, linked);
                        self.fs.entries.insert(target.clone(), linked);
                        for link in links {
                            self.touch(&link);
                        }
                        self.touch(&target);
                    }
                }
                Op::MoveIn(d, n) => {
                    let target = self.pick_dir(d).join(NAMES[n]);
                    if self.fs.find(&target).is_none() {
                        let top = self.fresh(Kind::Dir);
                        let a = self.fresh(Kind::File);
                        let b = self.fresh(Kind::File);
                        self.fs.entries.insert(target.clone(), top);
                        self.fs.entries.insert(target.join("a.md"), a);
                        self.fs.entries.insert(target.join("b.md"), b);
                        self.touch(&target);
                    }
                }
            }
        }

        pub fn rename(&mut self, from: &Path, to: &Path) {
            let (folded_to, folded_from) = (fold(to), fold(from));
            if folded_to != folded_from && folded_to.starts_with(&format!("{folded_from}/")) {
                return;
            }
            let Some(moving) = self.fs.entries.get(from).copied() else {
                return;
            };
            let existing = self.fs.find(to);
            if let Some((exact, m)) = &existing
                && m.ino == moving.ino
                && exact != from
            {
                return;
            }
            if let Some((exact, m)) = &existing
                && m.ino != moving.ino
            {
                let empty_dir = m.kind == Kind::Dir
                    && !self
                        .fs
                        .entries
                        .keys()
                        .any(|p| p.parent() == Some(exact.as_path()));
                if (m.kind == Kind::Dir || moving.kind == Kind::Dir)
                    && !(empty_dir && moving.kind == Kind::Dir)
                {
                    return;
                }
                self.fs.entries.remove(exact);
                self.touch(exact);
            }
            let t = self.tick();
            let moved: Vec<(PathBuf, Meta)> = self
                .subtree(from)
                .into_iter()
                .filter_map(|p| {
                    let m = self.fs.entries.remove(&p)?;
                    let suffix = p.strip_prefix(from).ok()?.to_path_buf();
                    if suffix.as_os_str().is_empty() {
                        Some((to.to_path_buf(), Meta { ctime_ns: t, ..m }))
                    } else {
                        Some((to.join(suffix), m))
                    }
                })
                .collect();
            self.fs.entries.extend(moved);
            self.touch(from);
            self.touch(to);
        }

        pub fn take(&mut self, k: usize) -> Touched {
            let k = k.min(self.pending.len());
            let paths = self.pending.drain(..k).collect();
            let rescan = if std::mem::take(&mut self.rescan) {
                [PathBuf::new()].into()
            } else {
                BTreeSet::new()
            };
            Touched { paths, rescan }
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 512, ..ProptestConfig::default() })]

    #[test]
    fn events_explain_every_batch_and_the_shadow_converges(
        volfs in any::<bool>(),
        setup in prop::collection::vec(model::op(), 0..12),
        steps in prop::collection::vec(model::step(), 0..40),
    ) {
        let mut world = model::World::new(volfs);
        for op in &setup {
            world.apply(op);
        }
        world.pending.clear();
        let mut shadow: Shadow = visible(&world.fs).into_iter().collect();
        for step in &steps {
            match step {
                model::Step::Op(op) => world.apply(op),
                model::Step::Flush(k) => {
                    let touched = world.take(*k);
                    run(&mut shadow, &touched, &world.fs);
                }
                model::Step::Overflow => {
                    world.pending.clear();
                    world.rescan = true;
                }
            }
        }
        let rest = world.pending.len();
        let touched = world.take(rest);
        run(&mut shadow, &touched, &world.fs);
        prop_assert_eq!(shadow_map(&shadow), visible(&world.fs));
    }

    #[test]
    fn a_rename_seen_in_one_batch_is_always_reported_as_a_rename(
        setup in prop::collection::vec(model::op(), 1..16),
        pick in 0usize..64,
        dest in 0usize..64,
        name in 0usize..6,
        split in any::<bool>(),
    ) {
        let mut world = model::World::new(true);
        for op in &setup {
            world.apply(op);
        }
        world.pending.clear();
        let mut shadow: Shadow = visible(&world.fs).into_iter().collect();
        let before = shadow.clone();
        world.apply(&model::Op::Rename(pick, dest, name));
        let pending = world.pending.clone();
        let mut seen = Vec::new();
        if split {
            for path in pending {
                let batch = run(&mut shadow, &Touched { paths: [path].into(), rescan: BTreeSet::new() }, &world.fs);
                seen.extend(batch.events);
            }
        } else {
            let batch = run(&mut shadow, &Touched { paths: pending.into_iter().collect(), rescan: BTreeSet::new() }, &world.fs);
            seen.extend(batch.events);
        }
        prop_assert_eq!(shadow_map(&shadow), visible(&world.fs));
        for (path, meta) in before.iter() {
            let now: Vec<&PathBuf> = world.fs.entries.iter().filter(|(_, m)| m.ino == meta.ino).map(|(p, _)| p).collect();
            if let [to] = now.as_slice()
                && *to != path
                && before.paths_with(meta.ino).count() == 1
                && before.iter().all(|(p, _)| fold(p) != fold(to))
            {
                let found = seen.iter().any(|e| matches!(e, WatchEvent::Renamed { from, to: t, .. } if &from.path == path && &t.path == *to));
                prop_assert!(found, "{} -> {} not reported as a rename: {:?}", path.display(), to.display(), seen);
            }
        }
    }

    #[test]
    fn walking_maximal_touched_folders_equals_walking_every_touched_folder(
        volfs in any::<bool>(),
        setup in prop::collection::vec(model::op(), 0..12),
        ops in prop::collection::vec(model::op(), 1..8),
    ) {
        let mut world = model::World::new(volfs);
        for op in &setup {
            world.apply(op);
        }
        world.pending.clear();
        let shadow: Shadow = visible(&world.fs).into_iter().collect();
        for op in &ops {
            world.apply(op);
        }
        let n = world.pending.len();
        let touched = world.take(n);
        let mut expanded = touched.clone();
        for t in &touched.paths {
            expanded.paths.extend(shadow.descendants(t));
            expanded.paths.extend(world.fs.entries.keys().filter(|p| p.starts_with(t) && *p != t).cloned());
        }
        let mut a = shadow.clone();
        let mut b = shadow.clone();
        let mut ea: Vec<String> = normalise(&mut a, &touched, &world.fs).events.iter().map(render).collect();
        let mut eb: Vec<String> = normalise(&mut b, &expanded, &world.fs).events.iter().map(render).collect();
        ea.sort();
        eb.sort();
        prop_assert_eq!(ea, eb);
        prop_assert_eq!(shadow_map(&a), shadow_map(&b));
    }
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 512, ..ProptestConfig::default() })]

    #[test]
    fn a_folder_rename_seen_destination_first_moves_every_entry_inside_it(
        (volfs, setup, choice) in model::folder_rename(),
    ) {
        let mut world = model::folder_world(volfs, &setup);
        let (from, target) = model::folder_renames(&world).swap_remove(choice);
        let moving = world.fs.entries[&from];
        let mut shadow: Shadow = visible(&world.fs).into_iter().collect();
        let before = shadow.clone();
        world.rename(&from, &target);
        let to = world.fs.entries.iter().find(|(_, m)| m.ino == moving.ino).map(|(p, _)| p.clone()).expect("the folder still exists");
        let first = run(&mut shadow, &Touched { paths: [to.clone()].into(), rescan: BTreeSet::new() }, &world.fs);
        let moved = |p: &Path| p.starts_with(&from) || p.starts_with(&to);
        let settled = |m: BTreeMap<PathBuf, Meta>| m.into_iter().filter(|(p, _)| moved(p) || fold(p) == fold(&to)).collect::<BTreeMap<_, _>>();
        prop_assert_eq!(settled(shadow_map(&shadow)), settled(visible(&world.fs)));
        let rest = run(&mut shadow, &Touched { paths: world.pending.iter().cloned().collect(), rescan: BTreeSet::new() }, &world.fs);
        for e in &rest.events {
            let (pre, post) = subjects(e);
            prop_assert!(!pre.is_some_and(moved) && !post.is_some_and(moved), "the source batch reported {:?}", rest.events);
        }
        prop_assert_eq!(shadow_map(&shadow), visible(&world.fs));
        for (path, meta) in before.iter() {
            let Ok(suffix) = path.strip_prefix(&from) else { continue };
            let target = to.join(suffix);
            if suffix.as_os_str().is_empty()
                || is_ignored(path)
                || before.paths_with(meta.ino).count() != 1
                || world.fs.entries.values().filter(|m| m.ino == meta.ino).count() != 1
                || world.fs.entries.get(&target).map(|m| m.ino) != Some(meta.ino)
            {
                continue;
            }
            let renamed = first.events.iter().any(|e| matches!(e, WatchEvent::Renamed { from: f, to: t, .. } if f.path == *path && t.path == target));
            prop_assert!(renamed, "{} -> {} not reported as a rename: {:?}", path.display(), target.display(), first.events);
            for e in &first.events {
                let created = matches!(e, WatchEvent::Created { now } if now.path == target);
                let removed = matches!(e, WatchEvent::Removed { was } if was.path == *path);
                prop_assert!(!created && !removed, "{:?} in {:?}", e, first.events);
            }
        }
        if before.get(&to).is_none() && before.iter().all(|(p, _)| fold(p) != fold(&to)) {
            let renamed = first.events.iter().any(|e| matches!(e, WatchEvent::Renamed { from: f, to: t, .. } if f.path == from && t.path == to));
            prop_assert!(renamed, "{} -> {} not reported as a rename: {:?}", from.display(), to.display(), first.events);
        }
    }
}

mod own {
    use super::*;

    const SPELLINGS: [[&str; 3]; 3] = [
        ["a.md", "A.md", "A.MD"],
        ["b.md", "B.md", "B.MD"],
        ["c.md", "C.md", "C.MD"],
    ];

    #[derive(Debug, Clone)]
    pub enum Step {
        Respell(usize, usize),
        Write(usize, usize, bool),
        Rename(usize, usize, usize, usize),
        Remove(usize, usize),
    }

    pub fn step() -> impl Strategy<Value = Step> {
        let n = || 0usize..SPELLINGS.len();
        let v = || 0usize..3;
        prop_oneof![
            2 => (n(), v()).prop_map(|(n, v)| Step::Respell(n, v)),
            3 => (n(), v(), any::<bool>()).prop_map(|(n, v, a)| Step::Write(n, v, a)),
            2 => (n(), v(), n(), v()).prop_map(|(a, va, b, vb)| Step::Rename(a, va, b, vb)),
            1 => (n(), v()).prop_map(|(n, v)| Step::Remove(n, v)),
        ]
    }

    fn file(ino: u64, tick: u64) -> Meta {
        let t = i128::from(tick);
        Meta {
            ino,
            kind: Kind::File,
            size: tick,
            mtime_ns: t,
            ctime_ns: t,
        }
    }

    pub struct World {
        pub fs: ModelFs,
        pub reported: BTreeMap<usize, PathBuf>,
        clock: u64,
    }

    impl World {
        pub fn new(present: &[(usize, usize)]) -> World {
            let mut world = World {
                fs: ModelFs::default(),
                reported: BTreeMap::new(),
                clock: 0,
            };
            for &(n, v) in present {
                if world.held(n).is_none() {
                    let t = world.tick();
                    let path = PathBuf::from(SPELLINGS[n][v]);
                    world.fs.entries.insert(path.clone(), file(t, t));
                    world.reported.insert(n, path);
                }
            }
            world
        }

        fn tick(&mut self) -> u64 {
            self.clock += 1;
            self.clock
        }

        pub fn held(&self, n: usize) -> Option<PathBuf> {
            let name = fold(Path::new(SPELLINGS[n][0]));
            self.fs.entries.keys().find(|p| fold(p) == name).cloned()
        }

        pub fn apply(&mut self, step: &Step, shadow: &mut Shadow) -> Result<(), WatchError> {
            match *step {
                Step::Respell(n, v) => {
                    if let Some(p) = self.held(n)
                        && let Some(meta) = self.fs.entries.remove(&p)
                    {
                        self.fs.entries.insert(PathBuf::from(SPELLINGS[n][v]), meta);
                    }
                    Ok(())
                }
                Step::Write(n, v, atomic) => {
                    let spelled = PathBuf::from(SPELLINGS[n][v]);
                    let t = self.tick();
                    match self.held(n) {
                        Some(p) => {
                            let ino = if atomic { t } else { self.fs.entries[&p].ino };
                            self.fs.entries.insert(p, file(ino, t));
                        }
                        None => {
                            self.fs.entries.insert(spelled.clone(), file(t, t));
                            self.reported.insert(n, spelled.clone());
                        }
                    }
                    Recorder::new(shadow, &Spelled::new(&self.fs)).wrote(&spelled)
                }
                Step::Rename(a, va, b, vb) => {
                    let Some(p) = self.held(a) else {
                        return Ok(());
                    };
                    let from = PathBuf::from(SPELLINGS[a][va]);
                    let to = PathBuf::from(SPELLINGS[b][vb]);
                    let t = i128::from(self.tick());
                    let moving = self
                        .fs
                        .entries
                        .remove(&p)
                        .map(|m| Meta { ctime_ns: t, ..m });
                    let Some(meta) = moving else {
                        return Ok(());
                    };
                    match self.held(b) {
                        Some(q) => {
                            self.fs.entries.insert(q, meta);
                        }
                        None => {
                            self.fs.entries.insert(to.clone(), meta);
                            self.reported.insert(b, to.clone());
                        }
                    }
                    if a != b {
                        self.reported.remove(&a);
                    }
                    Recorder::new(shadow, &Spelled::new(&self.fs)).renamed(&from, &to)
                }
                Step::Remove(n, v) => {
                    let Some(p) = self.held(n) else {
                        return Ok(());
                    };
                    self.fs.entries.remove(&p);
                    self.reported.remove(&n);
                    Recorder::new(shadow, &Spelled::new(&self.fs))
                        .removed(Path::new(SPELLINGS[n][v]))
                }
            }
        }

        pub fn every_spelling() -> Touched {
            Touched {
                paths: SPELLINGS.iter().flatten().map(PathBuf::from).collect(),
                rescan: BTreeSet::new(),
            }
        }

        pub fn pending_renames(&self) -> Vec<String> {
            let mut out: Vec<String> = self
                .reported
                .iter()
                .filter_map(|(&n, was)| {
                    let now = self.held(n).expect("a reported note is on disk");
                    (now != *was)
                        .then(|| format!("renamed {} -> {} file", was.display(), now.display()))
                })
                .collect();
            out.sort();
            out
        }
    }

    pub fn fold_unique(shadow: &Shadow) -> bool {
        let folds: BTreeSet<String> = shadow.iter().map(|(p, _)| fold(p)).collect();
        folds.len() == shadow.iter().count()
    }
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 512, ..ProptestConfig::default() })]

    #[test]
    fn own_writes_keep_one_spelling_per_name_and_leave_external_respellings_to_the_next_batch(
        present in prop::collection::vec((0usize..3, 0usize..3), 0..4),
        steps in prop::collection::vec(own::step(), 0..24),
    ) {
        let mut world = own::World::new(&present);
        let mut shadow: Shadow = world.fs.entries.iter().map(|(p, m)| (p.clone(), *m)).collect();
        for step in &steps {
            world.apply(step, &mut shadow).unwrap_or_else(|e| panic!("{step:?}: {e}"));
            prop_assert!(own::fold_unique(&shadow), "after {:?}: {:?}", step, shadow);
        }
        let expected = world.pending_renames();
        let batch = run(&mut shadow, &own::World::every_spelling(), &world.fs);
        let mut seen: Vec<String> = batch.events.iter().map(render).collect();
        seen.sort();
        prop_assert_eq!(seen, expected);
        prop_assert_eq!(shadow_map(&shadow), visible(&world.fs));
    }
}
