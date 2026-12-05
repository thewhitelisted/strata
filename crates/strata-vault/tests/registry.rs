use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::io;
use std::os::unix::fs::{MetadataExt, PermissionsExt, symlink};
use std::path::{Path, PathBuf};
use std::rc::Rc;

use proptest::prelude::*;
use strata_vault::registry::folder::{
    CoreConfig, FileId, FolderFacts, FolderIdentity, LinkedWorktree, MainWorktree, Nesting,
    Refusal, WORKTREE_BARE_BODY, WORKTREE_UNKNOWN_BODY, find_linked_worktree, main_worktree_of,
    nesting, nesting_by_path, parse_core_config, parse_git_file, refusal, worktree_body,
};
use strata_vault::registry::overlap::{Overlap, folder_paths, overlap, path_key};
use strata_vault::registry::store::{
    Entry, LOCK_FILE, Registry, TEMP_PREFIX, TEMP_SUFFIX, VaultId,
};
use strata_vault::registry::system::{
    BookmarkError, Bookmarks, PathBookmarks, Resolved, SystemVolume, Volume, is_local_mount,
};
use strata_vault::registry::{
    AlreadyRegisteredDialog, Dirs, EntryError, LocateOutcome, OpenOtherAction, OpenOutcome,
    RegistryError, VaultRegistry, VaultStatus, already_registered_dialog,
};

#[path = "support/image.rs"]
mod image;

use image::Image;

fn temp_files(dir: &Path) -> Vec<String> {
    let Ok(entries) = fs::read_dir(dir) else {
        return Vec::new();
    };
    entries
        .map(|e| {
            e.expect("temp dir entries are readable")
                .file_name()
                .to_string_lossy()
                .into_owned()
        })
        .filter(|name| name.starts_with(TEMP_PREFIX) && name.ends_with(TEMP_SUFFIX))
        .collect()
}

const INPUT_SPACE: &[(&str, &str)] = &[
    ("no snapshot / empty snapshot", "overlap_table"),
    ("11.9% rounds down to 11", "overlap_table"),
    ("exactly 50% and just under", "overlap_table"),
    ("duplicate snapshot paths", "overlap_table"),
    (
        "NFC vs NFD, case folding by volume",
        "overlap_normalization",
    ),
    ("random subsets vs reference", "overlap_matches_reference"),
    ("inside, contains, same, unrelated", "nesting_table"),
    ("random trees", "nesting_is_symmetric"),
    ("refusal order", "refusal_order"),
    ("dialog open and closed", "dialog_logic"),
    (
        "worktree root, subfolder, bare, submodule, repo",
        "linked_worktrees",
    ),
    ("registry round trip", "registry_round_trip"),
    (
        "corrupt, unknown schema, bad ids, bad hex",
        "corrupt_registry_is_typed_error",
    ),
    ("missing registry file", "missing_registry_is_empty"),
    ("leftover temp file", "leftover_temp_file_keeps_original"),
    ("failed write", "failed_write_keeps_original"),
    (
        "failed save during an operation",
        "failed_save_leaves_memory_unchanged",
    ),
    (
        "bookmark resolves but folder vanished, is a file, or is unreadable",
        "resolution_races_are_missing_and_io_errors_are_unavailable",
    ),
    (
        "registered path's parent replaced by a file",
        "parent_replaced_by_file_is_missing",
    ),
    (
        "registered path in a symlink loop",
        "symlink_loop_is_missing",
    ),
    (
        "registered path behind an unreadable folder",
        "unreadable_ancestor_is_unavailable",
    ),
    (
        "unavailable entry: nesting, same path, locate",
        "unavailable_entry_blocks_overlap_but_claims_nothing",
    ),
    (
        "malformed bookmark in one entry",
        "malformed_bookmark_is_unavailable",
    ),
    (
        "duplicate vault ids in the file",
        "duplicate_ids_are_corrupt",
    ),
    ("two registry instances", "two_registries_keep_both_entries"),
    (
        "many writers in parallel",
        "parallel_registries_keep_every_entry",
    ),
    ("random id collides", "fresh_id_skips_taken_ids"),
    (
        "core.bare, core.worktree, quoting",
        "core_config_decides_main_worktree",
    ),
    (
        "real git: separate git dir, bare, plain",
        "real_git_worktrees",
    ),
    (
        "symlink, .., case-variant spellings",
        "folder_identity_follows_the_filesystem",
    ),
    ("random open sequences", "open_by_path_is_idempotent"),
    ("nested open refused", "open_refuses_nested"),
    ("network volume", "open_refuses_network_volume"),
    ("linked worktree via open", "open_refuses_linked_worktree"),
    ("file and missing path", "open_rejects_non_folders"),
    (
        "stale entry stays missing",
        "missing_vault_stays_and_new_entry_is_created",
    ),
    ("moved vault follows bookmark", "moved_vault_updates_path"),
    (
        "missing vault comes back",
        "returning_vault_rechecks_nesting",
    ),
    ("duplicate folder", "duplicate_folder_is_typed_error"),
    ("locate preconditions", "locate_preconditions"),
    ("locate order and branches", "locate_branches"),
    (
        "remove then locate again",
        "locate_after_remove_runs_overlap_check",
    ),
    ("remove happy path", "remove_deletes_entry_and_dirs"),
    ("remove escape attempts", "remove_refuses_escapes"),
    ("partial delete failure", "remove_partial_failure"),
    ("uuid parsing", "vault_id_parsing"),
    ("plain-path bookmarks", "path_bookmarks"),
    ("system volume probes", "system_volume"),
    ("real end-to-end", "end_to_end_with_path_bookmarks"),
    (
        "deleted and recreated folder at the same path",
        "recreated_folder_is_a_new_vault_with_path_bookmarks",
    ),
    (
        "same folder, stale path spelling",
        "stale_spelling_is_refreshed_with_path_bookmarks",
    ),
];

#[test]
fn input_space_entries_name_real_tests() {
    let source = include_str!("registry.rs");
    for (_, test) in INPUT_SPACE {
        assert!(source.contains(&format!("fn {test}(")), "{test}");
    }
}

type BookmarkTable = HashMap<Vec<u8>, (PathBuf, FileId)>;

#[derive(Clone, Default)]
struct FakeBookmarks {
    table: Rc<RefCell<BookmarkTable>>,
    next: Rc<Cell<u64>>,
}

fn file_id(path: &Path) -> FileId {
    let meta = fs::metadata(path).expect("test folder exists");
    FileId {
        dev: meta.dev(),
        ino: meta.ino(),
    }
}

impl FakeBookmarks {
    fn relocate(&self, from: &Path, to: &Path) {
        for (path, _) in self.table.borrow_mut().values_mut() {
            if path == from {
                *path = to.to_owned();
            }
        }
    }
}

impl Bookmarks for FakeBookmarks {
    fn create(&self, folder: &Path) -> Result<Vec<u8>, BookmarkError> {
        let token = format!("fake-{}", self.next.get()).into_bytes();
        self.next.set(self.next.get() + 1);
        self.table
            .borrow_mut()
            .insert(token.clone(), (folder.to_owned(), file_id(folder)));
        Ok(token)
    }

    fn resolve(&self, data: &[u8]) -> Result<Option<Resolved>, BookmarkError> {
        let table = self.table.borrow();
        let (path, id) = table.get(data).ok_or(BookmarkError::Malformed)?;
        let live = fs::metadata(path)
            .ok()
            .filter(|m| m.is_dir() && m.dev() == id.dev && m.ino() == id.ino);
        Ok(live.map(|_| Resolved {
            path: path.clone(),
            stale: false,
        }))
    }

    fn start_access(&self, _folder: &Path) -> bool {
        true
    }

    fn stop_access(&self, _folder: &Path) {}
}

#[derive(Clone, Copy)]
struct TestVolume {
    local: bool,
}

impl Volume for TestVolume {
    fn is_local(&self, _folder: &Path) -> io::Result<bool> {
        Ok(self.local)
    }

    fn is_case_sensitive(&self, folder: &Path) -> io::Result<bool> {
        SystemVolume.is_case_sensitive(folder)
    }
}

struct World {
    _temp: tempfile::TempDir,
    root: PathBuf,
    dirs: Dirs,
    bookmarks: FakeBookmarks,
}

impl World {
    fn new() -> World {
        let temp = tempfile::tempdir().expect("system temp dir is writable");
        let root = fs::canonicalize(temp.path()).expect("temp dir resolves");
        let dirs = Dirs::for_home(&root.join("home"));
        World {
            _temp: temp,
            root,
            dirs,
            bookmarks: FakeBookmarks::default(),
        }
    }

    fn folder(&self, relative: &str) -> PathBuf {
        let path = self.root.join(relative);
        fs::create_dir_all(&path).expect("test folder can be created");
        path
    }

    fn registry(&self) -> VaultRegistry<FakeBookmarks, TestVolume> {
        self.registry_on(TestVolume { local: true })
    }

    fn registry_on(&self, volume: TestVolume) -> VaultRegistry<FakeBookmarks, TestVolume> {
        VaultRegistry::load(self.dirs.clone(), self.bookmarks.clone(), volume)
            .expect("registry loads")
    }

    fn on_disk(&self) -> Registry {
        Registry::load(&self.dirs.registry_file()).expect("registry file loads")
    }
}

fn opened(outcome: OpenOutcome) -> (VaultId, bool) {
    match outcome {
        OpenOutcome::Opened { id, created } => (id, created),
        OpenOutcome::Refused(refusal) => panic!("refused: {refusal:?}"),
    }
}

fn paths(prefix: &str, count: usize) -> Vec<String> {
    (0..count).map(|i| format!("{prefix}{i}.md")).collect()
}

#[test]
fn overlap_table() {
    let none: [&str; 0] = [];
    assert_eq!(overlap(&none, &["a.md"], true), Overlap::Skipped);
    assert_eq!(overlap(&none, &none, false), Overlap::Skipped);
    let snapshot = paths("n", 1000);
    let cases = [
        (119, Overlap::Low { percent: 11 }),
        (0, Overlap::Low { percent: 0 }),
        (499, Overlap::Low { percent: 49 }),
        (500, Overlap::Enough { percent: 50 }),
        (999, Overlap::Enough { percent: 99 }),
        (1000, Overlap::Enough { percent: 100 }),
    ];
    for (present, expected) in cases {
        assert_eq!(
            overlap(&snapshot, &snapshot[..present], true),
            expected,
            "{present}"
        );
    }
    assert_eq!(
        overlap(&["a", "b", "c"], &["a"], true),
        Overlap::Low { percent: 33 }
    );
    assert_eq!(
        overlap(&["a", "b", "c"], &["a", "b", "x", "y"], true),
        Overlap::Enough { percent: 66 }
    );
    assert_eq!(
        overlap(&["a", "b"], &["b"], true),
        Overlap::Enough { percent: 50 }
    );
    assert_eq!(
        overlap(&["a", "a", "b", "c"], &["a"], true),
        Overlap::Low { percent: 33 }
    );
    let mut folder = paths("n", 1000);
    folder.truncate(119);
    folder.extend(paths("other", 5000));
    assert_eq!(
        overlap(&snapshot, &folder, false),
        Overlap::Low { percent: 11 }
    );
}

#[test]
fn overlap_normalization() {
    let nfc = "Caf\u{e9}/R\u{e9}sum\u{e9}.md";
    let nfd = "Cafe\u{301}/Re\u{301}sume\u{301}.md";
    for case_sensitive in [true, false] {
        assert_eq!(path_key(nfc, case_sensitive), path_key(nfd, case_sensitive));
        assert_eq!(
            overlap(&[nfd], &[nfc], case_sensitive),
            Overlap::Enough { percent: 100 }
        );
    }
    assert_eq!(
        overlap(&["Notes/A.md"], &["notes/a.md"], false),
        Overlap::Enough { percent: 100 }
    );
    assert_eq!(
        overlap(&["Notes/A.md"], &["notes/a.md"], true),
        Overlap::Low { percent: 0 }
    );
    assert_eq!(
        overlap(&["CAF\u{c9}.md"], &["cafe\u{301}.md"], false),
        Overlap::Enough { percent: 100 }
    );
    assert_eq!(
        overlap(&["Stra\u{df}e.md"], &["STRASSE.md"], false),
        Overlap::Enough { percent: 100 }
    );
    assert_eq!(
        overlap(&["Stra\u{df}e.md"], &["STRASSE.md"], true),
        Overlap::Low { percent: 0 }
    );
}

proptest! {
    #[test]
    fn overlap_matches_reference(
        snapshot in proptest::collection::btree_set("[a-c]{1,3}", 0..30),
        folder in proptest::collection::vec("[a-c]{1,3}", 0..30),
    ) {
        let snapshot: Vec<String> = snapshot.into_iter().collect();
        let result = overlap(&snapshot, &folder, true);
        if snapshot.is_empty() {
            prop_assert_eq!(result, Overlap::Skipped);
        } else {
            let matched = snapshot.iter().filter(|p| folder.contains(p)).count();
            let percent = (100.0 * matched as f64 / snapshot.len() as f64).floor() as u8;
            let expected = if (matched as f64) / (snapshot.len() as f64) < 0.5 {
                Overlap::Low { percent }
            } else {
                Overlap::Enough { percent }
            };
            prop_assert_eq!(result, expected);
        }
    }
}

fn fid(n: u64) -> FileId {
    FileId { dev: 1, ino: n }
}

fn tree_identity(parents: &[usize], node: usize) -> FolderIdentity {
    let mut ancestors = Vec::new();
    let mut at = node;
    while at != 0 {
        at = parents[at];
        ancestors.push(fid(at as u64));
    }
    FolderIdentity {
        id: fid(node as u64),
        ancestors,
    }
}

#[test]
fn nesting_table() {
    let parents = [0, 0, 1, 2, 1, 0];
    let id = |n| tree_identity(&parents, n);
    assert_eq!(nesting(&id(3), &id(1)), Some(Nesting::Inside));
    assert_eq!(nesting(&id(1), &id(3)), Some(Nesting::Contains));
    assert_eq!(nesting(&id(2), &id(0)), Some(Nesting::Inside));
    assert_eq!(nesting(&id(3), &id(3)), None);
    assert_eq!(nesting(&id(3), &id(4)), None);
    assert_eq!(nesting(&id(5), &id(2)), None);
    let other_device = FolderIdentity {
        id: FileId { dev: 2, ino: 3 },
        ancestors: vec![fid(0)],
    };
    assert_eq!(nesting(&other_device, &id(3)), None);
    assert_eq!(nesting(&other_device, &id(0)), Some(Nesting::Inside));
}

proptest! {
    #[test]
    fn nesting_is_symmetric(
        raw_parents in proptest::collection::vec(any::<prop::sample::Index>(), 1..24),
        a in any::<prop::sample::Index>(),
        b in any::<prop::sample::Index>(),
    ) {
        let mut parents = vec![0usize];
        for (i, parent) in raw_parents.iter().enumerate() {
            parents.push(parent.index(i + 1));
        }
        let (a, b) = (a.index(parents.len()), b.index(parents.len()));
        let (ia, ib) = (tree_identity(&parents, a), tree_identity(&parents, b));
        let ab = nesting(&ia, &ib);
        let ba = nesting(&ib, &ia);
        let flipped = ba.map(|n| match n {
            Nesting::Inside => Nesting::Contains,
            Nesting::Contains => Nesting::Inside,
        });
        prop_assert_eq!(ab, flipped);
        let is_ancestor = |x: usize, y: usize| {
            let mut at = y;
            while at != 0 {
                at = parents[at];
                if at == x {
                    return true;
                }
            }
            false
        };
        let expected = if is_ancestor(b, a) {
            Some(Nesting::Inside)
        } else if is_ancestor(a, b) {
            Some(Nesting::Contains)
        } else {
            None
        };
        prop_assert_eq!(ab, expected);
    }
}

#[test]
fn refusal_order() {
    let parents = [0, 0, 1];
    let other = VaultId::random();
    let live = [(other, tree_identity(&parents, 1))];
    let worktree = LinkedWorktree {
        root: PathBuf::from("/wt"),
        main_worktree: MainWorktree::Path(PathBuf::from("/main")),
    };
    let facts = |local: bool, worktree: Option<LinkedWorktree>, node: usize| FolderFacts {
        path: PathBuf::from("/x"),
        identity: tree_identity(&parents, node),
        local,
        worktree,
    };
    assert_eq!(
        refusal(&facts(false, Some(worktree.clone()), 2), &live, &[]),
        Some(Refusal::NetworkVolume)
    );
    assert_eq!(
        refusal(&facts(true, Some(worktree.clone()), 2), &live, &[]),
        Some(Refusal::LinkedWorktree(worktree))
    );
    assert_eq!(
        refusal(&facts(true, None, 2), &live, &[]),
        Some(Refusal::Nested {
            other,
            nesting: Nesting::Inside
        })
    );
    assert_eq!(
        refusal(&facts(true, None, 0), &live, &[]),
        Some(Refusal::Nested {
            other,
            nesting: Nesting::Contains
        })
    );
    assert_eq!(refusal(&facts(true, None, 1), &live, &[]), None);
    assert_eq!(refusal(&facts(true, None, 2), &[], &[]), None);

    let away = VaultId::random();
    let at = |path: &str| [(away, PathBuf::from(path))];
    assert_eq!(
        refusal(&facts(true, None, 2), &[], &at("/")),
        Some(Refusal::Nested {
            other: away,
            nesting: Nesting::Inside
        })
    );
    assert_eq!(
        refusal(&facts(true, None, 2), &[], &at("/x/y")),
        Some(Refusal::Nested {
            other: away,
            nesting: Nesting::Contains
        })
    );
    assert_eq!(refusal(&facts(true, None, 2), &[], &at("/x")), None);
    assert_eq!(refusal(&facts(true, None, 2), &[], &at("/xy")), None);
    assert_eq!(
        refusal(&facts(false, None, 2), &[], &at("/")),
        Some(Refusal::NetworkVolume)
    );
    assert_eq!(
        refusal(&facts(true, None, 2), &live, &at("/")),
        Some(Refusal::Nested {
            other,
            nesting: Nesting::Inside
        })
    );
    assert_eq!(
        nesting_by_path(Path::new("/a/b"), Path::new("/a")),
        Some(Nesting::Inside)
    );
    assert_eq!(
        nesting_by_path(Path::new("/a"), Path::new("/a/b")),
        Some(Nesting::Contains)
    );
    assert_eq!(nesting_by_path(Path::new("/a"), Path::new("/a")), None);
    assert_eq!(nesting_by_path(Path::new("/a"), Path::new("/ab")), None);
}

#[test]
fn dialog_logic() {
    assert_eq!(
        already_registered_dialog(true),
        AlreadyRegisteredDialog {
            primary: OpenOtherAction::SwitchTo,
            remove_enabled: false
        }
    );
    assert_eq!(
        already_registered_dialog(false),
        AlreadyRegisteredDialog {
            primary: OpenOtherAction::OpenInstead,
            remove_enabled: true
        }
    );
}

fn make_worktree(world: &World, main_git: &Path, name: &str) -> PathBuf {
    let admin = main_git.join("worktrees").join(name);
    fs::create_dir_all(&admin).expect("worktree admin dir can be created");
    fs::write(admin.join("commondir"), "../..\n").expect("commondir can be written");
    let tree = world.folder(name);
    fs::write(tree.join(".git"), format!("gitdir: {}\n", admin.display()))
        .expect(".git file can be written");
    tree
}

#[test]
fn linked_worktrees() {
    assert_eq!(parse_git_file("gitdir: /a/b\n"), Some("/a/b"));
    assert_eq!(parse_git_file("gitdir:../x"), Some("../x"));
    assert_eq!(parse_git_file("gitdir: \n"), None);
    assert_eq!(parse_git_file("nonsense"), None);
    assert_eq!(parse_git_file(""), None);

    let world = World::new();
    let main = world.folder("main");
    fs::create_dir(main.join(".git")).unwrap();
    let tree = make_worktree(&world, &main.join(".git"), "wt");
    let expected = LinkedWorktree {
        root: tree.clone(),
        main_worktree: MainWorktree::Path(main.clone()),
    };
    assert_eq!(find_linked_worktree(&tree).unwrap(), Some(expected.clone()));
    let inside = world.folder("wt/notes/deeper");
    assert_eq!(
        find_linked_worktree(&inside).unwrap(),
        Some(expected.clone())
    );
    assert_eq!(
        worktree_body(&expected),
        format!("Open the main working tree instead: {}.", main.display())
    );
    assert_eq!(find_linked_worktree(&main).unwrap(), None);
    assert_eq!(
        find_linked_worktree(&world.folder("main/sub")).unwrap(),
        None
    );

    let bare = world.folder("bare.git");
    fs::write(bare.join("config"), "[core]\n\tbare = true\n").unwrap();
    let bare_tree = make_worktree(&world, &bare, "bare-wt");
    let found = find_linked_worktree(&bare_tree).unwrap().unwrap();
    assert_eq!(found.main_worktree, MainWorktree::Bare);
    assert_eq!(worktree_body(&found), WORKTREE_BARE_BODY);

    let unconfigured = world.folder("unconfigured.git");
    let unconfigured_tree = make_worktree(&world, &unconfigured, "unconfigured-wt");
    let found = find_linked_worktree(&unconfigured_tree).unwrap().unwrap();
    assert_eq!(found.main_worktree, MainWorktree::Unknown);
    assert_eq!(worktree_body(&found), WORKTREE_UNKNOWN_BODY);

    let relative = make_worktree(&world, &main.join(".git"), "rel");
    fs::write(
        relative.join(".git"),
        "gitdir: ../main/.git/worktrees/rel\n",
    )
    .unwrap();
    assert_eq!(
        find_linked_worktree(&relative)
            .unwrap()
            .unwrap()
            .main_worktree,
        MainWorktree::Path(main.clone())
    );

    let modules = main.join(".git/modules/sub");
    fs::create_dir_all(&modules).unwrap();
    let submodule = world.folder("submodule");
    fs::write(
        submodule.join(".git"),
        format!("gitdir: {}\n", modules.display()),
    )
    .unwrap();
    assert_eq!(find_linked_worktree(&submodule).unwrap(), None);

    let nested_repo = world.folder("wt/inner");
    fs::create_dir(nested_repo.join(".git")).unwrap();
    assert_eq!(find_linked_worktree(&nested_repo).unwrap(), None);

    assert_eq!(find_linked_worktree(&world.folder("plain")).unwrap(), None);

    let broken = make_worktree(&world, &main.join(".git"), "broken");
    let admin = main.join(".git/worktrees/broken");
    fs::remove_file(admin.join("commondir")).unwrap();
    fs::create_dir(admin.join("commondir")).unwrap();
    assert!(matches!(
        find_linked_worktree(&broken),
        Err(RegistryError::Io { path, .. }) if path == admin.join("commondir")
    ));

    let sealed = world.folder("sealed");
    fs::set_permissions(&sealed, fs::Permissions::from_mode(0o000)).unwrap();
    let result = find_linked_worktree(&sealed.join("inside"));
    fs::set_permissions(&sealed, fs::Permissions::from_mode(0o700)).unwrap();
    assert!(matches!(
        result,
        Err(RegistryError::Io { source, .. }) if source.kind() == io::ErrorKind::PermissionDenied
    ));
}

#[test]
fn core_config_decides_main_worktree() {
    let core = |bare: Option<bool>, worktree: Option<&str>| CoreConfig {
        bare,
        worktree: worktree.map(str::to_owned),
    };
    let cases: &[(&str, CoreConfig)] = &[
        ("", core(None, None)),
        ("[core]\n\tbare = true\n", core(Some(true), None)),
        ("[core]\n\tbare = false\n", core(Some(false), None)),
        ("[CORE]\n\tBare\n", core(Some(true), None)),
        (
            "[core]\nbare=yes\n[core]\nbare = off\n",
            core(Some(false), None),
        ),
        ("[core]\nbare = on ; c\n", core(Some(true), None)),
        ("[core]\nbare = 1\n", core(Some(true), None)),
        ("[core]\nbare = 0\n", core(Some(false), None)),
        ("[core]\nbare = maybe\n", core(None, None)),
        ("[core \"x\"]\nbare = true\n", core(None, None)),
        (
            "[remote \"o\"]\nbare = true\nworktree = /x\n",
            core(None, None),
        ),
        (
            "# [core]\n[core]\n# bare = true\n; bare = true\n",
            core(None, None),
        ),
        (
            "[core]\n\tbare = false\n\tworktree = /Users/me/My Notes\n",
            core(Some(false), Some("/Users/me/My Notes")),
        ),
        (
            "[core]\nworktree = \"/a;b#c\" # trailing\n",
            core(None, Some("/a;b#c")),
        ),
        (
            "[core]\nworktree = \"/q\\\"x\\\\y\\tz\\nw\\b\"\n",
            core(None, Some("/q\"x\\y\tz\nw\u{8}")),
        ),
        ("[core]\nworktree = /a\\", core(None, Some("/a"))),
        ("[core]\nworktree\n", core(None, None)),
    ];
    for (text, expected) in cases {
        assert_eq!(&parse_core_config(text), expected, "{text:?}");
    }

    let git = Path::new("/r/main/.git");
    let named = Path::new("/r/gitdirs/main");
    let at = |p: &str| MainWorktree::Path(PathBuf::from(p));
    let table: &[(&Path, CoreConfig, MainWorktree)] = &[
        (git, core(None, None), at("/r/main")),
        (git, core(Some(false), None), at("/r/main")),
        (git, core(Some(true), None), MainWorktree::Bare),
        (
            git,
            core(None, Some("../elsewhere")),
            at("/r/main/elsewhere"),
        ),
        (git, core(Some(true), Some("/w")), MainWorktree::Bare),
        (named, core(None, None), MainWorktree::Unknown),
        (named, core(Some(false), None), MainWorktree::Unknown),
        (named, core(Some(true), None), MainWorktree::Bare),
        (named, core(Some(true), Some("/w")), MainWorktree::Bare),
        (named, core(Some(false), Some("/r/main")), at("/r/main")),
        (named, core(None, Some("../../main")), at("/r/main")),
        (
            named,
            core(None, Some("./x/../tree")),
            at("/r/gitdirs/main/tree"),
        ),
        (Path::new("/"), core(None, None), MainWorktree::Unknown),
        (Path::new("/.git"), core(None, None), at("/")),
        (
            Path::new("/r/x.git"),
            core(None, None),
            MainWorktree::Unknown,
        ),
    ];
    for (common_dir, config, expected) in table {
        assert_eq!(
            &main_worktree_of(common_dir, config),
            expected,
            "{common_dir:?} {config:?}"
        );
    }

    let world = World::new();
    let gitdir = world.folder("gitdirs/main");
    let tree = make_worktree(&world, &gitdir, "wt");
    let main = world.folder("main");
    let body_of = |tree: &Path| {
        let found = find_linked_worktree(tree).unwrap().unwrap();
        (found.main_worktree.clone(), worktree_body(&found))
    };
    assert_eq!(
        body_of(&tree),
        (MainWorktree::Unknown, WORKTREE_UNKNOWN_BODY.to_owned())
    );
    fs::write(
        gitdir.join("config"),
        format!("[core]\n\tbare = false\n\tworktree = {}\n", main.display()),
    )
    .unwrap();
    assert_eq!(
        body_of(&tree),
        (
            MainWorktree::Path(main.clone()),
            format!("Open the main working tree instead: {}.", main.display())
        )
    );
    fs::write(gitdir.join("config"), "[core]\n\tworktree = ../../main\n").unwrap();
    assert_eq!(body_of(&tree).0, MainWorktree::Path(main.clone()));
    fs::write(gitdir.join("config"), "[core]\n\tbare = false\n").unwrap();
    assert_eq!(
        body_of(&tree),
        (MainWorktree::Unknown, WORKTREE_UNKNOWN_BODY.to_owned())
    );
    fs::write(gitdir.join("config"), "[core]\n\tbare = true\n").unwrap();
    assert_eq!(
        body_of(&tree),
        (MainWorktree::Bare, WORKTREE_BARE_BODY.to_owned())
    );
    fs::remove_file(gitdir.join("config")).unwrap();
    fs::create_dir(gitdir.join("config")).unwrap();
    assert!(matches!(
        find_linked_worktree(&tree),
        Err(RegistryError::Io { path, .. }) if path == gitdir.join("config")
    ));
}

fn git_available() -> bool {
    std::process::Command::new("git")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

fn run_git(args: &[&str]) {
    let output = std::process::Command::new("git")
        .args([
            "-c",
            "init.defaultBranch=main",
            "-c",
            "user.name=t",
            "-c",
            "user.email=t@example.invalid",
        ])
        .args(args)
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .output()
        .expect("git runs");
    assert!(
        output.status.success(),
        "git {args:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
}

fn git_commit_one(repo: &Path) {
    fs::write(repo.join("a.md"), "x").expect("repo file can be written");
    let repo = repo.to_str().expect("temp paths are UTF-8");
    run_git(&["-C", repo, "add", "."]);
    run_git(&["-C", repo, "commit", "-q", "-m", "x"]);
}

#[test]
fn real_git_worktrees() {
    if !git_available() {
        eprintln!("git is not installed; skipping real_git_worktrees");
        return;
    }
    let world = World::new();
    let s = |p: &Path| p.to_str().unwrap().to_owned();

    let main = world.root.join("main");
    let gitdir = world.root.join("gitdirs/main");
    fs::create_dir_all(world.root.join("gitdirs")).unwrap();
    run_git(&["init", "-q", "--separate-git-dir", &s(&gitdir), &s(&main)]);
    git_commit_one(&main);
    let wt = world.root.join("wt");
    run_git(&["-C", &s(&main), "worktree", "add", "-q", &s(&wt)]);
    let found = find_linked_worktree(&wt).unwrap().unwrap();
    assert_eq!(found.root, wt);
    assert_eq!(git_main_worktree(&wt), MainWorktree::Path(gitdir.clone()));
    assert_eq!(found.main_worktree, MainWorktree::Unknown);
    assert_eq!(worktree_body(&found), WORKTREE_UNKNOWN_BODY);
    assert!(!worktree_body(&found).contains(&s(&gitdir)));
    assert_eq!(find_linked_worktree(&main).unwrap(), None);
    run_git(&[
        "--git-dir",
        &s(&gitdir),
        "config",
        "core.worktree",
        &s(&main),
    ]);
    let found = find_linked_worktree(&wt).unwrap().unwrap();
    assert_eq!(found.main_worktree, MainWorktree::Path(main.clone()));
    assert_eq!(
        worktree_body(&found),
        format!("Open the main working tree instead: {}.", main.display())
    );

    let plain = world.root.join("plain");
    run_git(&["init", "-q", &s(&plain)]);
    git_commit_one(&plain);
    let wt2 = world.root.join("wt2");
    run_git(&["-C", &s(&plain), "worktree", "add", "-q", &s(&wt2)]);
    let deep = world.folder("wt2/sub/deeper");
    let found = find_linked_worktree(&deep).unwrap().unwrap();
    assert_eq!(found.main_worktree, MainWorktree::Path(plain.clone()));
    assert_eq!(found.main_worktree, git_main_worktree(&wt2));

    let bare = world.root.join("bare.git");
    run_git(&["clone", "-q", "--bare", &s(&plain), &s(&bare)]);
    let wt3 = world.root.join("wt3");
    run_git(&["-C", &s(&bare), "worktree", "add", "-q", &s(&wt3)]);
    let found = find_linked_worktree(&wt3).unwrap().unwrap();
    assert_eq!(found.main_worktree, MainWorktree::Bare);
    assert_eq!(found.main_worktree, git_main_worktree(&wt3));
    assert_eq!(worktree_body(&found), WORKTREE_BARE_BODY);
}

fn git_main_worktree(linked: &Path) -> MainWorktree {
    let output = std::process::Command::new("git")
        .args([
            "-C",
            linked.to_str().expect("temp paths are UTF-8"),
            "worktree",
            "list",
            "--porcelain",
        ])
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .output()
        .expect("git runs");
    let text = String::from_utf8(output.stdout).expect("git prints UTF-8 temp paths");
    let first = text
        .split("\n\n")
        .next()
        .expect("split yields at least one part");
    let path = first
        .lines()
        .next()
        .expect("git lists the main worktree first")
        .strip_prefix("worktree ")
        .expect("porcelain records start with \"worktree \"");
    if first.lines().any(|line| line == "bare") {
        MainWorktree::Bare
    } else {
        MainWorktree::Path(PathBuf::from(path))
    }
}

fn sample_registry(seed: &[(u128, Vec<u8>, String, Option<i64>)]) -> Registry {
    let mut registry = Registry::default();
    for (raw, bookmark, path, opened) in seed {
        let id = VaultId::parse(&uuid_text(*raw)).expect("uuid_text writes a canonical UUID");
        registry.vaults.insert(
            id,
            Entry {
                bookmark: bookmark.clone(),
                last_path: PathBuf::from(path),
                last_opened: *opened,
            },
        );
    }
    registry
}

fn uuid_text(raw: u128) -> String {
    let hex = format!("{raw:032x}");
    format!(
        "{}-{}-{}-{}-{}",
        &hex[0..8],
        &hex[8..12],
        &hex[12..16],
        &hex[16..20],
        &hex[20..32]
    )
}

proptest! {
    #[test]
    fn registry_round_trip(
        seed in proptest::collection::vec(
            (any::<u128>(), proptest::collection::vec(any::<u8>(), 0..64), "/[^\0]{0,40}", any::<Option<i64>>()),
            0..8,
        )
    ) {
        let registry = sample_registry(&seed);
        let json = registry.to_json().unwrap();
        prop_assert_eq!(&Registry::from_json(json.as_bytes(), Path::new("x")).unwrap(), &registry);
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("Strata/vaults.json");
        registry.save(&file).unwrap();
        prop_assert_eq!(&Registry::load(&file).unwrap(), &registry);
        prop_assert!(temp_files(&dir.path().join("Strata")).is_empty());
    }
}

#[test]
fn registry_json_shape() {
    let registry = sample_registry(&[(1, vec![0, 15, 255], "/v/Notes".into(), Some(7))]);
    assert_eq!(
        registry.to_json().unwrap(),
        "{\n  \"schema\": 1,\n  \"vaults\": {\n    \"00000000-0000-0000-0000-000000000001\": {\n      \"bookmark\": \"000fff\",\n      \"last_path\": \"/v/Notes\",\n      \"last_opened\": 7\n    }\n  }\n}\n"
    );
}

#[test]
fn corrupt_registry_is_typed_error() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("vaults.json");
    let good = "\"00000000-0000-0000-0000-000000000001\"";
    let cases = [
        "",
        "not json",
        "[]",
        "{\"vaults\": {}}",
        "{\"schema\": \"1\", \"vaults\": {}}",
        "{\"schema\": 1}",
        "{\"schema\": 1, \"vaults\": {}, \"extra\": true}",
        "{\"schema\": 1, \"vaults\": {\"nope\": {\"bookmark\": \"\", \"last_path\": \"/\", \"last_opened\": null}}}",
        "{\"schema\": 1, \"vaults\": {\"00000000-0000-0000-0000-00000000000A\": {\"bookmark\": \"\", \"last_path\": \"/\", \"last_opened\": null}}}",
        &format!(
            "{{\"schema\": 1, \"vaults\": {{{good}: {{\"bookmark\": \"0g\", \"last_path\": \"/\", \"last_opened\": null}}}}}}"
        ),
        &format!(
            "{{\"schema\": 1, \"vaults\": {{{good}: {{\"bookmark\": \"abc\", \"last_path\": \"/\", \"last_opened\": null}}}}}}"
        ),
        &format!(
            "{{\"schema\": 1, \"vaults\": {{{good}: {{\"bookmark\": \"AB\", \"last_path\": \"/\", \"last_opened\": null}}}}}}"
        ),
        &format!(
            "{{\"schema\": 1, \"vaults\": {{{good}: {{\"last_path\": \"/\", \"last_opened\": null}}}}}}"
        ),
    ];
    for text in cases {
        fs::write(&file, text).unwrap();
        let error = Registry::load(&file).unwrap_err();
        assert!(
            matches!(&error, RegistryError::Corrupt { path, .. } if path == &file),
            "{text}: {error:?}"
        );
        assert_eq!(fs::read_to_string(&file).unwrap(), text);
    }
    for (text, found) in [
        ("{\"schema\": 2, \"vaults\": {}}", 2),
        ("{\"schema\": 0}", 0),
    ] {
        fs::write(&file, text).unwrap();
        assert!(matches!(
            Registry::load(&file),
            Err(RegistryError::UnsupportedSchema { found: f, .. }) if f == found
        ));
    }
    fs::write(&file, "garbage").unwrap();
    let world_dirs = Dirs {
        app_support: dir.path().to_owned(),
        caches: dir.path().join("caches"),
    };
    assert!(matches!(
        VaultRegistry::load(
            world_dirs,
            FakeBookmarks::default(),
            TestVolume { local: true }
        ),
        Err(RegistryError::Corrupt { .. })
    ));
    assert_eq!(fs::read_to_string(&file).unwrap(), "garbage");
    let unreadable = dir.path().join("dir-not-file");
    fs::create_dir(&unreadable).unwrap();
    assert!(matches!(
        Registry::load(&unreadable),
        Err(RegistryError::Io { .. })
    ));
}

#[test]
fn missing_registry_is_empty() {
    let dir = tempfile::tempdir().unwrap();
    assert_eq!(
        Registry::load(&dir.path().join("absent/vaults.json")).unwrap(),
        Registry::default()
    );
    assert!(!dir.path().join("absent").exists());
}

#[test]
fn leftover_temp_file_keeps_original() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("vaults.json");
    let registry = sample_registry(&[(5, vec![1, 2], "/a".into(), None)]);
    registry.save(&file).unwrap();
    let original = fs::read(&file).unwrap();
    let leftover = format!("{TEMP_PREFIX}0123456789abcdef{TEMP_SUFFIX}");
    let partial = "{\"schema\": 1, \"vaults\": {tru";
    fs::write(dir.path().join(&leftover), partial).unwrap();
    assert_eq!(Registry::load(&file).unwrap(), registry);
    assert_eq!(fs::read(&file).unwrap(), original);
    let bigger = sample_registry(&[
        (5, vec![1, 2], "/a".into(), None),
        (6, vec![3], "/b".into(), Some(1)),
    ]);
    bigger.save(&file).unwrap();
    assert_eq!(Registry::load(&file).unwrap(), bigger);
    assert_eq!(temp_files(dir.path()), std::slice::from_ref(&leftover));
    assert_eq!(
        fs::read_to_string(dir.path().join(&leftover)).unwrap(),
        partial
    );
}

#[test]
fn failed_write_keeps_original() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("vaults.json");
    let registry = sample_registry(&[(5, vec![1, 2], "/a".into(), None)]);
    registry.save(&file).unwrap();
    let original = fs::read(&file).unwrap();
    let bigger = sample_registry(&[(6, vec![3], "/b".into(), None)]);
    fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o500)).unwrap();
    let result = bigger.save(&file);
    fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700)).unwrap();
    assert!(matches!(
        result,
        Err(RegistryError::Io { path, source })
            if path.parent() == Some(dir.path())
                && source.kind() == io::ErrorKind::PermissionDenied
    ));
    assert_eq!(fs::read(&file).unwrap(), original);
    assert!(temp_files(dir.path()).is_empty());

    let blocked_dir = tempfile::tempdir().unwrap();
    let blocked = blocked_dir.path().join("vaults.json");
    fs::create_dir(&blocked).unwrap();
    fs::write(blocked.join("keep"), "x").unwrap();
    assert!(matches!(
        bigger.save(&blocked),
        Err(RegistryError::Io { path, .. }) if path == blocked
    ));
    assert!(temp_files(blocked_dir.path()).is_empty());
    assert!(blocked.join("keep").exists());
    let mut non_utf8 = registry.clone();
    let bad =
        PathBuf::from(<std::ffi::OsStr as std::os::unix::ffi::OsStrExt>::from_bytes(b"/\xff"));
    non_utf8
        .vaults
        .values_mut()
        .for_each(|e| e.last_path = bad.clone());
    assert!(matches!(non_utf8.save(&file), Err(RegistryError::NonUtf8Path(p)) if p == bad));
    assert_eq!(fs::read(&file).unwrap(), original);
}

struct FixedBookmarks(PathBuf);

impl Bookmarks for FixedBookmarks {
    fn create(&self, _folder: &Path) -> Result<Vec<u8>, BookmarkError> {
        Ok(b"fixed".to_vec())
    }

    fn resolve(&self, _data: &[u8]) -> Result<Option<Resolved>, BookmarkError> {
        Ok(Some(Resolved {
            path: self.0.clone(),
            stale: false,
        }))
    }

    fn start_access(&self, _folder: &Path) -> bool {
        true
    }

    fn stop_access(&self, _folder: &Path) {}
}

#[test]
fn resolution_races_are_missing_and_io_errors_are_unavailable() {
    let world = World::new();
    let registry = sample_registry(&[(1, b"fixed".to_vec(), "/old".into(), None)]);
    registry.save(&world.dirs.registry_file()).unwrap();
    let id = *registry.vaults.keys().next().unwrap();
    let load = |path: PathBuf| {
        VaultRegistry::load(world.dirs.clone(), FixedBookmarks(path), SystemVolume).unwrap()
    };
    let missing = VaultStatus::Missing {
        last_path: PathBuf::from("/old"),
    };
    assert_eq!(
        load(world.root.join("vanished")).statuses().unwrap(),
        [(id, missing.clone())]
    );
    let file = world.root.join("file");
    fs::write(&file, "x").unwrap();
    assert_eq!(load(file).statuses().unwrap(), [(id, missing)]);
    let locked = world.folder("locked");
    world.folder("locked/inner");
    fs::set_permissions(&locked, fs::Permissions::from_mode(0o000)).unwrap();
    let result = load(locked.join("inner")).statuses();
    fs::set_permissions(&locked, fs::Permissions::from_mode(0o700)).unwrap();
    assert_eq!(
        result.unwrap(),
        [(
            id,
            VaultStatus::Unavailable {
                last_path: PathBuf::from("/old"),
                error: EntryError::Io {
                    path: locked.join("inner"),
                    kind: io::ErrorKind::PermissionDenied,
                    errno: Some(libc::EACCES),
                }
            }
        )]
    );
    assert_eq!(world.on_disk(), registry);
    let looped = world.root.join("loop");
    symlink(&looped, &looped).unwrap();
    assert_eq!(
        load(looped.join("inner")).statuses().unwrap(),
        [(
            id,
            VaultStatus::Missing {
                last_path: PathBuf::from("/old"),
            }
        )]
    );
    let under_file = world.root.join("file/inner");
    assert_eq!(
        load(under_file).statuses().unwrap(),
        [(
            id,
            VaultStatus::Missing {
                last_path: PathBuf::from("/old"),
            }
        )]
    );
}

#[test]
fn failed_save_leaves_memory_unchanged() {
    let world = World::new();
    let mut registry = world.registry();
    let missing = make_missing(&world, &mut registry, "gone");
    let before = registry.registry().clone();
    let new = world.folder("new");
    let target = world.folder("target");
    let app_support = world.dirs.app_support.clone();
    let blocked = |result: Result<_, RegistryError>| {
        matches!(result, Err(RegistryError::Io { path, source })
            if path.parent() == Some(app_support.as_path())
                && path.file_name().is_some_and(|n| n.to_string_lossy().ends_with(TEMP_SUFFIX))
                && source.kind() == io::ErrorKind::PermissionDenied)
    };
    fs::set_permissions(&app_support, fs::Permissions::from_mode(0o500)).unwrap();
    let opened_new = registry.open_folder(&new, 2).map(|_| ());
    let after_open = registry.registry().clone();
    let located = registry.locate(missing, &target, &[], false, 3).map(|_| ());
    let after_locate = registry.registry().clone();
    let removed = registry.remove_vault(missing);
    let after_remove = registry.registry().clone();
    fs::set_permissions(&app_support, fs::Permissions::from_mode(0o700)).unwrap();
    assert!(blocked(opened_new));
    assert_eq!(after_open, before);
    assert!(blocked(located));
    assert_eq!(after_locate, before);
    assert!(blocked(removed));
    assert_eq!(after_remove, before);
    assert_eq!(world.on_disk(), before);
    assert!(temp_files(&app_support).is_empty());
}

#[test]
fn folder_identity_follows_the_filesystem() {
    let world = World::new();
    let notes = world.folder("Notes");
    symlink(&notes, world.root.join("alias")).unwrap();
    let mut registry = world.registry();
    let (id, created) = opened(registry.open_folder(&notes, 1).unwrap());
    assert!(created);
    for spelling in [
        world.root.join("alias"),
        world.root.join("Notes/../Notes"),
        world.root.join("./Notes/"),
    ] {
        assert_eq!(
            opened(registry.open_folder(&spelling, 2).unwrap()),
            (id, false)
        );
    }
    let case_variant = world.root.join("NOTES");
    let case_sensitive = SystemVolume.is_case_sensitive(&notes).unwrap();
    if case_sensitive {
        assert!(registry.open_folder(&case_variant, 3).is_err());
    } else {
        assert_eq!(
            opened(registry.open_folder(&case_variant, 3).unwrap()),
            (id, false)
        );
    }
    let last_opened = if case_sensitive { 2 } else { 3 };
    assert_eq!(registry.registry().vaults.len(), 1);
    assert_eq!(registry.registry().vaults[&id].last_path, notes);
    assert_eq!(world.on_disk(), registry.registry().clone());
    let sibling = world.folder("Notes2");
    let (other, created) = opened(registry.open_folder(&sibling, 4).unwrap());
    assert!(created);
    assert_ne!(other, id);
    assert_eq!(world.on_disk().vaults[&other].last_opened, Some(4));
    assert_eq!(world.on_disk().vaults[&id].last_opened, Some(last_opened));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(24))]
    #[test]
    fn open_by_path_is_idempotent(ops in proptest::collection::vec((0usize..4, any::<bool>()), 1..12)) {
        let world = World::new();
        let folders: Vec<PathBuf> = (0..4).map(|i| world.folder(&format!("f{i}"))).collect();
        for (i, folder) in folders.iter().enumerate() {
            symlink(folder, world.root.join(format!("link{i}"))).unwrap();
        }
        let mut registry = world.registry();
        let mut ids: BTreeMap<usize, VaultId> = BTreeMap::new();
        for (i, (folder, via_link)) in ops.iter().enumerate() {
            let path = if *via_link { world.root.join(format!("link{folder}")) } else { folders[*folder].clone() };
            let (id, created) = opened(registry.open_folder(&path, i as i64).unwrap());
            prop_assert_eq!(created, !ids.contains_key(folder));
            prop_assert_eq!(*ids.entry(*folder).or_insert(id), id);
            prop_assert_eq!(registry.registry().vaults.len(), ids.len());
        }
        prop_assert_eq!(world.on_disk(), registry.registry().clone());
    }
}

#[test]
fn open_refuses_nested() {
    let world = World::new();
    let outer = world.folder("outer");
    let inner = world.folder("outer/a/inner");
    let mut registry = world.registry();
    let (outer_id, _) = opened(registry.open_folder(&outer, 1).unwrap());
    let before = world.on_disk();
    assert_eq!(
        registry.open_folder(&inner, 2).unwrap(),
        OpenOutcome::Refused(Refusal::Nested {
            other: outer_id,
            nesting: Nesting::Inside
        })
    );
    symlink(&inner, world.root.join("sneaky")).unwrap();
    assert_eq!(
        registry.open_folder(&world.root.join("sneaky"), 2).unwrap(),
        OpenOutcome::Refused(Refusal::Nested {
            other: outer_id,
            nesting: Nesting::Inside
        })
    );
    assert_eq!(
        registry.open_folder(&world.root, 2).unwrap(),
        OpenOutcome::Refused(Refusal::Nested {
            other: outer_id,
            nesting: Nesting::Contains
        })
    );
    assert_eq!(world.on_disk(), before);
    let side = world.folder("outer-side");
    assert!(opened(registry.open_folder(&side, 3).unwrap()).1);
}

#[test]
fn open_refuses_network_volume() {
    let world = World::new();
    let folder = world.folder("share");
    let mut registry = world.registry_on(TestVolume { local: false });
    assert_eq!(
        registry.open_folder(&folder, 1).unwrap(),
        OpenOutcome::Refused(Refusal::NetworkVolume)
    );
    assert!(registry.registry().vaults.is_empty());
    assert!(!world.dirs.registry_file().exists());
}

#[test]
fn open_refuses_linked_worktree() {
    let world = World::new();
    let main = world.folder("main");
    fs::create_dir(main.join(".git")).unwrap();
    let tree = make_worktree(&world, &main.join(".git"), "wt");
    let mut registry = world.registry();
    for folder in [tree.clone(), world.folder("wt/sub")] {
        assert_eq!(
            registry.open_folder(&folder, 1).unwrap(),
            OpenOutcome::Refused(Refusal::LinkedWorktree(LinkedWorktree {
                root: tree.clone(),
                main_worktree: MainWorktree::Path(main.clone()),
            }))
        );
    }
    assert!(opened(registry.open_folder(&main, 1).unwrap()).1);
}

#[test]
fn open_rejects_non_folders() {
    let world = World::new();
    let file = world.root.join("note.md");
    fs::write(&file, "x").unwrap();
    let mut registry = world.registry();
    assert!(
        matches!(registry.open_folder(&file, 1), Err(RegistryError::NotAFolder(p)) if p == file)
    );
    assert!(matches!(
        registry.open_folder(&world.root.join("absent"), 1),
        Err(RegistryError::Io { source, .. }) if source.kind() == io::ErrorKind::NotFound
    ));
    assert!(registry.registry().vaults.is_empty());
}

#[test]
fn missing_vault_stays_and_new_entry_is_created() {
    let world = World::new();
    let folder = world.folder("vault");
    let mut registry = world.registry();
    let (old, _) = opened(registry.open_folder(&folder, 1).unwrap());
    fs::remove_dir(&folder).unwrap();
    fs::create_dir(&folder).unwrap();
    assert_eq!(
        registry.statuses().unwrap(),
        [(
            old,
            VaultStatus::Missing {
                last_path: folder.clone()
            }
        )]
    );
    let (new, created) = opened(registry.open_folder(&folder, 2).unwrap());
    assert!(created);
    assert_ne!(new, old);
    let statuses: BTreeMap<VaultId, VaultStatus> =
        registry.statuses().unwrap().into_iter().collect();
    assert_eq!(
        statuses[&old],
        VaultStatus::Missing {
            last_path: folder.clone()
        }
    );
    assert_eq!(
        statuses[&new],
        VaultStatus::Live {
            path: folder.clone()
        }
    );
    let nested = world.folder("gone");
    let (gone, _) = opened(registry.open_folder(&nested, 3).unwrap());
    fs::remove_dir(&nested).unwrap();
    let child = world.folder("gone/child");
    assert!(opened(registry.open_folder(&child, 4).unwrap()).1);
    assert!(world.on_disk().vaults.contains_key(&gone));
}

#[test]
fn moved_vault_updates_path() {
    let world = World::new();
    let folder = world.folder("before");
    let mut registry = world.registry();
    let (id, _) = opened(registry.open_folder(&folder, 1).unwrap());
    let after = world.root.join("after");
    fs::rename(&folder, &after).unwrap();
    world.bookmarks.relocate(&folder, &after);
    assert_eq!(
        registry.statuses().unwrap(),
        [(
            id,
            VaultStatus::Live {
                path: after.clone()
            }
        )]
    );
    assert_eq!(world.on_disk().vaults[&id].last_path, after);
    assert_eq!(
        opened(registry.open_folder(&after, 2).unwrap()),
        (id, false)
    );
}

#[test]
fn returning_vault_rechecks_nesting() {
    let world = World::new();
    let outer = world.folder("drive/outer");
    let mut registry = world.registry();
    let (outer_id, _) = opened(registry.open_folder(&outer, 1).unwrap());
    let parked = world.root.join("parked");
    fs::rename(&outer, &parked).unwrap();
    let inner = world.folder("drive/outer/inner");
    let (inner_id, _) = opened(registry.open_folder(&inner, 2).unwrap());
    fs::rename(&inner, world.root.join("inner-away")).unwrap();
    fs::remove_dir(&outer).unwrap();
    fs::rename(&parked, &outer).unwrap();
    fs::rename(world.root.join("inner-away"), &inner).unwrap();
    assert_eq!(
        registry.open_folder(&outer, 3).unwrap(),
        OpenOutcome::Refused(Refusal::Nested {
            other: inner_id,
            nesting: Nesting::Contains
        })
    );
    assert_ne!(outer_id, inner_id);
}

#[test]
fn duplicate_folder_is_typed_error() {
    let world = World::new();
    let folder = world.folder("dup");
    let a = world.bookmarks.create(&folder).unwrap();
    let b = world.bookmarks.create(&folder).unwrap();
    let mut registry = Registry::default();
    let ids = [VaultId::random(), VaultId::random()];
    for (id, bookmark) in ids.iter().zip([a, b]) {
        registry.vaults.insert(
            *id,
            Entry {
                bookmark,
                last_path: folder.clone(),
                last_opened: None,
            },
        );
    }
    registry.save(&world.dirs.registry_file()).unwrap();
    let mut vaults = world.registry();
    let mut expected = ids.to_vec();
    expected.sort();
    assert!(matches!(
        vaults.open_folder(&folder, 1),
        Err(RegistryError::DuplicateFolder { ids }) if ids == expected
    ));
    assert_eq!(world.on_disk(), registry);
}

fn make_missing(
    world: &World,
    registry: &mut VaultRegistry<FakeBookmarks, TestVolume>,
    name: &str,
) -> VaultId {
    let folder = world.folder(name);
    let (id, _) = opened(
        registry
            .open_folder(&folder, 1)
            .expect("fresh folder opens"),
    );
    fs::remove_dir_all(&folder).expect("test folder can be removed");
    id
}

fn fill(folder: &Path, files: &[String]) {
    for file in files {
        let path = folder.join(file);
        let parent = path.parent().expect("a joined file path has a parent");
        fs::create_dir_all(parent).expect("test dirs can be created");
        fs::write(path, "x").expect("test file can be written");
    }
}

#[test]
fn locate_preconditions() {
    let world = World::new();
    let mut registry = world.registry();
    let target = world.folder("target");
    let unknown = VaultId::random();
    assert!(matches!(
        registry.locate(unknown, &target, &[], false, 1),
        Err(RegistryError::UnknownVault(id)) if id == unknown
    ));
    let (live, _) = opened(registry.open_folder(&world.folder("live"), 1).unwrap());
    assert!(matches!(
        registry.locate(live, &target, &[], false, 1),
        Err(RegistryError::NotMissing(id)) if id == live
    ));
    let missing = make_missing(&world, &mut registry, "gone");
    assert!(matches!(
        registry.locate(missing, &world.root.join("absent"), &[], false, 1),
        Err(RegistryError::Io { .. })
    ));
}

#[test]
fn locate_branches() {
    let world = World::new();
    let mut registry = world.registry();
    let missing = make_missing(&world, &mut registry, "archive");
    let snapshot = paths("notes/n", 1000);

    let (notes_id, _) = opened(
        registry
            .open_folder(&world.folder("notes-vault"), 1)
            .unwrap(),
    );
    let before = world.on_disk();
    assert_eq!(
        registry
            .locate(
                missing,
                &world.folder("notes-vault/inner"),
                &snapshot,
                true,
                2
            )
            .unwrap(),
        LocateOutcome::Refused(Refusal::Nested {
            other: notes_id,
            nesting: Nesting::Inside
        })
    );
    assert_eq!(
        registry
            .locate(missing, &world.folder("notes-vault"), &snapshot, true, 2)
            .unwrap(),
        LocateOutcome::AlreadyRegistered { other: notes_id }
    );
    let mut network = world.registry_on(TestVolume { local: false });
    assert_eq!(
        network
            .locate(missing, &world.folder("elsewhere"), &snapshot, true, 2)
            .unwrap(),
        LocateOutcome::Refused(Refusal::NetworkVolume)
    );
    let main = world.folder("main");
    fs::create_dir(main.join(".git")).unwrap();
    let tree = make_worktree(&world, &main.join(".git"), "wt");
    assert!(matches!(
        registry.locate(missing, &tree, &snapshot, true, 2).unwrap(),
        LocateOutcome::Refused(Refusal::LinkedWorktree(_))
    ));
    assert_eq!(world.on_disk(), before);

    let low = world.folder("candidate-low");
    fill(&low, &snapshot[..119]);
    fill(&low, &paths("extra/e", 50));
    assert_eq!(
        registry.locate(missing, &low, &snapshot, false, 3).unwrap(),
        LocateOutcome::LowOverlap { percent: 11 }
    );
    assert_eq!(world.on_disk(), before);

    let half = world.folder("candidate-half");
    fill(&half, &snapshot[..500]);
    assert_eq!(
        registry
            .locate(missing, &half, &snapshot, false, 4)
            .unwrap(),
        LocateOutcome::Assigned
    );
    let entry = &world.on_disk().vaults[&missing];
    assert_eq!(entry.last_path, half);
    assert_eq!(entry.last_opened, Some(4));
    assert_eq!(
        world
            .bookmarks
            .resolve(&entry.bookmark)
            .unwrap()
            .map(|r| r.path),
        Some(half.clone())
    );
    assert_eq!(world.on_disk().vaults.len(), 2);

    fs::remove_dir_all(&half).unwrap();
    assert_eq!(
        registry.locate(missing, &low, &snapshot, true, 5).unwrap(),
        LocateOutcome::Assigned
    );
    assert_eq!(world.on_disk().vaults[&missing].last_path, low);

    fs::remove_dir_all(&low).unwrap();
    let empty = world.folder("candidate-empty");
    assert_eq!(
        registry.locate(missing, &empty, &[], false, 6).unwrap(),
        LocateOutcome::Assigned
    );
    assert_eq!(
        registry
            .statuses()
            .unwrap()
            .into_iter()
            .find(|(id, _)| *id == missing)
            .unwrap()
            .1,
        VaultStatus::Live { path: empty }
    );
}

#[test]
fn locate_case_and_unicode_on_real_folder() {
    let world = World::new();
    let mut registry = world.registry();
    let missing = make_missing(&world, &mut registry, "archive");
    let folder = world.folder("restored");
    fill(&folder, &["Cafe\u{301}.md".to_owned(), "a.md".to_owned()]);
    let snapshot = vec![
        "Caf\u{e9}.md".to_owned(),
        "A.md".to_owned(),
        "x.md".to_owned(),
    ];
    let expected = if SystemVolume.is_case_sensitive(&folder).unwrap() {
        LocateOutcome::LowOverlap { percent: 33 }
    } else {
        LocateOutcome::Assigned
    };
    assert_eq!(
        registry
            .locate(missing, &folder, &snapshot, false, 2)
            .unwrap(),
        expected
    );
}

#[test]
fn locate_after_remove_runs_overlap_check() {
    let world = World::new();
    let mut registry = world.registry();
    let missing = make_missing(&world, &mut registry, "archive");
    let notes = world.folder("notes");
    fill(&notes, &paths("x", 20));
    let (notes_id, _) = opened(registry.open_folder(&notes, 1).unwrap());
    let snapshot = paths("archive-file", 20);
    assert_eq!(
        registry
            .locate(missing, &notes, &snapshot, false, 2)
            .unwrap(),
        LocateOutcome::AlreadyRegistered { other: notes_id }
    );
    registry.remove_vault(notes_id).unwrap();
    assert_eq!(
        registry
            .locate(missing, &notes, &snapshot, false, 3)
            .unwrap(),
        LocateOutcome::LowOverlap { percent: 0 }
    );
    assert_eq!(
        registry
            .locate(missing, &notes, &snapshot, true, 3)
            .unwrap(),
        LocateOutcome::Assigned
    );
    assert_eq!(
        world.on_disk().vaults.keys().copied().collect::<Vec<_>>(),
        [missing]
    );
}

fn state_dirs(world: &World, id: VaultId) -> (PathBuf, PathBuf) {
    let state = world.dirs.app_support.join("vaults").join(id.to_string());
    let cache = world.dirs.caches.join(id.to_string());
    fill(
        &state,
        &["repo.git/HEAD".to_owned(), "session.json".to_owned()],
    );
    fill(&cache, &["index.sqlite".to_owned()]);
    (state, cache)
}

#[test]
fn remove_deletes_entry_and_dirs() {
    let world = World::new();
    let mut registry = world.registry();
    let gone = make_missing(&world, &mut registry, "gone");
    let (keep, _) = opened(registry.open_folder(&world.folder("keep"), 1).unwrap());
    let (state, cache) = state_dirs(&world, gone);
    let (keep_state, keep_cache) = state_dirs(&world, keep);
    registry.remove_vault(gone).unwrap();
    assert!(!state.exists() && !cache.exists());
    assert!(keep_state.join("session.json").exists() && keep_cache.exists());
    assert_eq!(
        world.on_disk().vaults.keys().copied().collect::<Vec<_>>(),
        [keep]
    );
    assert!(
        matches!(registry.remove_vault(gone), Err(RegistryError::UnknownVault(id)) if id == gone)
    );
    registry.remove_vault(keep).unwrap();
    assert!(world.on_disk().vaults.is_empty());
    assert!(world.root.join("keep").exists());
    let (bare, _) = opened(registry.open_folder(&world.folder("bare"), 2).unwrap());
    registry.remove_vault(bare).unwrap();
    assert!(world.on_disk().vaults.is_empty());
}

#[test]
fn remove_refuses_escapes() {
    let world = World::new();
    let mut registry = world.registry();
    let outside = world.folder("outside");
    fill(&outside, &["precious.md".to_owned()]);

    let a = make_missing(&world, &mut registry, "a");
    fs::create_dir_all(world.dirs.app_support.join("vaults")).unwrap();
    symlink(
        &outside,
        world.dirs.app_support.join("vaults").join(a.to_string()),
    )
    .unwrap();
    assert!(matches!(
        registry.remove_vault(a),
        Err(RegistryError::OutsideBaseDir { .. })
    ));

    let b = make_missing(&world, &mut registry, "b");
    fs::create_dir_all(&world.dirs.caches).unwrap();
    symlink(&outside, world.dirs.caches.join(b.to_string())).unwrap();
    assert!(matches!(
        registry.remove_vault(b),
        Err(RegistryError::OutsideBaseDir { .. })
    ));

    let c_world = World::new();
    let mut c_registry = c_world.registry();
    let c = make_missing(&c_world, &mut c_registry, "c");
    let elsewhere = c_world.folder("elsewhere-vaults");
    fill(&elsewhere, &[format!("{c}/precious.md")]);
    fs::create_dir_all(&c_world.dirs.app_support).unwrap();
    symlink(&elsewhere, c_world.dirs.app_support.join("vaults")).unwrap();
    assert!(matches!(
        c_registry.remove_vault(c),
        Err(RegistryError::OutsideBaseDir { .. })
    ));
    assert!(elsewhere.join(c.to_string()).join("precious.md").exists());
    assert!(c_world.on_disk().vaults.contains_key(&c));

    assert!(outside.join("precious.md").exists());
    let on_disk = world.on_disk();
    assert!(on_disk.vaults.contains_key(&a) && on_disk.vaults.contains_key(&b));
}

#[test]
fn remove_partial_failure() {
    let world = World::new();
    let mut registry = world.registry();
    let id = make_missing(&world, &mut registry, "v");
    let (state, cache) = state_dirs(&world, id);
    let locked = state.join("repo.git");
    fs::set_permissions(&locked, fs::Permissions::from_mode(0o500)).unwrap();
    let result = registry.remove_vault(id);
    fs::set_permissions(&locked, fs::Permissions::from_mode(0o700)).unwrap();
    let Err(RegistryError::RemoveDir {
        id: failed,
        failures,
    }) = result
    else {
        panic!("expected RemoveDir, got {result:?}");
    };
    assert_eq!(failed, id);
    assert_eq!(
        failures.iter().map(|f| f.path.clone()).collect::<Vec<_>>(),
        [fs::canonicalize(&state).unwrap()]
    );
    assert!(world.on_disk().vaults.is_empty());
    assert!(registry.registry().vaults.is_empty());
    assert!(!cache.exists());

    let both = make_missing(&world, &mut registry, "both");
    let (state, cache) = state_dirs(&world, both);
    let locked_state = state.join("repo.git");
    fs::set_permissions(&locked_state, fs::Permissions::from_mode(0o500)).unwrap();
    fs::set_permissions(&cache, fs::Permissions::from_mode(0o500)).unwrap();
    let result = registry.remove_vault(both);
    fs::set_permissions(&locked_state, fs::Permissions::from_mode(0o700)).unwrap();
    fs::set_permissions(&cache, fs::Permissions::from_mode(0o700)).unwrap();
    let Err(error @ RegistryError::RemoveDir { .. }) = result else {
        panic!("expected RemoveDir, got {result:?}");
    };
    let message = error.to_string();
    let RegistryError::RemoveDir {
        id: failed,
        failures,
    } = error
    else {
        unreachable!()
    };
    assert_eq!(failed, both);
    assert_eq!(
        failures.iter().map(|f| f.path.clone()).collect::<Vec<_>>(),
        [
            fs::canonicalize(&state).unwrap(),
            fs::canonicalize(&cache).unwrap()
        ]
    );
    assert!(
        failures
            .iter()
            .all(|f| f.source.kind() == io::ErrorKind::PermissionDenied)
    );
    let listed: Vec<String> = failures
        .iter()
        .map(|f| format!("{}: {}", f.path.display(), f.source))
        .collect();
    assert_eq!(
        message,
        format!(
            "vault {both} was removed from the registry, but deleting its folders failed: {}",
            listed.join("; ")
        )
    );
    assert!(!world.on_disk().vaults.contains_key(&both));

    let other = make_missing(&world, &mut registry, "w");
    fs::create_dir_all(&world.dirs.caches).unwrap();
    fs::set_permissions(&world.dirs.caches, fs::Permissions::from_mode(0o000)).unwrap();
    let result = registry.remove_vault(other);
    fs::set_permissions(&world.dirs.caches, fs::Permissions::from_mode(0o700)).unwrap();
    assert!(matches!(
        result,
        Err(RegistryError::Io { source, .. }) if source.kind() == io::ErrorKind::PermissionDenied
    ));
    assert!(world.on_disk().vaults.contains_key(&other));
}

#[test]
fn vault_id_parsing() {
    let id = VaultId::random();
    assert_eq!(VaultId::parse(&id.to_string()), Some(id));
    assert_ne!(VaultId::random(), id);
    for _ in 0..64 {
        let text = VaultId::random().to_string();
        assert_eq!(text.len(), 36);
        assert_eq!(&text[14..15], "4", "{text}");
        assert!("89ab".contains(&text[19..20]), "{text}");
    }
    for bad in [
        "",
        "../x",
        "00000000-0000-0000-0000-00000000000A",
        "00000000000000000000000000000001",
        "{00000000-0000-0000-0000-000000000001}",
        "urn:uuid:00000000-0000-0000-0000-000000000001",
        "00000000-0000-0000-0000-000000000001/..",
        "00000000-0000-0000-0000-00000000000g",
        "00000000-0000-0000-0000_000000000001",
        "0000000-00000-0000-0000-000000000001",
        "00000000-0000-0000-0000-0000000000\u{e9}",
    ] {
        assert_eq!(VaultId::parse(bad), None, "{bad}");
    }
    assert!(VaultId::parse("00000000-0000-0000-0000-000000000001").is_some());
}

#[test]
fn path_bookmarks() {
    let world = World::new();
    let sealed = world.folder("sealed");
    let hidden = world.folder("sealed/v");
    let hidden_data = PathBookmarks.create(&hidden).unwrap();
    fs::set_permissions(&sealed, fs::Permissions::from_mode(0o000)).unwrap();
    let result = PathBookmarks.resolve(&hidden_data);
    fs::set_permissions(&sealed, fs::Permissions::from_mode(0o700)).unwrap();
    assert!(matches!(result, Err(BookmarkError::Io { path, .. }) if path == hidden));
    let folder = world.folder("v");
    let data = PathBookmarks.create(&folder).unwrap();
    assert_eq!(
        PathBookmarks.resolve(&data).unwrap(),
        Some(Resolved {
            path: folder.clone(),
            stale: false
        })
    );
    fs::remove_dir(&folder).unwrap();
    assert_eq!(PathBookmarks.resolve(&data).unwrap(), None);
    fs::create_dir(&folder).unwrap();
    assert_eq!(PathBookmarks.resolve(&data).unwrap(), None);
    fs::remove_dir(&folder).unwrap();
    fs::write(&folder, "file").unwrap();
    assert_eq!(PathBookmarks.resolve(&data).unwrap(), None);
    let real = world.folder("real");
    symlink(&real, world.root.join("spelled")).unwrap();
    let spelled = PathBookmarks.create(&world.root.join("spelled")).unwrap();
    assert_eq!(
        PathBookmarks.resolve(&spelled).unwrap(),
        Some(Resolved {
            path: real.clone(),
            stale: true
        })
    );
    let canonical = PathBookmarks.create(&real).unwrap();
    assert_eq!(
        PathBookmarks.resolve(&canonical).unwrap(),
        Some(Resolved {
            path: real,
            stale: false
        })
    );
    for bad in [
        &b""[..],
        b"fake-1",
        &data[..data.len() - folder.as_os_str().len()],
    ] {
        assert!(matches!(
            PathBookmarks.resolve(bad),
            Err(BookmarkError::Malformed)
        ));
    }
    assert!(matches!(
        PathBookmarks.create(&world.root.join("absent")),
        Err(BookmarkError::Io { .. })
    ));
    assert!(PathBookmarks.start_access(&folder));
    PathBookmarks.stop_access(&folder);
}

#[test]
fn system_volume() {
    let world = World::new();
    let folder = world.folder("probe");
    assert!(SystemVolume.is_local(&folder).unwrap());
    let local = libc::MNT_LOCAL as u32;
    assert!(is_local_mount(local));
    assert!(is_local_mount(local | 0x1 | 0x0010_0000));
    assert!(!is_local_mount(0));
    assert!(!is_local_mount(0x1 | 0x0010_0000));
    assert!(!is_local_mount(!local));
    assert!(SystemVolume.is_case_sensitive(Path::new("/dev")).unwrap());
    fs::write(folder.join("a.md"), "x").unwrap();
    let insensitive = fs::metadata(folder.join("A.md")).is_ok();
    assert_eq!(
        SystemVolume.is_case_sensitive(&folder).unwrap(),
        !insensitive
    );
    let digits = world.folder("123");
    fs::write(digits.join("1"), "x").unwrap();
    assert_eq!(
        SystemVolume.is_case_sensitive(&digits).unwrap(),
        !insensitive
    );
    let upper = world.folder("UPPER");
    assert_eq!(
        SystemVolume.is_case_sensitive(&upper).unwrap(),
        !insensitive
    );
    let nested = world.folder("123/sub");
    fs::write(nested.join("x.md"), "x").unwrap();
    assert_eq!(
        SystemVolume.is_case_sensitive(&digits).unwrap(),
        !insensitive
    );
    assert!(SystemVolume.is_local(&world.root.join("absent")).is_err());
    assert!(
        SystemVolume
            .is_case_sensitive(&world.root.join("absent"))
            .is_err()
    );
    assert!(folder_paths(&world.root.join("absent")).is_err());
}

#[test]
fn an_empty_folder_with_no_ascii_letter_takes_the_case_rule_of_its_ancestors() {
    let world = World::new();
    let probe = world.folder("probe");
    fs::write(probe.join("a.md"), "x").unwrap();
    let insensitive = fs::metadata(probe.join("A.md")).is_ok();
    for name in ["\u{65e5}\u{672c}", "123", "123/456", "\u{65e5}\u{672c}/7"] {
        let folder = world.folder(name);
        assert_eq!(
            SystemVolume.is_case_sensitive(&folder).unwrap(),
            !insensitive,
            "{name}"
        );
    }
}

#[test]
fn a_volume_with_nothing_to_probe_is_taken_as_case_insensitive() {
    let world = World::new();
    for filesystem in ["APFS", "Case-sensitive APFS"] {
        let image = Image::attach(&world.root, filesystem, "123");
        assert_ne!(
            fs::metadata(&image.mount).unwrap().dev(),
            fs::metadata(&world.root).unwrap().dev()
        );
        assert!(
            !SystemVolume.is_case_sensitive(&image.mount).unwrap(),
            "{filesystem}"
        );
        let digits = image.mount.join("456");
        fs::create_dir(&digits).unwrap();
        fs::write(digits.join("7"), "x").unwrap();
        assert!(
            !SystemVolume.is_case_sensitive(&digits).unwrap(),
            "{filesystem}"
        );
        let nested = image.mount.join("Abc/123");
        fs::create_dir_all(&nested).unwrap();
        assert_eq!(
            SystemVolume.is_case_sensitive(&nested).unwrap(),
            filesystem.starts_with("Case"),
            "{filesystem}"
        );
        fs::write(digits.join("a.md"), "x").unwrap();
        assert_eq!(
            SystemVolume.is_case_sensitive(&digits).unwrap(),
            filesystem.starts_with("Case"),
            "{filesystem}"
        );
    }
}

#[test]
fn folder_paths_lists_files_and_links_not_git() {
    let world = World::new();
    let folder = world.folder("v");
    fill(
        &folder,
        &[
            "a.md".into(),
            "sub/b.md".into(),
            ".hidden".into(),
            ".git/HEAD".into(),
            "sub/.git/x".into(),
        ],
    );
    symlink(world.folder("outside"), folder.join("link")).unwrap();
    fs::create_dir(folder.join("empty")).unwrap();
    assert_eq!(
        folder_paths(&folder).unwrap(),
        [".hidden", "a.md", "link", "sub/b.md"]
    );
}

#[test]
fn end_to_end_with_path_bookmarks() {
    let world = World::new();
    let open =
        |dirs: &Dirs| VaultRegistry::load(dirs.clone(), PathBookmarks, SystemVolume).unwrap();
    let vault = world.folder("Research");
    fill(&vault, &paths("note", 10));
    let mut registry = open(&world.dirs);
    let (id, created) = opened(registry.open_folder(&vault, 100).unwrap());
    assert!(created);
    let moved = world.root.join("Research (restored)");
    fs::rename(&vault, &moved).unwrap();
    let mut registry = open(&world.dirs);
    assert_eq!(
        registry.statuses().unwrap(),
        [(
            id,
            VaultStatus::Missing {
                last_path: vault.clone()
            }
        )]
    );
    assert_eq!(
        registry
            .locate(id, &moved, &paths("note", 10), false, 200)
            .unwrap(),
        LocateOutcome::Assigned
    );
    let mut registry = open(&world.dirs);
    assert_eq!(
        registry.statuses().unwrap(),
        [(
            id,
            VaultStatus::Live {
                path: moved.clone()
            }
        )]
    );
    assert_eq!(
        opened(registry.open_folder(&moved, 300).unwrap()),
        (id, false)
    );
    let text = fs::read_to_string(world.dirs.registry_file()).unwrap();
    assert!(text.contains(&id.to_string()) && text.contains("\"schema\": 1"));
    assert!(temp_files(&world.dirs.app_support).is_empty());
    assert!(world.dirs.app_support.join(LOCK_FILE).exists());
    let before = PathBookmarks
        .resolve(&registry.registry().vaults[&id].bookmark)
        .unwrap();
    assert_eq!(before.map(|r| r.stale), Some(false));
}

#[test]
fn recreated_folder_is_a_new_vault_with_path_bookmarks() {
    let world = World::new();
    let folder = world.folder("Notes");
    let mut registry =
        VaultRegistry::load(world.dirs.clone(), PathBookmarks, SystemVolume).unwrap();
    let (old, _) = opened(registry.open_folder(&folder, 1).unwrap());
    let old_bookmark = world.on_disk().vaults[&old].bookmark.clone();
    fs::remove_dir_all(&folder).unwrap();
    fs::create_dir(&folder).unwrap();
    assert_eq!(
        registry.statuses().unwrap(),
        [(
            old,
            VaultStatus::Missing {
                last_path: folder.clone()
            }
        )]
    );
    let (new, created) = opened(registry.open_folder(&folder, 2).unwrap());
    assert!(created);
    assert_ne!(new, old);
    let on_disk = world.on_disk();
    assert_eq!(on_disk.vaults[&old].bookmark, old_bookmark);
    assert_eq!(on_disk.vaults[&old].last_opened, Some(1));
    let statuses: BTreeMap<VaultId, VaultStatus> =
        registry.statuses().unwrap().into_iter().collect();
    assert_eq!(
        statuses[&old],
        VaultStatus::Missing {
            last_path: folder.clone()
        }
    );
    assert_eq!(statuses[&new], VaultStatus::Live { path: folder });
}

#[test]
fn stale_spelling_is_refreshed_with_path_bookmarks() {
    let world = World::new();
    let real = world.folder("Real");
    symlink(&real, world.root.join("alias")).unwrap();
    let mut entry_registry = Registry::default();
    let id = VaultId::random();
    entry_registry.vaults.insert(
        id,
        Entry {
            bookmark: PathBookmarks.create(&world.root.join("alias")).unwrap(),
            last_path: world.root.join("alias"),
            last_opened: None,
        },
    );
    entry_registry.save(&world.dirs.registry_file()).unwrap();
    let mut registry =
        VaultRegistry::load(world.dirs.clone(), PathBookmarks, SystemVolume).unwrap();
    assert_eq!(
        registry.statuses().unwrap(),
        [(id, VaultStatus::Live { path: real.clone() })]
    );
    let stored = &world.on_disk().vaults[&id];
    assert_eq!(stored.last_path, real);
    assert_eq!(
        PathBookmarks.resolve(&stored.bookmark).unwrap(),
        Some(Resolved {
            path: real,
            stale: false
        })
    );
}

fn path_registry(dirs: &Dirs) -> VaultRegistry<PathBookmarks, SystemVolume> {
    VaultRegistry::load(dirs.clone(), PathBookmarks, SystemVolume).expect("registry loads")
}

#[test]
fn parent_replaced_by_file_is_missing() {
    let world = World::new();
    let notes = world.folder("p/notes");
    let other = world.folder("other");
    let (id, _) = opened(path_registry(&world.dirs).open_folder(&notes, 1).unwrap());
    fs::remove_dir_all(world.root.join("p")).unwrap();
    fs::write(world.root.join("p"), "x").unwrap();
    let mut registry = path_registry(&world.dirs);
    assert_eq!(
        registry.statuses().unwrap(),
        [(id, VaultStatus::Missing { last_path: notes })]
    );
    let (fresh, created) = opened(registry.open_folder(&other, 2).unwrap());
    assert!(created && fresh != id);
    let target = world.folder("target");
    assert_eq!(
        registry.locate(id, &target, &[], false, 3).unwrap(),
        LocateOutcome::Assigned
    );
}

#[test]
fn symlink_loop_is_missing() {
    let world = World::new();
    let notes = world.folder("p/notes");
    let other = world.folder("other");
    let (id, _) = opened(path_registry(&world.dirs).open_folder(&notes, 1).unwrap());
    fs::remove_dir_all(world.root.join("p")).unwrap();
    symlink(world.root.join("q"), world.root.join("p")).unwrap();
    symlink(world.root.join("p"), world.root.join("q")).unwrap();
    let mut registry = path_registry(&world.dirs);
    assert_eq!(
        registry.statuses().unwrap(),
        [(id, VaultStatus::Missing { last_path: notes })]
    );
    assert!(opened(registry.open_folder(&other, 2).unwrap()).1);
    let target = world.folder("target");
    assert_eq!(
        registry.locate(id, &target, &[], false, 3).unwrap(),
        LocateOutcome::Assigned
    );
}

#[test]
fn unreadable_ancestor_is_unavailable() {
    let world = World::new();
    let notes = world.folder("zone/locked/notes");
    let gone = world.folder("gone");
    let other = world.folder("other");
    let mut registry = path_registry(&world.dirs);
    let (id, _) = opened(registry.open_folder(&notes, 1).unwrap());
    let (gone_id, _) = opened(registry.open_folder(&gone, 1).unwrap());
    fs::remove_dir(&gone).unwrap();
    let t1 = world.folder("t1");
    let t2 = world.folder("t2");
    let locked = world.root.join("zone/locked");
    fs::set_permissions(&locked, fs::Permissions::from_mode(0o000)).unwrap();
    let mut registry = path_registry(&world.dirs);
    let statuses = registry.statuses();
    let opened_other = registry.open_folder(&other, 2);
    let opened_zone = registry.open_folder(&world.root.join("zone"), 2);
    let locate_it = registry.locate(id, &t1, &[], false, 3);
    let locate_gone = registry.locate(gone_id, &t2, &[], false, 3);
    fs::set_permissions(&locked, fs::Permissions::from_mode(0o700)).unwrap();
    let error = EntryError::Io {
        path: notes.clone(),
        kind: io::ErrorKind::PermissionDenied,
        errno: Some(libc::EACCES),
    };
    let statuses: BTreeMap<VaultId, VaultStatus> = statuses.unwrap().into_iter().collect();
    assert_eq!(
        statuses[&id],
        VaultStatus::Unavailable {
            last_path: notes.clone(),
            error: error.clone()
        }
    );
    assert_eq!(statuses[&gone_id], VaultStatus::Missing { last_path: gone });
    assert!(opened(opened_other.unwrap()).1);
    assert_eq!(
        opened_zone.unwrap(),
        OpenOutcome::Refused(Refusal::Nested {
            other: id,
            nesting: Nesting::Contains
        })
    );
    assert!(matches!(
        locate_it,
        Err(RegistryError::Unavailable { id: failed, error: e }) if failed == id && e == error
    ));
    assert_eq!(locate_gone.unwrap(), LocateOutcome::Assigned);
    let statuses: BTreeMap<VaultId, VaultStatus> =
        registry.statuses().unwrap().into_iter().collect();
    assert_eq!(statuses[&id], VaultStatus::Live { path: notes });
}

#[derive(Clone, Copy)]
struct ScriptedBookmarks;

impl Bookmarks for ScriptedBookmarks {
    fn create(&self, folder: &Path) -> Result<Vec<u8>, BookmarkError> {
        if folder.ends_with("nocreate") {
            return Err(BookmarkError::Io {
                path: folder.to_owned(),
                source: io::Error::from_raw_os_error(libc::EACCES),
            });
        }
        PathBookmarks.create(folder)
    }

    fn resolve(&self, data: &[u8]) -> Result<Option<Resolved>, BookmarkError> {
        if data == b"eio" {
            return Err(BookmarkError::Io {
                path: PathBuf::from("/eio"),
                source: io::Error::from_raw_os_error(libc::EIO),
            });
        }
        if let Some(path) = data.strip_prefix(b"stale:") {
            return Ok(Some(Resolved {
                path: PathBuf::from(
                    std::str::from_utf8(path).expect("scripted bookmarks hold UTF-8 paths"),
                ),
                stale: true,
            }));
        }
        PathBookmarks.resolve(data)
    }

    fn start_access(&self, _folder: &Path) -> bool {
        true
    }

    fn stop_access(&self, _folder: &Path) {}
}

#[test]
fn unavailable_entry_blocks_overlap_but_claims_nothing() {
    let world = World::new();
    let shared = world.folder("area/shared");
    let nocreate = world.folder("nocreate");
    let gone = world.folder("gone");
    let mut seed = Registry::default();
    let flaky = VaultId::parse("00000000-0000-4000-8000-000000000001").unwrap();
    let stuck = VaultId::parse("00000000-0000-4000-8000-000000000002").unwrap();
    let missing = VaultId::parse("00000000-0000-4000-8000-000000000003").unwrap();
    let entry = |bookmark: Vec<u8>, last_path: &Path| Entry {
        bookmark,
        last_path: last_path.to_owned(),
        last_opened: None,
    };
    seed.vaults.insert(flaky, entry(b"eio".to_vec(), &shared));
    let stale = format!("stale:{}", nocreate.display()).into_bytes();
    seed.vaults.insert(stuck, entry(stale, &nocreate));
    seed.vaults
        .insert(missing, entry(PathBookmarks.create(&gone).unwrap(), &gone));
    fs::remove_dir(&gone).unwrap();
    seed.save(&world.dirs.registry_file()).unwrap();
    let t = world.folder("t");
    let mut registry =
        VaultRegistry::load(world.dirs.clone(), ScriptedBookmarks, SystemVolume).unwrap();
    let eio = EntryError::Io {
        path: PathBuf::from("/eio"),
        kind: io::Error::from_raw_os_error(libc::EIO).kind(),
        errno: Some(libc::EIO),
    };
    let eacces = EntryError::Io {
        path: nocreate.clone(),
        kind: io::ErrorKind::PermissionDenied,
        errno: Some(libc::EACCES),
    };
    assert!(eio.to_string().starts_with("/eio: "));
    assert!(eio.to_string().contains("Input/output error"), "{eio}");
    assert_eq!(
        registry.statuses().unwrap(),
        [
            (
                flaky,
                VaultStatus::Unavailable {
                    last_path: shared.clone(),
                    error: eio.clone()
                }
            ),
            (
                stuck,
                VaultStatus::Unavailable {
                    last_path: nocreate.clone(),
                    error: eacces.clone()
                }
            ),
            (missing, VaultStatus::Missing { last_path: gone }),
        ]
    );
    let unavailable = |result: Result<(), RegistryError>, id: VaultId, error: &EntryError| matches!(result, Err(RegistryError::Unavailable { id: i, error: e }) if i == id && &e == error);
    assert!(unavailable(
        registry.open_folder(&shared, 2).map(|_| ()),
        flaky,
        &eio
    ));
    assert!(unavailable(
        registry.locate(missing, &shared, &[], false, 2).map(|_| ()),
        flaky,
        &eio
    ));
    assert!(unavailable(
        registry.locate(flaky, &t, &[], false, 2).map(|_| ()),
        flaky,
        &eio
    ));
    assert!(unavailable(
        registry.locate(stuck, &t, &[], false, 2).map(|_| ()),
        stuck,
        &eacces
    ));
    let inner = world.folder("area/shared/inner");
    assert_eq!(
        registry.open_folder(&inner, 2).unwrap(),
        OpenOutcome::Refused(Refusal::Nested {
            other: flaky,
            nesting: Nesting::Inside
        })
    );
    assert_eq!(
        registry
            .locate(missing, &world.root.join("area"), &[], false, 2)
            .unwrap(),
        LocateOutcome::Refused(Refusal::Nested {
            other: flaky,
            nesting: Nesting::Contains
        })
    );
    assert_eq!(world.on_disk(), seed);
    let elsewhere = world.folder("elsewhere");
    let (fresh, created) = opened(registry.open_folder(&elsewhere, 3).unwrap());
    assert!(created);
    let found = world.folder("found");
    assert_eq!(
        registry.locate(missing, &found, &[], false, 4).unwrap(),
        LocateOutcome::Assigned
    );
    registry.remove_vault(flaky).unwrap();
    let keys: Vec<VaultId> = world.on_disk().vaults.keys().copied().collect();
    let mut expected = vec![stuck, missing, fresh];
    expected.sort();
    assert_eq!(keys, expected);
}

#[test]
fn malformed_bookmark_is_unavailable() {
    let world = World::new();
    let mut seed = Registry::default();
    let id = VaultId::random();
    seed.vaults.insert(
        id,
        Entry {
            bookmark: b"junk".to_vec(),
            last_path: PathBuf::from("/somewhere"),
            last_opened: Some(1),
        },
    );
    seed.save(&world.dirs.registry_file()).unwrap();
    let mut registry = path_registry(&world.dirs);
    assert_eq!(
        registry.statuses().unwrap(),
        [(
            id,
            VaultStatus::Unavailable {
                last_path: PathBuf::from("/somewhere"),
                error: EntryError::MalformedBookmark
            }
        )]
    );
    assert!(opened(registry.open_folder(&world.folder("other"), 2).unwrap()).1);
    assert_eq!(world.on_disk().vaults[&id], seed.vaults[&id]);
}

#[test]
fn duplicate_ids_are_corrupt() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("vaults.json");
    let id = "11111111-1111-4111-8111-111111111111";
    let other = "22222222-2222-4222-8222-222222222222";
    let entry = |path: &str| {
        format!("{{\"bookmark\": \"00\", \"last_path\": \"{path}\", \"last_opened\": null}}")
    };
    let duplicated = format!(
        "{{\"schema\": 1, \"vaults\": {{\"{id}\": {}, \"{other}\": {}, \"{id}\": {}}}}}",
        entry("/a"),
        entry("/b"),
        entry("/c")
    );
    fs::write(&file, &duplicated).unwrap();
    let error = Registry::load(&file).unwrap_err();
    assert!(
        matches!(&error, RegistryError::Corrupt { path, detail } if path == &file && detail.contains(id)),
        "{error:?}"
    );
    assert_eq!(fs::read_to_string(&file).unwrap(), duplicated);
    fs::write(&file, "{\"schema\": 1, \"vaults\": []}").unwrap();
    assert!(matches!(
        Registry::load(&file),
        Err(RegistryError::Corrupt { detail, .. }) if detail.contains("a map of vault ids to entries")
    ));
    let twice_schema = "{\"schema\": 1, \"schema\": 1, \"vaults\": {}}";
    fs::write(&file, twice_schema).unwrap();
    assert!(matches!(
        Registry::load(&file),
        Err(RegistryError::Corrupt { .. })
    ));
    let distinct = format!(
        "{{\"schema\": 1, \"vaults\": {{\"{id}\": {}, \"{other}\": {}}}}}",
        entry("/a"),
        entry("/b")
    );
    fs::write(&file, distinct).unwrap();
    assert_eq!(Registry::load(&file).unwrap().vaults.len(), 2);
}

#[test]
fn two_registries_keep_both_entries() {
    let world = World::new();
    let mut first = world.registry();
    let mut second = world.registry();
    let a_folder = world.folder("a");
    let b_folder = world.folder("b");
    let (a, _) = opened(first.open_folder(&a_folder, 1).unwrap());
    let (b, _) = opened(second.open_folder(&b_folder, 2).unwrap());
    let mut both = vec![a, b];
    both.sort();
    let keys = |r: &Registry| r.vaults.keys().copied().collect::<Vec<_>>();
    assert_eq!(keys(&world.on_disk()), both);
    assert_eq!(keys(second.registry()), both);
    assert_eq!(first.statuses().unwrap().len(), 2);
    assert_eq!(keys(first.registry()), both);
    first.remove_vault(b).unwrap();
    assert_eq!(
        opened(second.open_folder(&a_folder, 3).unwrap()),
        (a, false)
    );
    assert_eq!(keys(&world.on_disk()), [a]);
    assert!(temp_files(&world.dirs.app_support).is_empty());
}

#[test]
fn parallel_registries_keep_every_entry() {
    let world = World::new();
    let threads = 6;
    let per_thread = 5;
    let folders: Vec<Vec<PathBuf>> = (0..threads)
        .map(|t| {
            (0..per_thread)
                .map(|i| world.folder(&format!("t{t}/v{i}")))
                .collect()
        })
        .collect();
    std::thread::scope(|scope| {
        for mine in &folders {
            let dirs = world.dirs.clone();
            scope.spawn(move || {
                for folder in mine {
                    let mut registry = path_registry(&dirs);
                    assert!(opened(registry.open_folder(folder, 1).unwrap()).1);
                }
            });
        }
    });
    let on_disk = world.on_disk();
    assert_eq!(on_disk.vaults.len(), threads * per_thread);
    let mut paths: Vec<PathBuf> = on_disk
        .vaults
        .values()
        .map(|e| e.last_path.clone())
        .collect();
    paths.sort();
    let mut expected: Vec<PathBuf> = folders.into_iter().flatten().collect();
    expected.sort();
    assert_eq!(paths, expected);
    assert!(temp_files(&world.dirs.app_support).is_empty());
}

#[test]
fn fresh_id_skips_taken_ids() {
    let ids: Vec<VaultId> = (1..=3u128)
        .map(|n| VaultId::parse(&uuid_text(n)).unwrap())
        .collect();
    let mut taken = BTreeMap::new();
    for id in &ids[..2] {
        taken.insert(
            *id,
            Entry {
                bookmark: Vec::new(),
                last_path: PathBuf::from("/"),
                last_opened: None,
            },
        );
    }
    let mut script = vec![ids[0], ids[1], ids[0], ids[2]].into_iter();
    let mut calls = 0;
    let fresh = VaultId::fresh(&taken, || {
        calls += 1;
        script.next().expect("script has a free id")
    });
    assert_eq!((fresh, calls), (ids[2], 4));
    let mut calls = 0;
    let first = VaultId::fresh(&BTreeMap::new(), || {
        calls += 1;
        ids[0]
    });
    assert_eq!((first, calls), (ids[0], 1));
}
