use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

pub struct Image {
    pub mount: PathBuf,
    _dir: tempfile::TempDir,
}

fn hdiutil(args: &[&OsStr]) {
    let out = Command::new("hdiutil")
        .args(args)
        .output()
        .expect("hdiutil must be installed to run the disk image tests");
    assert!(
        out.status.success(),
        "hdiutil {args:?} failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

impl Image {
    pub fn attach(base: &Path, filesystem: &str, mount_name: &str) -> Image {
        let dir = tempfile::Builder::new()
            .prefix("strata-image-")
            .tempdir_in(base)
            .expect("temp dir");
        let image = dir.path().join("vault.dmg");
        let mount = dir.path().join(mount_name);
        fs::create_dir(&mount).expect("mount point");
        hdiutil(&[
            "create".as_ref(),
            "-size".as_ref(),
            "16m".as_ref(),
            "-fs".as_ref(),
            filesystem.as_ref(),
            "-volname".as_ref(),
            "STRATAX".as_ref(),
            image.as_os_str(),
        ]);
        hdiutil(&[
            "attach".as_ref(),
            "-nobrowse".as_ref(),
            "-mountpoint".as_ref(),
            mount.as_os_str(),
            image.as_os_str(),
        ]);
        Image { mount, _dir: dir }
    }
}

impl Drop for Image {
    fn drop(&mut self) {
        let detached = Command::new("hdiutil")
            .args(["detach".as_ref(), "-force".as_ref(), self.mount.as_os_str()])
            .output();
        if !std::thread::panicking() {
            let out = detached.expect("hdiutil detach runs");
            assert!(
                out.status.success(),
                "hdiutil detach failed: {}",
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }
}
