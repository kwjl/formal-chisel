//! End-to-end tests with real CIRCT. Run with cargo test --test cli -- --ignored.
#![cfg(unix)]

use formal_chisel::dsl::Module;
use std::fs;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn fc(root: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_fc"))
        .current_dir(root)
        .args(args)
        .output()
        .unwrap()
}

fn success(root: &Path, result: Output, mode: &str) -> PathBuf {
    let log = String::from_utf8_lossy(&result.stderr);
    assert!(result.status.success(), "{log}");
    assert!(log.lines().any(|line| line.starts_with(mode)), "{log}");
    let artifact = root.join(String::from_utf8(result.stdout).unwrap().trim());
    assert!(artifact.exists(), "missing {}", artifact.display());
    artifact
}

fn failure(result: Output) -> String {
    assert!(!result.status.success(), "{result:?}");
    assert!(result.stdout.is_empty(), "{result:?}");
    String::from_utf8(result.stderr).unwrap()
}

#[test]
fn cold_build_rejects_snapshot_cache_and_proof_bypass() {
    let tmp = tempfile::tempdir().unwrap();
    for option in ["snapshot.fir", "--cache", "--no-verify", "--cores"] {
        let error = failure(fc(tmp.path(), &["cold", option]));
        assert!(error.contains("unexpected argument"), "{error}");
    }
    assert!(fs::read_dir(tmp.path()).unwrap().next().is_none());
}

#[test]
#[ignore = "requires firtool"]
fn build_reuses_one_core_per_configuration_and_rejects_damage() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let build = |cores: &str, rob: &str, issue: &str, out: &str| {
        fc(
            root,
            &[
                "build",
                "--cores",
                cores,
                "--rob",
                rob,
                "--issue",
                issue,
                "--cache",
                "core cache",
                "--out",
                out,
            ],
        )
    };
    let first = success(root, build("1", "4", "1", "single"), "compiled");
    let inode = fs::metadata(&first).unwrap().ino();
    let again = success(root, build("1", "4", "1", "single"), "cache hit");
    assert_eq!(again, first);
    // Republishing unchanged output would invalidate incremental downstream builds.
    assert_eq!(fs::metadata(&again).unwrap().ino(), inode);

    let multi = success(root, build("3", "4", "1", "triple"), "cache hit");
    let cache = root.join("core cache");
    let mut entries = fs::read_dir(&cache).unwrap();
    let core_path = entries.next().unwrap().unwrap().path().join("Core.sv");
    assert!(entries.next().is_none());
    let core = fs::read_to_string(&core_path).unwrap();
    assert!(core.contains("module Core"));
    for (artifact, harts) in [(&first, 1), (&multi, 3)] {
        let sv = fs::read_to_string(artifact).unwrap();
        assert!(sv.starts_with(&core));
        assert_eq!(sv.matches("Core hart").count(), harts);
    }
    for file in ["Core.fir", "Properties.lean", "Rob.lean"] {
        let original = fs::read(root.join("single").join(file)).unwrap();
        assert!(!original.is_empty());
        assert_eq!(original, fs::read(root.join("triple").join(file)).unwrap());
    }

    for (rob, issue, dest) in [("8", "1", "deeper"), ("4", "2", "wider")] {
        let changed = success(root, build("1", rob, issue, dest), "compiled");
        assert_ne!(fs::read(&changed).unwrap(), fs::read(&first).unwrap());
    }
    assert_eq!(fs::read_dir(&cache).unwrap().count(), 3);

    fs::write(&core_path, "// modified").unwrap();
    let error = failure(build("1", "4", "1", "damaged"));
    assert!(error.contains("damaged cache entry"), "{error}");
    assert!(!root.join("damaged").exists());
}

#[test]
#[ignore = "requires firtool"]
fn lower_tracks_input_bytes_and_keeps_previous_artifacts() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    let lower = || fc(root, &["lower", "Tiny.fir", "--out", "split output"]);
    let write_source = |value| {
        let m = Module::new("Tiny");
        m.output("bit_out", m.lit(1, value));
        fs::write(root.join("Tiny.fir"), m.firrtl()).unwrap();
    };

    write_source(0);
    let first = success(root, lower(), "compiled");
    let list = fs::read_to_string(first.join("filelist.f")).unwrap();
    assert!(list.lines().any(|line| line.ends_with("Tiny.sv")));
    let original = fs::read_to_string(first.join("Tiny.sv")).unwrap();
    assert!(original.contains("module Tiny"));
    assert_eq!(success(root, lower(), "cache hit"), first);

    write_source(1); // Same path and size, different circuit.
    let changed = success(root, lower(), "compiled");
    assert_ne!(first, changed);
    assert_ne!(
        fs::read_to_string(changed.join("Tiny.sv")).unwrap(),
        original
    );
    assert_eq!(fs::read_to_string(first.join("Tiny.sv")).unwrap(), original);
}

#[test]
#[ignore = "requires firtool"]
fn invalid_inputs_do_not_publish() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path();
    failure(fc(
        root,
        &["build", "--rob", "3", "--cache", "cache", "--out", "bad"],
    ));
    assert!(!root.join("bad").exists());

    fs::write(root.join("Broken.fir"), "invalid FIRRTL").unwrap();
    failure(fc(root, &["lower", "Broken.fir", "--out", "failed"]));
    let output = root.join("failed");
    assert!(!output.exists() || fs::read_dir(output).unwrap().next().is_none());
}
