//! A completed entry is immutable. A failed lower or a racing writer cannot
//! publish a partial file list. Check contents on hits, including collateral.
use anyhow::{ensure, Context, Result};
use blake3::Hasher;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use tempfile::{NamedTempFile, TempDir};

#[derive(Default)]
pub struct Key(Hasher);

impl Key {
    pub fn bytes(&mut self, block: &[u8]) {
        self.0.update(&(block.len() as u64).to_le_bytes());
        self.0.update(block);
    }

    pub fn file(&mut self, path: &Path) -> Result<()> {
        // Use parallel, memory-mapped content hashing for large CIRCT inputs.
        let mut sum = Hasher::new();
        sum.update_mmap_rayon(path)
            .with_context(|| format!("reading {}", path.display()))?;
        self.bytes(sum.finalize().as_bytes());
        Ok(())
    }

    pub fn finish(self) -> String {
        self.0.finalize().to_hex().to_string()
    }
}

const SEAL: &str = ".fc-blake3";

fn tree(path: &Path, key: &mut Key) -> Result<()> {
    let mut files: Vec<_> = fs::read_dir(path)?.collect::<std::io::Result<_>>()?;
    files.sort_by_key(|e| e.file_name());
    for entry in files {
        let name = entry.file_name();
        if name == SEAL {
            continue;
        }
        key.bytes(name.as_encoded_bytes());
        let kind = entry.file_type()?;
        if kind.is_dir() {
            key.bytes(b"dir");
            tree(&entry.path(), key)?;
            key.bytes(b"end");
        } else {
            ensure!(
                kind.is_file(),
                "unexpected cache entry {}",
                entry.path().display()
            );
            key.bytes(b"file");
            key.file(&entry.path())?;
        }
    }
    Ok(())
}

fn seal(dir: &Path, id: &str) -> Result<String> {
    let mut key = Key::default();
    key.bytes(id.as_bytes());
    tree(dir, &mut key)?;
    Ok(key.finish())
}

pub struct Entry {
    pub path: PathBuf,
    pub hit: bool,
    _scratch: Option<TempDir>,
}

pub fn get(
    root: &Path,
    key: Key,
    fresh: bool,
    compile: impl FnOnce(&Path) -> Result<()>,
) -> Result<Entry> {
    let id = key.finish();
    fs::create_dir_all(root)?;
    let root = root.canonicalize()?;
    let path = root.join(&id);
    if fresh || !path.try_exists()? {
        let stage = TempDir::new_in(&root)?;
        compile(stage.path())?;
        if fresh {
            return Ok(Entry {
                path: stage.path().into(),
                hit: false,
                _scratch: Some(stage),
            });
        }
        fs::write(stage.path().join(SEAL), seal(stage.path(), &id)?)?;
        match fs::rename(stage.path(), &path) {
            Ok(()) => {
                return Ok(Entry {
                    path,
                    hit: false,
                    _scratch: None,
                })
            }
            Err(e) if !path.try_exists()? => return Err(e.into()),
            Err(_) => (), // Another process won. Validate its result.
        }
    }
    ensure!(
        fs::read_to_string(path.join(SEAL)).ok() == Some(seal(&path, &id)?),
        "damaged cache entry {}. Move it aside before retrying",
        path.display()
    );
    Ok(Entry {
        path,
        hit: true,
        _scratch: None,
    })
}

/// Don't invalidate an incremental downstream compile when nothing changed.
pub fn publish(path: &Path, bytes: &[u8]) -> Result<()> {
    if fs::read(path).is_ok_and(|old| old == bytes) {
        return Ok(());
    }
    let mut file = NamedTempFile::new_in(path.parent().unwrap())?;
    file.write_all(bytes)?;
    file.persist(path)?;
    Ok(())
}
