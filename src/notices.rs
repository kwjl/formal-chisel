//! Collateral for the native CLI. Keep hot paths independent of Python and the source tree.
use crate::cache;
use anyhow::{ensure, Result};
use std::{env, fs, path::Path};

pub const FILE: &str = "FC-LICENSES.txt";

macro_rules! inventory {
    ($($path:literal),* $(,)?) => {
        concat!(
            "Formal Chisel | conservative attribution inventory, not release clearance.\n",
            "Apache-2.0 covers original project work only. Check all supplied IP separately.\n",
            $("\n--- ", $path, " ---\n", include_str!(concat!("../", $path)),)*
        )
    };
}

pub fn bundle() -> Result<Vec<u8>> {
    let mut bytes = inventory!(
        "LICENSE",
        "NOTICE",
        "cold/direct/LICENSE.circt",
        "cold/boom-licenses/README.md",
        "cold/boom-licenses/LICENSE",
        "cold/boom-licenses/LICENSE.Berkeley",
        "cold/boom-licenses/LICENSE.SiFive",
        "cold/boom-licenses/LICENSE.jtag",
        "cold/boom-licenses/Chisel.LICENSE",
        "cold/boom-licenses/HardFloat.LICENSE",
        "cold/boom-licenses/HardFloat-notices.txt",
        "cold/boom-licenses/BOOM-notices.txt",
        "cold/chipyard/boom3/BOOM-notices.txt",
    )
    .as_bytes()
    .to_vec();
    if let Some(path) = env::var_os("FC_EXTRA_NOTICES") {
        let extra = fs::read(path)?;
        bytes.extend_from_slice(b"\n--- Supplied notices ---\n");
        bytes.extend(extra);
        ensure!(bytes.len() <= 4 << 20, "oversized license bundle");
    }
    Ok(bytes)
}

pub fn publish(out: &Path) -> Result<()> {
    cache::publish(&out.join(FILE), &bundle()?)
}
