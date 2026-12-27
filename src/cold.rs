//! Same generator and back end, separate fresh process per run. There is no
//! FIRRTL input option, cache lookup or previously generated RTL on this path.
use crate::{boom, cache, checked, Compiler};
use anyhow::{ensure, Context, Result};
use clap::ValueEnum;
use serde::Serialize;
use std::fs;
use std::path::Path;
use std::process::Command;
use std::time::Instant;

const HARTS: usize = 64;

#[derive(Clone, Copy, Debug, ValueEnum, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Frontend {
    Native,
    Jvm,
}

#[derive(Clone, Copy, Debug, ValueEnum, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Profile {
    Release,
    Fast,
    Icarus,
}

impl Frontend {
    fn command(self, tools: &Path) -> Result<Command> {
        match self {
            Self::Native => {
                let binary = tools.join("elaborate");
                ensure!(
                    binary.is_file(),
                    "missing native generator. Run make cold-tools"
                );
                // The default adaptive heap triggers over 100 collections
                // while building this graph. Size it for the transient objects.
                let mut cmd = Command::new(binary);
                cmd.args(["-Xms6g", "-Xmx10g", "-Xmn3g"]);
                Ok(cmd)
            }
            Self::Jvm => {
                let java =
                    fs::read_to_string(tools.join("java")).context("run make cold-tools first")?;
                let cp = fs::read_to_string(tools.join("classpath"))?;
                let mut cmd = Command::new(java.trim());
                cmd.args(["-Xmx10g", "-cp", cp.trim(), "cold.Elaborate"]);
                Ok(cmd)
            }
        }
    }
}

impl Profile {
    fn compiler(self) -> Result<Compiler> {
        match self {
            Self::Release => Compiler::new(&["--lowering-options=disallowPortDeclSharing"]),
            Self::Fast => Compiler::new(&[
                "--lowering-options=disallowPortDeclSharing",
                "--verify-each=false",
                "--ignore-info-locators",
                "--strip-fir-debug-info=false",
                "--num-threads=8",
            ]),
            Self::Icarus => Compiler::boom_simulator(),
        }
    }
}

pub fn run(frontend: Frontend, profile: Profile, circt_timing: bool, out: &Path) -> Result<()> {
    let tools = Path::new(env!("CARGO_MANIFEST_DIR")).join(".tools/cold");
    let workspace = tempfile::tempdir()?;
    let dir = workspace.path().canonicalize()?;
    let fir = dir.join("BoomTile.fir");
    let rtl = dir.join("rtl");
    fs::create_dir(&rtl)?;
    let mut gen = frontend.command(&tools)?;
    let mut compiler = profile.compiler()?;
    if circt_timing {
        compiler
            .flags
            .extend(["--mlir-timing", "--mlir-timing-display=list"]);
    }
    let t = Instant::now();
    let gc_args: Vec<_> = gen
        .get_args()
        .take_while(|a| a.to_string_lossy().starts_with("-X"))
        .map(|a| a.to_string_lossy().into_owned())
        .collect();
    let output = gen
        .current_dir(&dir)
        .arg(&fir)
        .output()
        .context("launching Chisel generator")?;
    let elaborate = t.elapsed();
    let mut log = output.stdout;
    log.extend_from_slice(&output.stderr);
    ensure!(
        output.status.success(),
        "Chisel failed ({})\n{}",
        output.status,
        String::from_utf8_lossy(&log)
    );
    let bytes = fs::metadata(&fir)
        .context("generator did not emit FIRRTL")?
        .len();
    ensure!(bytes > 0, "empty FIRRTL");
    let t = Instant::now();
    checked(
        compiler
            .command(&rtl)
            .arg(&fir)
            .args(["--split-verilog", "-o", "."]),
    )?;
    let circt = t.elapsed();
    let t = Instant::now();
    let lean = boom::link(&rtl, out, HARTS, true)?;
    let link = t.elapsed().saturating_sub(lean);
    // Compare the elaborator outputs as well as the final RTL. Include this
    // work in the timed CLI invocation, outside individual tool timings.
    let digest = blake3::Hasher::new().update_mmap_rayon(&fir)?.finalize();
    let to_ms = |d: std::time::Duration| d.as_secs_f64() * 1000.;
    let metrics = serde_json::json!({
        "frontend":frontend, "profile":profile, "cores":HARTS,
        "elaborate_ms":to_ms(elaborate), "circt_ms":to_ms(circt),
        "link_ms":to_ms(link), "lean_ms":to_ms(lean),
        "fir_bytes":bytes, "fir_digest":digest.to_hex().as_str(),
        "flags":compiler.flags, "heap_args":gc_args,
    });
    cache::publish(&out.join("elaboration.log"), &log)?;
    cache::publish(
        &out.join("metrics.json"),
        &serde_json::to_vec_pretty(&metrics)?,
    )?;
    eprintln!(
        "Chisel {:.1} ms, CIRCT {:.1} ms, link {:.1} ms, Lean {:.1} ms",
        to_ms(elaborate),
        to_ms(circt),
        to_ms(link),
        to_ms(lean)
    );
    println!("{}", out.join("BoomCluster.sv").display());
    Ok(())
}
