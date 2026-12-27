//! Compile the native BOOM sources or run the reference Scala elaborator.
//! Each invocation creates new input for CIRCT and checks the Lean proof.
use crate::{boom, cache, checked, Compiler};
use anyhow::{ensure, Context, Result};
use clap::ValueEnum;
use serde::Serialize;
use std::fs;
use std::path::Path;
use std::process::{Command, Stdio};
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
pub enum Ir {
    Direct,
    Firrtl,
}

#[derive(Clone, Copy, Debug, ValueEnum, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Profile {
    /// Full CIRCT pipeline with per-pass verification.
    Release,
    /// Reduced BOOM pipeline for direct MLIR. Tuned firtool for textual FIRRTL.
    Fast,
    /// Full CIRCT pipeline without per-pass verification for direct MLIR.
    Stock,
    Icarus,
}

impl Frontend {
    fn command(self, tools: &Path, source: Option<&Path>) -> Result<Command> {
        match self {
            Self::Native => {
                let root = Path::new(env!("CARGO_MANIFEST_DIR"));
                let default = root.join("cold/boom");
                let source = source.unwrap_or(&default);
                ensure!(
                    source.is_dir(),
                    "expected native source directory {}",
                    source.display()
                );
                // The child process runs in a fresh directory, while --source
                // is relative to the directory from which fc was invoked.
                let source = source.canonicalize()?;
                let binary = tools.join("chisel");
                ensure!(
                    binary.is_file(),
                    "missing native Chisel compiler. Run make cold-tools"
                );
                let mut cmd = Command::new(binary);
                cmd.arg(source);
                Ok(cmd)
            }
            Self::Jvm => {
                ensure!(source.is_none(), "--source requires --frontend native");
                let java = fs::read_to_string(tools.join("java"))
                    .context("run python3 cold/prepare.py first")?;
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
            Self::Stock => anyhow::bail!("stock requires --ir direct"),
            Self::Icarus => Compiler::boom_simulator(),
        }
    }
}

pub fn run(
    frontend: Frontend,
    ir: Option<Ir>,
    profile: Profile,
    circt_timing: bool,
    source: Option<&Path>,
    out: &Path,
) -> Result<()> {
    let tools = Path::new(env!("CARGO_MANIFEST_DIR")).join(".tools/cold");
    let workspace = tempfile::tempdir()?;
    let dir = workspace.path().canonicalize()?;
    let rtl = dir.join("rtl");
    fs::create_dir(&rtl)?;
    let ir = ir.unwrap_or(match frontend {
        Frontend::Native => Ir::Direct,
        Frontend::Jvm => Ir::Firrtl,
    });
    ensure!(
        !matches!((frontend, ir), (Frontend::Native, Ir::Firrtl)),
        "native Chisel requires --ir direct. Use --frontend jvm for textual FIRRTL"
    );
    let mut gen = frontend.command(&tools, source)?;
    let gc_args: Vec<_> = gen
        .get_args()
        .take_while(|a| a.to_string_lossy().starts_with("-X"))
        .map(|a| a.to_string_lossy().into_owned())
        .collect();
    let mut lower;
    let input;
    let flags;
    match ir {
        Ir::Direct => {
            // No lookup of firtool, text serialization or MLIR assembly parser.
            let binary = tools.join("direct");
            ensure!(
                binary.is_file(),
                "missing CIRCT builder. Run make direct-tools"
            );
            input = dir.join("BoomTile.fcb");
            gen.arg(&input);
            if matches!(frontend, Frontend::Jvm) {
                gen.arg("--direct");
            }
            lower = Command::new(binary);
            let mode = match profile {
                Profile::Release => "release",
                Profile::Stock => "stock",
                Profile::Fast => "fast",
                Profile::Icarus => "icarus",
            };
            lower.current_dir(&rtl).arg(&input).arg(mode);
            flags = if circt_timing {
                vec![mode, "--timing"]
            } else {
                vec![mode]
            };
            if circt_timing {
                lower.arg("--timing");
            }
        }
        Ir::Firrtl => {
            input = dir.join("BoomTile.fir");
            gen.arg(&input);
            let mut compiler = profile.compiler()?;
            if circt_timing {
                compiler
                    .flags
                    .extend(["--mlir-timing", "--mlir-timing-display=list"]);
            }
            lower = compiler.command(&rtl);
            lower.arg(&input).args(["--split-verilog", "-o", "."]);
            flags = compiler.flags;
        }
    }
    let t = Instant::now();
    let output = gen
        .current_dir(&dir)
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
    let bytes = fs::metadata(&input)
        .context("generator produced no input")?
        .len();
    ensure!(bytes > 0, "empty generator output");
    // Both frontends target the same 10-bit port. Check Lean in parallel
    // with CIRCT, then require a byte match with the actual RTL obligation.
    let (detail, circt, proof, digest) = std::thread::scope(|scope| -> Result<_> {
        let verify = scope.spawn(|| -> Result<_> {
            let proof = boom::check_ids(HARTS, 10)?;
            let digest = blake3::Hasher::new().update_mmap(&input)?.finalize();
            Ok((proof, digest))
        });
        let t = Instant::now();
        let detail = match ir {
            Ir::Direct => {
                let result = lower
                    .stderr(Stdio::inherit())
                    .output()
                    .context("launching direct CIRCT builder")?;
                ensure!(
                    result.status.success(),
                    "direct CIRCT builder failed ({})",
                    result.status
                );
                let timings: serde_json::Value = serde_json::from_slice(&result.stdout)
                    .context("missing direct CIRCT metrics")?;
                for key in ["mlir_ms", "passes_ms"] {
                    ensure!(
                        timings[key].as_f64().is_some_and(|v| v > 0.),
                        "invalid {key}"
                    );
                }
                timings
            }
            Ir::Firrtl => {
                checked(&mut lower)?;
                serde_json::Value::Null
            }
        };
        let circt = t.elapsed();
        let (proof, digest) = verify
            .join()
            .map_err(|_| anyhow::anyhow!("proof worker failed"))??;
        Ok((detail, circt, proof, digest))
    })?;
    let t = Instant::now();
    let lean = boom::link(&rtl, out, HARTS, boom::Verification::Checked(proof))?;
    let link = t.elapsed();
    let to_ms = |d: std::time::Duration| d.as_secs_f64() * 1000.;
    let metrics = serde_json::json!({
        "frontend":frontend, "profile":profile, "ir":ir, "cores":HARTS,
        "elaborate_ms":to_ms(elaborate), "circt_ms":to_ms(circt),
        "lean_parallel":true, "link_ms":to_ms(link), "lean_ms":to_ms(lean), "direct":detail,
        "input_bytes":bytes, "input_digest":digest.to_hex().as_str(),
        "flags":flags, "heap_args":gc_args,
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
