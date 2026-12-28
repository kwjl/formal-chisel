//! Compile BOOM or Rocket sources or run the reference Scala elaborator.
//! Each invocation creates new input for CIRCT and checks the Lean proof.
use crate::{boom, cache, checked, diplomacy, Compiler};
use anyhow::{ensure, Context, Result};
use clap::ValueEnum;
use serde::Serialize;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

const HARTS: usize = 64;
const HART_BITS: u32 = 10;

#[derive(Clone, Copy, Debug, ValueEnum, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Frontend {
    Native,
    /// Compile upstream BOOM or Rocket generators and negotiate the tile boundary.
    Hybrid,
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

#[derive(clap::Args)]
pub struct Upstream {
    /// Directory containing the boom and rocket-chip source trees.
    #[arg(long, value_name = "DIR")]
    upstream: Option<PathBuf>,
    /// Scala entry point with the Config expression and Boundary definition.
    #[arg(long, value_name = "FILE.scala")]
    design: Option<PathBuf>,
}

fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

impl Upstream {
    fn sources(&self) -> Result<PathBuf> {
        self.upstream
            .clone()
            .unwrap_or_else(|| root().join(".tools/upstream"))
            .canonicalize()
            .context("missing BOOM and Rocket sources. Run make upstream-sources")
    }
    fn entry(&self) -> Result<PathBuf> {
        self.design
            .clone()
            .unwrap_or_else(|| root().join("cold/src/main/scala/Elaborate.scala"))
            .canonicalize()
            .context("missing Scala design entry point")
    }
}

pub fn configure(expr: Option<&str>, src: &Upstream) -> Result<()> {
    let mut cmd = Command::new(root().join(".tools/cold/chisel"));
    let sources = src.sources()?;
    match expr {
        Some(expr) => cmd.arg("--config").arg(sources).arg(expr),
        None => cmd.arg("--inspect").arg(sources).arg(src.entry()?),
    };
    checked(&mut cmd)
}

pub fn module(
    class: &str,
    files: &[PathBuf],
    params: &[String],
    out: &Path,
    interpret: bool,
) -> Result<()> {
    ensure!(
        !class.is_empty()
            && class
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_'),
        "invalid class name"
    );
    let tools = root().join(".tools/cold");
    let work = tempfile::tempdir()?;
    let dir = work.path().canonicalize()?;
    let events = dir.join("module.fcb");
    let mut cmd = Command::new(tools.join("chisel"));
    let built_in = matches!(
        class,
        "RocketALU" | "AMOALU" | "BoomRAS" | "ForwardingAgeLogic"
    );
    cmd.arg(if interpret || !built_in {
        "--generate"
    } else {
        "--module"
    })
    .arg(&events)
    .arg(class);
    for file in files {
        ensure!(
            file.extension().is_some_and(|ext| ext == "scala"),
            "expected a .scala file"
        );
        cmd.arg(file.canonicalize()?);
    }
    for param in params {
        ensure!(
            param
                .split_once('=')
                .is_some_and(|(key, value)| !key.is_empty() && value.parse::<i32>().is_ok()),
            "expected NAME=integer"
        );
        cmd.arg(param);
    }
    checked(&mut cmd)?;
    checked(
        Command::new(tools.join("direct"))
            .current_dir(&dir)
            .arg(&events)
            .arg("release"),
    )?;
    let name = format!("{class}.sv");
    ensure!(dir.join(&name).is_file(), "missing standalone RTL");
    let sv = boom::collect_verilog(&dir)?;
    fs::create_dir_all(out)?;
    cache::publish(&out.join(&name), &sv)?;
    println!("{}", out.join(name).display());
    Ok(())
}

impl Frontend {
    fn command(
        self,
        tools: &Path,
        source: Option<&Path>,
        upstream: &Upstream,
        report: &Path,
    ) -> Result<Command> {
        ensure!(
            matches!(self, Self::Hybrid)
                || (upstream.upstream.is_none() && upstream.design.is_none()),
            "--upstream and --design require --frontend hybrid"
        );
        match self {
            Self::Native | Self::Hybrid => {
                let root = Path::new(env!("CARGO_MANIFEST_DIR"));
                let binary = tools.join("chisel");
                ensure!(
                    binary.is_file(),
                    "missing native Chisel compiler. Run make cold-tools"
                );
                let mut cmd = Command::new(binary);
                if matches!(self, Self::Hybrid) {
                    ensure!(source.is_none(), "--source is for the original native port. Use --upstream for hybrid builds");
                    cmd.arg("--hybrid")
                        .arg(upstream.sources()?)
                        .arg(upstream.entry()?)
                        .arg(root.join("cold/meta/large.json"))
                        .arg(report);
                } else {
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
                    cmd.arg(source);
                }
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
    upstream: &Upstream,
    out: &Path,
) -> Result<()> {
    // A native or JVM reference build cannot attest to a prior hybrid
    // negotiation. Keep that output intact, including any user edits.
    if !matches!(frontend, Frontend::Hybrid) {
        for name in ["negotiation.json", "Diplomacy.lean"] {
            ensure!(
                !out.join(name).try_exists()?,
                "{} contains hybrid verification files. Choose a separate --out directory",
                out.display()
            );
        }
    }
    let tools = Path::new(env!("CARGO_MANIFEST_DIR")).join(".tools/cold");
    let workspace = tempfile::tempdir()?;
    let dir = workspace.path().canonicalize()?;
    let rtl = dir.join("rtl");
    fs::create_dir(&rtl)?;
    let ir = ir.unwrap_or(match frontend {
        Frontend::Native | Frontend::Hybrid => Ir::Direct,
        Frontend::Jvm => Ir::Firrtl,
    });
    ensure!(
        !matches!(
            (frontend, ir),
            (Frontend::Native | Frontend::Hybrid, Ir::Firrtl)
        ),
        "native Chisel requires --ir direct. Use --frontend jvm for textual FIRRTL"
    );
    let report = dir.join("negotiation.json");
    let mut gen = frontend.command(&tools, source, upstream, &report)?;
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
            input = dir.join("Tile.fcb");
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
    // All frontends target the same 10-bit port. Check Lean in parallel
    // with CIRCT, then require a byte match with the actual RTL obligation.
    let (detail, circt, proof, digest, routes) = std::thread::scope(|scope| -> Result<_> {
        // The two proofs have independent hypotheses. Start both immediately
        // and let each worker report its own elapsed time.
        let verify = scope.spawn(|| -> Result<_> {
            let proof = boom::check_ids(HARTS, HART_BITS)?;
            let digest = blake3::Hasher::new().update_mmap(&input)?.finalize();
            Ok((proof, digest))
        });
        let negotiation = matches!(frontend, Frontend::Hybrid).then(|| {
            scope.spawn(|| -> Result<_> {
                let start = Instant::now();
                let data = fs::read(&report).context("missing negotiated design")?;
                let theorem = diplomacy::verify(&serde_json::from_slice(&data)?, HARTS, HART_BITS)?;
                Ok((data, theorem, start.elapsed()))
            })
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
        let routes = negotiation
            .map(|worker| {
                worker
                    .join()
                    .map_err(|_| anyhow::anyhow!("negotiation proof worker failed"))?
            })
            .transpose()?;
        Ok((detail, circt, proof, digest, routes))
    })?;
    let t = Instant::now();
    let (tile, bus) = routes
        .as_ref()
        .map_or((boom::Tile::Boom, None), |(_, verified, _)| {
            (verified.tile, Some(verified.bus))
        });
    let other = match tile {
        boom::Tile::Boom => boom::Tile::Rocket,
        boom::Tile::Rocket => boom::Tile::Boom,
    };
    ensure!(
        !out.join(format!("{}.sv", other.cluster())).try_exists()?,
        "{} contains {}. Choose a separate --out directory for {}",
        out.display(),
        other.cluster(),
        tile.cluster()
    );
    let hart_time = boom::link_tile(
        &rtl,
        out,
        HARTS,
        boom::Verification::Checked(proof),
        tile,
        bus,
    )?;
    let diplomacy_time = if let Some((report, verified, elapsed)) = routes {
        cache::publish(&out.join("negotiation.json"), &report)?;
        cache::publish(&out.join("Diplomacy.lean"), verified.proof.as_bytes())?;
        elapsed
    } else {
        std::time::Duration::ZERO
    };
    let link = t.elapsed();
    let lean = hart_time.max(diplomacy_time);
    let to_ms = |d: std::time::Duration| d.as_secs_f64() * 1000.;
    let metrics = serde_json::json!({
        "frontend": frontend, "profile": profile, "ir": ir, "cores": HARTS, "tile": tile.module(),
        "elaborate_ms": to_ms(elaborate), "circt_ms": to_ms(circt), "link_ms": to_ms(link),
        "hart_id_lean_ms": to_ms(hart_time), "diplomacy_lean_ms": to_ms(diplomacy_time),
        "lean_parallel": true, "lean_ms": to_ms(lean), "direct": detail,
        "input_bytes": bytes, "input_digest": digest.to_hex().as_str(),
        "flags": flags, "heap_args": gc_args,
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
    println!("{}", out.join(format!("{}.sv", tile.cluster())).display());
    Ok(())
}
