mod boom;
mod cache;
mod cold;
mod diplomacy;
mod notices;
mod rvfi;
use anyhow::{anyhow, bail, ensure, Context, Result};
use clap::{Parser, Subcommand};
use formal_chisel::{cluster, core, dsl::Port};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

#[derive(Parser)]
#[command(
    name = "fc",
    version,
    about = "Native RV64 hardware, CIRCT lowering and Lean 4 checks"
)]
struct Cli {
    #[command(subcommand)]
    action: Action,
}

#[derive(Subcommand)]
enum Action {
    /// Run the native RISC-V Sail oracle and check an ordered RVFI retirement trace in Lean.
    VerifyRvfi {
        /// 32-bit hexadecimal words at 0x80000000, one per line.
        #[arg(long)]
        program: PathBuf,
        /// Single-hart RVFI observations including three reset trampoline events.
        #[arg(long)]
        trace: PathBuf,
        /// Dynamic instructions after reset (defaults to the number of program words).
        #[arg(long)]
        count: Option<usize>,
        /// Destination of the independently replayable Lean certificate.
        #[arg(long)]
        out: PathBuf,
    },
    /// Compile a reusable Chisel module or ChipyardSystem generator without elaborating RTL.
    CompileGenerator {
        /// Chisel class name, or ChipyardSystem for the native Rocket/BOOM platform.
        #[arg(long)]
        top: String,
        /// Scala source files or directories. For a system, pass one upstream source root.
        #[arg(long, required = true, num_args = 1.., value_name = "PATH")]
        sources: Vec<PathBuf>,
        /// Replace the system's Scala Diplomacy binding graph.
        #[arg(long, value_name = "FILE.scala")]
        fabric: Option<PathBuf>,
        /// Bundle a reusable Chisel module for the optional memory-mapped peripheral slot.
        #[arg(long, value_name = "MODULE.fcgen")]
        peripheral: Option<PathBuf>,
        /// Bundle a CPU adapter descriptor or a public CPU preset (repeatable).
        #[arg(long, value_name = "FILE.json|ibex|ibex-tlc|cva6")]
        cpu_adapter: Vec<PathBuf>,
        #[arg(long, value_name = "FILE.fcgen")]
        output: PathBuf,
    },
    /// Check a generator archive and print its interface and contents.
    InspectGenerator { generator: PathBuf },
    /// Elaborate a compiled generator for a JSON or YAML product specification.
    Elaborate {
        generator: PathBuf,
        #[arg(long, value_name = "FILE")]
        spec: PathBuf,
        /// Product directory. Defaults to build/products/<spec name>.
        #[arg(long)]
        out: Option<PathBuf>,
        /// Use optimized FIRRTL (fast), stock FIRRTL (release), native HW checked
        /// against FIRRTL (hw), or checked HW with a reported FIRRTL fallback (auto).
        /// Strict hw-only skips the FIRRTL comparison and keeps linked RTL and
        /// product Lean checks. hw-synth is an experimental native BOOM synthesis
        /// build with Lean checks of shared fabric and wiring only. Overrides FC_BACKEND.
        #[arg(long, value_parser = ["fast", "release", "hw", "hw-only", "hw-synth", "auto"])]
        backend: Option<String>,
        #[arg(long, default_value = "systemverilog", value_parser = ["systemverilog"])]
        emit: String,
        /// Every published product requires Lean verification.
        #[arg(long, default_value = "lean4", value_parser = ["lean4"])]
        verify: String,
    },
    /// Evaluate upstream CDE configuration or a complete tile boundary without the JVM.
    Config {
        /// Scala Config expression. Omit to evaluate the selected design and negotiate edges.
        #[arg(long, conflicts_with = "design")]
        expression: Option<String>,
        #[command(flatten)]
        upstream: cold::Upstream,
    },
    /// Compile a Scala Chisel generator and its children directly to SystemVerilog.
    Module {
        /// Use the multi-file Scala interpreter even for a built-in class name.
        #[arg(long)]
        interpret: bool,
        #[arg(long)]
        class: String,
        /// Constructor argument or inherited integer member, for example operandBits=64.
        #[arg(long = "param", value_name = "NAME=VALUE")]
        params: Vec<String>,
        #[arg(long, default_value = "build/modules")]
        out: PathBuf,
        #[arg(required = true, value_name = "FILE.scala")]
        files: Vec<PathBuf>,
    },
    /// Elaborate 64 Large BOOM v4 or Rocket harts, lower through CIRCT and check Lean.
    Cold {
        /// Choose the native port, upstream generator frontend, or JVM reference.
        #[arg(long, value_enum, default_value_t = cold::Frontend::Native)]
        frontend: cold::Frontend,
        /// Native Chisel source directory, defaulting to cold/boom.
        #[arg(long, value_name = "DIR")]
        source: Option<PathBuf>,
        #[command(flatten)]
        upstream: cold::Upstream,
        /// Native and hybrid require direct MLIR. JVM defaults to textual FIRRTL.
        #[arg(long, value_enum)]
        ir: Option<cold::Ir>,
        /// Fast skips per-pass IR verification. All profiles check the Lean proof.
        #[arg(long, value_enum, default_value_t = cold::Profile::Fast)]
        profile: cold::Profile,
        /// Print the CIRCT pass timing report to stderr.
        #[arg(long)]
        circt_timing: bool,
        /// Output directory. Hybrid builds default to build/hybrid64.
        #[arg(
            long,
            default_value = "build/cold64",
            default_value_if("frontend", "hybrid", "build/hybrid64")
        )]
        out: PathBuf,
    },
    /// Elaborate a speculative integer cluster. All harts share one core definition.
    Build {
        #[arg(long, default_value_t = 2)]
        cores: usize,
        #[arg(long, default_value_t = 16)]
        rob: usize,
        #[arg(long, default_value_t = 2)]
        issue: usize,
        #[arg(long, default_value = "build")]
        out: PathBuf,
        #[arg(long, default_value = ".fc-cache")]
        cache: PathBuf,
        /// Rerun Lean on the generated theorems and generic FIFO refinement before publishing.
        #[arg(long)]
        verify: bool,
        /// Ignore the compiled core cache. Do not populate it.
        #[arg(long)]
        fresh: bool,
    },
    /// Replicate a public BOOM tile with a separate TileLink interface per hart.
    Boom {
        #[arg(default_value = "build/inputs/LargeBoomTile.fir")]
        fir: PathBuf,
        #[arg(long, default_value_t = 64)]
        cores: usize,
        #[arg(long, default_value = "build/boom")]
        out: PathBuf,
        #[arg(long, default_value = ".fc-cache")]
        cache: PathBuf,
        /// Emit Icarus-compatible RTL with optional register and RAM initialization.
        #[arg(long)]
        icarus: bool,
        /// Check that the tile IDs fit and are pairwise distinct with Lean.
        #[arg(long)]
        verify: bool,
    },
    /// Lower self-contained Chisel FIRRTL to an immutable directory with filelist.f.
    Lower {
        fir: PathBuf,
        /// Ignore unknown annotations and disable optional layers (for Chipyard snapshots).
        #[arg(long)]
        chipyard: bool,
        /// Self-contained annotations in addition to those embedded in the FIRRTL.
        #[arg(long)]
        annotation: Vec<PathBuf>,
        /// Parent of the content-addressed output directory printed on stdout.
        #[arg(long, default_value = "build/lowered")]
        out: PathBuf,
    },
}

fn tool(name: &str, package: &str) -> Result<PathBuf> {
    let env_key = name.to_ascii_uppercase();
    let local = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join(".tools")
        .join(package)
        .join("bin")
        .join(name);
    let requested = env::var_os(&env_key).map(PathBuf::from).unwrap_or_else(|| {
        if local.is_file() {
            local
        } else {
            name.into()
        }
    });
    let search = env::var_os("PATH").unwrap_or_default();
    let path = env::split_paths(&search)
        .map(|dir| dir.join(&requested))
        .find(|p| p.is_file())
        .with_context(|| {
            format!("cannot find {name}. Run scripts/bootstrap.sh or set {env_key}")
        })?;
    Ok(path.canonicalize()?)
}

fn checked(command: &mut Command) -> Result<()> {
    let status = command
        .status()
        .with_context(|| format!("starting {command:?}"))?;
    ensure!(status.success(), "{command:?} exited with {status}");
    Ok(())
}

const COMMON: &[&str] = &[
    "-O=release",
    "--strip-debug-info",
    "--disable-all-randomization",
];
const NATIVE: &[&str] = &[
    "--lowering-options=disallowLocalVariables,disallowPackedArrays,svVarDeclStyle=reg",
    "--verification-flavor=if-else-fatal",
];
const CHIPYARD: &[&str] = &[
    "--default-layer-specialization=disable",
    "--disable-annotation-unknown",
];

struct Compiler {
    binary: PathBuf,
    flags: Vec<&'static str>,
}

impl Compiler {
    fn new(extra: &[&'static str]) -> Result<Self> {
        Ok(Self {
            binary: tool("firtool", "circt")?,
            flags: [COMMON, extra].concat(),
        })
    }

    fn boom_simulator() -> Result<Self> {
        Ok(Self {
            binary: tool("firtool", "circt")?,
            flags: vec![
                "-O=release",
                "--strip-debug-info",
                concat!(
                    "--lowering-options=disallowLocalVariables,disallowPackedArrays,",
                    "svVarDeclStyle=reg,disallowPortDeclSharing,noAlwaysComb"
                ),
                "--verification-flavor=if-else-fatal",
            ],
        })
    }

    fn key(&self) -> Result<cache::Key> {
        let mut key = cache::Key::default();
        key.bytes(b"fc-v1");
        key.file(&self.binary)?;
        for flag in &self.flags {
            key.bytes(flag.as_bytes());
        }
        Ok(key)
    }

    fn command(&self, dir: &Path) -> Command {
        let mut cmd = Command::new(&self.binary);
        cmd.current_dir(dir).args(&self.flags);
        cmd
    }
}

fn build(compiler: &Compiler, cfg: core::Config, root: &Path, fresh: bool) -> Result<cache::Entry> {
    cfg.validate().map_err(|e| anyhow!(e))?;
    let mut key = compiler.key()?;
    key.bytes(b"core");
    // Fingerprint the actual generator, including the bundled generic proof.
    // Changes to the number of harts only require relinking a small wrapper.
    key.file(&env::current_exe()?)?;
    key.bytes(&cfg.rob.to_le_bytes());
    key.bytes(&cfg.issue.to_le_bytes());
    cache::get(root, key, fresh, |dir| {
        let m = core::elaborate(cfg);
        fs::write(dir.join("Core.fir"), m.firrtl())?;
        fs::write(dir.join("Properties.lean"), m.lean())?;
        fs::write(dir.join("Rob.lean"), include_bytes!("../formal/Rob.lean"))?;
        fs::write(dir.join("ports.json"), serde_json::to_vec(&m.ports())?)?;
        checked(compiler.command(dir).args(["Core.fir", "-o", "Core.sv"]))?;
        ensure!(
            fs::metadata(dir.join("Core.sv"))?.len() > 0,
            "empty CIRCT result"
        );
        Ok(())
    })
}

fn link(dir: &Path, out: &Path, cores: usize, verify: bool) -> Result<()> {
    if verify {
        let lean = tool("lean", "lean")?;
        for file in ["Rob.lean", "Properties.lean"] {
            checked(
                Command::new(&lean)
                    .arg("-DwarningAsError=true")
                    .arg(dir.join(file)),
            )?;
            eprintln!("Lean checked {file}");
        }
    }
    let ports: Vec<Port> = serde_json::from_slice(&fs::read(dir.join("ports.json"))?)?;
    let mut sv = fs::read(dir.join("Core.sv"))?;
    sv.extend_from_slice(cluster::wrapper(&ports, cores).as_bytes());
    fs::create_dir_all(out)?;
    for file in ["Core.fir", "Properties.lean", "Rob.lean"] {
        cache::publish(&out.join(file), &fs::read(dir.join(file))?)?;
    }
    cache::publish(&out.join("Cluster.sv"), &sv)
}

fn lower(
    compiler: &Compiler,
    fir: &Path,
    annotations: &[PathBuf],
    out: &Path,
) -> Result<cache::Entry> {
    let input = fir
        .canonicalize()
        .with_context(|| format!("opening {}", fir.display()))?;
    ensure!(
        input.extension().is_some_and(|ext| ext == "fir"),
        "expected a self-contained .fir input"
    );
    let files: Vec<_> = annotations
        .iter()
        .map(fs::canonicalize)
        .collect::<std::io::Result<_>>()?;
    let mut key = compiler.key()?;
    key.bytes(b"split-verilog");
    let licenses = notices::bundle()?;
    key.bytes(&licenses);
    key.file(&input)?;
    for a in &files {
        key.file(a)?;
    }
    cache::get(out, key, false, |dir| {
        let mut cmd = compiler.command(dir);
        cmd.arg(&input).args(["--split-verilog", "-o", "."]);
        for a in &files {
            cmd.arg("--annotation-file").arg(a);
        }
        checked(&mut cmd)?;
        // Distinct .sv, DPI and include files must remain separate.
        let list = fs::read_to_string(dir.join("filelist.f"))?;
        ensure!(
            list.lines().any(|s| s.ends_with(".sv")),
            "empty SystemVerilog file list"
        );
        fs::write(dir.join(notices::FILE), &licenses)?;
        Ok(())
    })
}

fn generator_driver() -> Command {
    let mut cmd = Command::new("python3");
    cmd.arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("cold/chipyard/generator.py"));
    cmd
}

fn main() -> Result<()> {
    let start = Instant::now();
    let (entry, output) = match Cli::parse().action {
        Action::VerifyRvfi {
            program,
            trace,
            count,
            out,
        } => {
            return rvfi::verify(&program, &trace, count, &out);
        }
        Action::CompileGenerator {
            top,
            sources,
            fabric,
            peripheral,
            cpu_adapter,
            output,
        } => {
            let mut cmd = generator_driver();
            cmd.arg("compile")
                .arg("--top")
                .arg(top)
                .arg("--output")
                .arg(output);
            if let Some(graph) = fabric {
                cmd.arg("--fabric").arg(graph);
            }
            if let Some(module) = peripheral {
                cmd.arg("--peripheral").arg(module);
            }
            for adapter in cpu_adapter {
                cmd.arg("--cpu-adapter").arg(adapter);
            }
            return checked(cmd.arg("--").args(sources));
        }
        Action::InspectGenerator { generator } => {
            return checked(generator_driver().arg("inspect").arg("--").arg(generator))
        }
        Action::Elaborate {
            generator,
            spec,
            out,
            backend,
            ..
        } => {
            let data = fs::read(&spec).with_context(|| format!("reading {}", spec.display()))?;
            ensure!(data.len() <= 1 << 20, "product spec exceeds 1 MiB");
            // Parse YAML into its own mapping first so duplicate keys fail.
            // JSON uses the same schema and duplicate-key policy.
            let value: serde_yaml::Value = serde_yaml::from_slice(&data)
                .with_context(|| format!("parsing {}", spec.display()))?;
            let mut stream = tempfile::tempfile()?;
            serde_json::to_writer(&mut stream, &value)?;
            std::io::Seek::rewind(&mut stream)?;
            let mut cmd = generator_driver();
            cmd.arg("elaborate").stdin(stream);
            if let Some(profile) = backend {
                cmd.arg("--backend").arg(profile);
            }
            if let Some(path) = out {
                cmd.arg("--out").arg(path);
            }
            return checked(cmd.arg("--").arg(generator));
        }
        Action::Config {
            expression,
            upstream,
        } => return cold::configure(expression.as_deref(), &upstream),
        Action::Module {
            interpret,
            class,
            params,
            out,
            files,
        } => {
            cold::module(&class, &files, &params, &out, interpret)?;
            return notices::publish(&out);
        }
        Action::Cold {
            frontend,
            upstream,
            source,
            ir,
            profile,
            circt_timing,
            out,
        } => {
            cold::run(
                frontend,
                ir,
                profile,
                circt_timing,
                source.as_deref(),
                &upstream,
                &out,
            )?;
            return notices::publish(&out);
        }
        Action::Build {
            cores,
            rob,
            issue,
            out,
            cache,
            verify,
            fresh,
        } => {
            if !(1..=1024).contains(&cores) {
                bail!("cores must be in 1..=1024");
            }
            let compiler = Compiler::new(NATIVE)?;
            let entry = build(&compiler, core::Config { rob, issue }, &cache, fresh)?;
            link(&entry.path, &out, cores, verify)?;
            notices::publish(&out)?;
            (entry, out.join("Cluster.sv"))
        }
        Action::Boom {
            fir,
            cores,
            out,
            cache,
            verify,
            icarus,
        } => {
            ensure!((1..=1024).contains(&cores), "cores must be in 1..=1024");
            let compiler = if icarus {
                Compiler::boom_simulator()?
            } else {
                Compiler::new(&["--lowering-options=disallowPortDeclSharing"])?
            };
            let entry = lower(&compiler, &fir, &[], &cache)?;
            let verification = if verify {
                boom::Verification::Inline
            } else {
                boom::Verification::Skip
            };
            boom::link(&entry.path, &out, cores, verification)?;
            notices::publish(&out)?;
            (entry, out.join("BoomCluster.sv"))
        }
        Action::Lower {
            fir,
            chipyard,
            annotation,
            out,
        } => {
            let compiler = Compiler::new(if chipyard { CHIPYARD } else { &[] })?;
            let entry = lower(&compiler, &fir, &annotation, &out)?;
            let output = entry.path.clone();
            (entry, output)
        }
    };
    let mode = if entry.hit { "cache hit" } else { "compiled" };
    eprintln!("{mode} in {:.3} ms", start.elapsed().as_secs_f64() * 1e3);
    println!("{}", output.display());
    Ok(())
}
