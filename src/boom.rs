//! Fast replication of CIRCT's scalarized public BoomTile module. Only a
//! flat, direction-explicit port list is accepted. Fail on any other syntax.
use crate::{cache, checked, tool};
use anyhow::{ensure, Context, Result};
use formal_chisel::dsl::Port;
use std::fmt::Write;
use std::fs;
use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};

fn port(decl: &str) -> Result<Port> {
    let mut parts = decl.split_whitespace();
    let dir = parts.next().context("empty port")?;
    ensure!(
        matches!(dir, "input" | "output"),
        "expected direction on port {decl}"
    );
    let first = parts.next().context("missing port name")?;
    let (name, width) = if first.starts_with('[') {
        let high: u32 = first
            .strip_prefix('[')
            .and_then(|s| s.strip_suffix(":0]"))
            .context("expected a descending packed range ending at zero")?
            .parse()?;
        (
            parts.next().context("missing vector port name")?,
            high.checked_add(1).context("width overflow")?,
        )
    } else {
        (first, 1)
    };
    ensure!(
        parts.next().is_none()
            && name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
            && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_'),
        "unsupported port {decl}"
    );
    Ok(Port {
        name: name.into(),
        input: dir == "input",
        width,
    })
}

fn wrapper(header: &str, n: usize) -> Result<(String, String)> {
    let ports: Vec<_> = header.split(',').map(port).collect::<Result<_>>()?;
    let input = |name| {
        ports
            .iter()
            .find(|p| p.input && p.name == name)
            .map(|p| p.width)
            .with_context(|| format!("missing {name} input on BoomTile"))
    };
    ensure!(
        input("clock")? == 1 && input("reset")? == 1,
        "expected a scalar clock and reset"
    );
    let w = input("auto_hartid_in")?;
    ensure!(
        (1..=1024).contains(&n) && n <= 1usize.checked_shl(w).unwrap_or(usize::MAX),
        "need 1..=1024 harts and unique IDs within a {w}-bit port"
    );
    let mut sv = String::from("module BoomCluster(\n  input wire clock,\n  input wire reset");
    let mut connections = format!(
        "    BoomTile tile (\n      .clock(clock), .reset(reset), .auto_hartid_in({w}'(h))"
    );
    for p in ports {
        if matches!(p.name.as_str(), "clock" | "reset" | "auto_hartid_in") {
            continue;
        }
        let dir = if p.input { "input" } else { "output" };
        let range = if p.width == 1 {
            String::new()
        } else {
            format!("[{}:0]", p.width - 1)
        };
        write!(sv, ",\n  {dir} wire [{}:0]{range} {}", n - 1, p.name)?;
        write!(connections, ",\n      .{}({}[h])", p.name, p.name)?;
    }
    writeln!(sv,"\n);\n  for (genvar h = 0; h < {n}; h++) begin : harts\n{connections}\n    );\n  end\nendmodule")?;
    Ok((sv, hart_proof(n, w)))
}

fn hart_proof(n: usize, w: u32) -> String {
    format!("{}\ntheorem tile_ids_unique (i j : Fin {n}) (different : i ≠ j) :\n    BitVec.ofNat {w} i.val ≠ BitVec.ofNat {w} j.val :=\n  HartId.distinct (by decide) i j different\n",include_str!("../formal/HartId.lean"))
}

pub struct CheckedProof(String, Duration);

pub enum Verification {
    Skip,
    Inline,
    Checked(CheckedProof),
}

fn verify_proof(proof: String) -> Result<CheckedProof> {
    let start = Instant::now();
    let work = tempfile::tempdir()?;
    let input = work.path().join("HartId.lean");
    fs::write(&input, &proof)?;
    checked(
        Command::new(tool("lean", "lean")?)
            .arg("-DwarningAsError=true")
            .arg(input),
    )?;
    eprintln!("Lean checked tile ID uniqueness");
    Ok(CheckedProof(proof, start.elapsed()))
}

pub fn check_ids(n: usize, width: u32) -> Result<CheckedProof> {
    verify_proof(hart_proof(n, width))
}

pub fn link(dir: &Path, out: &Path, cores: usize, verify: Verification) -> Result<Duration> {
    let tile =
        fs::read_to_string(dir.join("BoomTile.sv")).context("expected a public BoomTile.sv")?;
    let (_, tail) = tile
        .split_once("module BoomTile(")
        .context("expected an unparameterized BoomTile module")?;
    let (header, _) = tail
        .split_once(");")
        .context("missing BoomTile port list")?;
    let (wrapper, proof) = wrapper(header, cores)?;
    let lean_time = match verify {
        Verification::Skip => Duration::ZERO,
        Verification::Inline => verify_proof(proof.clone())?.1,
        Verification::Checked(checked) => {
            // Derive the obligation again from the actual SV port and wrapper.
            // Never publish a proof for a different specialization.
            ensure!(
                proof == checked.0,
                "Lean proof does not match emitted hart ID port"
            );
            checked.1
        }
    };
    let mut sv = Vec::new();
    for name in fs::read_to_string(dir.join("filelist.f"))?.lines() {
        let path = Path::new(name);
        ensure!(
            path.components().all(|c| matches!(
                c,
                std::path::Component::Normal(_) | std::path::Component::CurDir
            )) && matches!(path.extension().and_then(|e| e.to_str()), Some("v" | "sv")),
            "expected only standalone Verilog files in the tile file list, found {name}"
        );
        sv.extend_from_slice(&fs::read(dir.join(name))?);
        sv.push(b'\n');
    }
    sv.extend_from_slice(wrapper.as_bytes());
    fs::create_dir_all(out)?;
    cache::publish(&out.join("HartId.lean"), proof.as_bytes())?;
    cache::publish(&out.join("BoomCluster.sv"), &sv)?;
    Ok(lean_time)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn rejects_proof_for_wrong_port_before_publication() {
        let tmp = tempfile::tempdir().unwrap();
        let out = tmp.path().join("out");
        fs::write(
            tmp.path().join("BoomTile.sv"),
            "module BoomTile(input clock, input reset, input [8:0] auto_hartid_in); endmodule",
        )
        .unwrap();
        let proof = CheckedProof(hart_proof(64, 10), Duration::ZERO);
        let err = link(tmp.path(), &out, 64, Verification::Checked(proof)).unwrap_err();
        assert!(err.to_string().contains("does not match"));
        assert!(!out.exists());
    }

    #[test]
    fn refuses_truncated_ids_and_unknown_ports() {
        let header = "input clock, input reset, input auto_hartid_in, output [5:0] data";
        assert!(wrapper(header, 3).is_err());
        let (sv, _) = wrapper(header, 2).unwrap();
        assert!(sv.contains("output wire [1:0][5:0] data"));
        assert!(sv.contains(".auto_hartid_in(1'(h))"));
        assert!(port("input [4:2] data").is_err());
        assert!(port("output x extra").is_err());
    }
}
