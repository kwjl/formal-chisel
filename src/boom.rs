//! Fast replication of CIRCT's scalarized public tile module. Only a
//! flat, direction-explicit port list is accepted. Fail on any other syntax.
use crate::{cache, checked, tool};
use anyhow::{ensure, Context, Result};
use formal_chisel::dsl::Port;
use std::fmt::Write;
use std::fs;
use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tile {
    Boom,
    Rocket,
}

#[derive(Clone, Copy, Debug)]
pub struct BusWidths {
    pub source: u32,
    pub address: u32,
}

impl Tile {
    pub fn module(self) -> &'static str {
        match self {
            Self::Boom => "BoomTile",
            Self::Rocket => "RocketTile",
        }
    }

    pub fn cluster(self) -> &'static str {
        match self {
            Self::Boom => "BoomCluster",
            Self::Rocket => "RocketCluster",
        }
    }
}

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

fn wrapper(tile: Tile, header: &str, n: usize, bus: Option<BusWidths>) -> Result<(String, String)> {
    let ports: Vec<_> = header.split(',').map(port).collect::<Result<_>>()?;
    let module = tile.module();
    let cluster = tile.cluster();
    let mut names = std::collections::HashSet::new();
    for p in &ports {
        ensure!(
            names.insert(&p.name),
            "duplicate port {} on {module}",
            p.name
        );
    }
    let input = |name| {
        ports
            .iter()
            .find(|p| p.input && p.name == name)
            .map(|p| p.width)
            .with_context(|| format!("missing {name} input on {module}"))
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
    // The negotiated crossbar source ID ranges are meaningful only at
    // the same width as every emitted source port on this coherent bus.
    if let Some(widths) = bus {
        for (channel, inbound) in [('a', false), ('b', true), ('c', false), ('d', true)] {
            let name = format!("auto_buffer_out_{channel}_bits_source");
            ensure!(
                ports
                    .iter()
                    .any(|p| p.name == name && p.input == inbound && p.width == widths.source),
                "negotiated source IDs do not match {module}.{name}"
            );
            if channel != 'd' {
                let name = format!("auto_buffer_out_{channel}_bits_address");
                ensure!(
                    ports
                        .iter()
                        .any(|p| p.name == name && p.input == inbound && p.width == widths.address),
                    "negotiated address width does not match {module}.{name}"
                );
            }
        }
    }
    let mut sv = format!("module {cluster}(\n  input wire clock,\n  input wire reset");
    let mut connections = format!(
        "    {module} tile (\n      .clock(clock), .reset(reset), .auto_hartid_in({w}'(h))"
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
    link_tile(dir, out, cores, verify, Tile::Boom, None)
}

pub fn link_tile(
    dir: &Path,
    out: &Path,
    cores: usize,
    verify: Verification,
    tile: Tile,
    bus: Option<BusWidths>,
) -> Result<Duration> {
    let module = tile.module();
    let rtl = fs::read_to_string(dir.join(format!("{module}.sv")))
        .with_context(|| format!("expected a public {module}.sv"))?;
    let (_, tail) = rtl
        .split_once(&format!("module {module}("))
        .with_context(|| format!("expected an unparameterized {module} module"))?;
    let (header, _) = tail
        .split_once(");")
        .with_context(|| format!("missing {module} port list"))?;
    let (wrapper, proof) = wrapper(tile, header, cores, bus)?;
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
    let mut sv = collect_verilog(dir)?;
    sv.extend_from_slice(wrapper.as_bytes());
    fs::create_dir_all(out)?;
    cache::publish(&out.join("HartId.lean"), proof.as_bytes())?;
    cache::publish(&out.join(format!("{}.sv", tile.cluster())), &sv)?;
    Ok(lean_time)
}

/// Keep every emitted child module in the top-level SystemVerilog file.
pub fn collect_verilog(dir: &Path) -> Result<Vec<u8>> {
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
    Ok(sv)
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
    fn links_rocket_and_checks_emitted_coherent_bus_widths() {
        let tmp = tempfile::tempdir().unwrap();
        let out = tmp.path().join("out");
        let mut header = "input clock, input reset, input [9:0] auto_hartid_in".to_owned();
        for (channel, dir) in [
            ('a', "output"),
            ('b', "input"),
            ('c', "output"),
            ('d', "input"),
        ] {
            write!(
                header,
                ", {dir} [1:0] auto_buffer_out_{channel}_bits_source"
            )
            .unwrap();
            if channel != 'd' {
                write!(
                    header,
                    ", {dir} [31:0] auto_buffer_out_{channel}_bits_address"
                )
                .unwrap();
            }
        }
        let bus = BusWidths {
            source: 2,
            address: 32,
        };
        for invalid in [
            header.replace("[1:0] auto_buffer_out_d", "[0:0] auto_buffer_out_d"),
            header.replace("[31:0]", "[30:0]"),
            header.replace("input [1:0]", "output [1:0]"),
            format!("{header}, input auto_hartid_in"),
        ] {
            assert!(wrapper(Tile::Rocket, &invalid, 64, Some(bus)).is_err());
        }
        fs::write(
            tmp.path().join("RocketTile.sv"),
            format!("module RocketTile({header}); endmodule"),
        )
        .unwrap();
        fs::write(tmp.path().join("filelist.f"), "RocketTile.sv\n").unwrap();
        let checked = CheckedProof(hart_proof(64, 10), Duration::ZERO);
        link_tile(
            tmp.path(),
            &out,
            64,
            Verification::Checked(checked),
            Tile::Rocket,
            Some(bus),
        )
        .unwrap();
        let linked = fs::read_to_string(out.join("RocketCluster.sv")).unwrap();
        assert!(linked.contains("module RocketCluster("));
        assert!(linked.contains("RocketTile tile ("));
        assert!(linked.contains(".auto_hartid_in(10'(h))"));
        assert!(linked.contains("output wire [63:0][1:0] auto_buffer_out_a_bits_source"));
        assert!(linked.contains("input wire [63:0][31:0] auto_buffer_out_b_bits_address"));
        assert_eq!(
            fs::read_to_string(out.join("HartId.lean")).unwrap(),
            hart_proof(64, 10)
        );
        assert!(!out.join("BoomCluster.sv").exists());
    }

    #[test]
    fn refuses_truncated_ids_and_unknown_ports() {
        let header = "input clock, input reset, input auto_hartid_in, output [5:0] data";
        assert!(wrapper(Tile::Boom, header, 3, None).is_err());
        let (sv, _) = wrapper(Tile::Boom, header, 2, None).unwrap();
        assert!(sv.contains("output wire [1:0][5:0] data"));
        assert!(sv.contains(".auto_hartid_in(1'(h))"));
        assert!(port("input [4:2] data").is_err());
        assert!(port("output x extra").is_err());
    }
}
