//! Compare the same executable image against a single hart. This is a
//! bounded differential check, independent of the RTL observation adapter.
use super::{checked, tool};
use anyhow::{bail, ensure, Context, Result};
use serde_json::{json, Value};
use std::fmt::Write;
use std::fs;
use std::path::Path;
use std::process::Command;

const START: u64 = 0x10000;
const RAM: u64 = 0x8000_0000;
const BOOT: [u32; 3] = [0x00100293, 0x01f29293, 0x00028067];
const NAMES: [&str; 10] = [
    "order",
    "pc_rdata",
    "insn",
    "rd_addr",
    "rd_wdata",
    "mem_addr",
    "mem_rmask",
    "mem_wmask",
    "mem_rdata",
    "mem_wdata",
];
type Event = [u64; 10];

fn hex(s: &str) -> Result<u64> {
    ensure!(
        !s.is_empty() && s.bytes().all(|c| c.is_ascii_hexdigit()),
        "invalid hex {s:?}"
    );
    Ok(u64::from_str_radix(s, 16)?)
}

// Minimal ELF64, little-endian EM_RISCV with a reset ROM and zero-filled RAM.
// No RISC-V cross compiler, linker or pre-generated instruction trace.
fn elf(words: &[u32]) -> Vec<u8> {
    let mut img = b"\x7fELF\x02\x01\x01".to_vec();
    img.resize(16, 0);
    macro_rules! emit {
        ($($x:expr),+ $(,)?) => { $(img.extend(($x).to_le_bytes());)+ };
    }
    let header = 64 + 2 * 56u64;
    emit!(2u16, 243u16, 1u32, START, 64u64, 0u64, 0u32, 64u16, 56u16, 2u16, 0u16, 0u16, 0u16);
    let boot_bytes = BOOT.len() as u64 * 4;
    emit!(1u32, 5u32, header, START, START, boot_bytes, boot_bytes, 4u64);
    emit!(
        1u32,
        7u32,
        header + boot_bytes,
        RAM,
        RAM,
        words.len() as u64 * 4,
        65536u64,
        4u64
    );
    for w in BOOT.iter().chain(words) {
        emit!(w);
    }
    img
}

fn observed(trace: &str) -> Result<Vec<Event>> {
    trace
        .lines()
        .enumerate()
        .map(|(i, l)| {
            let mut fields = l.split_whitespace();
            ensure!(fields.next() == Some("RVFI"), "row {i}: expected RVFI");
            let mut e = [0; 10];
            for (j, item) in e.iter_mut().enumerate() {
                *item = hex(fields.next().context("missing RVFI field")?)
                    .with_context(|| format!("row {i}: {}", NAMES[j]))?;
            }
            ensure!(fields.next().is_none(), "row {i}: extra field");
            ensure!(e[0] == i as u64, "missing or out-of-order RVFI event {i}");
            Ok(e)
        })
        .collect()
}

fn number(s: &str) -> Result<u64> {
    hex(s
        .strip_prefix("0x")
        .context("expected a Sail hexadecimal value")?)
}

fn oracle(trace: &str) -> Result<Vec<Event>> {
    let mut result: Vec<Event> = Vec::new();
    let mut fetch = None;
    for l in trace.lines() {
        let fields = l.split_whitespace().collect::<Vec<_>>();
        match fields.as_slice() {
            [n, "[M]:", pc, inst, ..] => {
                let pc = number(pc)?;
                let inst = number(
                    inst.strip_prefix('(')
                        .and_then(|s| s.strip_suffix(')'))
                        .context("malformed Sail opcode")?,
                )?;
                let idx = result.len() as u64;
                ensure!(
                    *n == format!("[{idx}]") && fetch.take() == Some((pc, inst)),
                    "Sail instruction/fetch mismatch at {idx}"
                );
                // Integer arithmetic, branches, jumps and ordinary scalar memory.
                ensure!(
                    inst <= u32::MAX as u64
                        && matches!(
                            inst & 127,
                            0x03 | 0x23
                                | 0x13
                                | 0x33
                                | 0x17
                                | 0x37
                                | 0x1b
                                | 0x3b
                                | 0x63
                                | 0x67
                                | 0x6f
                        ),
                    "unsupported Sail instruction {inst:#010x} at {pc:#x}"
                );
                result.push([idx, pc, inst, 0, 0, 0, 0, 0, 0, 0]);
            }
            [reg, "<-", data] if reg.starts_with('x') => {
                let e = result.last_mut().context("unmatched Sail writeback")?;
                let rd = reg[1..].parse::<u64>()?;
                ensure!(
                    fetch.is_none() && e[3] == 0 && (1..32).contains(&rd),
                    "invalid Sail writeback"
                );
                e[3] = rd;
                e[4] = number(data)?;
            }
            [mem, dir, data] if mem.starts_with("mem[") => {
                let (kind, addr) = mem[4..]
                    .strip_suffix(']')
                    .and_then(|s| s.split_once(','))
                    .context("invalid Sail memory record")?;
                let addr = number(addr)?;
                let value = number(data)?;
                if kind == "X" {
                    ensure!(
                        *dir == "->" && fetch.replace((addr, value)).is_none(),
                        "invalid Sail fetch"
                    );
                    continue;
                }
                let e = result.last_mut().context("unmatched Sail memory event")?;
                let j = match (kind, *dir) {
                    ("R", "->") => 0,
                    ("W", "<-") => 1,
                    _ => bail!("unexpected Sail memory action {l}"),
                };
                let len = data.len() - 2;
                ensure!(
                    fetch.is_none()
                        && e[6] == 0
                        && e[7] == 0
                        && matches!(len, 2 | 4 | 8 | 16)
                        && (RAM..RAM + 65536).contains(&addr),
                    "unsupported memory event {l}"
                );
                e[5] = addr;
                e[6 + j] = (1 << (len / 2)) - 1;
                e[8 + j] = value;
            }
            _ => bail!("unexpected Sail event, unsupported instruction, interrupt or trap: {l}"),
        }
    }
    ensure!(fetch.is_none(), "incomplete Sail fetch");
    // A missing final action must not be confused with the zero-valued
    // inactive fields in a freshly allocated event.
    for e in &result {
        let op = e[2] & 127;
        let rd = if matches!(op, 0x23 | 0x63) {
            0
        } else {
            (e[2] >> 7) & 31
        };
        ensure!(
            e[3] == rd,
            "missing or unexpected Sail destination at {}",
            e[0]
        );
        let bytes = 1u64 << ((e[2] >> 12) & 3);
        let mask = (1 << bytes) - 1;
        let expected = match op {
            0x03 => (mask, 0),
            0x23 => (0, mask),
            _ => (0, 0),
        };
        ensure!(
            (e[6], e[7]) == expected && e[5] % bytes == 0,
            "missing or inconsistent Sail memory access at {}",
            e[0]
        );
    }
    Ok(result)
}

fn run_sail(dir: &Path, words: &[u32], count: usize) -> Result<Vec<Event>> {
    let sail = tool("sail_riscv_sim", "sail")?;
    let version = Command::new(&sail).arg("--version").output()?;
    ensure!(
        version.status.success() && std::str::from_utf8(&version.stdout)?.trim() == "0.17.1",
        "expected sail_riscv_sim 0.17.1, run make sail-tools"
    );
    // Preserve the pinned model's PMAs and devices. Relocate the reset ROM.
    let defaults = Command::new(&sail).arg("--print-default-config").output()?;
    ensure!(defaults.status.success(), "cannot read Sail configuration");
    let text = std::str::from_utf8(&defaults.stdout)?
        .lines()
        .map(|l| l.split("//").next().unwrap())
        .collect::<Vec<_>>()
        .join("\n");
    let mut cfg: Value = serde_json::from_str(&text)?;
    let regions = &mut cfg["memory"]["regions"];
    ensure!(
        regions[0]["base"]["value"] == "0x1000",
        "unexpected Sail ROM"
    );
    regions[0]["base"]["value"] = json!("0x10000");
    regions[0]["attributes"]["executable"] = json!(true);
    fs::write(
        dir.join("boot.json"),
        serde_json::to_string(&json!({"memory":{"regions":regions}}))?,
    )?;
    fs::write(dir.join("image.elf"), elf(words))?;
    checked(
        Command::new(sail)
            .current_dir(dir)
            .args([
                "--config-override",
                "boot.json",
                "--trace-instr",
                "--trace-gpr",
                "--trace-mem",
                "--trace-exception",
                "--trace-interrupt",
                "--trace-output",
                "sail.trace",
                "--inst-limit",
            ])
            .arg(count.to_string())
            .arg("image.elf"),
    )?;
    oracle(&fs::read_to_string(dir.join("sail.trace"))?)
}

fn render(s: &mut String, name: &str, records: &[Event]) {
    writeln!(s, "def {name} : List Event := [").unwrap();
    for (i, e) in records.iter().enumerate() {
        let words = e
            .iter()
            .map(|v| format!("0x{v:x}"))
            .collect::<Vec<_>>()
            .join(", ");
        writeln!(
            s,
            "  ⟨{words}⟩{}",
            if i + 1 == records.len() { "" } else { "," }
        )
        .unwrap();
    }
    s.push_str("]\n\n");
}

pub fn verify(program: &Path, trace: &Path, count: Option<usize>, out: &Path) -> Result<()> {
    if out.try_exists()? {
        let dest = out.canonicalize()?;
        ensure!(
            dest != program.canonicalize()? && dest != trace.canonicalize()?,
            "certificate would overwrite an input"
        );
    }
    let words = fs::read_to_string(program)?
        .lines()
        .map(|s| {
            ensure!(s.trim().len() == 8, "expected a 32-bit hex word, got {s:?}");
            Ok(hex(s.trim())? as u32)
        })
        .collect::<Result<Vec<_>>>()?;
    let n = count.unwrap_or(words.len());
    ensure!(
        !words.is_empty() && words.len() <= 16384 && n > 0 && n <= 16384,
        "invalid image or instruction count"
    );
    let count = n + BOOT.len();
    let rtl = observed(&fs::read_to_string(trace)?)?;
    ensure!(
        rtl.len() == count,
        "expected {count} RTL retirements including reset, saw {}",
        rtl.len()
    );
    let parent = out
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    fs::create_dir_all(parent)?;
    let tmp = tempfile::tempdir_in(parent)?;
    let sail = run_sail(tmp.path(), &words, count)?;
    ensure!(
        sail.len() == count,
        "Sail returned {} instructions, expected {count}",
        sail.len()
    );
    for (i, (a, b)) in rtl.iter().zip(&sail).enumerate() {
        for (j, field) in NAMES.iter().enumerate() {
            ensure!(
                a[j] == b[j],
                "retirement {i} at {:#x}: {field} RTL={:#x}, Sail={:#x}",
                b[1],
                a[j],
                b[j]
            );
        }
    }
    let mut code = String::from(include_str!("../formal/RVFI.lean"));
    code.push_str("\nnamespace RVFI.Certificate\nset_option maxRecDepth 8192\nset_option maxHeartbeats 4000000\n\n");
    render(&mut code, "rtl", &rtl);
    render(&mut code, "sail", &sail);
    code.push_str("theorem checked : Agreement rtl sail := by\n  exact ⟨rfl, by decide, by decide⟩\n\nend RVFI.Certificate\n");
    let cert = tmp.path().join("Certificate.lean");
    fs::write(&cert, code)?;
    checked(
        Command::new(tool("lean", "lean")?)
            .arg("-DwarningAsError=true")
            .arg(&cert),
    )?;
    fs::rename(&cert, out)?;
    println!(
        "Sail and RVFI agree on {count} events. Lean checked {}",
        out.display()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const LOAD: &str = "mem[X,0x80000000] -> 0x00028483\n\
                        [0] [M]: 0x80000000 (0x00028483) lb x9, 0(x5)\n\
                        mem[R,0x80002000] -> 0x80\n\
                        x9 <- 0xffffffffffffff80\n";

    #[test]
    fn oracle_preserves_access_size_and_signed_writeback() {
        let e = oracle(LOAD).unwrap()[0];
        assert_eq!(e[3..5], [9, 0xffffffffffffff80]);
        assert_eq!(e[5..], [0x80002000, 1, 0, 0x80, 0]);
        // Width comes from the logged bus access, even with leading zeros.
        let word = LOAD
            .replace("0x00028483", "0x0002a483")
            .replace("-> 0x80\n", "-> 0x00000080\n");
        assert_eq!(oracle(&word).unwrap()[0][6], 15);
    }

    #[test]
    fn oracle_rejects_ambiguous_or_incomplete_steps() {
        for bad in [
            "mem[X,0x80000000] -> 0x00100093\n[0] [M]: 0x80000000 (0x00100093) addi x1,x0,1\n"
                .into(),
            LOAD.replace("x9", "x8"),
            LOAD.replace("-> 0x80\n", "-> 0x0080\n"),
            LOAD.replace("mem[R,0x80002000] -> 0x80\n", ""),
            LOAD.replace("[0]", "[1]"),
            LOAD.replace("(0x00028483)", "(0x00028403)"),
            LOAD.replace("0x00028483", "0x00000073"),
            LOAD.replace("0x80002000", "0x90002000"),
            LOAD.replace("[M]", "[S]"),
            format!("{LOAD}x9 <- 0x0\n"),
            format!("{LOAD}mem[X,0x80000004] -> 0x00000013\n"),
            format!("{LOAD}mem[W,0x80002000] <- 0x80\n"),
            format!("{LOAD}exception\n"),
        ] {
            assert!(oracle(&bad).is_err(), "{bad}");
        }
    }
}
