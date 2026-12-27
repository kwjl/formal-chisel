//! Link identical harts sharing a clock and reset using the
//! public port schema of the elaborated core. This step needs no CIRCT passes.
use crate::dsl::Port;
use std::fmt::Write;

pub fn wrapper(ports: &[Port], cores: usize) -> String {
    assert!((1..=1024).contains(&cores));
    let mut out = String::from("\nmodule Cluster(\n  input wire clock,\n  input wire reset");
    let hart: Vec<_> = ports
        .iter()
        .filter(|p| !matches!(p.name.as_str(), "clock" | "reset"))
        .collect();
    for h in 0..cores {
        for p in &hart {
            let dir = if p.input { "input" } else { "output" };
            let width = if p.width == 1 {
                String::new()
            } else {
                format!("[{}:0] ", p.width - 1)
            };
            write!(out, ",\n  {dir} wire {width}h{h}_{}", p.name).unwrap();
        }
    }
    out.push_str("\n);\n");
    for h in 0..cores {
        write!(out, "  Core hart{h} (\n    .clock(clock), .reset(reset)").unwrap();
        for p in &hart {
            write!(out, ",\n    .{}(h{h}_{})", p.name, p.name).unwrap();
        }
        out.push_str("\n  );\n");
    }
    out.push_str("endmodule\n");
    out
}
