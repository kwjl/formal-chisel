use super::{Binary, Graph, Module, Op, Signal};
use std::collections::BTreeSet;
use std::fmt::Write;

impl Graph {
    // Collect only the cone of logic leading to a predicate. Replacing a
    // subgraph with a free variable strengthens the proof obligation.
    fn cone(&self, root: Signal, cuts: &[Signal]) -> (BTreeSet<usize>, BTreeSet<usize>) {
        let mut vars = BTreeSet::new();
        let mut lets = BTreeSet::new();
        let mut pending = vec![root];
        while let Some(s) = pending.pop() {
            let op = self.ops[s.id].0;
            if cuts.contains(&s) || matches!(op, Op::Source(_)) {
                vars.insert(s.id);
                continue;
            }
            if !lets.insert(s.id) {
                continue;
            }
            match op {
                Op::Source(_) | Op::Lit(_) => (),
                Op::Bits(a, ..) | Op::Pad(a, _) | Op::Not(a) => pending.push(a),
                Op::Binary(_, a, b) | Op::Cat(a, b) => pending.extend([a, b]),
                Op::Mux(c, a, b) => pending.extend([c, a, b]),
            }
        }
        (vars, lets)
    }

    fn lean_expr(&self, id: usize) -> String {
        let (op, w) = self.ops[id];
        let r = |s: Signal| format!("v{}", s.id);
        match op {
            Op::Source(_) => unreachable!(),
            Op::Lit(n) => n.to_string(),
            Op::Bits(x, _, l) => format!("BitVec.extractLsb' {l} {w} {}", r(x)),
            Op::Pad(x, true) => format!("BitVec.signExtend {w} {}", r(x)),
            Op::Pad(x, false) => format!("BitVec.zeroExtend {w} {}", r(x)),
            Op::Not(x) => format!("~~~{}", r(x)),
            Op::Cat(a, b) => format!("{} ++ {}", r(a), r(b)),
            Op::Mux(c, a, b) => format!("if {} = 1 then {} else {}", r(c), r(a), r(b)),
            Op::Binary(kind, a, b) => {
                use Binary::*;
                let (a, b) = (r(a), r(b));
                match kind {
                    And => format!("{a} &&& {b}"),
                    Or => format!("{a} ||| {b}"),
                    Xor => format!("{a} ^^^ {b}"),
                    Add => format!("{a} + {b}"),
                    Sub => format!("{a} - {b}"),
                    Eq => format!("if {a} = {b} then 1 else 0"),
                    Lt => format!("if {a} < {b} then 1 else 0"),
                    Slt => format!("if BitVec.slt {a} {b} then 1 else 0"),
                    Shl => format!("{a} <<< {b}"),
                    Shr => format!("{a} >>> {b}"),
                    Sra => format!("BitVec.sshiftRight' {a} {b}"),
                }
            }
        }
    }
}

impl Module {
    /// A standalone theorem file. Signal IDs match the FIRRTL node IDs.
    pub fn lean(&self) -> String {
        let g = self.graph.borrow();
        let mut out = String::from("import Std.Tactic.BVDecide\n\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 4096\n");
        writeln!(out, "namespace Generated{}", self.name).unwrap();
        for p in &g.properties {
            let (vars, lets) = g.cone(p.predicate, &p.cuts);
            writeln!(out, "\ntheorem {}", p.name).unwrap();
            for id in vars {
                let (op, w) = g.ops[id];
                let name = match op {
                    Op::Source(i) => &g.sources[i].name,
                    _ => "arbitrary cut point",
                };
                writeln!(out, "    (v{id} : BitVec {w}) -- {name}").unwrap();
            }
            writeln!(out, "    :").unwrap();
            for id in lets {
                writeln!(
                    out,
                    "    let v{id} : BitVec {} := {}",
                    g.ops[id].1,
                    g.lean_expr(id)
                )
                .unwrap();
            }
            writeln!(out, "    v{} = 1 := by bv_decide", p.predicate.id).unwrap();
        }
        writeln!(out, "\nend Generated{}", self.name).unwrap();
        out
    }
}
