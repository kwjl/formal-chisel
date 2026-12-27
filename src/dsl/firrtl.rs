use super::{Binary, Module, Op, Signal};
use std::fmt::Write;

impl Module {
    /// Emit a standalone CIRCT input. Width-changing FIRRTL primitives are
    /// explicitly truncated back to the width in the graph.
    pub fn firrtl(&self) -> String {
        let g = self.graph.borrow();
        let mut out = format!(
            "FIRRTL version 4.0.0\ncircuit {} :\n  public module {} :\n",
            self.name, self.name
        );
        for port in &g.ports {
            let dir = if port.input { "input" } else { "output" };
            let ty = if port.name == "clock" {
                "Clock".into()
            } else {
                format!("UInt<{}>", port.width)
            };
            writeln!(out, "    {dir} {} : {ty}", port.name).unwrap();
        }
        let mut names: Vec<String> = Vec::with_capacity(g.ops.len());
        for (id, &(op, w)) in g.ops.iter().enumerate() {
            let r = |s: Signal| names[s.id].as_str();
            let expr = match op {
                Op::Source(i) => {
                    let src = &g.sources[i];
                    if src.register {
                        writeln!(out, "    reg {} : UInt<{w}>, clock", src.name).unwrap();
                    }
                    names.push(src.name.clone());
                    continue;
                }
                Op::Lit(n) => {
                    names.push(format!("UInt<{w}>({n})"));
                    continue;
                }
                Op::Bits(x, h, l) => format!("bits({}, {h}, {l})", r(x)),
                Op::Pad(x, true) => format!("asUInt(pad(asSInt({}), {w}))", r(x)),
                Op::Pad(x, false) => format!("pad({}, {w})", r(x)),
                Op::Not(x) => format!("not({})", r(x)),
                Op::Cat(a, b) => format!("cat({}, {})", r(a), r(b)),
                Op::Mux(c, a, b) => format!("mux({}, {}, {})", r(c), r(a), r(b)),
                Op::Binary(kind, a, b) => {
                    use Binary::*;
                    let (a, b) = (r(a), r(b));
                    match kind {
                        And => format!("and({a}, {b})"),
                        Or => format!("or({a}, {b})"),
                        Xor => format!("xor({a}, {b})"),
                        Add => format!("bits(add({a}, {b}), {}, 0)", w - 1),
                        Sub => format!("bits(sub({a}, {b}), {}, 0)", w - 1),
                        Eq => format!("eq({a}, {b})"),
                        Lt => format!("lt({a}, {b})"),
                        Slt => format!("lt(asSInt({a}), asSInt({b}))"),
                        Shl => format!("bits(dshl({a}, {b}), {}, 0)", w - 1),
                        Shr => format!("dshr({a}, {b})"),
                        Sra => format!("asUInt(dshr(asSInt({a}), {b}))"),
                    }
                }
            };
            writeln!(out, "    node _v{id} = {expr}").unwrap();
            names.push(format!("_v{id}"));
        }
        for src in &g.sources {
            if src.register {
                let d = src
                    .driver
                    .unwrap_or_else(|| panic!("undriven register {}", src.name));
                writeln!(out, "    connect {}, {}", src.name, names[d.id]).unwrap();
            }
        }
        for (port, s) in &g.outputs {
            writeln!(out, "    connect {port}, {}", names[s.id]).unwrap();
        }
        for p in &g.properties {
            writeln!(
                out,
                "    assert(clock, {}, not(reset), \"{}\") : {}",
                names[p.predicate.id], p.name, p.name
            )
            .unwrap();
        }
        out
    }
}
