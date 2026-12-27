//! A small, embedded Chisel-like language. Signals are unsigned, fixed-width
//! handles into a single hash-consed graph. Both backends consume this graph.
mod firrtl;
mod lean;

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicU32, Ordering};

#[derive(Clone, Copy, Debug, Hash, Eq, PartialEq)]
pub struct Signal {
    owner: u32,
    id: usize,
    width: u32,
}

impl Signal {
    pub fn width(self) -> u32 {
        self.width
    }
}

#[derive(Clone, Copy, Debug, Hash, Eq, PartialEq)]
enum Binary {
    And,
    Or,
    Xor,
    Add,
    Sub,
    Eq,
    Lt,
    Slt,
    Shl,
    Shr,
    Sra,
}

#[derive(Clone, Copy, Debug, Hash, Eq, PartialEq)]
enum Op {
    Source(usize),
    Lit(u64),
    Bits(Signal, u32, u32),
    Pad(Signal, bool),
    Not(Signal),
    Cat(Signal, Signal),
    Binary(Binary, Signal, Signal),
    Mux(Signal, Signal, Signal),
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct Port {
    pub name: String,
    pub width: u32,
    pub input: bool,
}

struct Source {
    name: String,
    register: bool,
    driver: Option<Signal>,
}

struct Property {
    name: String,
    predicate: Signal,
    cuts: Vec<Signal>,
}

#[derive(Default)]
struct Graph {
    ops: Vec<(Op, u32)>,
    index: HashMap<(Op, u32), Signal>,
    sources: Vec<Source>,
    ports: Vec<Port>,
    outputs: Vec<(String, Signal)>,
    names: HashSet<String>,
    properties: Vec<Property>,
}

pub struct Module {
    name: String,
    id: u32,
    graph: RefCell<Graph>,
    reset: Signal,
}

fn identifier(name: &str) {
    assert!(
        name.starts_with(|c: char| c.is_ascii_alphabetic())
            && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_'),
        "invalid identifier {name:?}"
    );
}

macro_rules! binary {
    ($($name:ident => $kind:ident),*) => {$(
        pub fn $name(&self, a: Signal, b: Signal) -> Signal {
            self.binary(Binary::$kind, a, b)
        }
    )*}
}

impl Module {
    /// Every module has a rising-edge clock and active-high synchronous reset.
    pub fn new(name: &str) -> Self {
        static NEXT: AtomicU32 = AtomicU32::new(1);
        identifier(name);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let mut g = Graph::default();
        g.names.insert("clock".into());
        g.ports.push(Port {
            name: "clock".into(),
            width: 1,
            input: true,
        });
        let mut m = Self {
            name: name.into(),
            id,
            graph: RefCell::new(g),
            reset: Signal {
                owner: id,
                id: 0,
                width: 1,
            },
        };
        m.reset = m.input("reset", 1);
        m
    }

    pub fn reset(&self) -> Signal {
        self.reset
    }
    pub fn ports(&self) -> Vec<Port> {
        self.graph.borrow().ports.clone()
    }
    pub fn node_count(&self) -> usize {
        self.graph.borrow().ops.len()
    }

    fn check(&self, s: Signal) {
        assert_eq!(s.owner, self.id, "cannot connect signals across modules");
    }

    fn reserve(&self, name: &str) {
        identifier(name);
        assert!(
            self.graph.borrow_mut().names.insert(name.into()),
            "duplicate name {name}"
        );
    }

    fn intern(&self, op: Op, width: u32) -> Signal {
        assert!(width > 0, "zero-width signal");
        let mut g = self.graph.borrow_mut();
        let id = g.ops.len();
        let key = (op, width);
        if let Some(s) = g.index.get(&key) {
            return *s;
        }
        let s = Signal {
            id,
            width,
            owner: self.id,
        };
        g.ops.push(key);
        g.index.insert(key, s);
        s
    }

    fn source(&self, name: &str, width: u32, register: bool) -> Signal {
        self.reserve(name);
        let mut g = self.graph.borrow_mut();
        let id = g.sources.len();
        g.sources.push(Source {
            name: name.into(),
            register,
            driver: None,
        });
        if !register {
            g.ports.push(Port {
                name: name.into(),
                width,
                input: true,
            });
        }
        drop(g);
        self.intern(Op::Source(id), width)
    }

    pub fn input(&self, name: &str, width: u32) -> Signal {
        self.source(name, width, false)
    }
    pub fn reg(&self, name: &str, width: u32) -> Signal {
        self.source(name, width, true)
    }

    pub fn output(&self, name: &str, s: Signal) {
        self.check(s);
        self.reserve(name);
        let mut g = self.graph.borrow_mut();
        g.ports.push(Port {
            name: name.into(),
            width: s.width,
            input: false,
        });
        g.outputs.push((name.into(), s));
    }

    /// Drive a register exactly once. Return the actual reset-inclusive D input
    /// so a property can refer to precisely the value sampled on the next edge.
    pub fn next(&self, reg: Signal, value: Signal) -> Signal {
        self.check(reg);
        assert_eq!(reg.width, value.width, "register width mismatch");
        let d = self.mux(self.reset, self.lit(reg.width, 0), value);
        let mut g = self.graph.borrow_mut();
        let Op::Source(i) = g.ops[reg.id].0 else {
            panic!("expected a register")
        };
        let source = &mut g.sources[i];
        assert!(
            source.register && source.driver.is_none(),
            "invalid or repeated driver for {}",
            source.name
        );
        source.driver = Some(d);
        d
    }

    pub fn lit(&self, width: u32, value: u64) -> Signal {
        assert!(width >= 64 || value < 1u64 << width, "literal too wide");
        self.intern(Op::Lit(value), width)
    }

    pub fn bits(&self, x: Signal, hi: u32, lo: u32) -> Signal {
        self.check(x);
        assert!(lo <= hi && hi < x.width, "slice {hi}:{lo} out of range");
        if hi + 1 == x.width && lo == 0 {
            return x;
        }
        self.intern(Op::Bits(x, hi, lo), hi - lo + 1)
    }

    pub fn bit(&self, x: Signal, i: u32) -> Signal {
        self.bits(x, i, i)
    }

    pub fn cat(&self, a: Signal, b: Signal) -> Signal {
        self.check(a);
        self.check(b);
        self.intern(Op::Cat(a, b), a.width.checked_add(b.width).unwrap())
    }

    fn pad(&self, x: Signal, width: u32, signed: bool) -> Signal {
        self.check(x);
        assert!(width >= x.width, "extension cannot truncate");
        if width == x.width {
            return x;
        }
        self.intern(Op::Pad(x, signed), width)
    }

    pub fn sext(&self, x: Signal, width: u32) -> Signal {
        self.pad(x, width, true)
    }
    pub fn zext(&self, x: Signal, width: u32) -> Signal {
        self.pad(x, width, false)
    }

    pub fn mux(&self, c: Signal, a: Signal, b: Signal) -> Signal {
        for s in [c, a, b] {
            self.check(s);
        }
        assert_eq!(c.width, 1, "mux selector must be one bit");
        assert_eq!(a.width, b.width, "mux arm width mismatch");
        if a == b {
            return a;
        }
        self.intern(Op::Mux(c, a, b), a.width)
    }

    pub fn not(&self, x: Signal) -> Signal {
        self.check(x);
        self.intern(Op::Not(x), x.width)
    }

    fn binary(&self, kind: Binary, mut a: Signal, mut b: Signal) -> Signal {
        use Binary::*;
        self.check(a);
        self.check(b);
        if matches!(kind, Shl | Shr | Sra) {
            assert!(b.width <= 16, "dynamic shift too wide");
        } else {
            assert_eq!(a.width, b.width, "{kind:?} width mismatch");
        }
        if matches!(kind, And | Or | Xor | Add | Eq) && a.id > b.id {
            std::mem::swap(&mut a, &mut b);
        }
        let width = if matches!(kind, Eq | Lt | Slt) {
            1
        } else {
            a.width
        };
        self.intern(Op::Binary(kind, a, b), width)
    }

    binary!(and => And, or => Or, xor => Xor, add => Add, sub => Sub,
            eq => Eq, lt => Lt, slt => Slt, shl => Shl, shr => Shr, sra => Sra);

    /// Balanced mux tree. Exactly 2^index.width entries are required.
    pub fn select(&self, index: Signal, table: &[Signal]) -> Signal {
        assert_eq!(table.len(), 1usize.checked_shl(index.width).unwrap());
        let mut level = table.to_vec();
        for i in 0..index.width {
            let bit = self.bit(index, i);
            level = level
                .as_chunks::<2>()
                .0
                .iter()
                .map(|p| self.mux(bit, p[1], p[0]))
                .collect();
        }
        level[0]
    }

    /// The same predicate is a runtime hardware assertion and a Lean theorem.
    /// Cut points are universally quantified abstractions of subexpressions.
    pub fn prove(&self, name: &str, predicate: Signal, cuts: &[Signal]) {
        self.reserve(name);
        self.check(predicate);
        assert_eq!(predicate.width, 1);
        for &s in cuts {
            self.check(s);
        }
        self.graph.borrow_mut().properties.push(Property {
            name: name.into(),
            predicate,
            cuts: cuts.to_vec(),
        });
    }
}
