//! A speculative RV64 integer hart. The ROB doubles as reservation stations
//! and a physical register file. All externally visible effects occur at head.
use crate::dsl::{Module, Signal};
use crate::isa::{self, Exec};

#[derive(Clone, Copy, Debug)]
pub struct Config {
    pub rob: usize,
    pub issue: usize,
}

impl Config {
    pub fn validate(self) -> Result<(), &'static str> {
        if !self.rob.is_power_of_two() || !(4..=256).contains(&self.rob) {
            return Err("ROB depth must be a power of two in 4..=256");
        }
        if !(1..=self.rob.min(8)).contains(&self.issue) {
            return Err("issue width must be in 1..=8 and no larger than the ROB");
        }
        Ok(())
    }
}

#[derive(Clone, Copy)]
struct Operand {
    tag: Signal,
    waiting: Signal,
    value: Signal,
}

impl Operand {
    fn reg(m: &Module, name: &str, width: u32) -> Self {
        Self {
            tag: m.reg(&format!("{name}_tag"), width),
            waiting: m.reg(&format!("{name}_waiting"), 1),
            value: m.reg(&format!("{name}_value"), 64),
        }
    }

    // Capture broadcasts in both resident and incoming operands. The latter
    // closes the same-cycle execute/rename and load-retire/rename hazards.
    fn wake(mut self, m: &Module, buses: &[Broadcast]) -> Self {
        for bus in buses {
            let hit = m.and(self.waiting, m.and(bus.valid, m.eq(self.tag, bus.tag)));
            self.value = m.mux(hit, bus.value, self.value);
            self.waiting = m.and(self.waiting, m.not(hit));
        }
        self
    }

    fn update(self, m: &Module, alloc: Signal, incoming: Self, buses: &[Broadcast]) {
        let old = self.wake(m, buses);
        m.next(self.tag, m.mux(alloc, incoming.tag, self.tag));
        m.next(self.waiting, m.mux(alloc, incoming.waiting, old.waiting));
        m.next(self.value, m.mux(alloc, incoming.value, old.value));
    }
}

struct Slot {
    valid: Signal,
    done: Signal,
    pc: Signal,
    insn: Signal,
    load: Signal,
    a: Operand,
    b: Operand,
    result: Signal,
    redirect: Signal,
    target: Signal,
}

impl Slot {
    fn new(m: &Module, i: usize, w: u32) -> Self {
        let reg = |name, width| m.reg(&format!("s{i}_{name}"), width);
        Self {
            valid: reg("valid", 1),
            done: reg("done", 1),
            pc: reg("pc", 64),
            insn: reg("insn", 32),
            load: reg("load", 1),
            a: Operand::reg(m, &format!("s{i}_a"), w),
            b: Operand::reg(m, &format!("s{i}_b"), w),
            result: reg("result", 64),
            redirect: reg("redirect", 1),
            target: reg("target", 64),
        }
    }
}

struct Broadcast {
    valid: Signal,
    tag: Signal,
    value: Signal,
}

struct Lane {
    grant: Signal,
    exec: Exec,
}

fn pack(m: &Module, xs: &[Signal]) -> Signal {
    if xs.len() == 1 {
        return xs[0];
    }
    let (lo, hi) = xs.split_at(xs.len() / 2);
    m.cat(pack(m, hi), pack(m, lo))
}

fn read(m: &Module, slots: &[Slot], tag: Signal, field: fn(&Slot) -> Signal) -> Signal {
    m.select(tag, &slots.iter().map(field).collect::<Vec<_>>())
}

fn nonzero(m: &Module, s: Signal) -> Signal {
    m.not(m.eq(s, m.lit(s.width(), 0)))
}

// Priority encoder plus load-forwarding and ALU bypass buses. Fixed priority
// cannot starve a ready slot indefinitely because retirement is in order.
fn issue(m: &Module, slots: &[Slot], width: usize, enable: Signal) -> (Vec<Lane>, Vec<Broadcast>) {
    let ready: Vec<_> = slots
        .iter()
        .map(|s| {
            let blocked = m.or(s.done, m.or(s.a.waiting, s.b.waiting));
            m.and(s.valid, m.not(blocked))
        })
        .collect();
    let n = slots.len() as u32;
    let zero = m.lit(n, 0);
    let requests = m.mux(enable, pack(m, &ready), zero);
    let mut remaining = requests;
    let mut issued = zero;
    let mut lanes = Vec::new();
    let mut buses = Vec::new();
    let mut valids = Vec::new();
    let mut pcs = Vec::new();
    for i in 0..width {
        // Isolate the lowest set bit, then remove it for the next lane.
        let grant = m.and(remaining, m.sub(zero, remaining));
        let valid = nonzero(m, grant);
        let onehot = m.eq(m.and(grant, m.sub(grant, m.lit(n, 1))), zero);
        let subset = m.eq(m.and(grant, m.not(remaining)), zero);
        let progress = m.eq(valid, nonzero(m, remaining));
        m.prove(
            &format!("lane{i}_priority"),
            m.and(onehot, m.and(subset, progress)),
            &[remaining],
        );
        let next = m.and(remaining, m.not(grant));
        let distinct = m.eq(m.and(issued, grant), zero);
        let separated = m.eq(m.and(issued, remaining), zero);
        let union = m.or(issued, grant);
        let preserve = m.eq(m.and(union, next), zero);
        if i > 0 {
            m.prove(
                &format!("lane{i}_distinct"),
                m.or(m.not(separated), m.and(distinct, preserve)),
                &[issued, remaining],
            );
        }
        remaining = next;
        issued = union;

        // Reduce the grant vector to a binary index using a balanced tree.
        let tag = encode(m, grant);
        // Check that the tag used by all operand muxes and broadcast
        // comparators addresses exactly the granted reservation station.
        let encoded = m.eq(m.shl(m.lit(n, 1), tag), grant);
        m.prove(
            &format!("lane{i}_tag"),
            m.or(m.not(m.and(valid, onehot)), encoded),
            &[grant],
        );
        let pick = |f: fn(&Slot) -> Signal| read(m, slots, tag, f);
        let pc = pick(|s| s.pc);
        let exec = isa::execute(
            m,
            pick(|s| s.insn),
            pc,
            pick(|s| s.a.value),
            pick(|s| s.b.value),
        );
        buses.push(Broadcast {
            valid: m.and(valid, m.not(pick(|s| s.load))),
            tag,
            value: exec.result,
        });
        pcs.push(pc);
        valids.push(valid);
        lanes.push(Lane { grant, exec });
    }
    m.output("issue_valid", pack(m, &valids));
    m.output("issue_pc", pack(m, &pcs));
    (lanes, buses)
}

// The input is one-hot or zero. A zero grant reads slot zero with valid low.
fn encode(m: &Module, mask: Signal) -> Signal {
    let half = mask.width() / 2;
    if half == 1 {
        return m.bit(mask, 1);
    }
    let hi = m.bits(mask, 2 * half - 1, half);
    let lo = m.bits(mask, half - 1, 0);
    m.cat(nonzero(m, hi), encode(m, m.or(hi, lo)))
}

fn control_invariant(
    m: &Module,
    head: Signal,
    tail: Signal,
    count: Signal,
    capacity: Signal,
) -> Signal {
    let bounded = m.not(m.lt(capacity, count));
    let offset = m.bits(count, head.width() - 1, 0);
    m.and(bounded, m.eq(tail, m.add(head, offset)))
}

/// Elaborate one hart independent of cluster size.
pub fn elaborate(cfg: Config) -> Module {
    cfg.validate().expect("invalid core configuration");
    let module = Module::new("Core");
    let m = &module;
    let n = cfg.rob;
    let w = n.ilog2();
    let zero = m.lit(1, 0);
    let capacity = m.lit(w + 1, n as u64);
    let insn = m.input("insn", 32);
    let insn_valid = m.input("insn_valid", 1);
    let mem_ready = m.input("mem_ready", 1);
    let mem_rdata = m.input("mem_rdata", 64);
    let pc = m.reg("fetch_pc", 64);
    let stopped = m.reg("stopped", 1);
    let head = m.reg("head", w);
    let tail = m.reg("tail", w);
    let count = m.reg("count", w + 1);
    let slots: Vec<_> = (0..n).map(|i| Slot::new(m, i, w)).collect();
    let at_head = |f: fn(&Slot) -> Signal| read(m, &slots, head, f);

    // No speculative memory effects. A head load holds its address stable
    // while younger independent ALU operations can continue to issue.
    let old_insn = at_head(|s| s.insn);
    let decoded = isa::decode(m, old_insn);
    let addr = at_head(|s| s.result);
    let target = at_head(|s| s.target);
    let jump = at_head(|s| s.redirect);
    let size = m.bits(old_insn, 13, 12);
    let mask = m.select(size, &[0, 1, 3, 7].map(|v| m.lit(3, v)));
    let memory = m.or(decoded.load, decoded.store);
    let bad_addr = m.and(memory, nonzero(m, m.and(m.bits(addr, 2, 0), mask)));
    let bad_pc = m.and(jump, nonzero(m, m.bits(target, 1, 0)));
    let illegal = m.or(m.not(decoded.legal), m.or(bad_addr, bad_pc));
    let running = m.not(m.or(stopped, m.reset()));
    let done = m.and(at_head(|s| s.valid), at_head(|s| s.done));
    let live = m.and(running, nonzero(m, count));
    let complete = m.and(live, done);
    let fault = m.and(complete, illegal);
    let eligible = m.and(complete, m.not(illegal));
    let mem_valid = m.and(eligible, memory);
    let pop = m.and(eligible, m.or(m.not(memory), mem_ready));
    let redirect = m.and(pop, jump);
    let flush = m.or(fault, redirect);
    let load_value = isa::load_data(m, m.bits(old_insn, 14, 12), mem_rdata);
    let data = m.mux(decoded.load, load_value, addr);
    let trap = m.or(stopped, fault);
    m.next(stopped, trap);
    m.output("trap", trap);
    m.output("mem_valid", mem_valid);
    m.output("mem_write", decoded.store);
    m.output("mem_addr", addr);
    m.output("mem_wdata", at_head(|s| s.b.value));
    m.output("mem_size", size);
    m.output("commit_valid", pop);
    m.output("commit_pc", at_head(|s| s.pc));
    m.output("commit_insn", old_insn);
    m.output("commit_rd", decoded.rd);
    m.output("commit_data", data);

    // Prove the actual gate equations for arbitrary completion, decode and
    // port inputs. The cut points cannot assume the claims being checked.
    let mem_transfer = m.and(mem_valid, mem_ready);
    let precise = m.eq(mem_transfer, m.and(pop, memory));
    let no_effect = m.not(m.and(trap, m.or(mem_valid, pop)));
    m.prove(
        "precise_memory",
        m.and(precise, no_effect),
        &[done, memory, illegal],
    );

    // Predict fall-through. A taken branch or jump retires and invalidates
    // all speculative entries and mappings on the same edge.
    let active = m.and(running, m.not(flush));
    let ready = m.and(active, m.lt(count, capacity));
    let push = m.and(ready, insn_valid);
    m.output("pc", pc);
    m.output("insn_ready", ready);
    let sequential = m.mux(push, m.add(pc, m.lit(64, 4)), pc);
    let next_pc = m.next(pc, m.mux(redirect, target, sequential));
    let recovery = m.and(
        m.not(m.and(flush, push)),
        m.or(m.not(redirect), m.eq(next_pc, target)),
    );
    m.prove(
        "redirect_recovery",
        recovery,
        &[done, illegal, memory, jump, target],
    );
    let advance = |ptr: Signal, en| m.mux(flush, m.lit(w, 0), m.add(ptr, m.zext(en, w)));
    let h = m.next(head, advance(head, pop));
    let t = m.next(tail, advance(tail, push));
    let updated = m.sub(m.add(count, m.zext(push, w + 1)), m.zext(pop, w + 1));
    let c = m.next(count, m.mux(flush, m.lit(w + 1, 0), updated));
    let before = control_invariant(m, head, tail, count, capacity);
    let after = control_invariant(m, h, t, c, capacity);
    let step = m.or(m.not(m.or(m.reset(), before)), after);
    let guards = m.and(
        m.or(m.not(pop), nonzero(m, count)),
        m.or(m.not(push), m.lt(count, capacity)),
    );
    m.prove(
        "rob_guards_and_induction",
        m.and(step, guards),
        &[done, illegal, memory, jump],
    );

    let (lanes, mut buses) = issue(m, &slots, cfg.issue, active);
    buses.push(Broadcast {
        valid: m.and(pop, decoded.load),
        tag: head,
        value: data,
    });
    let incoming = isa::decode(m, insn);
    let destination = nonzero(m, incoming.rd);
    let safe_write = m.and(incoming.legal, m.not(incoming.store));
    let legal_mem = m.and(incoming.legal, m.xor(incoming.load, incoming.store));
    m.prove(
        "decode_side_effects",
        m.and(
            m.or(m.not(destination), safe_write),
            m.or(m.not(m.or(incoming.load, incoming.store)), legal_mem),
        ),
        &[],
    );
    // ROB tags rename architectural registers. Only the youngest outstanding
    // writer may clear a mapping at retirement. x0 has no storage.
    let mut arch = vec![m.lit(64, 0)];
    let mut tags = vec![m.lit(w, 0)];
    let mut busy = vec![zero];
    for i in 1..32 {
        let value = m.reg(&format!("x{i}"), 64);
        let tag = m.reg(&format!("map{i}"), w);
        let pending = m.reg(&format!("busy{i}"), 1);
        let writes = m.and(pop, m.eq(decoded.rd, m.lit(5, i)));
        let rename = m.and(push, m.eq(incoming.rd, m.lit(5, i)));
        let clear = m.and(writes, m.eq(head, tag));
        let keep = m.and(pending, m.not(clear));
        m.next(value, m.mux(writes, data, value));
        m.next(tag, m.mux(rename, tail, tag));
        m.next(pending, m.and(m.not(flush), m.or(rename, keep)));
        arch.push(value);
        tags.push(tag);
        busy.push(pending);
    }

    let source = |rs| {
        let tag = m.select(rs, &tags);
        let pending = m.select(rs, &busy);
        let available = m.and(
            read(m, &slots, tag, |s| s.done),
            m.not(read(m, &slots, tag, |s| s.load)),
        );
        let waiting = m.and(pending, m.not(available));
        let value = m.mux(
            pending,
            read(m, &slots, tag, |s| s.result),
            m.select(rs, &arch),
        );
        Operand {
            tag,
            waiting,
            value,
        }
        .wake(m, &buses)
    };
    let a = source(incoming.rs1);
    let b = source(incoming.rs2);

    for (i, s) in slots.iter().enumerate() {
        let index = m.lit(w, i as u64);
        let alloc = m.and(push, m.eq(index, tail));
        let retire = m.and(pop, m.eq(index, head));
        let valid = m.or(alloc, m.and(s.valid, m.not(retire)));
        m.next(s.valid, m.and(m.not(flush), valid));
        m.next(s.pc, m.mux(alloc, pc, s.pc));
        m.next(s.insn, m.mux(alloc, insn, s.insn));
        m.next(s.load, m.mux(alloc, incoming.load, s.load));
        s.a.update(m, alloc, a, &buses);
        s.b.update(m, alloc, b, &buses);
        let (mut result, mut target, mut redirect, mut done) =
            (s.result, s.target, s.redirect, s.done);
        for lane in &lanes {
            let granted = m.bit(lane.grant, i as u32);
            result = m.mux(granted, lane.exec.result, result);
            target = m.mux(granted, lane.exec.target, target);
            redirect = m.mux(granted, lane.exec.redirect, redirect);
            done = m.or(done, granted);
        }
        m.next(s.result, result);
        m.next(s.target, target);
        m.next(s.redirect, redirect);
        m.next(s.done, m.and(m.not(alloc), done));
    }
    module
}
