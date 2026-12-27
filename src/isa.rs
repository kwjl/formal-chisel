//! RV64I combinational decode and execution. Memory accesses take place at
//! retirement. Both source tags and the destination tag are zero when unused.

use crate::dsl::{Module, Signal};

pub struct Decode {
    pub rs1: Signal,
    pub rs2: Signal,
    pub rd: Signal,
    pub legal: Signal,
    pub load: Signal,
    pub store: Signal,
}

pub struct Exec {
    /// Effective address for loads/stores, link PC for jumps, otherwise ALU data.
    pub result: Signal,
    pub redirect: Signal,
    pub target: Signal,
}

struct Format {
    reg: Signal,
    imm: Signal,
    word: Signal,
    lui: Signal,
    auipc: Signal,
    jal: Signal,
    jalr: Signal,
    branch: Signal,
    load: Signal,
    store: Signal,
    fence: Signal,
}

fn classify(m: &Module, insn: Signal) -> Format {
    let opcode = m.bits(insn, 6, 0);
    let op = |v| m.eq(opcode, m.lit(7, v));
    let f3 = m.bits(insn, 14, 12);
    let f3_zero = m.eq(f3, m.lit(3, 0));
    Format {
        reg: m.or(op(0x33), op(0x3b)),
        imm: m.or(op(0x13), op(0x1b)),
        word: m.or(op(0x3b), op(0x1b)),
        lui: op(0x37),
        auipc: op(0x17),
        jal: op(0x6f),
        jalr: m.and(op(0x67), f3_zero),
        // Branch encodings 010 and 011 are reserved.
        branch: m.and(op(0x63), m.or(m.bit(f3, 2), m.not(m.bit(f3, 1)))),
        load: m.and(op(0x03), m.not(m.eq(f3, m.lit(3, 7)))),
        store: m.and(op(0x23), m.not(m.bit(f3, 2))),
        fence: m.and(op(0x0f), f3_zero),
    }
}

pub fn decode(m: &Module, insn: Signal) -> Decode {
    let f = classify(m, insn);
    let f3 = m.bits(insn, 14, 12);
    let add = m.eq(f3, m.lit(3, 0));
    let right = m.eq(f3, m.lit(3, 5));
    let shift = m.or(right, m.eq(f3, m.lit(3, 1)));
    let allowed_width = m.or(m.not(f.word), m.or(add, shift));

    // OP and OP-32 require funct7=0 except for SUB[W] and SRA[W].
    let f7 = m.bits(insn, 31, 25);
    let base = m.eq(f7, m.lit(7, 0));
    let alt = m.eq(f7, m.lit(7, 0x20));
    let reg_ok = m.or(base, m.and(alt, m.or(add, right)));

    // Bit 25 is shamt[5] for XLEN shifts but reserved for W shifts.
    let f6 = m.bits(insn, 31, 26);
    let base6 = m.eq(f6, m.lit(6, 0));
    let alt6 = m.eq(f6, m.lit(6, 0x10));
    let shift_ok = m.and(
        m.or(base6, m.and(alt6, right)),
        m.not(m.and(f.word, m.bit(insn, 25))),
    );
    let reg = m.and(f.reg, m.and(allowed_width, reg_ok));
    let imm = m.and(f.imm, m.and(allowed_width, m.or(m.not(shift), shift_ok)));

    let alu = m.or(reg, imm);
    let upper = m.or(f.lui, f.auipc);
    let jump = m.or(f.jal, f.jalr);
    let writes = m.or(m.or(alu, upper), m.or(jump, f.load));
    let two_sources = m.or(f.branch, f.store);
    let uses_a = m.or(m.or(alu, two_sources), m.or(f.load, f.jalr));
    let uses_b = m.or(reg, two_sources);
    let tag = |used, lo| m.mux(used, m.bits(insn, lo + 4, lo), m.lit(5, 0));
    Decode {
        rs1: tag(uses_a, 15),
        rs2: tag(uses_b, 20),
        rd: tag(writes, 7),
        legal: m.or(writes, m.or(two_sources, f.fence)),
        load: f.load,
        store: f.store,
    }
}

pub fn execute(m: &Module, insn: Signal, pc: Signal, a: Signal, b: Signal) -> Exec {
    let f = classify(m, insn);
    let f0 = m.bit(insn, 12);
    let f1 = m.bit(insn, 13);
    let f2 = m.bit(insn, 14);
    let alt = m.bit(insn, 30);
    let zero = m.lit(1, 0);
    let i = m.sext(m.bits(insn, 31, 20), 64);
    let s = m.sext(m.cat(m.bits(insn, 31, 25), m.bits(insn, 11, 7)), 64);
    let u = m.sext(m.cat(m.bits(insn, 31, 12), m.lit(12, 0)), 64);
    let br_hi = m.cat(m.bit(insn, 31), m.bit(insn, 7));
    let br_lo = m.cat(m.bits(insn, 30, 25), m.bits(insn, 11, 8));
    let br = m.sext(m.cat(m.cat(br_hi, br_lo), zero), 64);
    let j_hi = m.cat(m.bit(insn, 31), m.bits(insn, 19, 12));
    let j_lo = m.cat(m.bit(insn, 20), m.bits(insn, 30, 21));
    let j = m.sext(m.cat(m.cat(j_hi, j_lo), zero), 64);

    let rhs = m.mux(f.imm, i, b);
    let lt = m.slt(a, rhs);
    let ltu = m.lt(a, rhs);
    let jump = m.or(f.jal, f.jalr);
    let condition = m.mux(f2, m.mux(f1, ltu, lt), m.eq(a, b));
    let taken = m.and(f.branch, m.xor(condition, f0));
    let offset = m.mux(f.jalr, i, m.mux(f.jal, j, br));
    let target = m.add(m.mux(f.jalr, a, pc), offset);

    // Share one adder across integer addition, address generation, AUIPC and links.
    let relative = m.or(jump, f.auipc);
    let addend = m.mux(f.reg, b, m.mux(f.store, s, i));
    let pc_addend = m.mux(jump, m.lit(64, 4), u);
    let sum = m.add(m.mux(relative, pc, a), m.mux(relative, pc_addend, addend));
    let add_sub = m.mux(m.and(f.reg, alt), m.sub(a, b), sum);

    let shamt = m.cat(m.and(m.not(f.word), m.bit(rhs, 5)), m.bits(rhs, 4, 0));
    let left = m.shl(a, shamt);
    // A single logical shifter implements both right shifts. Complementing
    // before and after the shift fills with ones for negative SRA[W] inputs.
    let negative = m.mux(f.word, m.bit(a, 31), m.bit(a, 63));
    let invert = m.and(alt, negative);
    let arg = m.mux(invert, m.not(a), a);
    let arg = m.mux(f.word, m.zext(m.bits(arg, 31, 0), 64), arg);
    let shifted = m.shr(arg, shamt);
    let right = m.mux(invert, m.not(shifted), shifted);

    // Balanced funct3 select tree, shared by OP, OP-IMM and W variants.
    let arith = m.mux(f0, left, add_sub);
    let compare = m.zext(m.mux(f0, ltu, lt), 64);
    let xor_shift = m.mux(f0, right, m.xor(a, rhs));
    let or_and = m.mux(f0, m.and(a, rhs), m.or(a, rhs));
    let alu = m.mux(f2, m.mux(f1, or_and, xor_shift), m.mux(f1, compare, arith));
    let alu = m.mux(f.word, m.sext(m.bits(alu, 31, 0), 64), alu);
    Exec {
        result: m.mux(m.or(f.reg, f.imm), alu, m.mux(f.lui, u, sum)),
        redirect: m.or(jump, taken),
        // Branch and JAL targets are even from any aligned PC. JALR clears bit 0.
        target: m.cat(m.bits(target, 63, 1), zero),
    }
}

/// The memory port returns the addressed bytes right-justified.
pub fn load_data(m: &Module, funct3: Signal, data: Signal) -> Signal {
    let extend = |hi| {
        let low = m.bits(data, hi, 0);
        m.mux(m.bit(funct3, 2), m.zext(low, 64), m.sext(low, 64))
    };
    let odd = m.bit(funct3, 0);
    m.mux(
        m.bit(funct3, 1),
        m.mux(odd, data, extend(31)),
        m.mux(odd, extend(15), extend(7)),
    )
}
