// Straight-line two-state code for the Lean interpreter. The same flattened,
// clock-checked transition as --signature supplies every operand. Each line
// defines a fresh wire after the inputs and registers in signature order.
// Arrays use packed words with row zero at the least significant end.
#pragma once

struct Translation::Replay {
  enum Opcode : unsigned {
    Constant = 0, And = 1, Or = 2, Xor = 3, Add = 4, Sub = 5, Mul = 6,
    Shl = 7, ShrU = 8, ShrS = 9, Concat = 10, Mux = 11, Extract = 12,
    Replicate = 13, Eq = 14, Ne = 15, Ult = 16, Ule = 17, Slt = 18,
    Sle = 19, Parity = 20, Read = 21, Write = 22, Copy = 23
  };

  Translation &t;
  llvm::raw_ostream &out;
  llvm::DenseMap<Value, unsigned> ids;
  unsigned count = 0;

  unsigned instruction(Opcode op, unsigned bits, unsigned a, unsigned b = 0,
                       unsigned c = 0) {
    out << unsigned(op) << ' ' << bits << ' ' << a << ' ' << b << ' ' << c << '\n';
    return count++;
  }

  unsigned literal(const APInt &value) {
    out << unsigned(Constant) << ' ' << value.getBitWidth() << ' '
        << llvm::toString(value, 10, false) << " 0 0\n";
    return count++;
  }

  unsigned read(Value v) {
    v = t.source(v);
    if (auto it = ids.find(v); it != ids.end())
      return it->second;
    // Unrolled MMIO selectors can contain thousands of nested muxes.
    // Keep DFS frames off the C++ call stack. The set of active values
    // still detects combinational cycles across hierarchy boundaries.
    struct Frame { Value value; unsigned next; };
    SmallVector<Frame, 32> stack;
    auto push = [&](Value value) {
      if (!t.pending.insert(value).second)
        fail("cyclic combinational graph");
      auto *op = value.getDefiningOp();
      if (!op || t.projected.contains(op))
        fail("unbound replay operand, data use of clock or escaped split RAM driver");
      stack.push_back({value, 0});
    };
    push(v);
    while (!stack.empty()) {
      auto &frame = stack.back();
      auto *op = frame.value.getDefiningOp();
      if (frame.next < op->getNumOperands()) {
        // Keep MLIR operand order, including forward references.
        auto arg = op->getOperand(frame.next++);
        if (isa<seq::FirMemReadOp>(op) && isa<seq::ClockType>(arg.getType()))
          continue;
        auto source = t.source(arg);
        if (!ids.contains(source))
          push(source);
        continue;
      }
      ids.try_emplace(frame.value, t.opt.sourceSSA ? sourceOp(op) : lower(op));
      t.pending.erase(frame.value);
      stack.pop_back();
    }
    return ids.lookup(v);
  }

  // A separate exporter for the normalized, single-clock SSA used in
  // the Lean compiler theorem. Read the mnemonic, operands, attributes
  // and direction of comparisons out of MLIR, never out of replay code.
  // Shares traversal, constant packing, hierarchy lookup and flat pin order.
  unsigned named(StringRef name, unsigned width, unsigned a, unsigned b = 0,
                 unsigned c = 0) {
    out << name << ' ' << width << ' ' << a << ' ' << b << ' ' << c << '\n';
    return count++;
  }

  unsigned sourceOp(Operation *op) {
    auto args = op->getOperands();
    unsigned bits = width(op->getResult(0).getType());
    auto name = op->getName().getStringRef();
    auto id = [&](unsigned i) {
      auto it = ids.find(t.source(args[i]));
      if (it == ids.end()) fail("unbound source SSA operand");
      return it->second;
    };
    auto size = [&](unsigned i) { return width(args[i].getType()); };
    if (isa<hw::ConstantOp, hw::AggregateConstantOp>(op)) {
      auto c = dyn_cast<hw::ConstantOp>(op);
      APInt val = c ? c.getValue() : packConstant(cast<hw::AggregateConstantOp>(op));
      out << name << ' ' << bits << ' ' << llvm::toString(val, 10, false) << " 0 0\n";
      return count++;
    }
    if (auto cmp = dyn_cast<comb::ICmpOp>(op)) {
      auto pred = comb::stringifyICmpPredicate(cmp.getPredicate());
      return named((name + "." + pred).str(), bits, id(0), id(1), size(0));
    }
    if (auto ex = dyn_cast<comb::ExtractOp>(op))
      return named(name, bits, id(0), ex.getLowBit());
    if (isa<comb::ReplicateOp>(op))
      return named(name, bits, id(0), size(0));
    if (isa<hw::BitcastOp, comb::ParityOp>(op))
      return named(name, bits, id(0));
    if (isa<hw::ArrayInjectOp, comb::MuxOp>(op))
      return named(name, bits, id(0), id(1), id(2));
    if (isa<hw::ArrayGetOp>(op))
      return named(name, bits, id(0), id(1));
    bool packed = isa<hw::ArrayCreateOp, hw::ArrayConcatOp, comb::ConcatOp>(op);
    bool arithmetic = llvm::StringSwitch<bool>(name)
        .Cases({"comb.and", "comb.or", "comb.xor"}, true)
        .Cases({"comb.add", "comb.sub", "comb.mul"}, true)
        .Cases({"comb.shl", "comb.shru", "comb.shrs"}, true)
        .Default(false);
    if (args.empty() || (!packed && !arithmetic))
      fail("unsupported source SSA operation " + name);
    auto acc = id(0), w = size(0);
    for (unsigned i = 1; i < args.size(); ++i) {
      unsigned low = packed ? size(i) : 0;
      w += low;
      acc = named(name, w, acc, id(i), low);
    }
    if (w != bits) fail("inconsistent source SSA widths");
    return acc;
  }

  unsigned sourceNext(Value q) {
    auto it = t.regs.find(q);
    if (it == t.regs.end()) fail("source SSA requires flat registers");
    const auto &r = it->second;
    unsigned w = width(q.getType());
    auto d = read(r.next);
    if (r.enable) d = named("seq.enable", w, read(r.enable), d, read(q));
    if (r.reset) {
      auto rst = read(r.reset);
      d = named("seq.reset", w, rst, read(r.resetValue), d);
    }
    return d;
  }

  unsigned lower(Operation *op) {
    auto args = op->getOperands();
    auto bits = width(op->getResult(0).getType());
    auto id = [&](unsigned i) { return read(args[i]); };
    auto size = [&](unsigned i) { return width(args[i].getType()); };
    if (auto c = dyn_cast<hw::ConstantOp>(op))
      return literal(c.getValue());
    if (auto c = dyn_cast<hw::AggregateConstantOp>(op))
      return literal(packConstant(c));
    if (isa<hw::BitcastOp>(op)) {
      if (bits != size(0)) fail("packed bitcast width mismatch");
      return instruction(Copy, bits, id(0));
    }
    if (isa<hw::ArrayGetOp, seq::FirMemReadOp>(op)) {
      t.checkedRows(args[0], args[1], bits);
      return instruction(Read, bits, id(0), id(1));
    }
    if (auto w = dyn_cast<hw::ArrayInjectOp>(op)) {
      t.checkedRows(w.getInput(), w.getIndex(), width(w.getElement().getType()));
      return instruction(Write, bits, read(w.getInput()), read(w.getIndex()),
                         read(w.getElement()));
    }
    if (auto ex = dyn_cast<comb::ExtractOp>(op))
      return instruction(Extract, bits, id(0), ex.getLowBit());
    if (isa<comb::ReplicateOp>(op))
      return instruction(Replicate, bits, id(0), size(0));
    if (isa<comb::MuxOp>(op))
      return instruction(Mux, bits, id(0), id(1), id(2));
    if (isa<comb::ParityOp>(op))
      return instruction(Parity, bits, id(0));
    if (auto cmp = dyn_cast<comb::ICmpOp>(op)) {
      auto pred = comb::stringifyICmpPredicate(cmp.getPredicate());
      auto a = id(0), b = id(1);
      if (pred == "eq" || pred == "ceq")
        return instruction(Eq, bits, a, b, size(0));
      if (pred == "ne" || pred == "cne")
        return instruction(Ne, bits, a, b, size(0));
      if (pred == "weq" || pred == "wne")
        fail("unsupported wildcard comparison");
      if (pred[1] == 'g')
        std::swap(a, b);
      auto code = pred[0] == 's' ? (pred[2] == 't' ? Slt : Sle)
                                 : (pred[2] == 't' ? Ult : Ule);
      return instruction(code, bits, a, b, size(0));
    }

    auto code = llvm::StringSwitch<Opcode>(op->getName().getStringRef())
                    .Case("comb.and", And).Case("comb.or", Or).Case("comb.xor", Xor)
                    .Case("comb.add", Add).Case("comb.sub", Sub).Case("comb.mul", Mul)
                    .Case("comb.shl", Shl).Case("comb.shru", ShrU).Case("comb.shrs", ShrS)
                    .Case("comb.concat", Concat).Case("hw.array_create", Concat)
                    .Case("hw.array_concat", Concat)
                    .Default(Constant);
    if (code == Constant || args.empty())
      fail("unsupported replay operation " + op->getName().getStringRef());
    auto acc = id(0), total = size(0);
    for (unsigned i = 1; i < args.size(); ++i) {
      if (code == Concat) total += size(i);
      acc = instruction(code, total, acc, id(i), code == Concat ? size(i) : 0);
    }
    if (total != bits)
      fail("replay result width mismatch");
    return acc;
  }

  unsigned next(Value q) {
    auto bits = width(q.getType());
    auto old = read(q);
    if (auto it = t.splitMemories.find(q); it != t.splitMemories.end()) {
      const auto &mem = it->second;
      unsigned rowBits = width(cast<hw::ArrayType>(q.getType()).getElementType());
      t.checkedRows(q, mem.address, rowBits);
      auto addr = read(mem.address);
      auto row = instruction(Read, rowBits, old, addr);
      // splitDrivers already proved that the sorted lanes partition the
      // original row, have a common address, and preserve untouched slices.
      unsigned data = 0, total = 0;
      for (auto lane : llvm::reverse(mem.lanes)) {
        auto size = width(lane.data.getType());
        auto prev = instruction(Extract, size, row, lane.low);
        auto en = read(lane.enable);
        auto part = instruction(Mux, size, en, read(lane.data), prev);
        data = total ? instruction(Concat, total + size, data, part, size) : part;
        total += size;
      }
      return instruction(Write, bits, old, addr, data);
    }
    if (isa<seq::FirMemType>(q.getType())) {
      auto wr = t.writes.lookup(q);
      if (!wr) return old;
      t.checkedRows(q, wr.getAddress(), width(wr.getData().getType()));
      auto addr = read(wr.getAddress());
      auto value = instruction(Write, bits, old, addr, read(wr.getData()));
      if (auto en = wr.getEnable())
        value = instruction(Mux, bits, read(en), value, old);
      return value;
    }
    auto r = t.regs.lookup(q);
    auto value = read(r.next);
    if (r.enable)
      value = instruction(Mux, bits, read(r.enable), value, old);
    if (r.reset) {
      auto reset = read(r.reset);
      value = instruction(Mux, bits, reset, read(r.resetValue), value);
    }
    return value;
  }
};

string Translation::replay(llvm::json::Object abi) {
  string code;
  llvm::raw_string_ostream out(code);
  out << llvm::json::Value(std::move(abi)) << "\n";
  Replay program{*this, out, {}};
  for (auto pins : {ArrayRef<Port>(inputs), ArrayRef<Port>(state)})
    for (auto p : pins)
      if (!program.ids.try_emplace(p.value, program.count++).second)
        fail("duplicate replay input or register");
  SmallVector<unsigned> results;
  for (auto p : outputs) results.push_back(program.read(p.value));
  for (auto p : state)
    results.push_back(opt.sourceSSA ? program.sourceNext(p.value) : program.next(p.value));
  // Check dead logic too, as in --signature. Only the live code is needed
  // by the interpreter. A failure anywhere aborts the whole translation.
  auto live = code.size();
  for (auto *op : graph)
    for (auto v : op->getResults())
      program.read(v);
  code.resize(live);
  out << "outputs\n";
  for (auto [i, id] : llvm::enumerate(results))
    out << (i ? " " : "") << id;
  out << "\n";
  return code;
}
