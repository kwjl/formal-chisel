// Lossless pin maps over HW SSA values. Sources are top-level inputs and
// instance results. Sinks are outputs and instance operands. Number source
// bits in disjoint intervals, starting at one. Constants occupy a separate
// namespace. A signal can fan out without changing its bit identities.
class PinMap {
  llvm::StringMap<Value> sources, sinks;
  llvm::StringMap<StringRef> units;
  llvm::DenseMap<Value, uint64_t> bases;
  uint64_t next = 1;
  static constexpr uint64_t literal = uint64_t(1) << 63;

  void pin(StringRef name, Value v, bool source) {
    if (!(source ? sources : sinks).try_emplace(name, v).second)
      fail("ambiguous wiring pin " + name);
    if (source) {
      if (!bases.try_emplace(v, next).second)
        fail("aliased wiring sources");
      next += width(v.getType());
      if (next >= literal)
        fail("oversized wiring table");
    }
  }

  static unsigned number(StringRef s) {
    unsigned n;
    if (s.getAsInteger(10, n))
      fail("invalid wiring integer " + s);
    return n;
  }

  // Only copy operations with known bit positions may be crossed. A range
  // that straddles two concat operands must be described as separate fields.
  uint64_t origin(Value v, unsigned lo, unsigned bits) {
    for (unsigned depth = 0; depth < 1024; ++depth) {
      unsigned size = width(v.getType());
      if (!bits || bits > size || lo > size - bits)
        fail("wiring slice out of bounds");
      if (auto base = bases.lookup(v))
        return base + lo;
      auto *op = v.getDefiningOp();
      if (!op)
        fail("unbound wiring input");
      if (auto c = dyn_cast<hw::ConstantOp>(op)) {
        if (bits > 63)
          fail("split constant wiring fields wider than 63 bits");
        return literal | c.getValue().extractBitsAsZExtValue(bits, lo);
      }
      if (auto agg = dyn_cast<hw::AggregateConstantOp>(op)) {
        auto t = dyn_cast<hw::ArrayType>(v.getType());
        auto fields = agg.getFields();
        if (!t || fields.empty() || fields.size() != t.getNumElements() ||
            !isa<IntegerAttr>(fields[0]) || !llvm::all_equal(fields))
          fail("expected a uniform wiring constant");
        auto element = cast<IntegerAttr>(fields[0]).getValue();
        unsigned w = element.getBitWidth();
        if (bits > 63 || bits > w - lo % w)
          fail("split constant wiring fields at element boundaries");
        return literal | element.extractBitsAsZExtValue(bits, lo % w);
      }
      if (auto ex = dyn_cast<comb::ExtractOp>(op)) {
        lo += ex.getLowBit();
        v = op->getOperand(0);
      } else if (isa<hw::BitcastOp>(op)) {
        v = op->getOperand(0);
      } else if (isa<hw::ArrayGetOp>(op)) {
        auto i = op->getOperand(1).getDefiningOp<hw::ConstantOp>();
        v = op->getOperand(0);
        if (!i || i.getValue().getLimitedValue() >= width(v.getType()) / size)
          fail("non-static or invalid wiring subscript");
        lo += size * i.getValue().getZExtValue();
      } else if (isa<comb::ConcatOp, hw::ArrayCreateOp, hw::ArrayConcatOp>(op)) {
        bool found = false;
        for (auto part : llvm::reverse(op->getOperands())) {
          unsigned w = width(part.getType());
          if (lo < w) {
            if (bits > w - lo)
              fail("wiring field has multiple origins");
            v = part;
            found = true;
            break;
          }
          lo -= w;
        }
        if (!found)
          fail("invalid packed wiring");
      } else {
        fail("non-wire driver " + op->getName().getStringRef());
      }
    }
    fail("cyclic or excessively deep wiring path");
  }

  // path[/full-width/low-bit] for slices, #value for a literal.
  uint64_t resolve(StringRef endpoint, unsigned bits, bool source) {
    if (source && endpoint.consume_front("#")) {
      uint64_t n;
      if (!bits || bits > 63 || endpoint.getAsInteger(10, n) || (n >> bits))
        fail("invalid wiring literal " + endpoint);
      return literal | n;
    }
    auto [path, range] = endpoint.split('/');
    auto v = (source ? sources : sinks).lookup(path);
    unsigned total = bits, lo = 0;
    if (!range.empty()) {
      auto [w, off] = range.split('/');
      total = number(w);
      lo = number(off);
    }
    if (!v || width(v.getType()) != total)
      fail("missing pin, wrong direction or width at " + path);
    return origin(v, lo, bits);
  }

public:
  PinMap(ModuleOp design, StringRef top) {
    auto mod = design.lookupSymbol<hw::HWModuleOp>(top);
    if (!mod)
      fail("missing wiring parent " + top);
    auto type = mod.getModuleType();
    auto *block = mod.getBodyBlock();
    for (unsigned i = 0; i < type.getNumInputs(); ++i)
      pin(type.getInputName(i), block->getArgument(i), true);
    for (unsigned i = 0; i < type.getNumOutputs(); ++i)
      pin(type.getOutputName(i), block->getTerminator()->getOperand(i), false);
    for (auto inst : block->getOps<hw::InstanceOp>()) {
      auto name = inst.getInstanceName();
      auto child = design.lookupSymbol<hw::HWModuleOp>(inst.getModuleName());
      if (!child || !units.try_emplace(name, inst.getModuleName()).second)
        fail("unknown or ambiguous wiring instance " + name);
      auto t = child.getModuleType();
      auto prefix = name.str() + ".";
      for (unsigned i = 0; i < t.getNumInputs(); ++i)
        pin(prefix + t.getInputName(i).str(), inst.getOperand(i), false);
      for (unsigned i = 0; i < t.getNumOutputs(); ++i)
        pin(prefix + t.getOutputName(i).str(), inst.getResult(i), true);
    }
  }

  string emit(StringRef name, StringRef contract) {
    // Compute a common field width for both maps. A corrupt route can
    // require more bits than any origin in the expected contract.
    std::vector<std::pair<uint64_t, uint64_t>> routes;
    uint64_t payload = 0;
    while (!contract.empty()) {
      auto [line, rest] = contract.split('\n');
      contract = rest;
      auto [dst, driver] = line.split('=');
      if (dst.consume_front("@")) {
        if (driver.empty() || units.lookup(dst) != driver || !units.erase(dst))
          fail("unexpected module at " + dst);
        continue;
      }
      auto [src, text] = driver.split(':');
      unsigned bits = number(text);
      auto found = resolve(dst, bits, false);
      auto wanted = resolve(src, bits, true);
      routes.emplace_back(found, wanted);
      payload |= (found | wanted) & ~literal;
    }
    if (routes.empty() || !units.empty())
      fail("empty routing contract or undeclared instances");

    // Reserve the high bit of each field for the literal tag, including
    // when the payload uses all 63 bits. Keep each Lean numeral <= 2048 bits.
    unsigned digits = (std::bit_width(payload) + 4) / 4;
    uint64_t tag = uint64_t(1) << (4 * digits - 1);
    string actual, required;
    auto put = [&](string &row, uint64_t value) {
      auto hex = llvm::utohexstr((value & ~literal) | (value & literal ? tag : 0));
      row.append(digits - hex.size(), '0');
      row += hex;
    };
    unsigned count = 0;
    for (auto [found, wanted] : routes) {
      if (count % (512 / digits) == 0) {
        auto prefix = count ? ",\n  0x" : "\n  0x";
        actual += prefix;
        required += prefix;
      }
      put(actual, found);
      put(required, wanted);
      ++count;
    }
    auto n = name.str();
    return "-- " + to_string(count) + " routes, " + to_string(4 * digits) + " bits each\n" +
           "def " + n + "Actual : List Nat := [" + actual + "]\n" +
           "def " + n + "Expected : List Nat := [" + required + "]\n" +
           "theorem " + n + " : " + n + "Actual = " + n + "Expected := rfl\n";
  }
};
