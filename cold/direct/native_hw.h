// Direct lowering of a closed, explicitly typed FCB1 design. The decoder
// shares the bounded binary reader with ir.h, but builds no FIRRTL IR.
// Reject a missing semantic rule before export, not after writing any SV.
#pragma once
#include "ir.h"
#include "circt/Dialect/Comb/CombOps.h"
#include "circt/Dialect/HW/HWOps.h"
#include "circt/Dialect/HW/PortImplementation.h"
#include "circt/Dialect/Seq/SeqOps.h"
#include <map>
#include <set>

namespace direct::native {
using namespace circt;
using namespace mlir;

// Only this exception permits auto fallback. Malformed streams, verifier
// failures and downstream errors remain fatal even in automatic mode.
struct Unsupported {
  std::string why;
};
[[noreturn]] inline void unsupported(const llvm::Twine &reason) {
  throw Unsupported{reason.str()};
}

inline unsigned checked(int64_t width) {
  if (width <= 0 || width > 65536)
    unsupported("unresolved, zero or oversized bit width");
  return width;
}

struct Scalar {
  unsigned width;
  bool clock = false;
};
struct Port {
  std::string path; // Exact FCB1 path. Keep io.a_b distinct from io.a.b.
  Scalar type;
  bool output;
};
struct Definition {
  hw::HWModuleOp mod;
  std::vector<Port> ports;
  StringRef body;
};
using Library = std::map<StringRef, Definition>;

struct Decode : Reader {
  bool childPorts = false;
  explicit Decode(StringRef data) : Reader{data} {}

  StringRef name() {
    auto s = str();
    if (s.empty() || llvm::isDigit(s.front()) ||
        !llvm::all_of(s, [](char c) { return c == '_' || llvm::isAlnum(c); }))
      unsupported("identifier outside the native subset");
    return s;
  }
  bool flag() {
    auto v = tag();
    if (v > 1) fail("invalid direction");
    return v;
  }
  Scalar scalar(unsigned k) {
    switch (k) {
    case 1: return {checked(number())};
    case 3: return {1, true};
    case 4:
      // A child reset can only come from a synchronous source here. As in
      // InferResets, never assign a meaning to an abstract root reset.
      if (!childPorts) unsupported("abstract reset outside child interface");
      return {1};
    case 2: unsupported("signed type");
    case 5: unsupported("asynchronous reset");
    default: unsupported("non-scalar declaration");
    }
  }

  void port(std::vector<Port> &ports, const std::string &path, bool output,
            unsigned depth = 0) {
    if (depth > 64 || ports.size() >= 65536)
      unsupported("oversized aggregate port");
    auto k = tag();
    if (k == 6) {
      auto n = count();
      if (!n) unsupported("empty bundle");
      while (n--) {
        auto field = name();
        bool flip = flag();
        port(ports, path + "." + field.str(), output != flip, depth + 1);
      }
    } else if (k == 7) {
      auto size = checked(number());
      auto element = bytes;
      for (unsigned i = 0; i < size; ++i) {
        bytes = element;
        port(ports, path + "[" + std::to_string(i) + "]", output, depth + 1);
      }
    } else {
      ports.push_back({path, scalar(k), output});
    }
  }
};

// The current value of a register is independent of all its drives.
// Wires and instance inputs must be completely driven before first use.
// Freeze them at that point, so a later connect cannot change a past read.
class Lower : Decode {
  ImplicitLocOpBuilder b;
  Library &library;
  struct Instance {
    Definition *def;
    hw::InstanceOp op;
  };
  struct Slot {
    Scalar type;
    Value source, drive;
    seq::CompRegOp reg;
    bool frozen = false;
    Instance *child = nullptr;
  };
  std::map<std::string, Slot> slots;
  std::map<std::string, Instance> instances;
  std::set<std::string> names;
  std::vector<std::string> localNodes;
  struct Memory {
    seq::FirMemOp op;
    unsigned addressBits, dataBits;
    bool written = false;
  };
  struct Store {
    std::string port;
    Memory *mem;
    Value address, clk;
  };
  std::map<std::string, Memory> memories;
  std::optional<Store> pending;
  SmallVector<std::pair<Value, bool>> guards;
  Value clock;
  using Updates = std::map<std::string, Value>;

  static unsigned width(Value v) { return v.getType().getIntOrFloatBitWidth(); }
  Value constant(const APInt &data) { return hw::ConstantOp::create(b, data); }
  Value zeros(unsigned n) { return constant(APInt(n, 0)); }
  Value slice(Value v, unsigned lo, unsigned n) {
    checked(n);
    if (n > width(v) || lo > width(v) - n) unsupported("slice outside input");
    if (width(v) == n) return v;
    return comb::ExtractOp::create(b, v, lo, n);
  }
  Value fit(Value v, unsigned n) {
    checked(n);
    if (n < width(v)) return slice(v, 0, n);
    if (n == width(v)) return v;
    return comb::ConcatOp::create(b, zeros(n - width(v)), v);
  }
  Value invert(Value v) {
    return comb::XorOp::create(b, v, constant(APInt::getAllOnes(width(v))));
  }
  Value cmp(comb::ICmpPredicate pred, Value lhs, Value rhs) {
    auto attr = comb::ICmpPredicateAttr::get(b.getContext(), pred);
    return comb::ICmpOp::create(b, attr, lhs, rhs);
  }
  Value mux(Value sel, Value yes, Value no) {
    if (width(sel) != 1) unsupported("non-boolean condition");
    auto n = std::max(width(yes), width(no));
    return comb::MuxOp::create(b, sel, fit(yes, n), fit(no, n), false);
  }

  Value primitive(StringRef op, ArrayRef<Value> a, ArrayRef<unsigned> p) {
    using P = comb::ICmpPredicate;
    if (a.size() == 3 && p.empty() && op == "mux") return mux(a[0], a[1], a[2]);
    if (a.size() == 2 && p.empty()) {
      auto x = a[0], y = a[1];
      auto w = std::max(width(x), width(y));
      if (op == "cat") {
        auto size = checked(width(x) + width(y));
        if (auto hi = x.getDefiningOp<hw::ConstantOp>())
          if (auto lo = y.getDefiningOp<hw::ConstantOp>())
            return constant(hi.getValue().concat(lo.getValue()));
        // Chisel Fill trees double identical operands. Use one replicate
        // instead of nested 2 × 2 × 2 copies in the RTL and Lean graph.
        if (x == y) {
          if (auto rep = x.getDefiningOp<comb::ReplicateOp>())
            x = rep.getInput();
          return comb::ReplicateOp::create(b, x, size / width(x));
        }
        return comb::ConcatOp::create(b, x, y);
      }
      if (op == "dshl") {
        if (width(y) > 16) unsupported("oversized dynamic shift");
        w = checked(width(x) + (1u << width(y)) - 1);
        return comb::ShlOp::create(b, fit(x, w), fit(y, w));
      }
      if (op == "dshr") {
        auto shifted = comb::ShrUOp::create(b, fit(x, w), fit(y, w));
        return fit(shifted, width(x));
      }
      if (op == "mul") w = checked(width(x) + width(y));
      if (op == "add" || op == "sub") w = checked(w + 1);
      x = fit(x, w);
      y = fit(y, w);
      if (op == "xor") return comb::XorOp::create(b, x, y);
      if (op == "or") return comb::OrOp::create(b, x, y);
      if (op == "and") return comb::AndOp::create(b, x, y);
      if (op == "add") return comb::AddOp::create(b, x, y);
      if (op == "sub") return comb::SubOp::create(b, x, y, false);
      if (op == "mul") return comb::MulOp::create(b, x, y);
      if (op == "eq") return cmp(P::eq, x, y);
      if (op == "neq") return cmp(P::ne, x, y);
      if (op == "lt") return cmp(P::ult, x, y);
      if (op == "leq") return cmp(P::ule, x, y);
      if (op == "gt") return cmp(P::ugt, x, y);
      if (op == "geq") return cmp(P::uge, x, y);
    }
    if (a.size() == 1) {
      auto x = a[0];
      auto w = width(x);
      if (p.empty()) {
        if (op == "asUInt") return x;
        if (op == "not") return invert(x);
        if (op == "orr") return cmp(P::ne, x, zeros(w));
        if (op == "andr") return cmp(P::eq, x, constant(APInt::getAllOnes(w)));
        if (op == "xorr") return comb::ParityOp::create(b, x);
      }
      if (p.size() == 2 && op == "bits" && p[1] <= p[0])
        return slice(x, p[1], p[0] - p[1] + 1);
      if (p.size() == 1) {
        auto n = p[0];
        if (op == "head" && n <= w) return slice(x, w - n, n);
        if (op == "tail" && n < w) return slice(x, 0, w - n);
        if (op == "pad") return fit(x, std::max(w, n));
        if (op == "shr") return n >= w ? zeros(1) : slice(x, n, w - n);
        if (op == "shl") {
          checked(w + n);
          if (!n) return x;
          return comb::ConcatOp::create(b, x, zeros(n));
        }
      }
    }
    unsupported("primitive or arity: " + op);
  }

  std::string path(unsigned k, unsigned depth = 0) {
    if (depth > 64) unsupported("deep reference");
    if (k == 1) return name().str();
    if (k == 2 || k == 3) {
      auto base = path(tag(), depth + 1);
      if (k == 2) return base + "." + name().str();
      return base + "[" + std::to_string(number()) + "]";
    }
    unsupported("dynamic or computed reference");
  }

  Slot &lookup(const std::string &key) {
    auto it = slots.find(key);
    if (it == slots.end()) unsupported("unresolved or bulk reference: " + key);
    return it->second;
  }

  void instantiate(const std::string &id, Instance &child) {
    if (child.op) return;
    SmallVector<Value> args;
    for (auto &p : child.def->ports)
      if (!p.output) {
        auto &s = lookup(id + "." + p.path);
        if (!s.drive) unsupported("instance input not ready: " + id);
        s.frozen = true;
        args.push_back(s.drive);
      }
    child.op = hw::InstanceOp::create(b, child.def->mod.getOperation(), b.getStringAttr(id), args);
    unsigned idx = 0;
    for (auto &p : child.def->ports)
      if (p.output)
        lookup(id + "." + p.path).source = child.op.getResult(idx++);
  }

  Value load(const std::string &key, bool wantClock) {
    auto &s = lookup(key);
    if (s.type.clock != wantClock) unsupported("clock cast");
    if (s.child) instantiate(key.substr(0, key.find('.')), *s.child);
    if (s.source) return s.source;
    if (!s.drive) unsupported("forward connection or loop: " + key);
    s.frozen = true;
    return s.drive;
  }

  Value expr(unsigned depth = 0) {
    if (depth > 512) unsupported("deep expression");
    auto k = tag();
    if (k <= 3) return load(path(k), false);
    if (k == 4) {
      auto base = path(tag());
      auto index = expr(depth + 1);
      // A homogeneous vector of leaves. HW's first operand is the
      // highest index. Pad non-power-of-two vectors with element zero,
      // matching CIRCT for unselectable entries of a guarded VecInit.
      SmallVector<Value> rows;
      for (unsigned i = 0;; ++i) {
        auto key = base + "[" + std::to_string(i) + "]";
        if (!slots.count(key)) break;
        auto row = load(key, false);
        if (!rows.empty() && width(row) != width(rows.front()))
          unsupported("heterogeneous dynamic vector");
        rows.push_back(row);
      }
      if (rows.size() < 2 || width(index) != llvm::Log2_64_Ceil(rows.size()))
        unsupported("dynamic vector shape or index width");
      auto pad = rows.front();
      rows.resize(1u << width(index), pad);
      std::reverse(rows.begin(), rows.end());
      auto array = hw::ArrayCreateOp::create(b, rows);
      return hw::ArrayGetOp::create(b, array, index);
    }
    if (k == 5) {
      auto w = checked(number());
      auto digits = str();
      auto data = decimal(digits);
      if (digits.starts_with("-") || !data.isIntN(w)) fail("invalid unsigned constant");
      return constant(data.zextOrTrunc(w));
    }
    if (k == 7) {
      auto cond = expr(depth + 1);
      auto yes = expr(depth + 1);
      auto no = expr(depth + 1);
      return mux(cond, yes, no);
    }
    if (k == 8) {
      auto op = str();
      SmallVector<Value, 3> args;
      SmallVector<unsigned, 2> params;
      for (auto n = count(); n; --n) args.push_back(expr(depth + 1));
      for (auto n = count(); n; --n) {
        auto value = number();
        if (value < 0 || value > 65536) unsupported("primitive parameter");
        params.push_back(value);
      }
      return primitive(op, args, params);
    }
    unsupported("non-UInt literal or dynamic reference");
  }

  // Aggregate connects are allowed only between matching static leaf
  // paths with a uniform sink/source flow. No field may be dropped.
  std::vector<std::string> fields(const std::string &base) {
    std::vector<std::string> result;
    for (char mark : {'.', '['}) {
      auto prefix = base + mark;
      for (auto i = slots.lower_bound(prefix); i != slots.end() &&
           i->first.starts_with(prefix); ++i)
        result.push_back(i->first.substr(base.size()));
    }
    if (result.empty()) unsupported("unresolved reference: " + base);
    return result;
  }
  void aggregate(const std::string &to, const std::string &from, Updates &updates) {
    auto suffixes = fields(to);
    if (suffixes != fields(from)) unsupported("incompatible aggregate shape");
    for (auto &suffix : suffixes) {
      auto key = to + suffix;
      auto &dst = lookup(key);
      auto src = from + suffix;
      if (dst.frozen || dst.child || dst.source || dst.type.clock || lookup(src).type.clock)
        unsupported("mixed flow or clock in aggregate");
      updates[key] = fit(load(src, false), dst.type.width);
    }
  }

  Value clockEdge() {
    auto edge = load(path(tag()), true);
    if (clock && clock != edge) unsupported("multiple clocks");
    clock = edge;
    return seq::ToClockOp::create(b, edge);
  }

  // seq.firmem is a Seq dialect operation. Construct it directly from
  // Mem and its ports, without materializing CHIRRTL/FIRRTL operations.
  void memory(const std::string &id) {
    auto ty = scalar(tag());
    auto rows = number();
    if (ty.clock || rows < 2 || !llvm::isPowerOf2_64(rows) || flag() || tag() != 0)
      unsupported("expected a power-of-two asynchronous UInt Mem");
    auto type = seq::FirMemType::get(b.getContext(), rows, ty.width, std::nullopt);
    auto op = seq::FirMemOp::create(b, type, 0, 1, seq::RUW::Undefined,
                                    seq::WUW::Undefined, b.getStringAttr(id), {}, {}, {}, {});
    memories.emplace(id, Memory{op, llvm::Log2_64(rows), ty.width});
  }

  void access(const std::string &id) {
    auto it = memories.find(name().str());
    if (it == memories.end()) unsupported("unknown memory");
    auto &mem = it->second;
    auto direction = tag();
    auto address = expr();
    if (width(address) != mem.addressBits) unsupported("memory address width");
    auto clk = clockEdge();
    if (direction == 1 && guards.empty()) {
      auto data = seq::FirMemReadOp::create(b, mem.op, address, clk, {});
      slots.emplace(id, Slot{{mem.dataBits}, data});
    } else if (direction == 2 && !mem.written) {
      pending = Store{id, &mem, address, clk};
      mem.written = true;
    } else unsupported("unsupported or competing memory ports");
  }

  void store(unsigned kind) {
    if (kind != 6 || path(tag()) != pending->port)
      unsupported("expected immediate, full-width memory port connect");
    auto &p = *pending;
    auto data = fit(expr(), p.mem->dataBits);
    Value enable;
    for (auto [condition, polarity] : guards) {
      auto bit = polarity ? condition : invert(condition);
      enable = enable ? comb::AndOp::create(b, enable, bit).getResult() : bit;
    }
    seq::FirMemWriteOp::create(b, p.mem->op, p.address, p.clk, enable, data, {});
    pending.reset();
  }

  // Each branch produces a sparse set of drives. Resolve nested priorities
  // at each join, preserving the enclosing drive on an omitted arm. Values
  // are coerced to destination width *before* conditional selection.
  void statement(Updates &updates, unsigned depth = 0) {
    if (depth > 128) unsupported("deep conditional");
    auto k = tag();
    if (pending) return store(k);
    if (k == 14) return;
    if (k == 6) {
      auto key = path(tag());
      if (!slots.count(key)) {
        aggregate(key, path(tag()), updates);
        return;
      }
      auto &s = lookup(key);
      if (s.frozen || s.child || (s.source && !s.reg))
        unsupported("read-only or previously consumed destination: " + key);
      if (s.type.clock && depth) unsupported("conditional clock");
      auto data = s.type.clock ? load(path(tag()), true) : expr();
      updates[key] = fit(data, s.type.width);
      return;
    }
    if (k == 8) {
      auto cond = expr();
      if (width(cond) != 1) unsupported("non-boolean when");
      Updates yes, no;
      for (auto *arm : {&yes, &no}) {
        // A nested arm inherits its parent's priority chain.
        *arm = updates;
        auto start = localNodes.size();
        guards.emplace_back(cond, arm == &yes);
        for (auto n = count(); n; --n) statement(*arm, depth + 1);
        if (pending) unsupported("unconnected memory port");
        guards.pop_back();
        while (localNodes.size() > start) {
          slots.erase(localNodes.back());
          names.erase(localNodes.back());
          localNodes.pop_back();
        }
      }
      for (auto &[key, value] : no) yes.try_emplace(key, Value{});
      for (auto &[key, value] : yes) {
        auto old = lookup(key).drive;
        auto other = no.count(key) ? no.at(key) : old;
        if (!value) value = old;
        if (!value || !other) unsupported("incomplete conditional drive: " + key);
        updates[key] = value == other ? value : mux(cond, value, other);
      }
      return;
    }
    if (k >= 11) unsupported("verification or simulation statement");
    if (k == 7) unsupported("invalidation");
    if (depth && k != 5 && k != 10) unsupported("declaration in conditional scope");
    auto id = name().str();
    if (!names.insert(id).second) fail("duplicate declaration " + id);
    if (k == 9) return memory(id);
    if (k == 10) return access(id);
    if (k == 4) {
      auto ref = name();
      auto it = library.find(ref);
      if (it == library.end() || !it->second.mod)
        unsupported("forward or recursive instance");
      auto &child = instances[id];
      child.def = &it->second;
      for (auto &port : child.def->ports) {
        auto &s = slots[id + "." + port.path];
        s.type = port.type;
        if (port.output) s.child = &child;
      }
      return;
    }
    if (k == 1) {
      std::vector<Port> leaves;
      port(leaves, id, false);
      for (auto &leaf : leaves) {
        if (leaf.output || leaf.type.clock) unsupported("mixed flow or clock wire");
        if (!slots.emplace(leaf.path, Slot{leaf.type}).second) fail("duplicate wire field");
      }
      return;
    }
    auto &s = slots[id];
    if (k == 5) {
      if (depth) localNodes.push_back(id);
      s.source = expr();
      s.type = {width(s.source)};
      return;
    }
    if (k < 1 || k > 3) fail("unknown declaration");
    s.type = scalar(tag());
    if (s.type.clock) unsupported("local clock");
    auto clk = clockEdge();
    auto init = zeros(s.type.width);
    if (k == 3) {
      auto reset = expr();
      if (width(reset) != 1) unsupported("non-boolean reset");
      auto resetValue = fit(expr(), s.type.width);
      s.reg = seq::CompRegOp::create(b, init, clk, reset, resetValue, b.getStringAttr(id));
    } else {
      s.reg = seq::CompRegOp::create(b, init, clk, b.getStringAttr(id));
    }
    s.source = s.drive = s.reg.getResult();
  }

public:
  Lower(mlir::ModuleOp root, StringRef id, Definition &def, Library &lib)
      : Decode(def.body), b(root.getLoc(), root.getContext()), library(lib) {
    b.setInsertionPointToEnd(root.getBody());
    SmallVector<hw::PortInfo> ports;
    std::set<std::string> flattened;
    unsigned in = 0, out = 0;
    for (auto &p : def.ports) {
      std::string flat;
      for (auto c : p.path)
        if (c != ']') flat.push_back(c == '.' || c == '[' ? '_' : c);
      if (!flattened.insert(flat).second) unsupported("flattened port name collision");
      ports.push_back({{b.getStringAttr(flat), b.getIntegerType(p.type.width),
                        p.output ? hw::ModulePort::Output : hw::ModulePort::Input},
                       p.output ? out++ : in++, {}, root.getLoc()});
      names.insert(p.path.substr(0, p.path.find_first_of(".[")));
    }
    if (!out) unsupported("module without outputs");
    auto mod = hw::HWModuleOp::create(b, b.getStringAttr(id), ArrayRef<hw::PortInfo>(ports));
    auto *block = mod.getBodyBlock();
    b.setInsertionPointToStart(block);
    in = 0;
    for (auto &p : def.ports) {
      auto &s = slots[p.path];
      s.type = p.type;
      if (!p.output) s.source = block->getArgument(in++);
    }
    while (!bytes.empty()) {
      Updates updates;
      statement(updates);
      for (auto &[key, value] : updates) {
        auto &s = lookup(key);
        if (s.frozen) unsupported("read before final connection: " + key);
        s.drive = value;
      }
    }
    if (pending) unsupported("unconnected memory port");
    for (auto &[key, child] : instances) instantiate(key, child);
    for (auto &[key, s] : slots) {
      if (s.reg) s.reg->setOperand(0, s.drive);
      if (!s.source && !s.drive) unsupported("undriven sink: " + key);
    }
    SmallVector<Value> outputs;
    for (auto &p : def.ports)
      if (p.output) outputs.push_back(lookup(p.path).drive);
    if (!block->empty() && isa<hw::OutputOp>(block->back()))
      block->back().setOperands(outputs);
    else
      hw::OutputOp::create(b, outputs);
    def.mod = mod;
  }
};

inline mlir::ModuleOp construct(MLIRContext &ctx, StringRef data, StringRef &top) {
  Decode r(data);
  if (r.take(4) != "FCB1") fail("expected FCB1");
  top = r.name();
  auto annotations = llvm::json::parse(r.str());
  if (!annotations) fail(llvm::toString(annotations.takeError()));
  if (!annotations->getAsArray() || !annotations->getAsArray()->empty())
    unsupported("annotations");
  Library library;
  OpBuilder b(&ctx);
  OwningOpRef<mlir::ModuleOp> root(mlir::ModuleOp::create(b.getUnknownLoc()));
  for (auto n = r.count(); n; --n) {
    if (r.tag() != 1) unsupported("external module");
    auto id = r.name();
    if (library.count(id)) fail("duplicate module");
    auto &def = library[id];
    r.childPorts = id != top;
    for (auto k = r.count(); k; --k) {
      auto port = r.name();
      r.port(def.ports, port.str(), r.flag());
    }
    def.body = r.str();
    Lower(*root, id, def, library);
  }
  if (!r.bytes.empty() || !library.count(top)) fail("missing top or trailing bytes");
  if (failed(mlir::verify(*root))) fail("invalid native HW MLIR");
  return root.release();
}
} // namespace direct::native
