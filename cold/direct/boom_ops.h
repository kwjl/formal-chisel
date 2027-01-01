// Scalar FCB1 operator typing and native lowering. HW integers are signless.
// Carry signedness through the width solver and only consume it at extension,
// comparison, shifts and division. No FIRRTL type or op is created here.
#pragma once
#include "native_hw.h"

namespace direct::boom {
using llvm::APInt;
using llvm::ArrayRef;
using llvm::StringRef;
using mlir::ImplicitLocOpBuilder;
using mlir::Value;
using native::unsupported;

struct Bits {
  int width; // -1 pending inference, 0 the unique empty bit vector
  bool sign;
};

struct Arg {
  Value value; // Null for an empty bit vector.
  Bits type;
};

// During width propagation an argument can be narrower than its final width.
// Check input bounds at emission so a temporary bound cannot reject a slice.
inline Bits infer(StringRef op, ArrayRef<Bits> a, ArrayRef<int> p) {
  for (auto i : p)
    if (i < 0 || i > 65536)
      unsupported("primitive parameter for " + op);
  for (auto ty : a)
    if (ty.width < -1 || ty.width > 65536)
      unsupported("operand width for " + op);
  if (a.size() == 1) {
    auto [w, sign] = a[0];
    if (op == "bits" && p.size() == 2 && p[0] >= p[1])
      return {p[0] - p[1] + 1, false};
    if (p.size() == 1) {
      int n = p[0];
      if (op == "head")
        return {n, false};
      if (op == "tail")
        return {w < n ? -1 : w - n, false};
      if (op == "pad")
        return {w < 0 ? -1 : std::max(w, n), sign};
      if (op == "shl")
        return {w < 0 ? -1 : w + n, sign};
      // Match the unsigned minimum-width pad inserted by the FCB1 reader.
      if (op == "shr")
        return {w < 0 ? -1 : std::max(1, w - n), sign};
    }
    if (p.empty()) {
      if (op == "not" || op == "asUInt")
        return {w, false};
      if (op == "asSInt")
        return {w, true};
      if (op == "neg")
        return {w < 0 ? -1 : w + 1, true};
      if (op == "cvt")
        return {w < 0 ? -1 : w + !sign, true};
      if (op == "orr" || op == "andr" || op == "xorr" || op == "asClock")
        return {1, false};
    }
  }
  if (a.size() == 2 && p.empty()) {
    int x = a[0].width, y = a[1].width;
    bool sign = a[0].sign, unknown = x < 0 || y < 0;
    if (op == "cat")
      return {unknown ? -1 : x + y, false};
    if (op == "eq" || op == "neq" || op == "lt" || op == "leq" || op == "gt" ||
        op == "geq")
      return {1, false};
    if (op == "and" || op == "or" || op == "xor")
      return {unknown ? -1 : std::max(x, y), false};
    if (op == "add" || op == "sub")
      return {unknown ? -1 : std::max(x, y) + 1, sign};
    if (op == "mul")
      return {unknown ? -1 : x + y, sign};
    if (op == "div")
      return {x < 0 ? -1 : x + sign, sign};
    if (op == "rem")
      return {unknown ? -1 : std::min(x, y), sign};
    if (op == "dshr")
      return {x, sign};
    if (op == "dshl") {
      if (y > 16)
        unsupported("oversized dynamic shift");
      return {unknown ? -1 : x + (1 << y) - 1, sign};
    }
  }
  if (op == "mux" && a.size() == 3 && p.empty()) {
    int x = a[1].width, y = a[2].width;
    return {x < 0 || y < 0 ? -1 : std::max(x, y), a[1].sign};
  }
  unsupported("primitive or arity: " + op);
}

// Share integer constants only within the current module's single block.
// APInt keys include both the width and the exact extended bit pattern.
struct ModuleBuilder : ImplicitLocOpBuilder {
  using ImplicitLocOpBuilder::ImplicitLocOpBuilder;
  llvm::DenseMap<APInt, Value> constants;
  // An indexed write to a vector of records expands the same address
  // comparisons and guards once per field. Share those pure operations
  // only after sizing both operands and inserting any observation wires.
  llvm::DenseMap<std::pair<Value, Value>, Value> guards, comparisons;

  Value constant(const APInt &bits) {
    Value &result = constants[bits];
    if (!result)
      result = hw::ConstantOp::create(*this, bits);
    return result;
  }
};

inline Value extract(ModuleBuilder &b, Value v, int lo, int w) {
  if (!w)
    return {};
  int size = v ? v.getType().getIntOrFloatBitWidth() : 0;
  if (w < 0 || lo < 0 || w > size || lo > size - w)
    unsupported("slice outside input");
  if (w == size)
    return v;
  // Chisel frequently slices packed subfields whose base is itself a slice.
  if (auto inner = v.getDefiningOp<comb::ExtractOp>()) {
    lo += inner.getLowBit();
    v = inner.getInput();
  }
  if (auto c = v.getDefiningOp<hw::ConstantOp>())
    return b.constant(c.getValue().extractBits(w, lo));
  return comb::ExtractOp::create(b, v, lo, w);
}

inline Value resize(ModuleBuilder &b, Arg arg, int width) {
  if (!width)
    return {};
  native::checked(width);
  auto [w, sign] = arg.type;
  auto x = arg.value;
  if (!w)
    return b.constant(APInt(width, 0));
  if (!x || w < 0)
    unsupported("missing value for resize");
  if (w == width)
    return x;
  if (w > width)
    return extract(b, x, 0, width);
  if (auto c = x.getDefiningOp<hw::ConstantOp>()) {
    auto value = c.getValue();
    return b.constant(sign ? value.sext(width) : value.zext(width));
  }
  Value pad;
  if (sign) {
    pad = extract(b, x, w - 1, 1);
    if (width - w > 1)
      pad = comb::ReplicateOp::create(b, pad, width - w);
  } else {
    pad = b.constant(APInt(width - w, 0));
  }
  return comb::ConcatOp::create(b, pad, x);
}

inline Value emit(ModuleBuilder &b, StringRef op, ArrayRef<Arg> a,
                  ArrayRef<int> p, Bits result, bool decoder) {
  using P = comb::ICmpPredicate;
  auto cmp = [&](P pred, Value x, Value y) -> Value {
    auto attr = comb::ICmpPredicateAttr::get(b.getContext(), pred);
    return comb::ICmpOp::create(b, attr, x, y);
  };
  auto constant = [&](int n, uint64_t val = 0) -> Value {
    return b.constant(APInt(n, val));
  };
  // Validate resolved operands, including size-dependent checks that were
  // deferred until the width solver reached its fixed point.
  llvm::SmallVector<Bits, 3> types;
  for (auto arg : a) {
    int size = arg.value ? arg.value.getType().getIntOrFloatBitWidth() : 0;
    if (size != arg.type.width)
      unsupported("operand width mismatch for " + op);
    types.push_back(arg.type);
  }
  int w = result.width;
  if (w < 0 || w > 65536 || infer(op, types, p).width != w)
    unsupported("result width mismatch for " + op);
  auto x = a[0].value;
  auto [wx, sign] = a[0].type;
  if (a.size() == 3) {
    if (wx != 1 || sign || a[1].type.sign != a[2].type.sign)
      unsupported("invalid mux types");
    if (!w)
      return {};
    if (auto c = x.getDefiningOp<hw::ConstantOp>())
      return resize(b, a[c.getValue().isZero() ? 2 : 1], w);
    auto yes = resize(b, a[1], w), no = resize(b, a[2], w);
    if (yes == no)
      return yes;
    return comb::MuxOp::create(b, x, yes, no, false);
  }
  if (a.size() == 1) {
    if (op == "asClock" && wx != 1)
      unsupported("clock cast width");
    if ((op == "head" || op == "tail") && p[0] > wx)
      unsupported("slice width");
    if (!w)
      return {};
    if (op == "bits")
      return extract(b, x, p[1], w);
    if (op == "head")
      return extract(b, x, wx - w, w);
    if (op == "tail" || op == "pad" || op == "cvt")
      return resize(b, a[0], w);
    if (op == "asUInt" || op == "asSInt" || op == "asClock")
      return x;
    if (op == "neg")
      return comb::SubOp::create(b, constant(w), resize(b, a[0], w), false);
    if (op == "shl") {
      if (!wx)
        return constant(w);
      if (!p[0])
        return x;
      return comb::ConcatOp::create(b, x, constant(p[0]));
    }
    if (op == "shr") {
      if (p[0] < wx)
        return extract(b, x, p[0], w);
      if (sign && wx)
        return extract(b, x, wx - 1, 1);
      return constant(1);
    }
    if (op == "not")
      return comb::XorOp::create(b, x, b.constant(APInt::getAllOnes(w)));
    if (!wx)
      return constant(1, op == "andr");
    if (wx == 1)
      return x;
    if (op == "orr")
      return cmp(P::ne, x, constant(wx));
    if (op == "andr")
      return cmp(P::eq, x, b.constant(APInt::getAllOnes(wx)));
    if (op == "xorr")
      return comb::ParityOp::create(b, x);
  }
  if (a.size() != 2)
    unsupported("primitive: " + op);
  int wy = a[1].type.width;
  auto y = a[1].value;
  if (op == "cat") {
    if (!wx)
      return y;
    if (!wy)
      return x;
    if (x == y) {
      if (auto rep = x.getDefiningOp<comb::ReplicateOp>())
        x = rep.getInput();
      return comb::ReplicateOp::create(b, x,
                                       w / x.getType().getIntOrFloatBitWidth());
    }
    return comb::ConcatOp::create(b, x, y);
  }
  bool shift = op == "dshl" || op == "dshr";
  if (a[1].type.sign != (shift ? false : sign))
    unsupported("operand signs for " + op);
  if (!w)
    return {};
  // Preserve every shift-count and divisor bit, even when the result is
  // narrower. Truncating the count before dshr would wrap a large shift.
  int n = std::max({w, wx, wy});
  x = resize(b, a[0], n);
  y = resize(b, a[1], n);
  if (decoder && (op == "eq" || op == "and")) {
    auto &table = op == "eq" ? b.comparisons : b.guards;
    Value &cached = table[{x, y}];
    if (!cached)
      cached = op == "eq" ? cmp(P::eq, x, y)
                          : comb::AndOp::create(b, x, y).getResult();
    return cached;
  }
  if (op == "and")
    return comb::AndOp::create(b, x, y);
  if (op == "or")
    return comb::OrOp::create(b, x, y);
  if (op == "xor")
    return comb::XorOp::create(b, x, y);
  if (op == "add")
    return comb::AddOp::create(b, x, y);
  if (op == "sub")
    return comb::SubOp::create(b, x, y, false);
  if (op == "mul")
    return comb::MulOp::create(b, x, y);
  if (op == "eq")
    return cmp(P::eq, x, y);
  if (op == "neq")
    return cmp(P::ne, x, y);
  if (op == "lt")
    return cmp(sign ? P::slt : P::ult, x, y);
  if (op == "leq")
    return cmp(sign ? P::sle : P::ule, x, y);
  if (op == "gt")
    return cmp(sign ? P::sgt : P::ugt, x, y);
  if (op == "geq")
    return cmp(sign ? P::sge : P::uge, x, y);
  if (op == "dshl")
    return comb::ShlOp::create(b, x, y);
  Value full;
  if (op == "dshr") {
    if (sign)
      full = comb::ShrSOp::create(b, x, y);
    else
      full = comb::ShrUOp::create(b, x, y);
  } else if (op == "div") {
    if (sign)
      full = comb::DivSOp::create(b, x, y);
    else
      full = comb::DivUOp::create(b, x, y);
  } else if (op == "rem") {
    if (sign)
      full = comb::ModSOp::create(b, x, y);
    else
      full = comb::ModUOp::create(b, x, y);
  } else {
    unsupported("primitive: " + op);
  }
  return extract(b, full, 0, w);
}
} // namespace direct::boom
