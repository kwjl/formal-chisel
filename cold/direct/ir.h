// Direct construction of CIRCT's FIRRTL dialect for the pinned BOOM generator.
// FCB1 carries Chisel AST nodes, not MLIR assembly or a serialized MLIR module.
#pragma once
#include "circt/Dialect/FIRRTL/AnnotationDetails.h"
#include "circt/Dialect/FIRRTL/CHIRRTLDialect.h"
#include "circt/Dialect/FIRRTL/FIRRTLDialect.h"
#include "circt/Dialect/FIRRTL/FIRRTLOps.h"
#include "circt/Dialect/FIRRTL/FIRRTLUtils.h"
#include "circt/Dialect/FIRRTL/Import/FIRAnnotations.h"
#include "llvm/Support/Endian.h"
#include "llvm/Support/JSON.h"
#include "mlir/IR/ImplicitLocOpBuilder.h"
#include "mlir/IR/Threading.h"
#include "mlir/IR/Verifier.h"
#include <atomic>
#include <memory>

namespace direct {
using namespace circt;
using namespace circt::firrtl;
using namespace circt::chirrtl;

[[noreturn]] inline void fail(const llvm::Twine &message) {
  llvm::errs() << "direct MLIR: " << message << "\n";
  std::_Exit(1);
}

// A bounded view of the header or one module body. No tokens, source locations
// or temporary identifier strings are created while traversing the AST.
struct Reader {
  StringRef bytes;
  bool usesAsyncReset = false;
  StringRef take(size_t n) {
    if (n > bytes.size())
      fail("truncated Chisel event stream");
    auto result = bytes.take_front(n);
    bytes = bytes.drop_front(n);
    return result;
  }
  uint8_t tag() { return take(1)[0]; }
  int32_t number() { return llvm::support::endian::read32be(take(4).data()); }
  unsigned count() {
    int32_t n = number();
    if (n < 0 || size_t(n) > bytes.size())
      fail("invalid sequence length");
    return n;
  }
  StringRef str() { return take(count()); }

  FIRRTLBaseType type(mlir::MLIRContext *ctx) {
    switch (tag()) {
    case 1: return UIntType::get(ctx, number());
    case 2: return SIntType::get(ctx, number());
    case 3: return ClockType::get(ctx);
    case 4: return ResetType::get(ctx);
    case 5: usesAsyncReset = true; return AsyncResetType::get(ctx);
    case 6: {
      SmallVector<BundleType::BundleElement, 8> fields;
      for (auto n = count(); n; --n) {
        auto name = StringAttr::get(ctx, str());
        bool flip = tag();
        fields.emplace_back(name, flip, type(ctx));
      }
      return BundleType::get(ctx, fields);
    }
    case 7: {
      auto size = number();
      if (size < 0) fail("negative vector size");
      return FVectorType::get(type(ctx), size);
    }
    case 8: return AnalogType::get(ctx, number());
    case 9: return type(ctx).getConstType(true);
    default: fail("unsupported Chisel type");
    }
  }
};

struct Prototype {
  FModuleLike op;
  const llvm::DenseMap<StringRef, unsigned> *index = nullptr;
};
using Symbols = llvm::DenseMap<StringRef, Prototype>;

// Generated class names include instance numbers. Intern parents too when
// the only differences in their bodies are references to already shared
// children. Compare every other byte, including local names, parameters,
// control flow and memory metadata. Forward references stay unshared.
struct BodyShape {
  using Piece = std::pair<StringRef, mlir::Operation *>;
  SmallVector<Piece, 4> pieces;
  StringRef tail;
  bool operator==(const BodyShape &other) const {
    return tail == other.tail && pieces == other.pieces;
  }
};

struct ShapeReader : Reader {
  // Populate the context's string table in declaration order, before
  // workers contend for it while creating operations in different bodies.
  // Keep decoding the same bytes in Body, including all semantic checks.
  mlir::MLIRContext *names = nullptr;

  void declaration() {
    auto id = str();
    if (names)
      (void)StringAttr::get(names, id);
  }

  void skipType() {
    switch (tag()) {
    case 1:
    case 2:
    case 8:
      take(4);
      return;
    case 3:
    case 4:
    case 5:
      return;
    case 6:
      for (auto n = count(); n; --n) {
        str();
        tag();
        skipType();
      }
      return;
    case 7:
      take(4);
      skipType();
      return;
    case 9:
      skipType();
      return;
    default:
      fail("unsupported Chisel type");
    }
  }
  void skipExpr() {
    switch (tag()) {
    case 1:
      str();
      return;
    case 2:
      skipExpr();
      str();
      return;
    case 3:
      skipExpr();
      take(4);
      return;
    case 4:
      skipExpr();
      skipExpr();
      return;
    case 5:
    case 6:
      take(4);
      str();
      return;
    case 7:
      skipExpr();
      skipExpr();
      skipExpr();
      return;
    case 8:
      str();
      for (auto n = count(); n; --n)
        skipExpr();
      take(size_t(count()) * 4);
      return;
    default:
      fail("bad expression tag");
    }
  }
  // A when has two separately counted statement lists. Keep the branch
  // lengths and tags in the literal spans, including empty else branches.
  void statements(const Symbols &syms, BodyShape &result, StringRef &start,
                  unsigned depth = 0) {
    if (depth > 512)
      fail("excessive statement nesting");
    switch (tag()) {
    case 1:
      declaration();
      skipType();
      break;
    case 2:
      declaration();
      skipType();
      skipExpr();
      break;
    case 3:
      declaration();
      skipType();
      skipExpr();
      skipExpr();
      skipExpr();
      break;
    case 4: {
      declaration();
      auto literal = start.drop_back(bytes.size());
      auto ref = str();
      auto it = syms.find(ref);
      if (it != syms.end() && it->second.op) {
        auto op = it->second.op;
        result.pieces.emplace_back(literal, op.getOperation());
        start = bytes;
      }
      break;
    }
    case 5:
      declaration();
      skipExpr();
      break;
    case 6:
      skipExpr();
      skipExpr();
      break;
    case 7:
      skipExpr();
      break;
    case 8:
      skipExpr();
      for (int arm = 0; arm < 2; arm++)
        for (auto n = count(); n; --n)
          statements(syms, result, start, depth + 1);
      break;
    case 9:
      declaration();
      skipType();
      take(6);
      break;
    case 10:
      declaration();
      str();
      tag();
      skipExpr();
      skipExpr();
      break;
    case 11:
      declaration();
      skipExpr();
      skipExpr();
      str();
      for (auto n = count(); n; --n)
        skipExpr();
      break;
    case 12:
      declaration();
      skipExpr();
      skipExpr();
      take(4);
      break;
    case 13:
      declaration();
      str();
      skipExpr();
      skipExpr();
      skipExpr();
      str();
      break;
    case 14:
      break;
    default:
      fail("unsupported statement");
    }
  }
  BodyShape shape(const Symbols &syms) {
    BodyShape result;
    auto start = bytes;
    while(!bytes.empty())statements(syms,result,start);
    result.tail=start;
    return result;
  }
};

inline APInt decimal(StringRef digits) {
  bool negative = digits.consume_front("-");
  APInt data;
  if (digits.getAsInteger(10, data))
    fail("bad integer");
  if (data.isNegative()) data = data.zext(data.getBitWidth() + 1);
  if (negative) data = -data;
  if (data.getBitWidth() > 32 && data.getSignificantBits() <= 32)
    data = data.trunc(32);
  return data;
}

class Body : Reader {
  mlir::ImplicitLocOpBuilder b;
  const Symbols &symbols;
  Block *entry;
  ArrayAttr empty;
  llvm::DenseMap<StringRef, Value> values;
  struct Instance { InstanceOp op; const Prototype *proto; };
  llvm::DenseMap<StringRef, Instance> instances;
  llvm::DenseMap<std::pair<Value, unsigned>, Value> fields;
  llvm::DenseMap<std::pair<Attribute, Type>, Value> constants;
  static constexpr auto named = NameKindEnum::InterestingName;

  Value lookup(StringRef name) {
    auto result = values.lookup(name);
    if (!result) fail("unknown reference " + name);
    return result;
  }

  // Reuse constant and static subaccess operations at their dominating site.
  Value literal(bool sign) {
    int width = number();
    auto data = decimal(str());
    if (width < -1) fail("invalid literal width");
    if (width >= 0) {
      if (width == 0 ? !data.isZero() :
          !(sign ? data.isSignedIntN(width) : data.isIntN(width)))
        fail("integer overflow");
      data = sign ? data.sextOrTrunc(width) : data.zextOrTrunc(width);
    }
    auto ty = IntType::get(b.getContext(), sign, width, true);
    auto attr = b.getIntegerAttr(b.getIntegerType(data.getBitWidth(), sign), data);
    auto &v = constants[{attr, ty}];
    if (!v) {
      OpBuilder::InsertionGuard guard(b);
      if (b.getInsertionBlock() != entry) {
        auto *parent = b.getInsertionBlock()->getParentOp();
        while (parent->getBlock() != entry) parent = parent->getParentOp();
        b.setInsertionPoint(parent);
      }
      v = ConstantOp::create(b, ty, attr);
    }
    return v;
  }

  template <class Op> Value field(Value base, unsigned index) {
    auto &v = fields[{base, index}];
    if (!v) {
      auto ty = Op::inferReturnType(cast<FIRRTLType>(base.getType()), index, {});
      if (!ty) fail("invalid aggregate access");
      OpBuilder::InsertionGuard guard(b);
      b.setInsertionPointAfterValue(base);
      v = Op::create(b, ty, base, index).getResult();
    }
    return v;
  }

  // CIRCT performs primitive result type inference, including constness and
  // unknown widths. Build the operation only after checking its arity.
  template <class Op, size_t... I, size_t... J>
  Value prim(ArrayRef<Value> args, ArrayRef<int64_t> params,
             std::index_sequence<I...>, std::index_sequence<J...>) {
    if (args.size() != sizeof...(I) || params.size() != sizeof...(J))
      fail("invalid primitive arity");
    auto ty = Op::inferReturnType(cast<FIRRTLType>(args[I].getType())...,
                                  params[J]..., {});
    if (!ty) fail("invalid primitive types for " + Op::getOperationName());
    return Op::create(b, ty, args[I]..., params[J]...).getResult();
  }
  Value primitive(StringRef op, ArrayRef<Value> args, ArrayRef<int64_t> params) {
    if (op == "asAsyncReset") usesAsyncReset = true;
#define PRIM(name, cls, n, m) \
    if (op == #name) return prim<cls##PrimOp>(args, params, \
        std::make_index_sequence<n>{}, std::make_index_sequence<m>{})
    PRIM(bits, Bits, 1, 2);
    PRIM(and, And, 2, 0);
    PRIM(or, Or, 2, 0);
    PRIM(not, Not, 1, 0);
    PRIM(eq, EQ, 2, 0);
    PRIM(mux, Mux, 3, 0);
    PRIM(xor, Xor, 2, 0);
    PRIM(add, Add, 2, 0);
    PRIM(sub, Sub, 2, 0);
    PRIM(tail, Tail, 1, 1);
    PRIM(head, Head, 1, 1);
    PRIM(shl, Shl, 1, 1);
    PRIM(shr, Shr, 1, 1);
    PRIM(pad, Pad, 1, 1);
    PRIM(dshr, DShr, 2, 0);
    PRIM(dshl, DShl, 2, 0);
    PRIM(neq, NEQ, 2, 0);
    PRIM(gt, GT, 2, 0);
    PRIM(geq, GEQ, 2, 0);
    PRIM(lt, LT, 2, 0);
    PRIM(leq, LEQ, 2, 0);
    PRIM(asUInt, AsUInt, 1, 0);
    PRIM(asSInt, AsSInt, 1, 0);
    PRIM(asAsyncReset, AsAsyncReset, 1, 0);
    PRIM(asClock, AsClock, 1, 0);
    PRIM(orr, OrR, 1, 0);
    PRIM(andr, AndR, 1, 0);
    PRIM(xorr, XorR, 1, 0);
    PRIM(mul, Mul, 2, 0);
    PRIM(div, Div, 2, 0);
    PRIM(rem, Rem, 2, 0);
    PRIM(cvt, Cvt, 1, 0);
    PRIM(neg, Neg, 1, 0);
#undef PRIM
    if (op == "cat" && args.size() == 2 && params.empty())
      return CatPrimOp::create(b, args);
    fail("unsupported primitive " + op);
  }
  Value expr() {
    auto kind = tag();
    switch (kind) {
    case 1: return lookup(str());
    case 2: {
      Value base;
      if (!bytes.empty() && bytes.front() == 1) {
        tag();
        auto name = str();
        auto it = instances.find(name);
        if (it != instances.end()) {
          auto &instance = it->second;
          const auto &ports = *instance.proto->index;
          auto port = ports.find(str());
          if (port == ports.end()) fail("unknown port on " + name);
          return instance.op.getResult(port->second);
        }
        base = lookup(name);
      } else {
        base = expr();
      }
      auto name = str();
      auto ty = dyn_cast<BundleType>(base.getType());
      if (!ty) fail("expected bundle for field " + name);
      auto idx = ty.getElementIndex(name);
      if (!idx) fail("missing bundle field " + name);
      return field<SubfieldOp>(base, *idx);
    }
    case 3: {
      auto base = expr();
      return field<SubindexOp>(base, number());
    }
    case 4: {
      auto base = expr();
      auto idx = expr();
      auto ty = SubaccessOp::inferReturnType(base.getType(), idx.getType(), {});
      if (!ty) fail("invalid dynamic index");
      return SubaccessOp::create(b, ty, base, idx);
    }
    case 5: case 6: return literal(kind == 6);
    case 7: return primitive("mux", {expr(), expr(), expr()}, {});
    case 8: {
      StringRef op = str();
      SmallVector<Value, 3> args;
      for (auto n = count(); n; --n) args.push_back(expr());
      SmallVector<int64_t, 2> params;
      for (auto n = count(); n; --n) params.push_back(number());
      auto v = primitive(op, args, params);
      // FIRRTL 3.3 unsigned right shifts retain a minimum width of one.
      if (op == "shr" && isa<UIntType>(v.getType()))
        return PadPrimOp::create(b, v, 1);
      return v;
    }
    default: fail("bad expression tag " + llvm::Twine(kind));
    }
  }

  void invalidate(Value v, Flow flow) {
    auto ty = cast<FIRRTLBaseType>(v.getType());
    if (ty.isPassive()) {
      if (flow != Flow::Source)
        emitConnect(b, v, InvalidValueOp::create(b, ty), false);
    } else if (auto bundle = dyn_cast<BundleType>(ty)) {
      for (unsigned i = 0; i < bundle.getNumElements(); ++i)
        invalidate(field<SubfieldOp>(v, i),
                   bundle.getElement(i).isFlip ? swapFlow(flow) : flow);
    } else if (auto vec = dyn_cast<FVectorType>(ty)) {
      for (unsigned i = 0; i < vec.getNumElements(); ++i)
        invalidate(field<SubindexOp>(v, i), flow);
    } else fail("unsupported invalidation");
  }

  void branch(Block &block, unsigned n) {
    OpBuilder::InsertionGuard guard(b);
    b.setInsertionPointToEnd(&block);
    while (n--) statement();
  }
  void statement() {
    auto kind = tag();
    auto *ctx = b.getContext();
    switch (kind) {
    case 1: case 2: case 3: {
      auto name = str();
      auto ty = type(ctx);
      auto id = b.getStringAttr(name);
      StringAttr sym;
      if (kind == 1) {
        values[name] = WireOp::create(b, ty, id, named, empty, sym).getResult();
      } else {
        auto clock = expr();
        if (kind == 2)
          values[name] = RegOp::create(b, ty, clock, id, named, empty, sym).getResult();
        else {
          auto reset = expr();
          auto init = expr();
          values[name] = RegResetOp::create(b, ty, clock, reset, init, id,
                                             named, empty, sym).getResult();
        }
      }
      break;
    }
    case 4: {
      auto name = str();
      auto module = str();
      auto it = symbols.find(module);
      if (it == symbols.end()) fail("unknown instance target " + module);
      auto &proto = it->second;
      SmallVector<Attribute> ports(proto.index->size(), empty);
      auto inst = InstanceOp::create(b, proto.op, b.getStringAttr(name), named,
          empty.getValue(), ports, false, false, hw::InnerSymAttr{});
      instances[name] = {inst, &proto};
      break;
    }
    case 5: {
      auto name = str();
      auto value = expr();
      values[name] = NodeOp::create(b, value, b.getStringAttr(name), named,
                                     empty, StringAttr{}).getResult();
      break;
    }
    case 6: {
      auto lhs = expr();
      auto rhs = expr();
      if (!areTypesEquivalent(cast<FIRRTLBaseType>(lhs.getType()),
                              cast<FIRRTLBaseType>(rhs.getType())))
        fail("incompatible connect types");
      emitConnect(b, lhs, rhs, false);
      break;
    }
    case 7: {
      auto v = expr();
      invalidate(v, foldFlow(v));
      break;
    }
    case 8: {
      auto op = WhenOp::create(b, expr(), false);
      branch(op.getThenBlock(), count());
      if (auto n = count()) {
        op.createElseRegion();
        branch(op.getElseBlock(), n);
      }
      break;
    }
    case 9: {
      auto name = str();
      auto ty = type(ctx);
      auto size = number();
      bool seq = tag();
      auto ruw = symbolizeRUWBehavior(tag());
      if (size <= 0 || !ruw) fail("invalid memory parameters");
      auto id = b.getStringAttr(name);
      if (seq)
        values[name] = SeqMemOp::create(b, ty, size, *ruw, id, named, empty,
                                        StringAttr{});
      else
        values[name] = CombMemOp::create(b, ty, size, id, named, empty, StringAttr{});
      break;
    }
    case 10: {
      auto name = str();
      auto mem = lookup(str());
      auto dir = symbolizeMemDirAttr(tag());
      if (!dir) fail("invalid memory port direction");
      auto index = expr();
      auto clock = expr();
      auto ty = cast<CMemoryType>(mem.getType()).getElementType();
      MemoryPortOp port;
      {
        OpBuilder::InsertionGuard guard(b);
        b.setInsertionPointAfterValue(mem);
        port = MemoryPortOp::create(b, ty, CMemoryPortType::get(ctx), mem,
                                    *dir, b.getStringAttr(name), empty);
      }
      MemoryPortAccessOp::create(b, port.getResult(1), index, clock);
      values[name] = port.getResult(0);
      break;
    }
    case 11: {
      auto id = b.getStringAttr(str());
      auto clock = expr();
      auto enable = expr();
      auto fmt = b.getStringAttr(str());
      SmallVector<Value> args;
      for (auto n = count(); n; --n) args.push_back(expr());
      PrintFOp::create(b, clock, enable, fmt, args, id);
      break;
    }
    case 12: {
      auto id = b.getStringAttr(str());
      auto clock = expr();
      auto enable = expr();
      StopOp::create(b, clock, enable, b.getI32IntegerAttr(number()), id);
      break;
    }
    case 13: {
      auto name = str();
      auto op = str();
      auto clock = expr();
      auto pred = expr();
      auto enable = expr();
      auto msg = str();
      if (op != "assert") fail("unsupported verification operation " + op);
      AssertOp::create(b, clock, pred, enable, msg, ValueRange{}, name);
      break;
    }
    case 14: SkipOp::create(b); break;
    default: fail("unsupported statement " + llvm::Twine(kind));
    }
  }

public:
  bool hasAsyncReset() const { return usesAsyncReset; }
  Body(StringRef body, FModuleOp mod, const Symbols &syms)
      : Reader{body}, b(mod.getLoc(), mod.getContext()), symbols(syms),
        entry(mod.getBodyBlock()), empty(b.getArrayAttr({})) {
    // Size these transient lookup tables by the encoded module size to avoid
    // repeated rehashing in the largest workers. One entry per 128 bytes is
    // a capacity hint only. DenseMap still grows for denser encodings.
    const auto estimate = body.size() / 128;
    values.reserve(entry->getNumArguments() + estimate);
    fields.reserve(estimate);
    b.setInsertionPointToEnd(entry);
    for (auto [i, arg] : llvm::enumerate(entry->getArguments()))
      values[mod.getPortName(i)] = arg;
    while (!bytes.empty()) statement();
  }
};

// Share only private definitions whose complete port and statement encodings
// match in this invocation. Keep all instances, names of annotated modules,
// and the stock CIRCT dedup pass for structurally equivalent definitions.
inline mlir::ModuleOp construct(mlir::MLIRContext &ctx, StringRef input,
                                StringRef &topName, bool share, unsigned &shared) {
  shared = 0;
  Reader r{input};
  if (r.take(4) != "FCB1") fail("expected FCB1");
  topName = r.str();
  if (topName.empty() || !llvm::all_of(topName, [](char c) {
          return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
                 (c >= '0' && c <= '9') || c == '_';
        }))
    fail("invalid top name");
  OpBuilder b(&ctx);
  auto loc = b.getUnknownLoc();
  auto root = mlir::ModuleOp::create(loc);
  b.setInsertionPointToStart(root.getBody());
  auto circuit = CircuitOp::create(b, loc, b.getStringAttr(topName));
  auto json = llvm::json::parse(r.str());
  if (!json) fail(llvm::toString(json.takeError()));
  SmallVector<Attribute> annotations;
  llvm::json::Path::Root path;
  if (!importAnnotationsFromJSONRaw(*json, annotations, path, &ctx))
    fail("bad annotations");
  circuit->setAttr(rawAnnotations, b.getArrayAttr(annotations));
  auto cb = circuit.getBodyBuilder();
  auto empty = b.getArrayAttr({});
  SmallVector<StringRef> targets;
  if (share) {
    // Only local annotations in the pinned dialect are eligible. Hierarchical
    // targets could distinguish two otherwise identical instantiations.
    if (auto *list = json->getAsArray()) {
      for (const auto &item : *list) {
        auto *obj = item.getAsObject();
        if (!obj) { share = false; break; }
        auto kind = obj->getString("class");
        auto target = obj->getString("target");
        if (!target || target->contains('/') ||
            (kind != "firrtl.passes.InlineAnnotation" &&
             kind != "firrtl.transforms.DontTouchAnnotation" &&
             kind != "firrtl.transforms.BlackBoxInlineAnno")) {
          share = false;
          break;
        }
        targets.push_back(*target);
      }
    } else share = false;
  }
  llvm::DenseMap<StringRef, FModuleLike> definitions;
  using Variant = std::pair<BodyShape, FModuleLike>;
  // Intern complete port signatures for this invocation. Even a duplicate
  // module needs port indices for references to its original name. An
  // identical encoding can reuse those indices and every decoded MLIR type.
  // Keep addresses stable while the signature table grows.
  struct Signature {
    SmallVector<PortInfo> ports;
    llvm::DenseMap<StringRef, unsigned> index;
    SmallVector<Variant, 1> variants;
    bool resolved = true;
  };
  llvm::DenseMap<StringRef, std::unique_ptr<Signature>> signatures;
  Symbols symbols;
  SmallVector<std::pair<FModuleOp, StringRef>> bodies;
  for (auto n = r.count(); n; --n) {
    auto kind = r.tag();
    auto id = b.getStringAttr(r.str());
    auto name = id.getValue();
    if (symbols.contains(name))
      fail("duplicate module " + name);
    auto &proto = symbols[name];
    auto start = r.bytes;
    ShapeReader scan{{start}};
    for (auto count = scan.count(); count; --count) {
      scan.str();
      scan.tag();
      scan.skipType();
    }
    auto encoding = start.drop_back(scan.bytes.size());
    auto &signature = signatures[encoding];
    if (!signature) {
      signature = std::make_unique<Signature>();
      auto &ports = signature->ports;
      for (auto count = r.count(); count; --count) {
        auto port = b.getStringAttr(r.str());
        auto dir = r.tag() ? Direction::Out : Direction::In;
        signature->index[port.getValue()] = ports.size();
        auto type = r.type(&ctx);
        // Equal encodings with inferred widths may resolve differently at
        // each use. Share the initial types, but keep the definitions apart.
        signature->resolved &= !type.hasUninferredWidth() && !type.containsAnalog();
        ports.emplace_back(port, type, dir, StringAttr{}, loc);
      }
    } else {
      r.bytes = scan.bytes;
    }
    proto.index = &signature->index;
    auto &ports = signature->ports;
    bool top = name == circuit.getName();
    auto conv = ConventionAttr::get(
        &ctx, top || kind == 2 ? Convention::Scalarized : Convention::Internal);
    if (kind == 1) {
      auto body = r.str();
      // The key spans port count, directions, types, body size and body.
      // StringRef equality checks bytes on hash collisions.
      auto key = start.drop_back(r.bytes.size());
      bool candidate = share && signature->resolved && !top &&
                       llvm::none_of(targets, [&](StringRef target) {
                         return target.contains(name);
                       });
      if (candidate) {
        if (auto it = definitions.find(key); it != definitions.end()) {
          proto.op = it->second;
          ++shared;
          continue;
        }
      }
      BodyShape shape;
      // Include unshared bodies in the name scan without admitting their
      // shapes to the sharing table (in particular, annotated parents).
      if (share)
        shape = ShapeReader{{body}, &ctx}.shape(symbols);
      if (candidate && !shape.pieces.empty()) {
        for (auto &[pattern, op] : signature->variants)
          if (shape == pattern) {
            proto.op = op;
            break;
          }
        if (proto.op) {
          definitions.try_emplace(key, proto.op);
          ++shared;
          continue;
        }
      }
      auto mod = FModuleOp::create(cb, loc, id, conv, ports, empty, empty);
      if (candidate && !shape.pieces.empty())
        signature->variants.emplace_back(std::move(shape), mod);
      if (candidate)
        definitions.try_emplace(key, mod);
      proto.op = mod;
      bodies.emplace_back(mod, body);
    } else if (kind == 2) {
      auto def = r.str();
      SmallVector<Attribute> params;
      for (auto count = r.count(); count; --count) {
        auto key = b.getStringAttr(r.str());
        auto paramKind = r.tag();
        auto text = r.str();
        Attribute attr;
        if (paramKind == 1) {
          auto val = decimal(text);
          if (val.getBitWidth() < 32) val = val.sext(32);
          attr = b.getIntegerAttr(b.getIntegerType(val.getBitWidth(), val.isNegative()), val);
        } else if (paramKind == 2) {
          attr = b.getStringAttr(text);
        } else fail("unsupported extmodule parameter");
        params.push_back(ParamDeclAttr::get(key, cast<mlir::TypedAttr>(attr)));
      }
      proto.op = FExtModuleOp::create(cb, loc, id, conv, ports, empty,
                                      def, empty, b.getArrayAttr(params), empty, empty);
    } else
      fail("unsupported module kind");
    if (!top) mlir::SymbolTable::setSymbolVisibility(proto.op,
                                          mlir::SymbolTable::Visibility::Private);
  }
  if (!r.bytes.empty() || !symbols.contains(topName))
    fail("missing top or trailing bytes");
  // Build largest modules first to minimize the single-worker tail.
  llvm::sort(bodies, [](auto &a, auto &b) { return a.second.size() > b.second.size(); });
  std::atomic<bool> asyncReset{r.usesAsyncReset};
  mlir::parallelForEach(&ctx, bodies, [&](auto &work) {
    if (Body(work.second, work.first, symbols).hasAsyncReset())
      asyncReset.store(true, std::memory_order_relaxed);
  });
  // Abstract Reset ports may resolve differently across instances in a
  // mixed-reset design. In FCB1 only AsyncReset types and asAsyncReset can
  // introduce an asynchronous reset. Fall back before inference or lowering.
  if (shared && asyncReset.load(std::memory_order_relaxed)) {
    root.erase();
    return construct(ctx, input, topName, false, shared);
  }
  if (failed(mlir::verify(root))) fail("invalid MLIR");
  return root;
}
} // namespace direct
