#pragma once

#include "mlir/IR/IRMapping.h"
#include "mlir/IR/Verifier.h"
#include "llvm/Support/MathExtras.h"
#include <stdexcept>

// An arbitrary-row observation for a 1R1W RAM and its parallel bitmap.
// Work on typed HW/Comb/Seq values. Never match net names or an emitted
// expression. The caller proves properties for every old row, tag and bit.
namespace {
class MemoryObservation {
  using Value = mlir::Value;
  using Module = circt::hw::HWModuleOp;
  using Reg = circt::seq::FirRegOp;
  mlir::OpBuilder b;
  mlir::Location loc;
  mlir::IRMapping map;
  llvm::DenseSet<Value> pending;
  llvm::DenseMap<Value, Value> bits;
  Reg bitmap;
  Value watch, oldBit, lookupBit, rom, lookup;
  unsigned width = 0;

  static void require(bool ok, const char *message) {
    if (!ok)
      throw std::runtime_error(message);
  }

  static bool constant(Value v, bool ones) {
    auto c = v.getDefiningOp<circt::hw::ConstantOp>();
    return c && (ones ? c.getValue().isAllOnes() : c.getValue().isZero());
  }

  // A shift by an index padded on the left cannot shift out of range.
  Value index(Value v) {
    if (v.getType().isInteger(width))
      return v;
    auto pad = v.getDefiningOp<circt::comb::ConcatOp>();
    require(pad && pad->getNumOperands() == 2 && constant(pad->getOperand(0), false)
                && pad->getOperand(1).getType().isInteger(width),
            "expected a zero-extended memory index");
    return pad->getOperand(1);
  }

  // Only bit-local operations, replicated guards and indexed one-hot
  // masks commute with selection of an arbitrary bitmap column.
  Value column(Value v) {
    using namespace circt;
    if (auto result = bits.lookup(v))
      return result;
    require(pending.insert(v).second && pending.size() <= 1024,
            "cyclic or excessively deep bitmap update");
    auto *op = v.getDefiningOp();
    Value result;
    if (v == bitmap.getData())
      result = oldBit;
    else if (constant(v, false) || constant(v, true))
      result = hw::ConstantOp::create(b, loc, llvm::APInt(1, constant(v, true)));
    else if (auto mux = v.getDefiningOp<comb::MuxOp>())
      result = comb::MuxOp::create(b, loc, scalar(op->getOperand(0)),
                                    column(op->getOperand(1)), column(op->getOperand(2)));
    else if (auto rep = v.getDefiningOp<comb::ReplicateOp>()) {
      require(op->getOperand(0).getType().isInteger(1), "non-scalar replication");
      result = scalar(op->getOperand(0));
    } else if (auto shift = v.getDefiningOp<comb::ShlOp>()) {
      auto one = op->getOperand(0).getDefiningOp<hw::ConstantOp>();
      require(one && one.getValue().isOne(), "expected one-hot mask");
      result = comb::ICmpOp::create(b, loc, comb::ICmpPredicate::eq, watch,
                                    scalar(index(op->getOperand(1))));
    } else if (op && mlir::isa<comb::AndOp, comb::OrOp, comb::XorOp>(op)) {
      for (auto arg : op->getOperands()) {
        auto x = column(arg);
        if (!result)
          result = x;
        else if (mlir::isa<comb::AndOp>(op))
          result = comb::AndOp::create(b, loc, result, x);
        else if (mlir::isa<comb::OrOp>(op))
          result = comb::OrOp::create(b, loc, result, x);
        else
          result = comb::XorOp::create(b, loc, result, x);
      }
    }
    require(bool(result), "unsupported bitmap update");
    pending.erase(v);
    bits[v] = result;
    return result;
  }

  // Read-only table contents are unconstrained. Every possible ROM
  // datum is quantified in Lean. No control, index or select is invented.
  Value scalar(Value v) {
    using namespace circt;
    if (map.contains(v))
      return map.lookup(v);
    require(pending.insert(v).second && pending.size() <= 1024,
            "cyclic or excessively deep data graph");
    auto *op = v.getDefiningOp();
    require(op && op->getNumResults() == 1, "unbound observation value");
    if (auto ex = mlir::dyn_cast<comb::ExtractOp>(op)) {
      auto shift = op->getOperand(0).getDefiningOp<comb::ShrUOp>();
      if (shift && shift->getOperand(0) == bitmap.getData()) {
        require(ex.getLowBit() == 0 && v.getType().isInteger(1) &&
                index(shift->getOperand(1)) == lookup, "RAM and bitmap lookup differ");
        map.map(v, lookupBit);
      }
    }
    if (!map.contains(v)) {
      require(mlir::isa<hw::ConstantOp>(op) ||
                  op->getName().getDialectNamespace() == "comb",
              "non-combinational data dependency");
      for (auto arg : op->getOperands())
        scalar(arg);
      b.clone(*op, map);
    }
    pending.erase(v);
    return map.lookup(v);
  }

public:
  explicit MemoryObservation(mlir::ModuleOp mod) : b(mod.getContext()), loc(mod.getLoc()) {}

  void run(mlir::ModuleOp mod, llvm::StringRef name) {
    using namespace circt;
    using namespace mlir;
    auto top = mod.lookupSymbol<Module>(name);
    require(bool(top), "missing observation top");
    hw::InstanceOp inst;
    hw::ArrayGetOp table;
    for (auto &op : *top.getBodyBlock()) {
      if (auto r = dyn_cast<Reg>(op)) {
        require(!bitmap && !r.getReset() && !r.getPreset(), "expected one plain bitmap register");
        bitmap = r;
      } else if (auto instance = dyn_cast<hw::InstanceOp>(op)) {
        require(!inst, "expected a single memory instance");
        inst = instance;
      } else if (auto get = dyn_cast<hw::ArrayGetOp>(op)) {
        require(!table && get->getOperand(0).getDefiningOp<hw::AggregateConstantOp>(),
                "expected one read-only table");
        table = get;
      } else
        require(isa<hw::ConstantOp, hw::AggregateConstantOp, hw::OutputOp>(op)
                || op.getName().getDialectNamespace() == "comb", "unsupported observation operation");
    }
    require(inst && bitmap && table && inst->getNumResults() == 1,
            "expected a RAM, bitmap and ROM");
    auto ram = mod.lookupSymbol<Module>(inst.getModuleName());
    require(ram && ram != top && std::distance(mod.getBody()->begin(), mod.getBody()->end()) == 2,
            "unexpected memory hierarchy");
    seq::FirMemOp mem;
    seq::FirMemReadOp rd;
    seq::FirMemWriteOp wr;
    for (auto &op : *ram.getBodyBlock()) {
      if (auto m = dyn_cast<seq::FirMemOp>(op)) {
        require(!mem && !m.getInit() && m.getReadLatency() == 0 && m.getWriteLatency() == 1 &&
                m.getRuw() != seq::RUW::New,
                "expected asynchronous read and synchronous write");
        mem = m;
      } else if (auto r = dyn_cast<seq::FirMemReadOp>(op)) {
        require(!rd && !r.getEnable(), "unexpected RAM reader");
        rd = r;
      } else if (auto w = dyn_cast<seq::FirMemWriteOp>(op)) {
        require(!wr && !w.getMask() && w.getEnable(), "unexpected RAM writer");
        wr = w;
      } else
        require(isa<hw::OutputOp, hw::ConstantOp, comb::MuxOp, comb::SubOp>(op),
                "unsupported RAM wrapper");
    }
    require(mem && wr && rd && rd.getMemory() == mem.getMemory() &&
            wr.getMemory() == mem.getMemory(), "unmatched memory ports");
    auto type = mem.getMemory().getType();
    auto rows = type.getDepth();
    require(llvm::isPowerOf2_64(rows) && rows >= 2 && rows <= (1<<20) &&
            bitmap.getData().getType().isInteger(rows), "inconsistent RAM/bitmap depth");
    width = llvm::Log2_64(rows);
    auto pin = [&](Value v) -> Value {
      auto arg = dyn_cast<BlockArgument>(v);
      require(arg && arg.getOwner() == ram.getBodyBlock(), "RAM pin is not a direct input");
      return inst->getOperand(arg.getArgNumber());
    };
    // An unpacked array with ascending indices lowers to D-1-address.
    // Cancel only the same bijection on both addresses.
    auto logical = [&](Value addr, bool reverse) -> Value {
      if (!reverse)
        return pin(addr);
      auto sub = addr.getDefiningOp<comb::SubOp>();
      require(sub && constant(sub->getOperand(0), true), "different RAM index encodings");
      return pin(sub->getOperand(1));
    };
    bool reverse = bool(rd.getAddress().getDefiningOp<comb::SubOp>());
    lookup = logical(rd.getAddress(), reverse);
    auto write = logical(wr.getAddress(), reverse);
    require(lookup.getType().isInteger(width) && write.getType() == lookup.getType() &&
            lookup != write && isa<BlockArgument>(bitmap.getClk()) &&
            pin(rd.getClk()) == bitmap.getClk() && pin(wr.getClk()) == bitmap.getClk(),
            "unexpected RAM address or clock wiring");
    auto data = ram.getBodyBlock()->getTerminator()->getOperand(0);
    if (auto mux = data.getDefiningOp<comb::MuxOp>()) {
      require(constant(pin(mux->getOperand(0)), true), "RAM read is not always enabled");
      data = mux->getOperand(1);
    }
    require(data == rd.getData(), "RAM read data was modified");

    SmallVector<hw::PortInfo> ports;
    auto add = [&](StringRef label, Type t, hw::ModulePort::Direction dir) {
      ports.push_back({{b.getStringAttr(label), t, dir}});
    };
    auto iface = top.getModuleType();
    for (unsigned i = 0; i < iface.getNumInputs(); ++i) {
      auto t = iface.getInputType(i);
      if (isa<seq::ClockType>(t)) {
        require(top.getBodyBlock()->getArgument(i) == bitmap.getClk(), "additional clock");
        continue;
      }
      add(iface.getInputName(i), t, hw::ModulePort::Input);
    }
    auto bit = b.getI1Type();
    auto idx = b.getIntegerType(width);
    auto word = b.getIntegerType(type.getWidth());
    add("rom_data", table->getResult(0).getType(), hw::ModulePort::Input);
    add("lookup_valid", bit, hw::ModulePort::Input);
    add("lookup_data", word, hw::ModulePort::Input);
    add("watched", idx, hw::ModulePort::Input);
    add("watched_valid", bit, hw::ModulePort::Input);
    for (unsigned i = 0; i < iface.getNumOutputs(); ++i)
      add(iface.getOutputName(i), iface.getOutputType(i), hw::ModulePort::Output);
    add("read_index", idx, hw::ModulePort::Output);
    add("write_index", idx, hw::ModulePort::Output);
    add("write_enable", bit, hw::ModulePort::Output);
    add("write_data", word, hw::ModulePort::Output);
    add("next_valid", bit, hw::ModulePort::Output);
    b.setInsertionPoint(top);
    auto observed = hw::HWModuleOp::create(b, loc, b.getStringAttr(name), ArrayRef(ports));
    auto *body = observed.getBodyBlock();
    b.setInsertionPointToStart(body);
    unsigned pos = 0;
    for (auto input : top.getBodyBlock()->getArguments())
      if (!isa<seq::ClockType>(input.getType()))
        map.map(input, body->getArgument(pos++));
    rom = body->getArgument(pos++);
    map.map(table->getResult(0), rom);
    lookupBit = body->getArgument(pos++);
    map.map(inst->getResult(0), body->getArgument(pos++));
    watch = body->getArgument(pos++);
    oldBit = body->getArgument(pos++);
    SmallVector<Value> results;
    for (auto out : top.getBodyBlock()->getTerminator()->getOperands())
      results.push_back(scalar(out));
    results.push_back(scalar(lookup));
    results.push_back(scalar(write));
    results.push_back(scalar(pin(wr.getEnable())));
    results.push_back(scalar(pin(wr.getData())));
    results.push_back(column(bitmap.getNext()));
    if (!body->empty() && isa<hw::OutputOp>(body->back()))
      body->back().erase();
    b.setInsertionPointToEnd(body);
    hw::OutputOp::create(b, loc, results);
    top.erase();
    ram.erase();
    require(succeeded(verify(mod)), "invalid observed graph");
  }
};
inline void observeMemory(mlir::ModuleOp mod, llvm::StringRef name) {
  MemoryObservation(mod).run(mod, name);
}
} // namespace

// Project constant output ports on an otherwise arbitrary hierarchy. A
// changing value or a packed broadcast with unequal lanes is an error.
// The full vector width is retained in the Lean interface.
inline void selectPorts(mlir::ModuleOp mod, llvm::StringRef name, llvm::StringRef names) {
  using namespace circt;
  using namespace mlir;
  auto top = mod.lookupSymbol<hw::HWModuleOp>(name);
  if (!top)
    throw std::runtime_error("missing selected top");
  OpBuilder b(mod.getContext());
  auto type = top.getModuleType();
  auto *term = top.getBodyBlock()->getTerminator();
  SmallVector<hw::PortInfo> ports;
  SmallVector<llvm::APInt> values;
  SmallVector<StringRef> wanted;
  names.split(wanted, ',');
  for (auto label : wanted) {
    unsigned i = 0;
    while (i < type.getNumOutputs() && type.getOutputName(i) != label)
      ++i;
    if (i == type.getNumOutputs() || llvm::any_of(ports, [&](const auto &p) {
          return p.getName() == label;
        }))
      throw std::runtime_error("invalid constant output selection");
    auto v = term->getOperand(i);
    if (auto c = v.getDefiningOp<hw::ConstantOp>()) {
      values.push_back(c.getValue());
    } else if (auto agg = v.getDefiningOp<hw::AggregateConstantOp>()) {
      auto t = dyn_cast<hw::ArrayType>(v.getType());
      auto fields = agg.getFields();
      if (!t || fields.empty() || fields.size() != t.getNumElements() ||
          !isa<IntegerAttr>(fields[0]) || !llvm::all_equal(fields))
        throw std::runtime_error("expected a uniform constant broadcast");
      auto element = cast<IntegerAttr>(fields[0]).getValue();
      if (fields.size() > (1U << 24) / element.getBitWidth())
        throw std::runtime_error("constant vector too wide");
      values.push_back(llvm::APInt::getSplat(fields.size() * element.getBitWidth(), element));
    } else {
      throw std::runtime_error("selected output is not constant");
    }
    ports.push_back({{b.getStringAttr(label), b.getIntegerType(values.back().getBitWidth()),
                      hw::ModulePort::Output}});
  }
  auto loc = top.getLoc();
  for (auto &op : llvm::make_early_inc_range(*mod.getBody()))
    op.erase();
  b.setInsertionPointToStart(mod.getBody());
  auto view = hw::HWModuleOp::create(b, loc, b.getStringAttr(name), ArrayRef(ports));
  auto *body = view.getBodyBlock();
  if (!body->empty() && isa<hw::OutputOp>(body->back()))
    body->back().erase();
  b.setInsertionPointToEnd(body);
  SmallVector<Value> outputs;
  for (auto &value : values)
    outputs.push_back(hw::ConstantOp::create(b, loc, value));
  hw::OutputOp::create(b, loc, outputs);
  if (failed(verify(mod)))
    throw std::runtime_error("invalid port projection");
}
