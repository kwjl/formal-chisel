// Register-layout evidence for comparing state before and after field DCE.
// Only record direct paths from a child memory read through a parent output.
// These observations never add, trim or substitute a transition function.
#pragma once

class StateLayout {
  llvm::json::Object memories;

  struct Storage {
    StringRef name;
    unsigned rows, bits;
  };

  static std::optional<Storage> storage(Value v) {
    // CIRCT guards inactive read ports with zero in the two-state import.
    if (auto mux = v.getDefiningOp<comb::MuxOp>()) {
      auto miss = mux.getFalseValue().getDefiningOp<hw::ConstantOp>();
      if (!miss || !miss.getValue().isZero()) return {};
      v = mux.getTrueValue();
    }
    if (auto read = v.getDefiningOp<seq::FirMemReadOp>()) {
      auto mem = read.getMemory().getDefiningOp<seq::FirMemOp>();
      if (!mem) return {};
      auto type = mem.getMemory().getType();
      return Storage{mem.getName().value_or("mem"), unsigned(type.getDepth()), type.getWidth()};
    }
    if (auto get = v.getDefiningOp<hw::ArrayGetOp>()) {
      Value state = get->getOperand(0);
      auto reg = state.getDefiningOp<seq::FirRegOp>();
      auto type = dyn_cast<hw::ArrayType>(state.getType());
      if (!reg || !type || !isa<IntegerType>(type.getElementType())) return {};
      return Storage{reg.getName(), unsigned(type.getNumElements()), width(type.getElementType())};
    }
    return {};
  }

public:
  void observe(hw::HWModuleOp parent, hw::InstanceOp inst, hw::HWModuleOp child,
               const string &instancePath) {
    auto *end = child.getBodyBlock()->getTerminator();
    auto *outputs = parent.getBodyBlock()->getTerminator();
    for (auto [index, v] : llvm::enumerate(end->getOperands())) {
      auto mem = storage(v);
      if (!mem) continue;
      auto path = instancePath + mem->name.str();
      auto port = child.getModuleType().getOutputName(index);
      for (auto [i, wire] : llvm::enumerate(outputs->getOperands())) {
        unsigned low = 0;
        auto bits = wire;
        if (auto ex = wire.getDefiningOp<comb::ExtractOp>()) {
          low = ex.getLowBit();
          bits = ex->getOperand(0);
        }
        if (bits != inst.getResult(index)) continue;
        if (!memories.get(path))
          memories[path] = llvm::json::Object{{"rows", mem->rows}, {"word", mem->bits},
                                              {"fields", llvm::json::Array{}}};
        memories.getObject(path)->getArray("fields")->emplace_back(
            llvm::json::Array{port, parent.getModuleType().getOutputName(i),
                              low, width(wire.getType())});
      }
    }
  }

  llvm::json::Object finish(ArrayRef<Port> state, const llvm::DenseSet<Value> &used) {
    // A binder is unused only if no read is needed to construct ANY
    // output or next state. Assertions are not output observations.
    llvm::json::Array unused;
    for (auto p : state)
      if (!used.contains(p.value))
        unused.emplace_back(p.name);
    return llvm::json::Object{{"memories", std::move(memories)}, {"unused", std::move(unused)}};
  }
};
