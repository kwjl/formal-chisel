// A fast acyclicity check for direct FIRRTL after type and when lowering.
// If we cannot establish acyclicity, run CIRCT's full checker and diagnostics.
#pragma once

#include "circt/Dialect/FIRRTL/FIRRTLInstanceGraph.h"
#include "circt/Dialect/FIRRTL/FIRRTLUtils.h"
#include "circt/Dialect/FIRRTL/Passes.h"
#include "mlir/IR/Threading.h"
#include "mlir/Pass/PassManager.h"
#include <atomic>
#include <vector>

namespace direct {
namespace loops {
using namespace circt;
using namespace circt::firrtl;

// For each output, record the ports in its combinational fan-in. Replacing
// each instance by these paths preserves every cycle through its parent.
// The child itself must have passed the check first.
struct Summary {
  unsigned level;
  size_t ports;
  SmallVector<std::pair<unsigned, unsigned>> paths;
};
using Modules = llvm::DenseMap<StringRef, Summary>;

class Graph {
  // Each edge points from a driven value to one of its dependencies. Compact
  // adjacency lists avoid allocating a separate container per SSA value.
  static constexpr size_t end = ~size_t(0);
  struct Arc {
    size_t dependency, next;
  };
  llvm::DenseMap<Value, size_t> ids;
  llvm::DenseMap<FieldRef, size_t> fields;
  std::vector<size_t> heads;
  std::vector<Arc> arcs;

  template <typename Map, typename Key> size_t intern(Map &table, Key value) {
    auto [it, inserted] = table.try_emplace(value, heads.size());
    if (inserted)
      heads.push_back(end);
    return it->second;
  }
  size_t index(Value value) { return intern(ids, value); }
  size_t field(FieldRef ref) {
    return ref.getFieldID() ? intern(fields, ref) : index(ref.getValue());
  }
  void link(size_t dest, size_t source) {
    arcs.push_back({source, heads[dest]});
    heads[dest] = arcs.size() - 1;
  }
  void link(Value dest, Value source) { link(index(dest), index(source)); }

  // In particular, a zero-latency memory read depends on address and enable.
  // Use CIRCT's actual port fields and latency rules for all state primitives.
  template <class Op> void primitive(Op op) {
    for (auto &[dest, source] : op.computeDataFlow())
      link(field(dest), field(source));
  }

  static bool scalar(Value value) {
    return isa<IntType, ClockType, ResetType, AsyncResetType>(value.getType());
  }

  // The module map stays fixed during graph construction. Record child
  // summaries by address here and read their paths only after checking them.
  SmallVector<std::pair<InstanceOp, const Summary *>> sites;

  bool collect(FModuleOp mod, const Modules &modules, unsigned level) {
    auto n = mod.getBodyBlock()->getOperations().size();
    ids.reserve(n);
    heads.reserve(n);
    arcs.reserve(n);
    // Give the ports the first consecutive IDs, in port order.
    for (auto arg : mod.getArguments()) {
      if (!scalar(arg))
        return false;
      index(arg);
    }
    for (auto &op : *mod.getBodyBlock()) {
      if (op.getNumRegions() || isa<InstanceChoiceOp>(op))
        return false;
      if (auto inst = dyn_cast<InstanceOp>(op)) {
        auto child = modules.find(inst.getModuleName());
        if (child == modules.end() || child->second.level >= level ||
            child->second.ports != inst.getNumResults() ||
            !llvm::all_of(inst.getResults(), scalar))
          return false;
        sites.emplace_back(inst, &child->second);
      } else if (auto connect = dyn_cast<FConnectLike>(op)) {
        auto dest = connect.getDest(), src = connect.getSrc();
        if (!isa<ConnectOp, MatchingConnectOp>(op) || !scalar(dest) ||
            !scalar(src))
          return false;
        // A register's next-state driver cannot drive its present state.
        if (!isa_and_nonnull<RegOp, RegResetOp>(dest.getDefiningOp()))
          link(dest, src);
      } else if (auto reg = dyn_cast<RegOp>(op)) {
        if (reg.isForceable() || !scalar(reg.getResult()))
          return false;
        primitive(reg);
      } else if (auto reg = dyn_cast<RegResetOp>(op)) {
        if (reg.isForceable() || !scalar(reg.getResult()))
          return false;
        primitive(reg);
      } else if (auto mem = dyn_cast<MemOp>(op)) {
        primitive(mem);
      } else if (auto sub = dyn_cast<SubfieldOp>(op)) {
        // Memory ports are the only supported aggregates. Every reference to
        // the same field must name the same vertex, even with multiple reads.
        if (!sub.getInput().getDefiningOp<MemOp>() || !scalar(sub.getResult()))
          return false;
        auto ref = getFieldRefFromValue(sub.getResult());
        if (!ref.getFieldID() || ref.getValue() != sub.getInput() ||
            !ids.try_emplace(sub.getResult(), field(ref)).second)
          return false;
      } else if (auto wire = dyn_cast<WireOp>(op)) {
        if (wire.isForceable() || !scalar(wire.getResult()))
          return false;
      } else if (isa<PrintFOp, StopOp, AssertOp, AssumeOp, CoverOp>(op)) {
        // These operations have no results and cannot close a path.
        continue;
      } else {
        // Nodes and scalar expressions depend on every operand. Ref types,
        // dynamic aggregate aliases, probes and unknown operations fall back.
        if ((!isa<NodeOp, ConstantOp, SpecialConstantOp, InvalidValueOp>(op) &&
             !isExpression(&op)) ||
            op.getNumResults() != 1 || !scalar(op.getResult(0)))
          return false;
        for (auto arg : op.getOperands()) {
          if (!scalar(arg))
            return false;
          link(op.getResult(0), arg);
        }
      }
    }
    return true;
  }

  // A back edge to an active vertex witnesses a cycle. Visit all vertices,
  // including those outside the cone of any output, without recursion.
  bool acyclic() const {
    enum State : uint8_t { unseen, active, finished };
    std::vector<State> state(heads.size(), unseen);
    struct Frame {
      size_t vertex, next;
    };
    SmallVector<Frame> stack;
    for (size_t root = 0; root < heads.size(); ++root) {
      if (state[root] != unseen)
        continue;
      state[root] = active;
      stack.push_back({root, heads[root]});
      while (!stack.empty()) {
        auto &frame = stack.back();
        if (frame.next == end) {
          state[frame.vertex] = finished;
          stack.pop_back();
          continue;
        }
        auto [vertex, next] = arcs[frame.next];
        frame.next = next;
        if (state[vertex] == active)
          return false;
        if (state[vertex] == finished)
          continue;
        state[vertex] = active;
        stack.push_back({vertex, heads[vertex]});
      }
    }
    return true;
  }

  // Use one generation per output to avoid clearing a module-sized bitmap
  // between ports, including on issue units with thousands of scalar ports.
  void summarize(FModuleOp mod, Summary &summary) const {
    std::vector<size_t> stamp(heads.size(), end);
    SmallVector<size_t> stack;
    for (size_t port = 0; port < summary.ports; ++port) {
      if (mod.getPortDirection(port) != Direction::Out)
        continue;
      stack.push_back(port);
      while (!stack.empty()) {
        auto vertex = stack.pop_back_val();
        if (stamp[vertex] == port)
          continue;
        stamp[vertex] = port;
        if (vertex < summary.ports && vertex != port)
          summary.paths.emplace_back(port, vertex);
        for (auto a = heads[vertex]; a != end; a = arcs[a].next)
          stack.push_back(arcs[a].dependency);
      }
    }
  }

public:
  bool prepare(FModuleOp mod, const Modules &modules) {
    return collect(mod, modules, modules.find(mod.getName())->second.level);
  }

  bool check(FModuleOp mod, Summary &summary) {
    for (auto [inst, child] : sites)
      for (auto [output, source] : child->paths)
        link(inst.getResult(output), inst.getResult(source));
    if (!acyclic())
      return false;
    summarize(mod, summary);
    return true;
  }
};
} // namespace loops

using namespace circt;
using namespace circt::firrtl;
class CheckScalarLoops final
    : public mlir::PassWrapper<CheckScalarLoops,
                               mlir::OperationPass<CircuitOp>> {
  bool check() {
    auto &ig = getAnalysis<InstanceGraph>();
    loops::Modules modules;
    std::vector<SmallVector<FModuleOp>> levels;
    // Include private definitions even when the top never instantiates them.
    auto walk = ig.walkPostOrder([&](InstanceGraphNode &node) {
      auto target = node.getModule();
      if (!target)
        return mlir::failure();
      if (auto ext = dyn_cast<FExtModuleOp>(*target)) {
        // CheckCombLoops treats external modules as opaque.
        return mlir::success(
            modules
                .try_emplace(ext.getName(),
                             loops::Summary{0, ext.getNumPorts(), {}})
                .second);
      }
      auto mod = dyn_cast<FModuleOp>(*target);
      if (!mod)
        return mlir::failure();
      unsigned depth = 0;
      for (auto *record : node) {
        auto child = record->getTarget()->getModule();
        if (!child)
          return mlir::failure();
        auto module = dyn_cast<FModuleLike>(*child);
        if (!module)
          return mlir::failure();
        auto it = modules.find(module.getModuleName());
        if (it == modules.end())
          return mlir::failure();
        depth = std::max(depth, it->second.level + 1);
      }
      if (!modules
               .try_emplace(mod.getName(),
                            loops::Summary{depth, mod.getNumPorts(), {}})
               .second)
        return mlir::failure();
      if (depth >= levels.size())
        levels.resize(depth + 1);
      levels[depth].push_back(mod);
      return mlir::success();
    });

    if (mlir::failed(walk) || levels.empty())
      return false;
    // Local edges do not depend on child paths. Let modules at every depth
    // build them together, keeping the largest modules off the serial path.
    struct Work {
      FModuleOp mod;
      loops::Graph graph;
    };
    SmallVector<Work, 0> work;
    for (const auto &level : levels)
      for (auto mod : level)
        work.push_back({mod, {}});
    std::atomic<bool> ok{true};
    mlir::parallelForEach(&getContext(), work, [&](Work &w) {
      if (!w.graph.prepare(w.mod, modules))
        ok.store(false, std::memory_order_relaxed);
    });
    if (!ok.load(std::memory_order_relaxed))
      return false;
    // Work is in level order. Complete instance edges, cycle checks and
    // output summaries only after the preceding levels have finished.
    MutableArrayRef<Work> pending(work);
    for (const auto &level : levels) {
      auto batch = pending.take_front(level.size());
      mlir::parallelForEach(&getContext(), batch, [&](Work &w) {
        if (!w.graph.check(w.mod, modules.find(w.mod.getName())->second))
          ok.store(false, std::memory_order_relaxed);
      });
      if (!ok.load(std::memory_order_relaxed))
        return false;
      pending = pending.drop_front(level.size());
    }
    return true;
  }

public:
  MLIR_DEFINE_EXPLICIT_INTERNAL_INLINE_TYPE_ID(CheckScalarLoops)
  void runOnOperation() override {
    if (!check()) {
      mlir::OpPassManager fallback(CircuitOp::getOperationName());
      fallback.addPass(createCheckCombLoops());
      if (failed(runPipeline(fallback, getOperation())))
        signalPassFailure();
    }
    markAllAnalysesPreserved();
  }
};
} // namespace direct
