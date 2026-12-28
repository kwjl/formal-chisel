// Sparse inter-module constant propagation for the scalar, single-driver
// FIRRTL produced by the direct pipeline after ExpandWhens and inlining.
#pragma once

#include "circt/Dialect/FIRRTL/FIRRTLAnnotations.h"
#include "circt/Dialect/FIRRTL/FIRRTLOps.h"
#include "circt/Dialect/FIRRTL/Passes.h"
#include "mlir/IR/Threading.h"
#include "mlir/Pass/Pass.h"
#include "mlir/Pass/PassManager.h"

namespace direct {
using namespace circt;
using namespace circt::firrtl;

namespace propagation {
// Only proven constants enter the worklist. Visit their existing SSA uses
// directly. This avoids building a second use graph or tracking a lattice
// entry for every dynamic value and aggregate field.
class Solver {
  llvm::DenseMap<StringRef, FModuleOp> modules;
  llvm::DenseMap<Operation *, SmallVector<InstanceOp>> instances;
  llvm::DenseMap<Value, IntegerAttr> constants;
  SmallVector<Value> work;

  struct Body {
    FModuleOp module;
    SmallVector<WireOp> wires;
    SmallVector<InstanceOp> sites;
    bool supported = true;
  };
  SmallVector<Body, 0> bodies;

  IntegerAttr lookup(Value v) const {
    if (!v)
      return {};
    if (auto c = v.getDefiningOp<ConstantOp>())
      return c.getValueAttr();
    return constants.lookup(v);
  }

  void mark(Value v, IntegerAttr attr) {
    auto type = dyn_cast<IntType>(v.getType());
    if (attr && type && type.getBitWidthOrSentinel() > 0 &&
        (type.isSigned() ? attr.getType().isSignedInteger()
                         : attr.getType().isUnsignedInteger()) &&
        type.getBitWidthOrSentinel() == int(attr.getValue().getBitWidth()) &&
        constants.try_emplace(v, attr).second)
      work.push_back(v);
  }

  // Follow only an unambiguous unconditional connection. Keep casts and
  // width-changing connects intact for the normal CIRCT lowering.
  static Value driver(Value dest) {
    Value source;
    for (auto &use : dest.getUses()) {
      if (use.getOperandNumber() != 0)
        continue;
      auto connect = dyn_cast<FConnectLike>(use.getOwner());
      if (!connect)
        continue;
      if (source || connect->getBlock() != dest.getParentBlock() ||
          connect.getSrc().getType() != dest.getType())
        return {};
      source = connect.getSrc();
    }
    return source;
  }

  // CIRCT's commutative folder puts a constant on the right. Retain that
  // convention when some sites are tied to literals and the rest are
  // forwarded from private input ports awaiting propagation. Public ports
  // are dynamic from the start. This affects operand order only.
  void orderComparisons(BlockArgument port, ArrayRef<InstanceOp> sites) {
    if (sites.size() < 2)
      return;
    for (auto *op : llvm::make_early_inc_range(port.getUsers())) {
      if (!isa<EQPrimOp, NEQPrimOp>(op) || op->getOperand(0) != port ||
          op->getOperand(1) == port || lookup(op->getOperand(1)))
        continue;
      bool literal = false;
      for (auto site : sites) {
        auto source = driver(site.getResult(port.getArgNumber()));
        if (!source)
          return;
        if (source.getDefiningOp<ConstantOp>())
          literal = true;
        else {
          auto parent = dyn_cast<BlockArgument>(source);
          if (!parent)
            return;
          auto forwarding =
              dyn_cast<FModuleOp>(parent.getOwner()->getParentOp());
          if (!forwarding || forwarding.isPublic() ||
              forwarding.getPortDirection(parent.getArgNumber()) !=
                  Direction::In)
            return;
        }
      }
      if (literal)
        op->setOperands({op->getOperand(1), port});
    }
  }

  void resolve(BlockArgument port, bool initial = false) {
    auto mod = cast<FModuleOp>(port.getOwner()->getParentOp());
    if (mod.isPublic() || !isa<IntType>(port.getType()) ||
        constants.contains(port) || hasDontTouch(port))
      return;
    auto i = port.getArgNumber();
    auto &sites = instances[mod];
    if (mod.getPortDirection(i) == Direction::Out) {
      if (auto c = lookup(driver(port))) {
        mark(port, c);
        for (auto site : sites)
          mark(site.getResult(i), c);
      }
      return;
    }
    // Never specialize a shared definition on just one of its callers.
    IntegerAttr common;
    for (auto site : sites) {
      auto attr = lookup(driver(site.getResult(i)));
      if (!attr || (common && attr != common)) {
        if (initial)
          orderComparisons(port, sites);
        return;
      }
      common = attr;
    }
    mark(port, common);
  }

  void wire(WireOp w) {
    if (!w.isForceable() && !hasDontTouch(w.getResult()))
      mark(w.getResult(), lookup(driver(w.getResult())));
  }

  void follow(FConnectLike connect) {
    auto d = connect.getDest();
    if (auto port = dyn_cast<BlockArgument>(d)) {
      if (isa<FModuleOp>(port.getOwner()->getParentOp()))
        resolve(port);
    } else if (auto w = d.getDefiningOp<WireOp>())
      wire(w);
    else if (auto inst = d.getDefiningOp<InstanceOp>()) {
      if (auto target = modules.lookup(inst.getModuleName()))
        resolve(target.getArgument(cast<mlir::OpResult>(d).getResultNumber()));
    }
  }

  void fold(Operation *op) {
    if (op->getNumResults() != 1 || !isa<IntType>(op->getResult(0).getType()) ||
        constants.contains(op->getResult(0)))
      return;
    if (auto node = dyn_cast<NodeOp>(op)) {
      if (!node.isForceable() && !hasDontTouch(node.getResult()))
        mark(node.getResult(), lookup(node.getInput()));
      return;
    }

    // Only FIRRTL expression folders can derive additional values. Registers,
    // memories and other state boundaries never forward their operands.
    if (!isExpression(op))
      return;
    SmallVector<Attribute, 4> operands;
    for (auto arg : op->getOperands())
      operands.push_back(lookup(arg));
    SmallVector<OpFoldResult, 1> results;
    if (failed(op->fold(operands, results)) || results.size() != 1)
      return;
    auto result = results.front();
    auto attr = dyn_cast<Attribute>(result);
    mark(op->getResult(0),
         attr ? dyn_cast<IntegerAttr>(attr) : lookup(cast<Value>(result)));
  }

  void rewrite() {
    llvm::DenseMap<Block *, llvm::DenseMap<std::pair<Attribute, Type>, Value>>
        pools;
    for (Value v : work) {
      auto *body = v.getParentBlock();
      auto attr = constants.lookup(v);
      auto &literal = pools[body][{attr, v.getType()}];
      if (!literal) {
        auto b = OpBuilder::atBlockBegin(body);
        auto *dialect = body->getParentOp()->getDialect();
        literal = dialect->materializeConstant(b, attr, v.getType(), v.getLoc())
                      ->getResult(0);
      }
      v.replaceUsesWithIf(literal, [](mlir::OpOperand &use) {
        return use.getOperandNumber() != 0 ||
               !isa<FConnectLike>(use.getOwner());
      });
    }
  }

public:
  // Check the scope before making any changes. The solver needs to see
  // every use of a module, with direct ground connections at all sites.
  bool collect(CircuitOp circuit) {
    for (auto &op : *circuit.getBodyBlock()) {
      if (isa<FExtModuleOp>(op))
        continue;
      auto mod = dyn_cast<FModuleOp>(op);
      if (!mod)
        return false;
      for (auto port : mod.getBodyBlock()->getArguments())
        if (!isa<IntType, ClockType, ResetType, AsyncResetType>(port.getType()))
          return false;
      modules[mod.getName()] = mod;
      bodies.emplace_back().module = mod;
    }
    // Scan the large operation lists in parallel once. Each worker writes
    // only to its module. Merge instance sites and seed constants in the
    // original circuit order, preserving deterministic folding and names.
    mlir::parallelForEach(circuit.getContext(), bodies, [](Body &body) {
      for (auto &op : *body.module.getBodyBlock()) {
        if (op.getNumRegions() || isa<InstanceChoiceOp>(op)) {
          body.supported = false;
          return;
        }
        if (auto inst = dyn_cast<InstanceOp>(op))
          body.sites.push_back(inst);
        else if (auto w = dyn_cast<WireOp>(op))
          body.wires.push_back(w);
      }
    });
    for (auto &body : bodies) {
      if (!body.supported)
        return false;
      for (auto inst : body.sites)
        if (auto target = modules.lookup(inst.getModuleName()))
          instances[target].push_back(inst);
    }
    return true;
  }

  void run(CircuitOp circuit) {
    for (auto &body : bodies) {
      for (auto port : body.module.getBodyBlock()->getArguments())
        resolve(port, true);
      for (auto w : body.wires)
        wire(w);
    }
    for (size_t i = 0; i < work.size(); ++i) {
      auto value = work[i];
      // Folding may commute the operation's operands and reorder the use list.
      for (auto *user : llvm::to_vector(value.getUsers())) {
        if (auto conn = dyn_cast<FConnectLike>(user)) {
          if (conn.getSrc() == value)
            follow(conn);
        } else
          fold(user);
      }
    }
    rewrite();

    // Before canonicalization remove dead name-only nodes so they cannot
    // rename a surviving expression. Preserve annotations and forceable nodes.
    mlir::parallelForEach(
        circuit.getContext(), circuit.getOps<FModuleOp>(), [](FModuleOp mod) {
          for (auto node : llvm::make_early_inc_range(mod.getOps<NodeOp>()))
            if (node->use_empty() && !node.isForceable() &&
                hasDroppableName(node) && !hasDontTouch(node.getResult()) &&
                AnnotationSet(node).empty())
              node.erase();
        });
  }
};
} // namespace propagation

class PropagatePortConstants final
    : public mlir::PassWrapper<PropagatePortConstants,
                               mlir::OperationPass<CircuitOp>> {
public:
  MLIR_DEFINE_EXPLICIT_INTERNAL_INLINE_TYPE_ID(PropagatePortConstants)
  void runOnOperation() override {
    auto circuit = getOperation();
    propagation::Solver solver;
    if (solver.collect(circuit)) {
      solver.run(circuit);
      return;
    }
    mlir::OpPassManager fallback(CircuitOp::getOperationName());
    fallback.addPass(createIMConstProp());
    if (failed(runPipeline(fallback, circuit)))
      signalPassFailure();
  }
};
} // namespace direct
