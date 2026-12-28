// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Includes adaptation of implicit truncation handling from CIRCT firtool-1.166.1.
// Solve FIRRTL widths on the constraint-carrying slice of an FCB1 design.
// The full circuit goes through verification, reset inference and lowering.
// The stock solver runs on a private copy so failure or an unsupported shape
// can always restart on the unmodified circuit, including its diagnostics.
#pragma once
#include "circt/Dialect/FIRRTL/FIRRTLOps.h"
#include "circt/Dialect/FIRRTL/Passes.h"
#include "mlir/IR/Diagnostics.h"
#include "mlir/IR/IRMapping.h"
#include "mlir/IR/OwningOpRef.h"
#include "mlir/Pass/PassManager.h"
#include <atomic>

namespace direct {
class WidthSlice final
    : public mlir::PassWrapper<WidthSlice,
                               mlir::OperationPass<circt::firrtl::CircuitOp>> {
public:
  MLIR_DEFINE_EXPLICIT_INTERNAL_INLINE_TYPE_ID(WidthSlice)

  static bool unknown(mlir::Type type) {
    auto t = mlir::dyn_cast<circt::firrtl::FIRRTLBaseType>(type);
    return t && t.hasUninferredWidth();
  }

  struct Work {
    circt::firrtl::FModuleOp mod, slice;
    llvm::SmallVector<std::pair<mlir::Value, mlir::Value>> solved;
    llvm::SmallVector<circt::firrtl::ConnectOp> connects;
    bool fallback = false;

    // InferWidths inserts implicit truncations on connections whose result
    // widths become known. Recreate those in the real block, with its actual
    // SSA source. Preserve sign and use the same folds as CIRCT 1.166.1.
    // See InferenceTypeUpdate::updateOperation in
    // lib/Dialect/FIRRTL/Transforms/InferWidths.cpp (LICENSE.circt).
    void apply() {
      using namespace circt;
      using namespace circt::firrtl;
      for (auto [orig, res] : solved)
        orig.setType(res.getType());
      mod.setPortTypesAttr(slice.getPortTypesAttr());
      for (auto con : connects) {
        auto lhsType = dyn_cast<FIRRTLBaseType>(con.getDest().getType());
        auto rhsType = dyn_cast<FIRRTLBaseType>(con.getSrc().getType());
        if (!lhsType || !rhsType)
          continue;
        auto lw = lhsType.getBitWidthOrSentinel(),
             rw = rhsType.getBitWidthOrSentinel();
        if (lw >= 0 && rw > lw) {
          OpBuilder b(con);
          Value t =
              b.createOrFold<TailPrimOp>(con.getLoc(), con.getSrc(), rw - lw);
          if (isa<SIntType>(rhsType))
            t = b.createOrFold<AsSIntPrimOp>(con.getLoc(), lhsType, t);
          con->replaceUsesOfWith(con.getSrc(), t);
        }
      }
    }

    void build() {
      using namespace circt;
      using namespace circt::firrtl;
      mlir::IRMapping map;
      auto *block = new Block;
      slice->getRegion(0).push_back(block);
      OpBuilder b(mod.getContext());
      b.setInsertionPointToEnd(block);
      for (auto arg : mod.getArguments()) {
        auto copy = block->addArgument(arg.getType(), arg.getLoc());
        map.map(arg, copy);
        if (unknown(arg.getType()))
          solved.emplace_back(arg, copy);
      }
      auto empty = b.getArrayAttr({});

      mod.getBodyBlock()->walk([&](Operation *op) {
        if (fallback)
          return;

        // FCB1 cannot encode properties, refs, intrinsic cells, classes or
        // domains. In the remaining dialect the only constraints on known
        // results come from connects, attaches and mux selectors. Walk into
        // both When branches since widths ignore conditional execution.
        bool select = llvm::any_of(op->getResultTypes(), unknown);
        if (!select &&
            isa<ConnectOp, MatchingConnectOp, MuxPrimOp, AttachOp>(op))
          select = llvm::any_of(op->getOperandTypes(), unknown);
        if (!select) {
          // emitConnect usually already truncates a fully known RHS. If
          // an earlier transform created a new one, let CIRCT decide.
          if (auto con = dyn_cast<ConnectOp>(op)) {
            auto dst = dyn_cast<FIRRTLBaseType>(con.getDest().getType());
            auto src = dyn_cast<FIRRTLBaseType>(con.getSrc().getType());
            if (dst && src && dst.getBitWidthOrSentinel() >= 0 &&
                src.getBitWidthOrSentinel() > dst.getBitWidthOrSentinel())
              fallback = true;
          }
          return;
        }
        // Unsized constants also need changes to their APInt attributes.
        if (op->getNumRegions() || isa<ConstantOp>(op)) {
          fallback = true;
          return;
        }
        // A concrete operand contributes only its type to the solver.
        // Fabricate a private SSA value for each missing producer. Never
        // allow cloning to link the analysis graph to an original use-list.
        for (auto val : op->getOperands()) {
          if (map.contains(val))
            continue;
          auto ty = dyn_cast<FIRRTLBaseType>(val.getType());
          if (!ty || ty.hasUninferredWidth()) {
            fallback = true;
            return;
          }
          auto v =
              WireOp::create(b, val.getLoc(), ty, b.getStringAttr(""),
                             NameKindEnum::DroppableName, empty, StringAttr{});
          map.map(val, v.getResult());
        }
        auto *copy = b.clone(*op, map);
        for (auto [lhs, rhs] : llvm::zip(op->getResults(), copy->getResults()))
          if (unknown(lhs.getType()))
            solved.emplace_back(lhs, rhs);
        if (auto c = dyn_cast<ConnectOp>(op))
          connects.push_back(c);
      });
    }
  };

  void full() {
    mlir::OpPassManager pm(circt::firrtl::CircuitOp::getOperationName());
    pm.addPass(circt::firrtl::createInferWidths());
    if (failed(runPipeline(pm, getOperation())))
      signalPassFailure();
  }

  void runOnOperation() override {
    using namespace circt;
    using namespace circt::firrtl;
    auto circuit = getOperation();
    auto *ctx = circuit.getContext();
    mlir::OwningOpRef<mlir::ModuleOp> owner(
        mlir::ModuleOp::create(circuit.getLoc()));
    OpBuilder b(ctx);
    b.setInsertionPointToStart(owner->getBody());
    auto slice = CircuitOp::create(b, circuit.getLoc(),
                                   b.getStringAttr(circuit.getName()));
    auto cb = slice.getBodyBuilder();
    SmallVector<Work, 0> work;
    for (auto &op : *circuit.getBodyBlock()) {
      if (auto mod = dyn_cast<FModuleOp>(op)) {
        auto shell = mod.cloneWithoutRegions();
        cb.insert(shell);
        work.push_back(Work{mod, shell});
      } else if (isa<FExtModuleOp>(op))
        cb.clone(op);
      else
        return full();
    }
    mlir::parallelForEach(ctx, work, [](Work &w) { w.build(); });
    for (auto &job : work)
      if (job.fallback)
        return full();

    // Verify the private graph too. If it is invalid or the solver has
    // diagnostics, rerun on the original graph for exact source context.
    bool solved = false;
    {
      std::atomic<bool> diagnosed = false;
      mlir::ScopedDiagnosticHandler capture(ctx, [&](mlir::Diagnostic &) {
        diagnosed = true;
        return mlir::success();
      });
      mlir::PassManager pm(ctx);
      pm.enableVerifier(true);
      pm.nest<CircuitOp>().addPass(createInferWidths());
      solved = succeeded(pm.run(*owner)) && !diagnosed;
    }
    if (!solved)
      return full();
    for (auto &job : work)
      job.apply();
  }
};
} // namespace direct
