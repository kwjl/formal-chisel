// CIRCT firtool-1.166.1 pass sequence specialized to cold.Elaborate.
// The caller adds HW to SV lowering and export after this function.
#pragma once

#include "acyclic.h"
#include "dce.h"
#include "prepare.h"
#include "propagate.h"

#include "circt/Conversion/Passes.h"
#include "circt/Dialect/FIRRTL/FIRRTLOps.h"
#include "circt/Dialect/FIRRTL/Passes.h"
#include "circt/Dialect/HW/HWOps.h"
#include "circt/Dialect/HW/HWPasses.h"
#include "circt/Dialect/SV/SVAttributes.h"
#include "circt/Dialect/Verif/VerifPasses.h"
#include "circt/Firtool/Firtool.h"
#include "circt/Support/Passes.h"
#include "mlir/Pass/Pass.h"
#include "mlir/Pass/PassManager.h"
#include "mlir/Transforms/Passes.h"

namespace direct {
// Scalarization introduces a wire per field between an aggregate port and
// the logic using it. Once ExpandWhens resolves all drivers, contract only
// pure aliases of ports, registers and instance results. No expression is
// folded and every read keeps the same dependency, including feedback
// through instance ports. Leave wire chains and expressions to the usual
// canonicalizer so name selection stays unchanged.
class ForwardWires final
    : public mlir::PassWrapper<ForwardWires,
                               mlir::OperationPass<circt::firrtl::FModuleOp>> {
public:
  MLIR_DEFINE_EXPLICIT_INTERNAL_INLINE_TYPE_ID(ForwardWires)

  void runOnOperation() override {
    using namespace circt;
    using namespace circt::firrtl;
    auto mod = getOperation();
    for (auto wire : llvm::make_early_inc_range(mod.getOps<WireOp>())) {
      auto value = wire.getResult();
      if (!isa<IntType, ClockType, AsyncResetType, ResetType>(value.getType()) ||
          wire.isForceable() || !wire.getDomains().empty() ||
          !hasDroppableName(wire) || wire.getInnerSymAttr() ||
          !AnnotationSet(wire).empty() || sv::hasSVAttributes(wire))
        continue;
      auto driver = getSingleConnectUserOf(value);
      if (!driver || driver->getBlock() != mod.getBodyBlock())
        continue;
      auto source = driver.getSrc();
      if (source.getType() != value.getType())
        continue;
      // The write need not precede the reads in FIRRTL, but its source
      // must dominate every read after substitution.
      if (auto *op = source.getDefiningOp()) {
        if (!isa<InstanceOp, RegOp, RegResetOp>(op) ||
            !llvm::all_of(value.getUsers(), [&](Operation *user) {
              return op->getBlock() == user->getBlock() &&
                     op->isBeforeInBlock(user);
            }))
          continue;
      }
      driver.erase();
      value.replaceAllUsesWith(source);
      wire.erase();
    }
  }
};

// In storage-heavy leaves, many fields share one address or enable. Fold
// them together in the cleanup traversal after propagation and wire removal.
// Retain the original order for hierarchy and synchronous RAMs, where
// simplification can expose read/write opportunities before inference.
class EarlyCanonicalize final
    : public mlir::PassWrapper<EarlyCanonicalize,
                               mlir::OperationPass<circt::firrtl::FModuleOp>> {
public:
  MLIR_DEFINE_EXPLICIT_INTERNAL_INLINE_TYPE_ID(EarlyCanonicalize)

  void runOnOperation() override {
    using namespace circt::firrtl;
    auto mod = getOperation();
    bool leaf = true, memory = false, synchronous = false, singleEntry = false;
    unsigned registers = 0;
    for (auto &op : *mod.getBodyBlock()) {
      if (mlir::isa<InstanceOp>(op)) {
        leaf = false;
        break;
      }
      if (auto mem = mlir::dyn_cast<MemOp>(op)) {
        memory = true;
        synchronous |= mem.getReadLatency() != 0;
        singleEntry |= mem.getDepth() == 1;
      } else if (mlir::isa<RegOp>(op)) {
        ++registers;
      }
    }
    // Keep the single-entry queue shortcut. For register-only leaves,
    // amortize the later folding pass over a large bank of scalar fields.
    constexpr unsigned registerThreshold = 256;
    if (leaf && (singleEntry ||
                 (!synchronous && (memory || registers > registerThreshold)))) {
      markAllAnalysesPreserved();
      return;
    }
    mlir::OpPassManager pipeline(FModuleOp::getOperationName());
    pipeline.addPass(circt::createSimpleCanonicalizerPass());
    if (mlir::failed(runPipeline(pipeline, mod)))
      signalPassFailure();
  }
};
} // namespace direct

// The pinned generator uses no layers, classes, domains, probes or optional
// instances. Its annotations only inline modules, preserve wires and embed the
// plusarg reader. This lets us skip the corresponding feature-specific passes,
// metadata generation and hierarchical symbol cleanup. Benchmarks compare
// against the stock firtool pipeline to catch any change to these assumptions.
inline void populateBoomPipeline(mlir::PassManager &pm,
                                 const circt::firtool::FirtoolOptions &opt) {
  using namespace circt;
  using namespace circt::firrtl;

  auto &circuit = pm.nest<CircuitOp>();
  circuit.addPass(createCheckRecursiveInstantiation());
  circuit.addPass(createLowerFIRRTLAnnotations());
  circuit.addPass(createLowerSignatures());

  // Keep adjacent module-local transforms in one parallel traversal.
  auto &early = circuit.nest<FModuleOp>();
  early.addPass(mlir::createCSEPass());
  early.addPass(createPassiveWires());
  early.addPass(createDropName({opt.getPreserveMode()}));
  early.addPass(createLowerCHIRRTLPass());

  const bool sim =
      opt.isRandomEnabled(firtool::FirtoolOptions::RandomKind::Reg);
  if (sim) {
    direct::prepareTypes(circuit);
    circuit.addPass(createDedup());
  } else
    circuit.addPass(std::make_unique<direct::PrepareDedup>());
  circuit.nest<FModuleOp>().addPass(createFlattenMemory());
  circuit.addPass(createLowerFIRRTLTypes(
      {PreserveAggregate::None, PreserveAggregate::None}));

  auto &expand = circuit.nest<FModuleOp>();
  expand.addPass(createExpandWhens());
  expand.addPass(createSFCCompat());
  if (!sim)
    expand.addPass(std::make_unique<direct::ForwardWires>());
  if (sim)
    circuit.addPass(createCheckCombLoops());
  else
    circuit.addPass(std::make_unique<direct::CheckScalarLoops>());
  circuit.addPass(createInliner());

  auto &canonical = circuit.nest<FModuleOp>();
  if (sim) {
    canonical.addPass(createRandomizeRegisterInit());
    canonical.addPass(createSimpleCanonicalizerPass());
  } else {
    canonical.addPass(std::make_unique<direct::EarlyCanonicalize>());
  }
  canonical.addPass(createInferReadWrite());
  // Clean up local wires and redundant registers in the same parallel walk
  // before whole-circuit propagation. Random initialization needs the original
  // ordering so the simulator observes the same uninitialized registers.
  if (!sim) {
    canonical.addPass(createRegisterOptimizer());
    canonical.addPass(createEliminateWires());
  }
  if (sim)
    circuit.addPass(createIMConstProp());
  else
    circuit.addPass(std::make_unique<direct::PropagatePortConstants>());

  auto &cleanup = circuit.nest<FModuleOp>();
  if (sim)
    cleanup.addPass(createEliminateWires());
  cleanup.addPass(createSimpleCanonicalizerPass());
  if (sim)
    cleanup.addPass(createRegisterOptimizer());
  // Canonicalization can expose more constants at module boundaries.
  if (sim)
    circuit.addPass(createIMConstProp());
  else
    circuit.addPass(std::make_unique<direct::PropagatePortConstants>());
  // In release builds the final canonicalizer can consume the remaining
  // material from propagation after DCE. All aggregate connections have
  // already been lowered. Preserve the reference simulation sequence.
  if (sim)
    circuit.nest<FModuleOp>().addPass(createSimpleCanonicalizerPass());
  if (sim)
    circuit.addPass(createIMDeadCodeElim());
  else
    circuit.addPass(std::make_unique<direct::dce::IMDeadCodeElimPass>());
  auto &finish = circuit.nest<FModuleOp>();
  if (sim)
    finish.addPass(createMergeConnections());
  finish.addPass(createSimpleCanonicalizerPass());
  circuit.addPass(createBlackBoxReader());

  pm.addPass(createLowerFIRRTLToHWPass(opt.shouldEnableAnnotationWarning(),
                                       opt.getVerificationFlavor(),
                                       opt.shouldLowerToCore()));
  auto &modules = pm.nest<hw::HWModuleOp>();
  modules.addPass(mlir::createCSEPass());
  modules.addPass(createSimpleCanonicalizerPass());
  pm.addPass(hw::createVerifyInnerRefNamespace());
  pm.nest<hw::HWModuleOp>().addPass(verif::createVerifyClockedAssertLikePass());
}
