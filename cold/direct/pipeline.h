// CIRCT firtool-1.166.1 pass sequence specialized to cold.Elaborate.
// The caller adds HW to SV lowering and export after this function.
#pragma once

#include "circt/Conversion/Passes.h"
#include "circt/Dialect/FIRRTL/FIRRTLOps.h"
#include "circt/Dialect/FIRRTL/Passes.h"
#include "circt/Dialect/HW/HWOps.h"
#include "circt/Dialect/HW/HWPasses.h"
#include "circt/Dialect/Verif/VerifPasses.h"
#include "circt/Firtool/Firtool.h"
#include "circt/Support/Passes.h"
#include "mlir/Pass/PassManager.h"
#include "mlir/Transforms/Passes.h"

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

  circuit.addPass(createInferWidths());
  circuit.addPass(createInferResets());
  circuit.addPass(createDropConst());
  circuit.addPass(createDedup());
  circuit.nest<FModuleOp>().addPass(createFlattenMemory());
  circuit.addPass(createLowerFIRRTLTypes(
      {PreserveAggregate::None, PreserveAggregate::None}));

  auto &expand = circuit.nest<FModuleOp>();
  expand.addPass(createExpandWhens());
  expand.addPass(createSFCCompat());
  circuit.addPass(createCheckCombLoops());
  circuit.addPass(createInliner());

  auto &canonical = circuit.nest<FModuleOp>();
  if (opt.isRandomEnabled(firtool::FirtoolOptions::RandomKind::Reg))
    canonical.addPass(createRandomizeRegisterInit());
  canonical.addPass(createSimpleCanonicalizerPass());
  canonical.addPass(createInferReadWrite());
  circuit.addPass(createIMConstProp());

  auto &cleanup = circuit.nest<FModuleOp>();
  cleanup.addPass(createEliminateWires());
  cleanup.addPass(createSimpleCanonicalizerPass());
  cleanup.addPass(createRegisterOptimizer());
  // Register optimization exposes new constants between module boundaries.
  circuit.addPass(createIMConstProp());
  circuit.nest<FModuleOp>().addPass(createSimpleCanonicalizerPass());
  circuit.addPass(createIMDeadCodeElim());
  auto &finish = circuit.nest<FModuleOp>();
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
