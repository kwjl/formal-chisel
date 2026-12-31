#include "circt/Dialect/LLHD/LLHDPasses.h"
#include "circt/Dialect/Seq/SeqPasses.h"
#include "circt/Transforms/Passes.h"
#include "mlir/Conversion/SCFToControlFlow/SCFToControlFlow.h"
#include "mlir/Transforms/Passes.h"

// CIRCT's LLHD lowering for the pinned SDK, specialized for typed slices.
// CSE immediately after control-flow removal can dominate a large LSU.
// Canonicalize the newly expanded branches first, then deduplicate once
// the drive and register passes have reduced them. Retain the final CSE.
static void lowerSlices(mlir::PassManager &pm, bool detectMemories,
                        bool loopFreeClosure) {
  using namespace circt;
  auto cleanup = [](mlir::OpPassManager &nest) {
    nest.addPass(mlir::createCSEPass());
    nest.addPass(mlir::createCanonicalizerPass());
  };
  pm.nest<hw::HWModuleOp>().addPass(llhd::createWrapProceduralOpsPass());
  pm.addPass(mlir::createSCFToControlFlowPass());
  pm.addPass(llhd::createInlineCallsPass());
  pm.addPass(mlir::createSymbolDCEPass());
  auto &m = pm.nest<hw::HWModuleOp>();
  m.addPass(llhd::createMem2RegPass());
  m.addPass(llhd::createHoistSignalsPass());
  m.addPass(llhd::createHoistNetsPass());
  m.addPass(llhd::createDeseqPass());
  m.addPass(llhd::createLowerProcessesPass());
  // For loop-free, module-selected RTL, defer both cleanups around
  // unrolling to the canonicalizer after control-flow removal. Keep
  // unrolling itself so all inputs still use the same LLHD transforms.
  if (!loopFreeClosure)
    cleanup(m);
  m.addPass(llhd::createUnrollLoopsPass());
  if (!loopFreeClosure)
    cleanup(m);
  m.addPass(llhd::createRemoveControlFlowPass());
  m.addPass(mlir::createCanonicalizerPass());
  m.addPass(circt::createMapArithToCombPass(true));
  m.addPass(llhd::createCombineDrivesPass());
  m.addPass(llhd::createSig2RegPass());
  cleanup(m);
  if (detectMemories) {
    m.addPass(seq::createRegOfVecToMem());
    // Clock inference is followed by a final CSE and canonicalization.
    if (!loopFreeClosure)
      cleanup(m);
  }
  pm.addPass(seq::createInferClockPorts());
  cleanup(pm.nestAny());
}
