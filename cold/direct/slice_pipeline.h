#include "circt/Conversion/MooreToCore.h"
#include "circt/Dialect/LLHD/LLHDPasses.h"
#include "circt/Dialect/Moore/MoorePasses.h"
#include "circt/Dialect/Seq/SeqPasses.h"
#include "circt/Transforms/Passes.h"
#include "mlir/Conversion/SCFToControlFlow/SCFToControlFlow.h"
#include "mlir/Transforms/Passes.h"

// The pinned SDK normally runs CSE and canonicalization three times
// before LLHD lowering. For loop-free selections, normalize expressions
// once before promoting references. Preserve the CSE after conversion:
// enabled registers can contain multiple probes of the same old value.
// Delay the next canonicalization until LLHD has removed control flow.
static void lowerSelectedMoore(mlir::PassManager &pm) {
  using namespace circt;
  pm.nestAny().addPass(mlir::createCanonicalizerPass());
  pm.addPass(moore::createVTablesPass());
  pm.addPass(mlir::createSymbolDCEPass());
  pm.nestAny().addPass(moore::createSimplifyRefsPass());
  pm.nest<moore::SVModuleOp>().addPass(mlir::createSROA());
  pm.nestAny().addPass(mlir::createMem2Reg());
  pm.addPass(createConvertMooreToCorePass());
  pm.nestAny().addPass(mlir::createCSEPass());
}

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
