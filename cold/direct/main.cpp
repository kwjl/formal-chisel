#include "boom_hw.h"
#include "pipeline.h"
#include "circt/Conversion/SeqToSV.h"
#include "circt/Dialect/SV/SVPasses.h"
#include "circt/Firtool/Firtool.h"
#include "circt/Dialect/HW/HWDialect.h"
#include "circt/Dialect/Seq/SeqDialect.h"
#include "circt/Dialect/Comb/CombDialect.h"
#include "circt/Dialect/Emit/EmitDialect.h"
#include "circt/Dialect/SV/SVDialect.h"
#include "circt/Dialect/LTL/LTLDialect.h"
#include "circt/Dialect/Debug/DebugDialect.h"
#include "circt/Dialect/OM/OMDialect.h"
#include "circt/Dialect/Sim/SimDialect.h"
#include "circt/Dialect/Verif/VerifDialect.h"
#include "circt/Support/LoweringOptions.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/Parallel.h"
#include "llvm/Support/ThreadPool.h"
#include "mlir/Support/Timing.h"
#include <chrono>

using namespace circt;
using namespace circt::firtool;

// Native synthesis only. Both FCB1 builders emit HW, Comb and Seq with
// ordinary clock edges. There are no clock gates, contracts, symbolic
// values, tests, sim or verif operations to lower. Match the pinned
// firtool release settings for registers, memories and SV cleanup.
static void populateNativeSV(mlir::PassManager &pm, const FirtoolOptions &opts) {
  LowerSeqToSVOptions regs;
  regs.disableRegRandomization = true;
  regs.disableMemRandomization = true;
  regs.emitSeparateAlwaysBlocks = opts.shouldEmitSeparateAlwaysBlocks();
  pm.addPass(createLowerSeqToSVPass(regs));
  seq::HWMemSimImplOptions memories;
  memories.disableRegRandomization = true;
  memories.disableMemRandomization = true;
  pm.addPass(seq::createHWMemSimImpl(memories));
  auto &post = pm.nest<hw::HWModuleOp>();
  // CSE has already run on the input graph. Combine duplicates from
  // sequential lowering and canonicalization in one subsequent walk.
  post.addPass(createSimpleCanonicalizerPass());
  post.addPass(mlir::createCSEPass());
  sv::HWCleanupOptions cleanup;
  cleanup.mergeAlwaysBlocks = !opts.shouldEmitSeparateAlwaysBlocks();
  post.addPass(sv::createHWCleanup(cleanup));
  pm.addPass(hw::createVerifyInnerRefNamespace());
}

int main(int argc, char **argv) {
  if (argc < 3) direct::fail("usage: direct events profile [--timing] [--separate-always]");
  StringRef profile(argv[2]), observations;
  bool sim = profile == "icarus" || profile == "hw-icarus";
  bool timing = false, separateAlways = false, dumpHW = false;
  bool graph = profile == "hw-graph" || profile == "hw-icarus";
  bool attemptHW = graph || profile == "hw" || profile == "auto";
  for (int i = 3; i < argc; ++i) {
    StringRef arg(argv[i]);
    if (arg == "--observe-map" && attemptHW && observations.empty() && i + 1 < argc)
      observations = argv[++i];
    else if (arg == "--timing" && !timing)
      timing = true;
    else if (arg == "--dump-hw" && attemptHW && !dumpHW)
      dumpHW = true;
    else if (arg == "--separate-always" && !separateAlways)
      separateAlways = true;
    else
      direct::fail("unexpected argument");
  }
  if (!sim && !attemptHW && profile != "fast" && profile != "stock" && profile != "release")
    direct::fail("unknown pipeline");
  auto strategy = llvm::hardware_concurrency(8);
  llvm::parallel::strategy = strategy;
  llvm::DefaultThreadPool pool(strategy);
  mlir::MLIRContext ctx(mlir::MLIRContext::Threading::DISABLED);
  ctx.setThreadPool(pool);
  if (attemptHW && !sim && profile != "auto")
    ctx.loadDialect<emit::EmitDialect, hw::HWDialect, comb::CombDialect,
                    seq::SeqDialect, sv::SVDialect>();
  else
    ctx.loadDialect<emit::EmitDialect, hw::HWDialect, comb::CombDialect,
                    seq::SeqDialect, om::OMDialect, sv::SVDialect,
                    verif::VerifDialect, ltl::LTLDialect, debug::DebugDialect,
                    sim::SimDialect>();

  using Clock = std::chrono::steady_clock;
  auto start = Clock::now();
  auto buf = llvm::MemoryBuffer::getFile(argv[1], false, false);
  if (!buf) direct::fail(buf.getError().message());
  StringRef top;
  unsigned shared = 0;
  mlir::ModuleOp mod;
  std::string fallback;
  direct::boom::Report graphReport;
  if (attemptHW) {
    try {
      auto data = (*buf)->getBuffer();
      direct::Reader header{data};
      if (header.take(4) != "FCB1") direct::fail("expected FCB1");
      graph |= header.str() == "BoomTile";
      if (!graph && !observations.empty()) direct::fail("observations require the graph backend");
      mod = graph ? direct::boom::construct(ctx, data, top, graphReport, sim, observations)
                  : direct::native::construct(ctx, data, top);
      profile = "hw";
      if (graph) shared = graphReport.shared;
      if (dumpHW) mod.print(llvm::errs());
    } catch (const direct::native::Unsupported &e) {
      if (profile != "auto") direct::fail("native HW unsupported: " + e.why);
      fallback = e.why;
      profile = "fast";
    }
  }
  if (!mod) {
    ctx.loadDialect<chirrtl::CHIRRTLDialect, firrtl::FIRRTLDialect>();
    mod = direct::construct(ctx, (*buf)->getBuffer(), top, profile == "fast", shared);
  }
  if (profile == "hw") {
    // The FCB1 readers and their StringRefs are gone. Native MLIR owns
    // its interned attributes, and the report owns any inline Verilog.
    // Release the mapped event stream before Seq lowering and SV export.
    top = {};
    buf.get().reset();
  }
  auto built = Clock::now();
  // Native builders use UnknownLoc throughout and create no debug IR.
  const bool nativeSynthesis = profile == "hw" && !sim;
  FirtoolOptions opts;
  opts.setOutputFilename(".").setBuildMode(FirtoolOptions::BuildModeRelease)
      .setStripDebugInfo(!nativeSynthesis).setStripFirDebugInfo(false);
  if (separateAlways)
    opts.setEmitSeparateAlwaysBlocks(true);
  LoweringOptions lowering;
  lowering.disallowPortDeclSharing = true;
  if (sim) {
    opts.setVerificationFlavor(firrtl::VerificationFlavor::IfElseFatal);
    lowering.parse("disallowLocalVariables,disallowPackedArrays,svVarDeclStyle=reg,noAlwaysComb",
                   [](auto error) { direct::fail(error); });
  } else {
    opts.mergeDisableRandom(FirtoolOptions::RandomKind::All);
  }
  lowering.setAsAttribute(mod);
  mlir::PassManager pm(&ctx);
  pm.enableVerifier(profile == "release" || profile == "hw");
  mlir::DefaultTimingManager tm;
  tm.setEnabled(timing);
  auto scope = tm.getRootScope();
  if (timing) pm.enableTiming(scope);
  if (profile == "hw") {
    pm.nest<hw::HWModuleOp>().addPass(mlir::createCSEPass());
  } else if (profile == "fast" || sim)
    populateBoomPipeline(pm, opts);
  else if (failed(populatePreprocessTransforms(pm, opts)) ||
      failed(populateCHIRRTLToLowFIRRTL(pm, opts)) ||
      failed(populateLowFIRRTLToHW(pm, opts, top)))
    direct::fail("invalid FIRRTL pipeline");
  if (nativeSynthesis)
    populateNativeSV(pm, opts);
  else if (failed(populateHWToSV(pm, opts)))
    direct::fail("invalid HW pipeline");
  if (failed(populateExportSplitVerilog(pm, opts, ".")) ||
      failed(pm.run(mod)))
    direct::fail("lowering failed");
  if (graph && profile == "hw") graphReport.publish();
  auto done = Clock::now();
  if (timing) { scope.stop(); tm.print(); }
  auto ms = [](auto d) { return std::chrono::duration<double, std::milli>(d).count(); };
  llvm::outs() << "{\"mlir_ms\":" << ms(built - start)
               << ",\"passes_ms\":" << ms(done - built)
               << ",\"shared_modules\":" << shared;
  if (attemptHW)
    llvm::outs() << ",\"backend\":" << llvm::json::Value(profile)
                 << ",\"fallback\":" << llvm::json::Value(fallback);
  if (graph && profile == "hw")
    llvm::outs() << ",\"synthesis_only\":true,\"simulation_assertions\":" << graphReport.assertions
                 << ",\"simulation_prints\":" << graphReport.prints
                 << ",\"inline_hints\":" << graphReport.inliningHints;
  llvm::outs() << "}\n";
  llvm::outs().flush();
  // This single-shot compiler can reclaim the entire context at process exit.
  std::exit(0);
}
