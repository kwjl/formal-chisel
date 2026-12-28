#include "interpreter.h"

namespace native::upstream {
void buildUnits(Program &p, const Tree &tree, const Value &core) {
  auto xlen = core.at("xLen").asInt();
  int n = core.at("nBreakpoints").asInt();
  auto va = 12 + (xlen == 32 ? 10 : 9) * core.at("pgLevels").asInt();
  auto extended = va + (va < xlen);
  auto imul = core.at("imulLatency").asInt();
  auto dfma = core.at("fpu").at("dfmaLatency").asInt();
  auto fwidth = core.at("fpu").at("fLen").asInt() + 1;
  Scala fpConstants(readSource(tree.rocket / "tile/FPU.scala"));
  fpConstants.seek("object FPConstants");
  fpConstants.seek("val RM_SZ =");
  auto rm = std::stoi(fpConstants.next());
  auto source = tree.boom / "exu/execution-units/functional-unit.scala";

  // Import the already elaborated child signatures. The shared Scala
  // interpreter evaluates the original module and all base initializers.
  LinkContext links;
  links.types["BrUpdateInfo"] = {"BrUpdateInfo", {}};
  links.types["FuncUnitReq"] = {"FuncUnitReq", {xlen}};
  links.types["ExeUnitResp"] = {"ExeUnitResp_2", {xlen}};
  links.modules["PipelinedMultiplier"] = {"PipelinedMultiplier", {xlen, imul}};
  links.modules["BranchKillablePipeline"] = {"BranchKillablePipeline",
                                             {string("FuncUnitReq"), imul}};
  buildLinked(p, source, "PipelinedMulUnit",
              {{"numStages", imul}, {"xLen", xlen}, {"dataWidth", xlen}},
              links);
  links.types["FuncUnitReq"] = {"FuncUnitReq_2", {fwidth}};
  links.types["ExeUnitResp"] = {"ExeUnitResp", {fwidth}};
  links.modules.erase("PipelinedMultiplier");
  links.modules["FPU"] = {"FPU", {}};
  links.modules["BranchKillablePipeline"] = {"BranchKillablePipeline_Variant3",
                                             {string("FuncUnitReq_2"), dfma}};
  buildLinked(p, source, "FPUUnit",
              {{"tile.TileKey.core.fpu.get.dfmaLatency", dfma},
               {"tile.FPConstants.RM_SZ", rm}},
              links);

  links = {};
  links.traits = {"HasBoomFrontendParameters"};
  buildLinked(p, tree.boom / "ifu/bpd/local.scala",
              "NullLocalBranchPredictorBank",
              {{"vaddrBitsExtended", extended},
               {"localHistoryLength", core.at("localHistoryLength").asInt()}},
              links);

  links = {};
  links.types = {{"ClientMetadata", {"ClientMetadata", {}}},
                 {"BoomDCacheReq", {"BoomDCacheReq", {}}}};
  // Bind an opaque implicit edge. The null generator never inspects its
  // properties.
  links.implicits = {"edge"};
  buildLinked(p, tree.boom / "lsu/prefetcher.scala", "NullPrefetcher",
              {{"coreMaxAddrBits", extended}}, links);
  require(n == 0, "active breakpoints require additional comparators");
  links = {};
  links.types = {{"MStatus", {"MStatus", {}}},
                 {"BP", {"BP", {}}},
                 {"BPWatch", {"BPWatch_2", {1}}}};
  buildLinked(p, tree.rocket / "rocket/Breakpoint.scala", "BreakpointUnit",
              {{"n", n},
               {"vaddrBits", va},
               {"coreParams.mcontextWidth", core.at("mcontextWidth").asInt()},
               {"coreParams.scontextWidth", core.at("scontextWidth").asInt()}},
              links);
}
} // namespace native::upstream
