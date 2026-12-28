#pragma once
#include "interpreter.h"

namespace native::upstream {
void buildUnitLeaves(Program &, const Tree &, const Value &core);

// Both tiles instantiate the same upstream generators. Link only the
// external types, so methods on classes in the source file stay executable.
inline void breakpointUnit(Program &p, const Tree &tree, const Value &core) {
  int xlen = core.at("xLen").asInt();
  auto va = 12 + (xlen == 32 ? 10 : 9) * core.at("pgLevels").asInt();
  LinkContext links;
  links.types["MStatus"] = {"MStatus", {}};
  links.sourceNames = true;
  buildLinked(p, tree.rocket / "rocket/Breakpoint.scala", "BreakpointUnit",
              {{"n", core.at("nBreakpoints").asInt()},
               {"xLen", xlen},
               {"vaddrBits", va},
               {"coreParams.useBPWatch", core.at("useBPWatch").asBool()},
               {"coreParams.mcontextWidth", core.at("mcontextWidth").asInt()},
               {"coreParams.scontextWidth", core.at("scontextWidth").asInt()}},
              links);
}

inline void hellaArbiter(Program &p, const Tree &tree, int clients) {
  LinkContext links;
  links.types["HellaCacheIO"] = {"HellaCacheIO", {}};
  links.optionalFields["HellaCacheIO"] = {"uncached_resp"};
  links.sourceNames = true;
  buildLinked(p, tree.rocket / "rocket/HellaCacheArbiter.scala",
              "HellaCacheArbiter", {{"n", clients}}, links);
}
} // namespace native::upstream
