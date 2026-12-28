#pragma once

#include "interpreter.h"

namespace native::upstream {
// Bind both ends of a negotiated TileLink adapter to the Scala node. The
// manager capability and client probe capability are independent inputs.
inline BoundNode adapterNode(const Boundary &b, const diplomacy::Edge &in,
                             const diplomacy::Edge &out, const string &base,
                             DiplomacyContext &context) {
  const bool acquire =
      std::any_of(b.regions.begin(), b.regions.end(),
                  [](const auto &region) { return region.acquireB.max > 0; });
  auto bind = [&](const diplomacy::Edge &e, string wire) {
    if (!e.hasBCE) {
      for (char letter : string("BCE"))
        context.zeroDefaults[wire + "." + char(letter - 'A' + 'a')] =
            "Decoupled_TLBundle" + string(1, letter) + "_" + e.shortName();
    }
    return BoundEdge{wire,
                     "Bus_" + e.shortName(),
                     {{"manager.beatBytes", int(e.beatBytes)},
                      {"manager.minLatency", int(e.minLatency)},
                      {"client.endSourceId", int(e.endSourceId)},
                      {"client.anySupportProbe", e.probeBytes != 0},
                      {"manager.anySupportAcquireB", acquire}}};
  };
  return {{bind(in, base + "In")}, {bind(out, base + "Out")}};
}

// Build after buildBuffers, which materializes channel and payload types
// for all negotiated widths.
// Generate the shared interrupt, bundle bridge and equal-width adapter
// classes and the master crossbar. Wider external adapters link separately.
void buildSignalBridges(Program &, const Tree &, const Boundary &);
void buildLocalNetwork(Program &, const Tree &, const Boundary &, const Value &,
                       const std::string &tile, const std::string &extraXbar);
void buildLinkedBuffers(Program &, const Tree &, const Boundary &,
                        const std::map<string, string> &buses);
void networkClasses(std::set<string> &, const Boundary &);
void buildNetwork(Program &, const Tree &, const Boundary &,
                  const Value &tileParams);
} // namespace native::upstream
