#include "queue.h"

namespace native::upstream {
void QueueSites::add(Program &p, const string &key, const string &payload,
                     const string &decoupled, unsigned depth, bool pipe,
                     bool flow) {
  require(depth >= 1 && depth <= 65536, "Queue requires a depth in [1,65536]");
  program_detail::RecordBuilder channel;
  auto bit = parseType("U1", p.bundles);
  channel.append("ready", true, bit);
  channel.append("valid", false, bit);
  channel.append("bits", false, parseType(payload, p.bundles));
  require(aggregate(p, decoupled).encoded ==
              std::move(channel).finish(decoupled).encoded,
          "expected DecoupledIO of " + payload);
  LinkedClass spec{key, {payload, int(depth), int(pipe), int(flow)}};
  auto [it, added] = sites.try_emplace(key, spec);
  require(added || it->second.arguments == spec.arguments,
          "inconsistent Queue specialization " + key);
}

void QueueSites::elaborate(Program &p, const Tree &tree,
                           bool splitWrites) const {
  vector<LinkedClass> inputs;
  for (const auto &[key, spec] : sites)
    inputs.push_back(spec);
  auto util = tree.chisel / "util";
  buildTemplates(p, util / "Decoupled.scala", "Queue", inputs,
                 {util / "Counter.scala"}, splitWrites);
  for (const auto &[key, _] : sites)
    p.classes.at(key).base = key.substr(0, key.find("_Variant"));
}
} // namespace native::upstream
