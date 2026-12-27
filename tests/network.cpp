#include "network.h"
#include <iostream>
#include <numeric>

namespace {
using namespace native;
using namespace native::upstream;

void test(const fs::path &sources) {
  Tree tree(sources);
  const auto tile = readSource(tree.boom / "common/tile.scala"),
             i = readSource(tree.boom / "ifu/icache.scala"),
             d = readSource(tree.boom / "lsu/dcache.scala");
  diplomacy::Parameters params;
  params.tileIds.resize(64);
  std::iota(params.tileIds.begin(), params.tileIds.end(), 0);
  params.tileScala = tile;
  params.icacheScala = i;
  params.dcacheScala = d;
  const auto b = diplomacy::negotiate(
      readSource("cold/src/main/scala/Elaborate.scala"), params);
  auto config = meta::evaluate(sources, "new WithNLargeBooms(64)");
  auto tileParams = config.tiles.at(0).at("tileParams");

  // Standalone network construction has no linked module implementations.
  Program p;
  auto bundles = readSource("cold/boom/Bundles.nch");
  program_detail::loadBundles(program_detail::lines(bundles), p.bundles);
  std::set<string> keys;
  bufferClasses(keys, b);
  for (auto &k : keys)
    p.classes[k].name = k;
  buildBuffers(p, tree, b);
  keys.clear();
  networkClasses(keys, b);
  require(keys.size() == 7, "missing network classes");
  for (auto &k : keys)
    p.classes[k].name = k;
  auto blank = p;
  buildNetwork(p, tree, b, tileParams);
  for (auto &k : keys) {
    const auto &cls = p.classes.at(k);
    require(!cls.ports.empty() && !cls.body.empty(),
            "missing network implementation " + k);
  }

  auto contains = [&](const string &key, const string &statement) {
    auto &body = p.classes.at(key).body;
    require(std::find(body.begin(), body.end(), statement) != body.end(),
            "missing " + statement);
  };
  contains("BundleBridgeNexus_TraceAux", "defaultWireOpt.enable := 0.U(1.W)");
  contains("TLWidthWidget16", "anonOut.e.valid := anonIn.e.valid");
  contains("TLWidthWidget16_Variant2", "_WIRE_11.valid := 0.U(1.W)");
  string master = "TLXbar_MasterXbar_BoomTile_i2_o1_" + b.shortName();
  contains(master,
           "val _in_1_a_bits_source_T = or(anonIn_1.a.bits.source,8.U(4.W))");
  contains(master, "anonIn_1.d.bits.source := 0.U(1.W)");
  contains(master, "state := muxState");

  auto reject = [](auto fn, const string &reason) {
    try {
      fn();
    } catch (const std::runtime_error &error) {
      require(string(error.what()).find(reason) != string::npos, error.what());
      return;
    }
    throw std::runtime_error("accepted invalid network, expected " + reason);
  };
  auto bad = b;
  for (auto &edge : bad.edges)
    if (edge.sink == "widget")
      edge.beatBytes /= 2;
  reject([&] { networkClasses(keys, bad); }, "equal-width TLWidthWidget");
  bad = b;
  for (auto &edge : bad.edges)
    if (edge.source == "buffer_2")
      edge.sinkPort = 0;
  reject(
      [&] {
        auto q = blank;
        buildNetwork(q, tree, bad, tileParams);
      },
      "crossbar port");
  tileParams.fields.at("core").fields.at("nBreakpoints") = Value::integer(1);
  reject([&] { buildNetwork(blank, tree, b, tileParams); }, "no watchpoints");
}
} // namespace
int main(int argc, char **argv) {
  try {
    test(argc > 1 ? argv[1] : ".tools/upstream");
    std::cout << "native BOOM network checks passed\n";
  } catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 1;
  }
}
