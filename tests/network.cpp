#include "network.h"
#include <chrono>
#include <fstream>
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
  auto bufferDecl = p;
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

  // Modify only a coherent channel in the actual widget implementation.
  // The non-coherent port must continue to evaluate its own Scala branch.
  struct Scratch {
    fs::path dir =
        fs::temp_directory_path() /
        ("fc-network-" +
         to_string(
             std::chrono::steady_clock::now().time_since_epoch().count()));
    ~Scratch() { fs::remove_all(dir); }
  } scratch;
  Tree edited = tree;
  edited.rocket = scratch.dir / "rocket";
  edited.chisel = scratch.dir / "chisel";
  auto copy = [](const fs::path &source, const fs::path &target,
                 const string &file) {
    fs::create_directories((target / file).parent_path());
    fs::copy_file(source / file, target / file);
  };
  for (auto file :
       {"tilelink/WidthWidget.scala", "tilelink/Xbar.scala",
        "tilelink/Arbiter.scala", "tilelink/Edges.scala",
        "tilelink/Parameters.scala", "tilelink/Bundles.scala",
        "tilelink/Buffer.scala", "diplomacy/Parameters.scala",
        "subsystem/HierarchicalElement.scala", "tile/BaseTile.scala"})
    copy(tree.rocket, edited.rocket, file);
  for (auto file : {"util/Decoupled.scala", "util/Counter.scala"})
    copy(tree.chisel, edited.chisel, file);
  auto change = [](const fs::path &file, string from, string to) {
    auto source = readSource(file);
    auto at = source.find(from);
    require(at != string::npos, "missing source mutation target " + from);
    source.replace(at, from.size(), to);
    std::ofstream(file) << source;
  };
  change(edited.rocket / "tilelink/WidthWidget.scala",
         "out.e.valid := in.e.valid", "out.e.valid := !in.e.valid");
  auto changed = blank;
  buildNetwork(changed, edited, b, tileParams);
  auto differs = [&](const string &key) {
    return changed.classes.at(key).body != p.classes.at(key).body;
  };
  require(differs("TLWidthWidget16") && !differs("TLWidthWidget16_Variant2"),
          "width widget did not follow negotiated coherence");
  // Queue.apply executes through BufferParams.apply only on buffered edges.
  change(edited.chisel / "util/Decoupled.scala", "q.io.enq.valid := enq.valid",
         "q.io.enq.valid := !enq.valid");
  changed = bufferDecl;
  buildBuffers(changed, edited, b);
  string buffer = "TLBuffer_" + b.shortName();
  require(differs(buffer) && !differs(buffer + "_Variant2"),
          "Queue.apply change did not propagate through TLBuffer");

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
