#include "shuttle.h"
#include "config.h"
#include "diplomacy.h"
#include "interpreter.h"
#include "library.h"
#include <fstream>

namespace native::shuttle {
namespace {
using namespace upstream;

Boundary negotiate(const fs::path &scala, const Config &config,
                   const Value &tile) {
  using namespace diplomacy;
  auto &ic = tile.at("icache");
  auto &dc = tile.at("dcache");
  Parameters p;
  p.beatBytes = config.beatBytes;
  p.hartIdBits = config.hartBits;
  p.blockBytes = config.cacheBlockBytes;
  p.fetchBytes = ic.at("fetchBytes").asInt();
  p.prefetch = ic.at("prefetch").asBool();
  p.nMSHRs = dc.at("nMSHRs").asInt();
  p.nMMIOs = dc.at("nMMIOs").asInt();
  p.dcacheRowBits = dc.at("rowBits").asInt();
  auto i = readSource(scala / "ifu/ICache.scala");
  auto d = readSource(scala / "dmem/DCache.scala");
  p.icacheScala = i;
  p.dcacheScala = d;
  Graph graph;
  addCacheClients(graph, p, "ShuttleICache", "ShuttleDCache");
  graph.crossbar("tlMasterXbar.node");
  graph.adapter("tlOtherMastersNode");
  graph.adapter("masterNode");
  Boundary b;
  Transfer block{64, 64}, access{1, 64}, io{1, 4096};
  b.regions = {{0x80000000, 0x7fffffff, "TRACKED", true, block, block, access,
                access, access, -1},
               {0, 0x7fffffff, "UNCACHED", true, {}, {}, io, io, io, 0}};
  graph.manager("manager", {{b.regions, p.beatBytes, 16, 1}});

  // For these configurations the TCM adapters are TLEphemeralNodes.
  require(tile.at("tcm").type == "None" && tile.at("sgtcm").type == "None" &&
              tile.at("core").at("vector").type == "None",
          "unsupported Shuttle accelerator");
  Scala t(readSource(scala / "common/Tile.scala"));
  string bindings;
  for (auto member : {"val frontend = LazyModule", "val dcache = LazyModule"}) {
    t.seek(member);
    t.seek("(tlMasterXbar.node");
    auto buffer = t.before(":= tcmAdjusterNode");
    t.expect(":= tcmAdjusterNode(shuttleParams.tcm) := "
             "tcmAdjusterNode(shuttleParams.sgtcm)");
    auto widget = t.before(") :=");
    t.expect(") :=");
    auto master = t.ref();
    t.expect(")");
    bindings +=
        "tlMasterXbar.node " + buffer + " " + widget + ") := " + master + "\n";
  }
  t.seek("DisableMonitors { implicit p => (tlOtherMastersNode");
  bindings += "tlOtherMastersNode " + t.before(") }") + "\n";
  t.expect(") }");
  t.expect("masterNode :=* tlOtherMastersNode");
  bindings += "masterNode :=* tlOtherMastersNode\n";
  bindings += "manager := TLBuffer(BufferParams.none) :=* masterNode";
  Environment env;
  env.parameters = {
      {"tileParams.icache.get.fetchBytes", p.fetchBytes},
      {"tileParams.dcache.get.rowBits", p.dcacheRowBits},
      {"shuttleParams.tileBeatBytes", tile.at("tileBeatBytes").asInt()}};
  elaborate(graph, bindings, env);
  b.edges = graph.resolve();
  static_cast<Bundle &>(b) = b.from("masterNode");
  b.hartIdBits = p.hartIdBits;
  b.resetVectorBits = 32;
  b.interrupts = {1, 2, 1, 1};
  b.interruptBits = 5;
  b.requireManagers();
  require(b.shortName() == "a32d128s4k4z4c" && b.endSourceId == 9 &&
              b.from("frontend.masterNode").shortName() == "a32d64s1k4z4u" &&
              b.from("dcache.node").shortName() == "a32d64s3k4z4c" &&
              b.from("buffer").sourceOffset == 8 &&
              b.from("buffer_1").sourceOffset == 0 &&
              b.from("tlMasterXbar.node").shortName() == "a32d64s4k4z4c",
          "Shuttle TileLink geometry mismatch");
  return b;
}
} // namespace

Program build(const fs::path &sources, const fs::path &dir, unsigned width,
              const fs::path &report) {
  using namespace upstream;
  auto c =
      meta::evaluate(sources, "new WithNShuttleCores(1," + to_string(width) +
                                  ") ++ new WithoutTLMonitors");
  auto &tile = c.tiles.at(0).at("tileParams");
  auto &core = tile.at("core");
  require(
      (width == 2 || width == 3) && c.tiles.size() == 1 && c.hartBits == 10 &&
          !c.monitorsEnabled && core.at("retireWidth").asInt() == int(width) &&
          core.at("fetchWidth").asInt() == 4 && core.at("xLen").asInt() == 64,
      "unsupported Shuttle core configuration");
  auto shuttle = sources / "shuttle/src/main/scala";
  auto b = negotiate(shuttle, c, tile);
  auto &dc = tile.at("dcache");
  auto &dcp = tile.at("dcacheParams");
  auto nb = dcp.at("nBanks").asInt();
  auto replay = dcp.at("replayQueueSize").asInt();
  auto mshr = dc.at("nMSHRs").asInt();
  auto mmio = dc.at("nMMIOs").asInt();
  require(dc.at("nSets").asInt() == 64 && dc.at("nWays").asInt() == 4 &&
              dc.at("rowBits").asInt() == 64 &&
              dc.at("blockBytes").asInt() == 64 && nb == 4 && replay == 6 &&
              mshr == 4 && mmio == 1 &&
              tile.at("icache").at("nSets").asInt() == 64 &&
              tile.at("icache").at("nWays").asInt() == 8 &&
              !tile.at("boundaryBuffers").asBool(),
          "unsupported Shuttle memory geometry");
  Tree tree(sources);
  vector<LinkedClass> arb, queues;
  auto arbiter = [&](int n, string ty) {
    auto key = "Arbiter" + to_string(n) + "_" + ty;
    arb.push_back({key, {ty == "Bool" ? "U1" : ty, n}});
  };
  for (auto ty : {"L1MetaWriteReq", "WritebackReq", "ShuttleMSHRReq", "Bool"})
    arbiter(mshr, ty);
  for (auto ty : {"Bool", "ShuttleDMemResp"})
    arbiter(mmio, ty);
  for (auto ty : {"L1MetaReadReq", "L1MetaWriteReq", "L1DataWriteReq",
                  "WritebackReq", "ShuttleDMemResp", "Valid_PTWReq"})
    arbiter(2, ty);
  for (auto ty : {"L1DataReadReq", "LLWB"})
    arbiter(3, ty);
  auto queue = [&](int n, string payload, string name = "") {
    auto key = "Queue" + to_string(n) + "_" + (name.empty() ? payload : name);
    queues.push_back({key, {payload, n, 0, 0}});
  };
  queue(replay, "ShuttleDMemResp");
  queue(2 * replay, "ShuttleDMemResp");
  queue(dc.at("nRPQ").asInt(), "ShuttleMSHRReq");
  const auto &icache = b.from("frontend.masterNode"),
             &dcache = b.from("dcache.node");
  queue(1, "TLBundleE", "TLBundleE_" + dcache.shortName());
  auto channels = [&](const diplomacy::Bundle &bus,
                      const vector<string> &suffixes) {
    int i = 0;
    for (auto &suffix : suffixes) {
      auto channel = string("TLBundle") + (bus.hasBCE ? "ABCDE" : "AD")[i++];
      queue(2, channel + suffix, channel + "_" + bus.shortName());
    }
  };
  channels(icache, {"", ""});
  channels(dcache, {"_2", "", "", "_2", ""});
  channels(b, {"_5", "_4", "_4", "_5", ""});
  Program p(dir);
  arbiters(p, tree, arb);
  auto util = tree.chisel / "util";
  buildTemplates(p, util / "Decoupled.scala", "Queue", queues,
                 {util / "Counter.scala"});
  Scala ic(readSource(shuttle / "ifu/ICache.scala"));
  ic.seek("LFSR(");
  auto bits = program_detail::integer(ic.next());
  ic.expect(", refill_fire)");
  fibonacci(p, tree, {{"MaxPeriodFibonacciLFSR", {bits}}});
  LinkContext bank;
  bank.sourceNames = true;
  bank.types["L1DataReadReq"] = {"L1DataReadReq", {}};
  bank.types["L1DataWriteReq"] = {"L1DataWriteReq", {}};
  for (int id = 0; id < nb; ++id) {
    bank.symbol =
        id ? "DataArrayBank_Variant" + to_string(id + 1) : "DataArrayBank";
    buildLinked(p, shuttle / "dmem/DataArrayBank.scala", "DataArrayBank",
                {{"bankId", id},
                 {"nBanks", nb},
                 {"singlePorted", dcp.at("singlePorted").asBool()},
                 {"nWays", dc.at("nWays").asInt()},
                 {"encRowBits", dc.at("rowBits").asInt()},
                 {"nSets", dc.at("nSets").asInt()},
                 {"refillCycles",
                  dc.at("blockBytes").asInt() * 8 / dc.at("rowBits").asInt()},
                 {"rowWords", 1},
                 {"wordBytes", 8},
                 {"encDataBits", 64}},
                bank);
    p.classes.at(bank.symbol).base = "DataArrayBank";
  }
  LinkContext l;
  l.sourceNames = true;
  l.types["ShuttleDCacheIO"] = {"ShuttleDCacheIO", {}};
  Scala src(readSource(shuttle / "common/Tile.scala"));
  src.seek("new ShuttleDCacheArbiter(");
  auto clients = program_detail::integer(src.next());
  src.expect(")");
  buildLinked(p, shuttle / "dmem/Arbiter.scala", "ShuttleDCacheArbiter",
              {{"n", clients}}, l);
  LinkContext links;
  links.sourceNames = true;
  links.sourceLocations = true;
  links.symbol = "ShuttleFetchBuffer";
  links.types["ShuttleUOP"] = {"ShuttleUOP", {}};
  links.types["ShuttleFetchBundle"] = {"ShuttleFetchBundle", {}};
  buildLinked(p, sources / "FetchBuffer.scala", "ShuttleFetchBuffer",
              {{"retireWidth", core.at("retireWidth").asInt()},
               {"fetchWidth", core.at("fetchWidth").asInt()}},
              links);
  std::ofstream file(report);
  file.exceptions(std::ios::failbit | std::ios::badbit);
  file << "{\"design\":{\"tile\":" << c.tiles.front().json()
       << ",\"boundary\":" << b.json() << "}}\n";
  file.close();
  return p;
}
} // namespace native::shuttle
