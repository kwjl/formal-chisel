#include "shuttle.h"
#include "../native/generic.h"
#include "arrays.h"
#include "cache_units.h"
#include "config.h"
#include "csr.h"
#include "diplomacy.h"
#include "execution.h"
#include "fp.h"
#include "interpreter.h"
#include "library.h"
#include "multiply.h"
#include "network.h"
#include "rocket.h"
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
  Tree tree(sources);
  auto shuttle = tree.shuttle();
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
  std::set<string> generated;
  fpClasses(generated, core);
  generated.insert({"AMOALU", "RocketALU", "OptimizationBarrier_PTE",
                    "OptimizationBarrier_TLBEntryData",
                    "OptimizationBarrier_UInt"});
  bufferClasses(generated, b);
  generated.insert(
      {"IntXbar_i4_o1", "BundleBridgeNexus_UInt10", "BundleBridgeNexus_UInt32",
       "BundleBridgeNexus_NoOutput", "BundleBridgeNexus_NoOutput_Variant2",
       "BundleBridgeNexus_TraceAux",
       "TLXbar_SlaveXbar_ShuttleTile_i0_o0_a1d8s1k1z1u",
       "TLXbar_i0_o0_a1d8s1k1z1u", "TLWidthWidget8", "TLWidthWidget8_Variant2",
       "RVCExpander", "PipelinedMultiplier", "FPUDecoder"});
  vector<LinkedClass> repeaters;
  for (auto ch : {"B", "D"}) {
    auto payload = string("TLBundle") + ch + "_" + b.shortName();
    repeaters.push_back({"Repeater_" + payload, {payload}});
    generated.insert(repeaters.back().key);
  }
  generated.insert({"ITLB", "ShuttleDTLB", "PTW", "MulDiv",
                    "L1MetadataArrayBank", "L1MetadataArrayBanked",
                    "PMAChecker", "PMPChecker_s3"});
  auto &master = b.from("tlMasterXbar.node");
  generated.insert("TLXbar_MasterXbar_ShuttleTile_i2_o1_" + master.shortName());
  generated.insert({"ShuttleDCacheMSHRFile", "MultiWritebackUnit", "IOHandler",
                    "WritebackUnit", "ProbeUnit"});
  for (int i = 0; i < mshr; ++i)
    generated.insert(i ? "ShuttleDCacheMSHR_Variant" + to_string(i + 1)
                       : "ShuttleDCacheMSHR");
  generated.insert({"FPToInt", "ShuttleFPPipe"});
  generated.insert("ShuttleBTB");
  generated.insert("TLWidthWidget8_Variant3");
  generated.insert("ShuttleICache");
  generated.insert("ShuttleTile");
  generated.insert("CSRFile");
  generated.insert("ShuttleFrontend");
  Program p(dir, {"ShuttleTile"});
  for (auto &key : generated) {
    require(!p.classes.contains(key), "duplicate Shuttle generator " + key);
    auto &cls = p.classes[key];
    cls.name = cls.base = key;
  }
  buildFP(p, tree, core, true, shuttle);
  buildLinkedBuffers(p, tree, b,
                     {{master.shortName(), "TLBundle_3"},
                      {icache.shortName(), "TLBundle"},
                      {dcache.shortName(), "TLBundle_2"},
                      {b.shortName(), "TLBundle_5"}});
  buildLocalNetwork(p, tree, b, tile, p.top, "TLXbar_i0_o0_a1d8s1k1z1u");

  buildTemplates(p, tree.rocket / "util/Repeater.scala", "Repeater", repeaters);
  {
    auto &out = b.from(master.sink);
    require(master.beatBytes * 2 == out.beatBytes && out.hasBCE &&
                master.hasBCE,
            "invalid external Shuttle adapter");
    auto inType = "Bus_" + master.shortName(),
         outType = "Bus_" + out.shortName();
    record(p, "ExternalWidthPorts",
           {"flip anon_in: " + inType, "anon_out: " + outType});
    Module m(p, "TLWidthWidget8_Variant3", "TLWidthWidget8", "auto",
             "ExternalWidthPorts");
    m.wire("anonIn", inType);
    m.wire("anonOut", outType);
    m.assign("auto.anon_out", "anonOut");
    m.assign("anonIn", "auto.anon_in");
    DiplomacyContext ctx;
    auto node = adapterNode(b, master, out, "anon", ctx);
    for (auto *e : {&node.in.front(), &node.out.front()}) {
      for (auto owner : {"manager", "client"})
        for (auto f : {"Arithmetic", "Logical", "PutFull", "PutPartial", "Get",
                       "Hint", "AcquireT"})
          e->params[string(owner) + ".anySupport" + f] = 0;
      for (auto &region : b.regions) {
        e->params["manager.anySupportGet"] |= region.get.max > 0;
        e->params["manager.anySupportPutFull"] |= region.putFull.max > 0;
        e->params["manager.anySupportPutPartial"] |= region.putPartial.max > 0;
        e->params["manager.anySupportAcquireT"] |= region.acquireT.max > 0;
      }
    }
    vector<int> unused;
    for (unsigned id = 0; id < master.endSourceId; ++id) {
      bool present = false;
      for (auto &edge : b.edges)
        if (edge.sink == master.source)
          present |= id >= edge.sourceOffset &&
                     id - edge.sourceOffset < edge.endSourceId;
      if (!present)
        unused.push_back(id);
    }
    ctx.sources = {tree.rocket / "util/Repeater.scala",
                   tree.rocket / "util/Misc.scala",
                   tree.rocket / "tilelink/Edges.scala",
                   tree.rocket / "util/package.scala"};
    ctx.modules["Repeater"] = repeaters;
    interpretDiplomacyBody(m, tree.rocket / "tilelink/WidthWidget.scala",
                           "TLWidthWidget", "Impl", {{"node", node}}, ctx,
                           {{"anonIn", unused}, {"anonOut", unused}});
  }
  buildCompressed(p, tree, core, shuttle / "common/Consts.scala");
  Scala cpu(readSource(shuttle / "exu/Core.scala"));
  cpu.seek("new PipelinedMultiplier(");
  auto w = program_detail::integer(cpu.next());
  cpu.expect(",");
  auto latency = program_detail::integer(cpu.next());
  cpu.expect(")");
  buildPipelinedMultiplier(p, tree, w, latency);
  fpuDecode(p, tree, core);
  auto &alu = p.classes.at("RocketALU");
  auto consts = readSource(tree.rocket / "rocket/Consts.scala");
  alu.scala = readSource(tree.rocket / "rocket/ALU.scala") + "\n" + consts;
  alu.params = {
      {"xLen", core.at("xLen").asInt()},
      {"useZbs", core.at("useZbs").asBool()},
      {"useZbb", core.at("useZbb").asBool()},
      {"usingConditionalZero", core.at("useConditionalZero").asBool()}};
  auto &amo = p.classes.at("AMOALU");
  amo.scala = readSource(tree.rocket / "rocket/AMOALU.scala") + "\n" + consts;
  amo.params = {{"operandBits", core.at("xLen").asInt()}};
  arbiters(p, tree, arb);
  auto util = tree.chisel / "util";
  buildTemplates(p, util / "Decoupled.scala", "Queue", queues,
                 {util / "Counter.scala"});
  Scala ic(readSource(shuttle / "ifu/ICache.scala"));
  ic.seek("LFSR(");
  auto bits = program_detail::integer(ic.next());
  ic.expect(", refill_fire)");
  fibonacci(p, tree, {{"MaxPeriodFibonacciLFSR", {bits}}});
  buildShuttleICache(p, tree, b, tile, bits);
  buildDivider(p, tree, core, shuttle / "exu/Core.scala");
  buildPMA(p, tree, b);
  buildShuttleCacheUnits(p, tree, b, tile);
  Scala edge(readSource(tree.rocket / "tilelink/Edges.scala"));
  edge.seek("def numBeats1(x: TLChannel)");
  edge.seek("val decode = UIntToOH1(size(bundle), maxLgSize) >> "
            "log2Ceil(manager.beatBytes) Mux(hasData(bundle), decode, 0.U)");
  edge.seek(
      "def done(bits:TLChannel,fire:Bool):Bool=firstlastHelper(bits,fire)._3");
  edge.expect("def done(x:DecoupledIO[TLChannel]):Bool=done(x.bits,x.fire)");
  LinkContext wb;
  wb.sourceNames = true;
  wb.methods.push_back(
      {tree.rocket / "tilelink/Edges.scala", "TLEdge", "firstlastHelper"});
  wb.modules["WritebackUnit"] = {"WritebackUnit", {}};
  for (auto t : {"L1MetaReadReq", "L1DataReadReq"})
    wb.types[t] = {t, {}};
  for (auto t : {"TLBundleC", "WritebackReq"})
    wb.types[t] = {t, {int(dcache.dataBits)}};
  buildLinked(p, shuttle / "dmem/MultiWritebackUnit.scala",
              "MultiWritebackUnit",
              {{"n", dcp.at("nWbs").asInt()},
               {"edge.bundle", int(dcache.dataBits)},
               {"edge.maxLgSize",
                int(std::bit_width(unsigned(dcache.maxTransfer - 1)))},
               {"edge.manager.beatBytes", int(dcache.beatBytes)},
               {"maxTransfer", int(dcache.maxTransfer)},
               {"manager.beatBytes", int(dcache.beatBytes)},
               {"encRowBits", dc.at("rowBits").asInt()}},
              wb);
  LinkContext misses;
  misses.sourceNames = misses.sourceLocations = true;
  misses.types["L1RefillReq"] = {"L1DataReadReq", {}};
  for (auto t : {"ShuttleMSHRReq", "ShuttleDMemResp", "L1MetaWriteReq"})
    misses.types[t] = {t, {}};
  for (auto t : {"TLBundleA", "TLBundleD", "TLBundleE", "WritebackReq"}) {
    bool narrow = string(t) == "TLBundleA" || string(t) == "TLBundleD";
    misses.types[t] = {string(t) + (narrow ? "_2" : ""),
                       {int(dcache.dataBits)}};
  }
  misses.modules["IOHandler"] = {"IOHandler", {int(mshr)}};
  std::map<string, vector<LinkedClass>> modules{{"Arbiter", arb}};
  for (int i = 0; i < mshr; ++i)
    modules["ShuttleDCacheMSHR"].push_back(
        {i ? "ShuttleDCacheMSHR_Variant" + to_string(i + 1)
           : "ShuttleDCacheMSHR",
         {i}});
  CacheContext cacheContext{tree, b, tile};
  int blockOffset = std::bit_width(unsigned(dc.at("blockBytes").asInt() - 1));
  int untagged =
      blockOffset + std::bit_width(unsigned(dc.at("nSets").asInt() - 1));
  buildLinkedCache(p, shuttle / "dmem/MSHRs.scala", "ShuttleDCacheMSHRFile",
                   {{"coreDataBits", core.at("xLen").asInt()},
                    {"coreDataBytes", core.at("xLen").asInt() / 8},
                    {"paddrBits", int(b.addressBits)},
                    {"nWays", dc.at("nWays").asInt()},
                    {"edge.bundle", int(dcache.dataBits)},
                    {"edge.manager.beatBytes", int(dcache.beatBytes)},
                    {"cfg.nMSHRs", mshr},
                    {"nIOMSHRs", mmio},
                    {"cfg.nSDQ", dc.at("nSDQ").asInt()},
                    {"tagBits", int(b.addressBits) - untagged},
                    {"untagBits", untagged},
                    {"lgCacheBlockBytes", blockOffset}},
                   misses, modules, &cacheContext);
  buildFloatUnits(p, tree, core);
  LinkContext fpipe;
  auto fpu = tree.rocket / "tile/FPU.scala";
  fpipe.dependencies = {fpu};
  fpipe.sourceNames = true;
  fpipe.symbol = "ShuttleFPPipe";
  for (auto method : {"unbox", "isBox", "floatTypes", "maxType", "minType",
                      "prevType", "typeTag", "typeTagGroup"})
    fpipe.methods.push_back({fpu, "HasFPUParameters", method, false});
  for (auto type : {"ShuttleUOP", "FPInput", "FPResult"})
    fpipe.types[type] = {type, {}};
  for (auto key : {"RD_MSB", "RD_LSB", "rd"})
    fpipe.methods.push_back(
        {shuttle / "common/MicroOp.scala", "ShuttleUOP", key, false});
  auto &fp = core.at("fpu");
  int fpLatency = fp.at("dfmaLatency").asInt();
  fpipe.modules["FPToInt"] = {"FPToInt", {}};
  for (auto module : {"IntToFP", "FPToFP"})
    fpipe.modules[module] = {module, {fpLatency}};
  std::vector<LinkedClass> fmas;
  for (auto [exp, sig] : {std::pair(11, 53), {8, 24}, {5, 11}})
    fmas.push_back(
        {"FPUFMAPipe_l" + to_string(fpLatency) + "_f" + to_string(exp + sig),
         {fpLatency, exp, sig}});
  buildLinked(p, shuttle / "exu/FPU.scala", "ShuttleFPPipe",
              {{"tileParams.core.fpu.get.dfmaLatency", fpLatency},
               {"minFLen", fp.at("minFLen").asInt()},
               {"fLen", fp.at("fLen").asInt()}},
              fpipe, {{"FPUFMAPipe", fmas}});
  LinkContext predictor;
  auto &btb = tile.at("btb");
  auto &bht = btb.at("bhtParams");
  auto targetSource = tree.rocket / "rocket/BTB.scala";
  predictor.dependencies = {targetSource,
                            tree.rocket / "util/Replacement.scala",
                            tree.rocket / "util/Misc.scala"};
  // The linked Shuttle parameters below supply this inherited trait.
  // Rocket evaluates the same trait directly in its own parameter scope.
  predictor.traits.insert({"ReplacementPolicy", "HasBtbParameters"});
  predictor.sourceNames = true;
  predictor.symbol = "ShuttleBTB";
  for (auto type :
       {"BTBReq", "BTBResp", "BHTUpdate", "BHTResp", "ShuttleBTBUpdate"})
    predictor.types[type] = {type, {}};
  predictor.methods.push_back({targetSource, "BHTResp", "taken", false});
  for (auto name : {"entries", "nPages", "updatesOutOfOrder"})
    predictor.methods.push_back(
        {targetSource, "HasBtbParameters", name, false});
  auto fetchBytes = tile.at("icache").at("fetchBytes").asInt();
  auto lineCount = tile.at("icache").at("nSets").asInt();
  auto matchBits = std::max(
      btb.at("nMatchBits").asInt(),
      int(std::bit_width(unsigned(c.cacheBlockBytes * lineCount - 1))));
  std::map<string, int> predictorInputs{
      {"fetchWidth", core.at("fetchWidth").asInt()},
      {"fetchBytes", fetchBytes},
      {"coreInstBytes", fetchBytes / core.at("fetchWidth").asInt()},
      {"matchBits", matchBits},
      {"vaddrBits", 12 + core.at("pgLevels").asInt() * 9}};
  for (auto name : {"nEntries", "nPages"})
    predictorInputs[string("btbParams.") + name] = btb.at(name).asInt();
  predictorInputs["btbParams.updatesOutOfOrder"] =
      btb.at("updatesOutOfOrder").asBool();
  for (auto name :
       {"nEntries", "historyBits", "historyLength", "counterLength"})
    predictorInputs[string("btbParams.bhtParams.get.") + name] =
        bht.at(name).asInt();
  buildLinked(p, shuttle / "ifu/BTB.scala", "ShuttleBTB", predictorInputs,
              predictor);
  buildITLB(p, tree, b, tile);
  buildShuttleDTLB(p, tree, b, tile);
  buildPTW(p, tree, b, tile);
  LinkContext pmp;
  pmp.sourceNames = true;
  pmp.symbol = "PMPChecker_s3";
  pmp.traits.insert("HasCoreParameters");
  pmp.types["PMP"] = {"PMP", {}};
  buildLinked(p, tree.rocket / "rocket/PMP.scala", "PMPChecker",
              {{"lgMaxSize", 3},
               {"PRV.SZ", 2},
               {"nPMPs", core.at("nPMPs").asInt()},
               {"paddrBits", int(b.addressBits)}},
              pmp);
  LinkContext meta;
  meta.sourceNames = true;
  meta.traits.insert("HasL1HellaCacheParameters");
  for (auto t :
       {"ClientMetadata", "L1Metadata", "L1MetaReadReq", "L1MetaWriteReq"})
    meta.types[t] = {t, {}};
  meta.dependencies = {tree.rocket / "tilelink/Metadata.scala",
                       tree.rocket / "rocket/HellaCache.scala"};
  meta.methods.push_back(
      {shuttle / "dmem/DCache.scala", "ShuttleDCacheModule", "onReset"});
  int sets = dc.at("nSets").asInt(), ways = dc.at("nWays").asInt(),
      tags = dcp.at("nTagBanks").asInt();
  require(tags == 4, "unsupported tag bank count");
  Scala cache(readSource(shuttle / "dmem/DCache.scala"));
  cache.seek("new L1MetadataArrayBanked(onReset _, nTagBanks,");
  auto reads = program_detail::integer(cache.next());
  cache.expect(",");
  auto writes = program_detail::integer(cache.next());
  cache.expect(")");
  buildLinked(p, shuttle / "dmem/TagArray.scala", "L1MetadataArrayBanked",
              {{"nWays", ways},
               {"nSets", sets},
               {"nReadPorts", reads},
               {"nWritePorts", writes},
               {"nBanks", tags}},
              meta, {{"Arbiter", arb}});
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
  links.dependencies = {shuttle / "util/Utils.scala",
                        tree.rocket / "rocket/Instructions.scala",
                        tree.rocket / "rocket/RocketCore.scala"};
  for (auto method : {"IMM_Z", "IMM_U", "IMM_UJ", "IMM_SB", "IMM_S", "IMM_I"})
    links.methods.push_back({tree.rocket / "rocket/Consts.scala",
                             "ScalarOpConstants", method, false});
  buildLinked(p, shuttle / "ifu/FetchBuffer.scala", "ShuttleFetchBuffer",
              {{"retireWidth", core.at("retireWidth").asInt()},
               {"fetchWidth", core.at("fetchWidth").asInt()}},
              links);
  // OptimizationBarrier is polymorphic. Resolve its argument types from
  // the typed call sites after both translation modules have expanded.
  for (auto &cls :
       compileBarriers(p, readSource(tree.rocket / "util/package.scala")))
    p.classes.at(cls.name) = std::move(cls);
  buildCsr(p, tree, b, tile);
  buildShuttleFrontend(p, tree, b, tile);
  buildShuttleTile(p, tree, b, tile);
  for (const auto &key : generated) {
    auto &cls = p.classes.at(key);
    require(!cls.scala.empty() || !cls.ports.empty(),
            "unresolved Shuttle generator " + key);
  }
  std::ofstream file(report);
  file.exceptions(std::ios::failbit | std::ios::badbit);
  file << "{\"design\":{\"tile\":" << c.tiles.front().json()
       << ",\"boundary\":" << b.json() << "}}\n";
  file.close();
  return p;
}
} // namespace native::shuttle
