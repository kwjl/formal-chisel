#include "../native/generic.h"
#include "arrays.h"
#include "branch.h"
#include "cache_units.h"
#include "collapsing.h"
#include "csr.h"
#include "execution.h"
#include "fp.h"
#include "generator.h"
#include "interpreter.h"
#include "issue.h"
#include "library.h"
#include "multiply.h"
#include "network.h"
#include "prediction.h"
#include "protection.h"
#include "records.h"
#include "regfile.h"
#include "rename.h"
#include "rocket.h"
#include "rocket_cache.h"
#include "rocket_tile.h"
#include <fstream>
#include <sstream>

namespace native::upstream {
namespace {
string summarize(const Config &cfg) {
  std::ostringstream out;
  out << "{\"numTiles\":" << cfg.numTiles << ",\"beatBytes\":" << cfg.beatBytes
      << ",\"cacheBlockBytes\":" << cfg.cacheBlockBytes
      << ",\"hartBits\":" << cfg.hartBits
      << ",\"monitorsEnabled\":" << std::boolalpha << cfg.monitorsEnabled
      << ",\"tiles\":[";
  for (size_t i = 0; i < cfg.tiles.size(); ++i)
    out << (i ? "," : "") << cfg.tiles[i].json();
  out << "]}";
  return out.str();
}

struct Design {
  Tree tree;
  Config cfg;
  Boundary boundary;

  Design(const fs::path &sources, const fs::path &file) : tree(sources) {
    string source = readSource(file);
    Scala decl(source);
    decl.seek("def design(): RawModule = { implicit val p: Parameters =");
    string expr = decl.before("val boundary = LazyModule(new Boundary)");
    cfg = meta::evaluate(sources, expr);
    require(!cfg.tiles.empty(), "no tiles to bind");
    const auto &first = cfg.tiles.front();
    const auto &tile = first.at("tileParams");
    bool boom = first.type == "BoomTileAttachParams";
    require(boom || first.type == "RocketTileAttachParams",
            "unsupported tile " + first.type);
    diplomacy::Parameters p;
    p.rocket = !boom;
    for (const auto &attachment : cfg.tiles) {
      require(attachment.type == first.type,
              "mixed tile types need separate boundaries");
      auto id = attachment.at("tileParams").at("tileId").asInt();
      require(id >= 0, "negative tile ID");
      p.tileIds.push_back(id);
    }
    auto &dcache = tile.at("dcache"), &icache = tile.at("icache");
    p.hartIdBits = cfg.hartBits;
    p.beatBytes = cfg.beatBytes;
    p.blockBytes = cfg.cacheBlockBytes;
    p.nMSHRs = dcache.at("nMSHRs").asInt();
    p.nMMIOs = dcache.at("nMMIOs").asInt();
    p.prefetch = icache.at("prefetch").asBool();
    p.dcacheRowBits = dcache.at("rowBits").asInt();
    p.icacheRowBits = icache.at("rowBits").asInt();
    p.fetchBytes = icache.at("fetchBytes").asInt();
    const auto t = readSource(boom ? tree.boom / "common/tile.scala"
                                   : tree.rocket / "tile/RocketTile.scala");
    const auto i = readSource(boom ? tree.boom / "ifu/icache.scala"
                                   : tree.rocket / "rocket/ICache.scala");
    const auto d = readSource(boom ? tree.boom / "lsu/dcache.scala"
                                   : tree.rocket / "rocket/HellaCache.scala");
    const auto f =
        boom ? string() : readSource(tree.rocket / "rocket/Frontend.scala");
    auto hierarchy =
        readSource(tree.rocket / "subsystem/HierarchicalElement.scala");
    p.hierarchyScala = hierarchy;
    p.tileScala = t;
    p.icacheScala = i;
    p.dcacheScala = d;
    p.frontendScala = f;
    boundary = diplomacy::negotiate(source, p);
  }

  string report() const {
    return "{\"config\":" + summarize(cfg) +
           ",\"boundary\":" + boundary.json() + "}";
  }

  void checkConfig(const fs::path &spec) const {
    // The native generators implement one parameter specialization. Check
    // *all* resolved constructor fields, not just the tile's external widths.
    // The predictor closure is executed below, so its wiring may be edited.
    require(!cfg.monitorsEnabled && cfg.numTiles == 64 && cfg.hartBits == 10 &&
                cfg.beatBytes == 16 && cfg.cacheBlockBytes == 64,
            "expected 64 Large BOOM tiles, 10-bit IDs, 16-byte beats, 64-byte "
            "blocks and no TL monitors");
    boundary.requireLargeBoom();
    const auto expected = program_detail::compact(readSource(spec));
    const auto &predictor =
        cfg.tiles.front().at("tileParams").at("core").at("branchPredictor");
    for (int i = 0; i < cfg.numTiles; ++i) {
      auto attachment = cfg.tiles.at(i);
      auto &params = attachment.fields.at("tileParams");
      require(params.at("tileId").asInt() == i,
              "tile IDs must be contiguous in the linked cluster");
      params.fields.erase("tileId");
      auto &core = params.fields.at("core");
      require(core.at("branchPredictor").json() == predictor.json(),
              "heterogeneous predictor graph");
      core.fields.erase("branchPredictor");
      require("[" + attachment.json() + "]" == expected,
              "configuration is incompatible with the Large BOOM "
              "generator. Inspect the resolved fields with fc config");
    }
  }
};

const std::set<string> fixedClasses = {"BoomTile",
                                       "HellaCacheArbiter",
                                       "RVCExpander",
                                       "PipelinedMulUnit",
                                       "FPUUnit",
                                       "BreakpointUnit",
                                       "NullPrefetcher",
                                       "NullLocalBranchPredictorBank",
                                       "ComposedBranchPredictorBank",
                                       "IntXbar_i4_o1",
                                       "BundleBridgeNexus_UInt10",
                                       "BundleBridgeNexus_UInt32",
                                       "BoomRAS",
                                       "ForwardingAgeLogic",
                                       "AMOALU",
                                       "RocketALU",
                                       "OptimizationBarrier_EntryData",
                                       "OptimizationBarrier_PTE",
                                       "OptimizationBarrier_TLBEntryData",
                                       "OptimizationBarrier_UInt",
                                       "plusarg_reader"};

} // namespace

string configure(const fs::path &sources, string_view expression) {
  return summarize(meta::evaluate(sources, expression));
}
string inspect(const fs::path &sources, const fs::path &design) {
  return Design(sources, design).report();
}

Program hybrid(const fs::path &sources, const fs::path &design,
               const fs::path &spec, const fs::path &report) {
  Design d(sources, design);
  Program p;
  auto &tree = d.tree;
  auto &b = d.boundary;
  const auto &tile = d.cfg.tiles.front().at("tileParams");
  const auto &core = tile.at("core");
  std::set<string> generated;
  auto declare = [&] {
    for (auto &key : generated) {
      auto &cls = p.classes[key];
      cls.name = cls.base = key;
    }
  };
  auto finish = [&] {
    // Barrier payloads are inferred from their call sites in the generated
    // TLBs.
    for (auto &cls :
         compileBarriers(p, readSource(tree.rocket / "util/package.scala")))
      p.classes.at(cls.name) = std::move(cls);
    require(p.classes.size() == generated.size(),
            "unexpected generator definition");
    std::ofstream out(report);
    out.exceptions(std::ios::badbit | std::ios::failbit);
    out << R"({"frontend":"hybrid","portedClassCount":0,"portedClasses":[],"generatedClasses":[)";
    for (auto &key : generated) {
      auto &cls = p.classes.at(key);
      require(!cls.ports.empty() || !cls.scala.empty(),
              "module was not materialized: " + key);
      out << (key == *generated.begin() ? "" : ",") << "\"" << key << "\"";
    }
    out << "],\"design\":" << d.report() << "}";
    out.close();

    return std::move(p);
  };

  if (tile.type == "RocketTileParams") {
    require(!d.cfg.monitorsEnabled && d.cfg.numTiles == 64 &&
                d.cfg.hartBits == 10 && d.cfg.beatBytes == 16 &&
                d.cfg.cacheBlockBytes == 64,
            "unsupported Rocket cluster parameters");
    auto normalized = tile;
    normalized.fields.erase("tileId");
    for (int i = 0; i < d.cfg.numTiles; ++i) {
      auto current = d.cfg.tiles.at(i).at("tileParams");
      require(current.at("tileId").asInt() == i,
              "non-contiguous Rocket tile IDs");
      current.fields.erase("tileId");
      require(current.json() == normalized.json(),
              "heterogeneous Rocket cluster");
    }
    b.requireManagers();
    p.top = "RocketTile";
    elaborateTypes(p, tree, b, tile);
    generated = {"Rocket",
                 "DCache",
                 "DCacheDataArray",
                 "Arbiter8_DCacheMetadataReq",
                 "Arbiter4_DCacheDataReq",
                 "ICache",
                 "FPU",
                 "FPToInt",
                 "RVCExpander",
                 "MulDiv",
                 "RocketALU",
                 "PTW",
                 "CSRFile",
                 "PMAChecker",
                 "OptimizationBarrier_PTE",
                 "OptimizationBarrier_UInt",
                 "OptimizationBarrier_TLBEntryData",
                 "Arbiter2_Valid_PTWReq",
                 "Arbiter3_LLWB",
                 "BreakpointUnit",
                 "PlusArgTimeout",
                 "plusarg_reader",
                 "MaxPeriodFibonacciLFSR",
                 "AMOALU",
                 "FPUDecoder"};
    rocketFrontendClasses(generated, b);
    rocketTileClasses(generated, b);
    rocketTranslationClasses(generated, b);
    fpClasses(generated, core);
    protectionClasses(generated, core);
    declare();
    rocketFPUTypes(p, tree, b, core);
    buildRocketTile(p, tree, b, tile);
    buildRocketTranslation(p, tree, b, tile);
    buildRocketShared(p, tree, core);
    buildPMA(p, tree, b);
    buildFP(p, tree, core);
    buildFloatUnits(p, tree, core);
    buildProtection(p, tree, b, core);
    buildCompressed(p, tree, core);
    buildDivider(p, tree, core);
    buildRocketICache(p, tree, b, tile);
    buildBreakpointUnit(p, tree, b, tile);
    buildRocketFrontend(p, tree, b, tile);
    buildRocketCache(p, tree, b, tile);
    buildPTW(p, tree, b, tile);
    buildCsr(p, tree, b, tile);
    rocketCoreTypes(p, tree, b, tile);
    rocketDecodeTypes(p, tree, tile);
    buildRocketCore(p, tree, b, tile);
    return finish();
  }
  d.checkConfig(spec);
  generated = fixedClasses;
  bufferClasses(generated, d.boundary);
  networkClasses(generated, d.boundary);
  branchClasses(generated, d.boundary);
  issueClasses(generated, d.boundary);
  executionClasses(generated, d.boundary);
  predictionClasses(generated, d.boundary);
  cacheUnitClasses(generated, d.boundary);
  csrClasses(generated, d.boundary);
  renameClasses(generated, d.boundary);
  collapsingClasses(generated, d.boundary);
  multiplyClasses(generated, d.boundary);
  arraysClasses(generated, d.boundary);
  libraryClasses(generated, d.boundary);
  regfileClasses(generated, d.boundary);
  generated.insert("BoomNonBlockingDCache");
  generated.insert("FPU");
  generated.insert("FPToInt");
  fpClasses(generated, d.cfg.tiles.front().at("tileParams").at("core"));
  protectionClasses(generated, d.cfg.tiles.front().at("tileParams").at("core"));
  p.top = "BoomTile";
  p.annotations = "[]";
  elaborateTypes(p, tree, b, tile);
  declare();
  // These members are inherited vals in BoomCoreParams, outside its
  // case-class constructor. Resolve the same values as CoreModule.
  Scala params(readSource(tree.boom / "common/parameters.scala"));
  params.seek("case class BoomCoreParams(");
  params.seek("val xLen =");
  auto width = params.next();
  require(width == "64", "the native BOOM generator requires RV64");
  const int xlen = std::stoi(width);
  const auto feature = [&](const string &field) {
    auto decl = params;
    decl.seek("val " + field + " =");
    if (decl.take("true"))
      return 1;
    decl.expect("false");
    return 0;
  };
  auto &alu = p.classes.at("RocketALU");
  alu.scala = readSource(tree.rocket / "rocket/ALU.scala") + "\n" +
              readSource(tree.rocket / "rocket/Consts.scala");
  alu.params = {{"xLen", xlen},
                {"useZbs", feature("useZbs")},
                {"useZbb", feature("useZbb")},
                {"usingConditionalZero", feature("useConditionalZero")}};
  const int addressWidth = 12 + 9 * core.at("pgLevels").asInt();
  const int extended = addressWidth + (addressWidth < xlen);
  auto &ras = p.classes.at("BoomRAS");
  ras.scala = readSource(tree.boom / "ifu/bpd/ras.scala");
  ras.params = {{"nRasEntries", std::max(2, core.at("numRasEntries").asInt())},
                {"vaddrBitsExtended", extended}};
  auto &age = p.classes.at("ForwardingAgeLogic");
  age.scala = readSource(tree.boom / "lsu/lsu.scala");
  age.params = {{"n", core.at("numStqEntries").asInt()}};
  auto &amo = p.classes.at("AMOALU");
  amo.scala = readSource(tree.rocket / "rocket/AMOALU.scala") + "\n" +
              readSource(tree.rocket / "rocket/Consts.scala");
  amo.params = {{"operandBits", xlen}};
  const auto resource =
      readSource(tree.rocket.parent_path() / "resources/vsrc/plusarg_reader.v");
  appendBlackBoxResource(p, "plusarg_reader", resource);
  p.classes.at("plusarg_reader") =
      compilePlusArg(p, readSource(tree.rocket / "util/PlusArg.scala"),
                     readSource(tree.boom / "exu/core.scala"), resource);
  p.directives["plusarg_reader"].resource =
      p.annotations.substr(1, p.annotations.size() - 2);
  p.annotations = "[]";
  buildPrediction(p, tree, d.boundary, tile);
  buildCacheUnits(p, tree, d.boundary, tile);
  buildPredictor(p, tree, core, extended);
  buildBuffers(p, tree, d.boundary);
  buildNetwork(p, tree, d.boundary, tile);
  buildLibrary(p, tree, d.boundary, tile);
  buildRegfile(p, tree, d.boundary, tile);
  buildFP(p, tree, core);
  buildFloatUnits(p, tree, core);
  buildCompressed(p, tree, core);
  buildProtection(p, tree, d.boundary, core);
  buildExecution(p, tree, d.boundary, tile);
  buildIssue(p, tree, d.boundary, tile);
  buildCollapsing(p, tree, d.boundary, tile);
  buildMultiply(p, tree, d.boundary, tile);
  buildArrays(p, tree, d.boundary, tile);
  buildBranch(p, tree, d.boundary, tile);
  buildUnits(p, tree, core);
  buildDCache(p, tree, d.boundary, tile);
  buildCsr(p, tree, d.boundary, tile);
  buildRename(p, tree, d.boundary, tile);
  buildTile(p, tree, d.boundary, tile);
  return finish();
}
} // namespace native::upstream
