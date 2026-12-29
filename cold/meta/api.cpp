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
#include "units.h"
#include <bit>
#include <deque>
#include <fstream>
#include <future>
#include <pthread.h>
#include <sstream>

namespace native::upstream {
namespace {
string summarize(const Config &cfg) {
  std::ostringstream out;
  out << "{\"numTiles\":" << cfg.numTiles << ",\"beatBytes\":" << cfg.beatBytes
      << ",\"memoryTransactions\":" << cfg.memoryTransactions
      << ",\"cacheBlockBytes\":" << cfg.cacheBlockBytes
      << ",\"hartBits\":" << cfg.hartBits
      << ",\"monitorsEnabled\":" << std::boolalpha << cfg.monitorsEnabled
      << ",\"tiles\":[";
  for (size_t i = 0; i < cfg.tiles.size(); ++i)
    out << (i ? "," : "") << cfg.tiles[i].json();
  out << "]}";
  return out.str();
}

// Workers start from the same immutable declarations. Each builds private
// types, bodies and annotations. No worker observes a sibling mid-construction.
// Publish in dependency order and reject conflicting exports at the join.
class Elaboration {
  Program declarations;
  // Recursive Scala evaluation needs more than Darwin's default 512 KiB
  // worker stack, particularly when the compiler is built with assertions.
  // Keep task addresses stable and join on exceptions before declarations die.
  struct Worker {
    std::packaged_task<Program()> task;
    std::future<Program> result;
    pthread_t thread;
    template <typename F>
    explicit Worker(F fn) : task(std::move(fn)), result(task.get_future()) {
      pthread_attr_t attr;
      require(!pthread_attr_init(&attr), "cannot initialize worker attributes");
      auto error = pthread_attr_setstacksize(&attr, 8 * 1024 * 1024);
      if (!error)
        error = pthread_create(
            &thread, &attr,
            [](void *worker) -> void * {
              static_cast<Worker *>(worker)->task();
              return nullptr;
            },
            this);
      pthread_attr_destroy(&attr);
      require(!error, "cannot launch elaboration worker");
    }
    ~Worker() { pthread_join(thread, nullptr); }
  };
  std::deque<Worker> pending;

public:
  explicit Elaboration(const Program &p) {
    declarations.top = p.top;
    declarations.annotations = "[]";
    declarations.bundles = p.bundles;
    for (auto &[key, cls] : p.classes) {
      auto &decl = declarations.classes[key];
      decl.name = cls.name;
      decl.base = cls.base;
    }
  }
  template <typename F> void submit(F fn) {
    pending.emplace_back([this, fn] {
      Program local = declarations;
      fn(local);
      return local;
    });
  }
  void link(Program &target) {
    for (auto &job : pending) {
      Program local = job.result.get();
      for (auto &[name, cls] : local.classes) {
        if (cls.ports.empty() && cls.body.empty() && cls.scala.empty())
          continue;
        auto &dest = target.classes.at(name);
        require(dest.ports.empty() && dest.body.empty() && dest.scala.empty(),
                "duplicate module definition " + name);
        dest = std::move(cls);
      }
      for (auto &[name, type] : local.bundles) {
        auto [it, added] = target.bundles.try_emplace(name, std::move(type));
        if (!added)
          require(it->second.encoded == type.encoded,
                  "conflicting linked interface " + name);
      }
      for (auto &[key, value] : local.directives)
        require(target.directives.emplace(key, std::move(value)).second,
                "duplicate module annotations " + key);
    }
    pending.clear();
  }
};

struct Design {
  Tree tree;
  Config cfg;
  Boundary boundary;
  bool boomV3 = false;

  Design(const fs::path &sources, const fs::path &file,
         string_view productConfig = {}) : tree(sources) {
    string source = readSource(file);
    Scala decl(source);
    // Both packages expose WithNLargeBooms. Resolve the import before
    // evaluating CDE, then use the same revision for the tile and caches.
    for (Scala imports = decl; !imports.peek().empty();) {
      if (imports.take("import boom.v3.common.")) {
        boomV3 = true;
        tree.boom = sources / "boom/src/main/scala/v3";
        break;
      }
      imports.next();
    }
    if (productConfig.empty()) {
      decl.seek("def design(): RawModule = { implicit val p: Parameters =");
      string expr = decl.before("val boundary = LazyModule(new Boundary)");
      cfg = meta::evaluate(sources, expr, 16, 64, 10, boomV3);
    } else {
      // Resolve the complete CDE chain before projecting it onto a single
      // homogeneous boundary. Hart IDs are inputs to the shared tile, so the
      // linker retains the global IDs while the boundary uses local indices.
      cfg = meta::evaluate(sources, productConfig, 16, 64, 10, boomV3);
      const auto family = file.stem();
      require(family == "boom" || family == "rocket", "invalid product boundary");
      std::erase_if(cfg.tiles, [&](const auto &a) {
        return a.type != (family == "boom" ? "BoomTileAttachParams"
                                           : "RocketTileAttachParams");
      });
      cfg.numTiles = int(cfg.tiles.size());
      for (int i = 0; i < cfg.numTiles; ++i)
        cfg.tiles[i].fields.at("tileParams").fields.at("tileId") =
            meta::Value::integer(i);
    }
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
    if (!boom) {
      p.useVM = tile.at("core").at("useVM").asBool();
      p.scratch = dcache.at("scratch").type != "None";
    }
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

  void checkConfig(const fs::path &spec, int tileCount) const {
    // The native generators implement one parameter specialization. Check
    // *all* resolved constructor fields, not just the tile's external widths.
    // The predictor closure is executed below, so its wiring may be edited.
    require(!cfg.monitorsEnabled && cfg.numTiles == tileCount && cfg.hartBits == 10 &&
                cfg.beatBytes == 16 && cfg.cacheBlockBytes == 64,
            "expected " + std::to_string(tileCount) +
                " Large BOOM tiles, 10-bit IDs, 16-byte beats, 64-byte "
            "blocks and no TL monitors");
    boundary.requireLargeBoom(!boomV3);
    const auto expected = program_detail::compact(readSource(spec));
    const auto predictor =
        cfg.tiles.front().at("tileParams").at("core").at("branchPredictor").json();
    for (int i = 0; i < cfg.numTiles; ++i) {
      auto attachment = cfg.tiles.at(i);
      auto &params = attachment.fields.at("tileParams");
      require(params.at("tileId").asInt() == i,
              "tile IDs must be contiguous in the linked cluster");
      params.fields.erase("tileId");
      auto &core = params.fields.at("core");
      require(core.at("branchPredictor").json() == predictor,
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
               const fs::path &spec, const fs::path &report,
               int tileCount, string_view productConfig) {
  require(tileCount >= 1 && tileCount <= 64, "expected 1 to 64 tiles");
  Design d(sources, design, productConfig);
  Program p;
  auto &tree = d.tree;
  auto &b = d.boundary;
  const auto &tile = d.cfg.tiles.front().at("tileParams");
  const auto &core = tile.at("core");
  std::set<string> generated, ported;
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
    require(p.classes.size() == generated.size() + ported.size(),
            "unexpected generator definition");
    std::ofstream out(report);
    out.exceptions(std::ios::badbit | std::ios::failbit);
    out << R"({"frontend":"hybrid","portedClassCount":)" << ported.size()
        << R"(,"portedClasses":[)";
    for (auto &key : ported)
      out << (key == *ported.begin() ? "" : ",") << "\"" << key << "\"";
    out << R"(],"generatedClasses":[)";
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
    require(!d.cfg.monitorsEnabled && d.cfg.numTiles == tileCount &&
                d.cfg.hartBits == 10 && d.cfg.beatBytes == 16 &&
                d.cfg.cacheBlockBytes == 64,
            "unsupported Rocket cluster parameters");
    auto normalized = tile;
    normalized.fields.erase("tileId");
    const auto expected = normalized.json();
    for (int i = 0; i < d.cfg.numTiles; ++i) {
      auto current = d.cfg.tiles.at(i).at("tileParams");
      require(current.at("tileId").asInt() == i,
              "non-contiguous Rocket tile IDs");
      current.fields.erase("tileId");
      require(current.json() == expected,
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
  d.checkConfig(spec, tileCount);
  auto arithmetic = [&] {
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
    int stores = core.at("numStqEntries").asInt();
    require(stores > 1, "invalid store queue size");
    if (d.boomV3)
      age.params = {{"num_entries", stores},
                    {"stqAddrSz", int(std::bit_width(unsigned(stores - 1)))}};
    else
      age.params = {{"n", stores}};
    auto &amo = p.classes.at("AMOALU");
    amo.scala = readSource(tree.rocket / "rocket/AMOALU.scala") + "\n" +
                readSource(tree.rocket / "rocket/Consts.scala");
    amo.params = {{"operandBits", xlen}};
    return extended;
  };
  if (d.boomV3) {
    generated = {"BoomTile",
                 "HellaCacheArbiter",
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
                 "PMAChecker",
                 "MulDiv",
                 "RVCExpander",
                 "FPToInt",
                 "ITLB",
                 "NBDTLB",
                 "PTW",
                 "CSRFile",
                 "NullLocalBranchPredictorBank",
                 "NullPrefetcher",
                 "BreakpointUnit",
                 "PipelinedMultiplier",
                 "BranchMaskGenerationLogic",
                 "BasicDispatcher",
                 "ComposedBranchPredictorBank",
                 "TLBuffer_" + b.shortName()};
    generated.insert({"LoopBranchPredictorBank", "LoopBranchPredictorColumn",
                      "BranchPredictor", "TageTable"});
    generated.insert({"BIMBranchPredictorBank", "BTBBranchPredictorBank",
                      "TageBranchPredictorBank",
                      "FAMicroBTBBranchPredictorBank"});
    for (unsigned i = 2; i <= 6; ++i)
      generated.insert("TageTable_Variant" + to_string(i));
    for (string family :
         {"RenameBusyTable", "RenameMapTable", "RenameFreeList"}) {
      generated.insert(family);
      generated.insert(family + "_Variant2");
    }
    generated.insert({"RenameStage", "RenameStage_Variant2", "PredRenameStage",
                      "BoomWritebackUnit", "BoomProbeUnit", "BoomIOMSHR",
                      "FetchBuffer", "BranchDecode", "BranchKillableQueue"});
    for (unsigned i = 2; i <= 5; ++i)
      generated.insert("BranchKillableQueue_Variant" + to_string(i));
    generated.insert({"BoomMSHRFile",
                      "BoomMSHR",
                      "ICache",
                      "FetchTargetQueue",
                      "FpPipeline",
                      "FPU",
                      "FDivSqrtUnit",
                      "IntToFPUnit",
                      "DecodeUnit",
                      "FPUExeUnit",
                      "ALUExeUnit",
                      "ALUExeUnit_Variant2",
                      "ALUExeUnit_Variant3",
                      "ALUExeUnit_Variant4",
                      "MemAddrCalcUnit",
                      "ALUUnit",
                      "ALUUnit_Variant2",
                      "ALUUnit_Variant3",
                      "PipelinedMulUnit",
                      "DivUnit",
                      "FPUUnit",
                      "IssueUnitCollapsing",
                      "IssueUnitCollapsing_Variant2",
                      "IssueUnitCollapsing_Variant3",
                      "IssueSlot",
                      "IssueSlot_Variant2",
                      "RegisterRead",
                      "RegisterRead_Variant2",
                      "FMADecoder",
                      "UOPCodeFPUDecoder",
                      "UOPCodeFDivDecoder"});
    for (int i = 1; i <= 5; ++i)
      generated.insert(elab::variant("RegisterReadDecode", i));
    generated.insert({"RegisterFileSynthesizable",
                      "RegisterFileSynthesizable_Variant2",
                      "RegisterFileSynthesizable_Variant3"});
    arraysClasses(generated, b);
    networkClasses(generated, b);
    protectionClasses(generated, core);
    fpClasses(generated, core, false);
    Library library(tree, b, tile);
    generated.insert(library.keys.begin(), library.keys.end());
    p = Program(spec.parent_path(), generated);
    for (auto &[name, _] : p.classes)
      ported.insert(name);
    declare();
    const int extended = arithmetic();
    auto linked = tile;
    Scala queues(readSource(tree.boom / "common/parameters.scala"));
    queues.seek("val memIssueParam = issueParams.find(_.iqType == IQT_MEM.litValue).get");
    queues.seek("val memWidth = memIssueParam.issueWidth");
    Scala tags(readSource(tree.boom / "common/consts.scala"));
    tags.seek("val IQT_MEM =");
    int mem = program_detail::integer(tags.next());
    int width = 0;
    for (const auto &q : core.at("issueParams").items)
      if (q.at("iqType").asInt() == mem) {
        require(!width, "multiple memory issue queues");
        width = q.at("issueWidth").asInt();
      }
    require(width == 1, "unsupported v3 memory issue width");
    linked.fields.at("core").fields.emplace("memWidth", Value::integer(width));
    buildRocketBuffers(p, tree, b);
    buildNetwork(p, tree, b, tile);
    buildUnitLeaves(p, tree, core);
    buildPrediction(p, tree, b, tile);
    buildMultiply(p, tree, b, linked);
    buildArrays(p, tree, b, linked);
    buildCacheUnits(p, tree, b, linked);
    buildICache(p, tree, b, linked);
    buildRegfile(p, tree, b, linked);
    buildBranch(p, tree, b, linked);
    buildIssue(p, tree, b, linked);
    buildCsr(p, tree, b, linked);
    buildProtection(p, tree, b, core);
    buildCompressed(p, tree, core);
    buildDivider(p, tree, core);
    buildFP(p, tree, core, false);
    buildFloatUnits(p, tree, core);
    buildITLB(p, tree, b, linked);
    buildNBDTLB(p, tree, b, linked);
    buildPTW(p, tree, b, linked);
    library.build(p, tree, tile);
    buildPredictor(p, tree, core, extended);
    buildRename(p, tree, b, linked);
    buildTile(p, tree, b, tile);
    p.directives.clear();
    return finish();
  }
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
  auto planning =
      std::async(std::launch::async, [&] { return Library(tree, b, tile); });
  regfileClasses(generated, d.boundary);
  generated.insert("BoomNonBlockingDCache");
  generated.insert("FPU");
  generated.insert("FPToInt");
  fpClasses(generated, d.cfg.tiles.front().at("tileParams").at("core"));
  protectionClasses(generated, d.cfg.tiles.front().at("tileParams").at("core"));
  p.top = "BoomTile";
  p.annotations = "[]";
  elaborateTypes(p, tree, b, tile);
  auto library = planning.get();
  generated.insert(library.keys.begin(), library.keys.end());
  declare();
  const int extended = arithmetic();
  const auto resource =
      readSource(tree.rocket.parent_path() / "resources/vsrc/plusarg_reader.v");
  appendBlackBoxResource(p, "plusarg_reader", resource);
  p.classes.at("plusarg_reader") =
      compilePlusArg(p, readSource(tree.rocket / "util/PlusArg.scala"),
                     readSource(tree.boom / "exu/core.scala"), resource);
  p.directives["plusarg_reader"].resource =
      p.annotations.substr(1, p.annotations.size() - 2);
  p.annotations = "[]";
  Elaboration groups(p);
  groups.submit([&](Program &part) { buildExecution(part, tree, b, tile); });
  groups.submit([&](Program &part) { buildCsr(part, tree, b, tile); });
  groups.submit([&](Program &part) {
    buildFP(part, tree, core);
    buildFloatUnits(part, tree, core);
    buildCompressed(part, tree, core);
    buildProtection(part, tree, b, core);
  });
  groups.submit([&](Program &part) {
    buildPrediction(part, tree, b, tile);
    buildCacheUnits(part, tree, b, tile);
    buildPredictor(part, tree, core, extended);
  });
  groups.submit([&](Program &part) {
    buildBuffers(part, tree, b);
    buildNetwork(part, tree, b, tile);
    library.build(part, tree, tile);
  });
  groups.submit([&](Program &part) {
    buildRegfile(part, tree, b, tile);
    buildIssue(part, tree, b, tile);
    buildCollapsing(part, tree, b, tile);
    buildMultiply(part, tree, b, tile);
  });
  groups.submit([&](Program &part) {
    buildArrays(part, tree, b, tile);
    buildBranch(part, tree, b, tile);
  });
  buildRename(p, tree, b, tile, nullptr, [&] {
    groups.link(p);
    buildUnits(p, tree, core);
    buildDCache(p, tree, b, tile);
  });
  buildTile(p, tree, d.boundary, tile);
  return finish();
}
} // namespace native::upstream
