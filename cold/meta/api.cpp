#include "../native/generic.h"
#include "generator.h"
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

  void checkPort(const fs::path &spec) const {
    // The linked datapath only implements one parameter specialization. Check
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
              "configuration is incompatible with the Large BOOM datapath "
              "port. Inspect the resolved fields with fc config");
    }
  }
};

const std::set<string> fixedClasses = {"BoomTile",
                                       "ComposedBranchPredictorBank",
                                       "IntXbar_i4_o1",
                                       "BundleBridgeNexus_UInt10",
                                       "BundleBridgeNexus_UInt32",
                                       "BoomRAS",
                                       "ForwardingAgeLogic",
                                       "AMOALU",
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
               const fs::path &port, const fs::path &spec,
               const fs::path &report) {
  Design d(sources, design);
  d.checkPort(spec);
  auto generated = fixedClasses;
  bufferClasses(generated, d.boundary);
  Program p(port, generated);
  require(p.top == "BoomTile", "hybrid source requires BoomTile");
  const size_t specialized = p.classes.size();
  for (auto &key : generated) {
    Class cls;
    cls.name = cls.base = key;
    p.classes.emplace(key, std::move(cls));
  }
  auto &tree = d.tree;
  const auto &tile = d.cfg.tiles.front().at("tileParams");
  const auto &core = tile.at("core");
  const int xlen = 64;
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
  for (auto &cls :
       compileBarriers(p, readSource(tree.rocket / "util/package.scala")))
    p.classes.at(cls.name) = std::move(cls);
  p.classes.at("plusarg_reader") =
      compilePlusArg(p, readSource(tree.rocket / "util/PlusArg.scala"),
                     readSource(tree.boom / "exu/core.scala"),
                     readSource(tree.rocket.parent_path() /
                                "resources/vsrc/plusarg_reader.v"));
  buildPredictor(p, tree, core, extended);
  buildBuffers(p, tree, d.boundary);
  buildTile(p, tree, d.boundary, tile);
  std::ofstream out(report);
  out.exceptions(std::ios::badbit | std::ios::failbit);
  out << "{\"frontend\":\"hybrid\",\"portedClassCount\":" << specialized
      << ",\"generatedClasses\":[";
  for (auto &key : generated) {
    auto &cls = p.classes.at(key);
    require(!cls.ports.empty() || !cls.scala.empty(),
            "module was not materialized: " + key);
    out << (key == *generated.begin() ? "" : ",") << "\"" << key << "\"";
  }
  out << "],\"design\":" << d.report() << "}";
  out.close();
  return p;
}
} // namespace native::upstream
