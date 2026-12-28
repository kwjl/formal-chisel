// Rocket Chip's blocking L1D, using the SRAM and arbiter constructors in
// rocket/DCache.scala. See ../boom-licenses for the Rocket Chip notices.
#include "rocket_cache.h"
#include "bundle_eval.h"
#include "interpreter.h"
#include "library.h"
#include <bit>

namespace native::upstream {
namespace {
void cacheArray(Program &p, const Tree &tree, const Boundary &boundary,
                const Value &tile, const string &base) {
  boundary.requireManagers();
  const auto &dc = tile.at("dcache"), &core = tile.at("core");
  const auto &port = boundary.from("dcache.node");
  unsigned ways = dc.at("nWays").asInt(), row = dc.at("rowBits").asInt(),
           sets = dc.at("nSets").asInt(), block = dc.at("blockBytes").asInt(),
           word = core.at("xLen").asInt(),
           ecc = dc.at("dataECCBytes").asInt() * 8;
  require(
      ways == 4 && row == 128 && sets == 64 && block == 64 && word == 64 &&
          ecc == 8 && port.endSourceId == 2 && port.dataBits == row &&
          port.probeBytes == block && port.beatBytes == row / 8 &&
          port.hasBCE && core.at("nPMPs").asInt() == 8 &&
          core.at("vector").type == "None" &&
          core.at("pgLevels").asInt() == 3 && port.addressBits == 32 &&
          dc.at("nMSHRs").asInt() == 0 && dc.at("nMMIOs").asInt() == 1 &&
          dc.at("subWordBits").type == "None" &&
          dc.at("dataECC").type == "None" && dc.at("tagECC").type == "None" &&
          dc.at("scratch").type == "None" &&
          !dc.at("separateUncachedResp").asBool() &&
          !dc.at("acquireBeforeRelease").asBool() &&
          !dc.at("pipelineWayMux").asBool() && !dc.at("clockGate").asBool() &&
          dc.at("replacementPolicy").asString() == "random",
      "unsupported Rocket DCache parameters");
  auto path = tree.rocket / "rocket/DCache.scala";
  const auto untag = std::bit_width(block * sets - 1);
  std::map<string, int> env = {
      {"nWays", int(ways)},
      {"nSets", int(sets)},
      {"rowBits", int(row)},
      {"subWordBits", int(word)},
      {"subWordBytes", int(word / 8)},
      {"wordBits", int(word)},
      {"wordBytes", int(word / 8)},
      {"eccBits", int(ecc)},
      {"encBits", int(ecc)},
      {"eccBytes", int(ecc / 8)},
      {"rowBytes", int(row / 8)},
      {"cacheBlockBytes", int(block)},
      {"rowOffBits", int(std::bit_width(row / 8 - 1))},
      {"untagBits", int(untag)},
      {"idxBits", int(std::bit_width(sets - 1))},
      {"vaddrBitsExtended", 13 + 9 * core.at("pgLevels").asInt()}};

  elab::Source decl(path);
  Records definitions;
  elab::Layout layout(definitions, env);
  record(p, "DCacheDataReq", layout.members(decl.root, "DCacheDataReq"));
  // The pinned cache has identity ECC. Keep the type hook conditional on
  // the source selecting tagCode for L1Metadata.
  Scala s(readSource(path));
  s.seek("class DCacheMetadataReq");
  s.seek(
      "val data=UInt(cacheParams.tagCode.width(new L1Metadata().getWidth).W)");
  layout.overrides["data"] = bits(port.addressBits - untag + 2);
  record(p, "DCacheMetadataReq",
         layout.members(decl.root, "DCacheMetadataReq"));

  LinkContext links;
  links.sourceNames = true;
  links.types["DCacheDataReq"] = {"DCacheDataReq", {}};
  links.text["tileParams.baseName"] = base;
  buildLinked(p, path, "DCacheDataArray", env, links);
  vector<LinkedClass> sites;
  for (auto name : {"metaArb", "dataArb"}) {
    s.seek(string("val ") + name + "=Module(new Arbiter(new");
    auto typ = s.id();
    s.expect(",");
    auto n = program_detail::integer(s.next());
    s.expect(")with InlineInstance)");
    bool data = string(name) == "dataArb";
    require(n == (data ? 4 : 8) &&
                typ == (data ? "DCacheDataReq" : "DCacheMetadataReq"),
            "unexpected DCache arbiter");
    sites.push_back({"Arbiter" + to_string(n) + "_" + typ, {typ, int(n)}});
  }
  arbiters(p, tree, sites);
}
} // namespace
void buildBlockingCache(Program &, const Tree &, const Boundary &,
                        const Value &, const string &);
void buildRocketCache(Program &p, const Tree &t, const Boundary &b,
                      const Value &tile) {
  Scala params(readSource(t.rocket / "tile/RocketTile.scala"));
  params.seek("val baseName=");
  auto name = params.next();
  require(name.size() >= 3 && name.front() == '"' && name.back() == '"',
          "invalid Rocket tile name");
  auto base = name.substr(1, name.size() - 2);
  cacheArray(p, t, b, tile, base);
  buildBlockingCache(p, t, b, tile, base);
}
} // namespace native::upstream
