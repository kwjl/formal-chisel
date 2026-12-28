#include "arrays.h"
#include "interpreter.h"
#include <bit>

namespace native::upstream {
namespace {
const string data = "BoomDuplicatedDataArray", meta = "L1MetadataArray";
string u(unsigned n, unsigned width = 0) {
  return to_string(n) + ".U(" +
         to_string(width ? width : std::max<unsigned>(1, std::bit_width(n))) +
         ".W)";
}
const string zero = u(0);

struct Emit {
  Module &m;
  std::map<string, unsigned> ids;
  string def(const string &id, const string &rhs) {
    auto name = numbered(id, ids[id]++);
    m.def(name, rhs);
    return name;
  }
};

// Execute PMAChecker for the two aligned regions of the tile boundary.
// The sole discriminating bit is the upper address bit. Properties shared
// by both regions have an empty routing mask and use a one-element Mux1H.
void permissions(Program &p, const Tree &tree, const Boundary &b) {
  const string key = "PMAChecker";
  b.requireManagers();
  Scala tl(readSource(tree.rocket / "tilelink/Parameters.scala"));
  tl.seek("def findSafe(address: UInt) = "
          "VecInit(sortedSlaves.map(_.address.map(_.contains(address)).reduce(_"
          " || _)))");
  tl.seek("val reductionMask = AddressDecoder(groups.map(_._2))");
  tl.seek("Mux1H(fastPropertyGroup(p).map { case (v,a) => "
          "(a.map(_.contains(address)).reduce(_||_),d(v)) })");
  auto regions = b.regions;
  std::sort(regions.begin(), regions.end(),
            [](auto &a, auto &b) { return a.base < b.base; });
  Scala s(readSource(tree.rocket / "rocket/PMA.scala"));
  s.seek("class PMAChecker");
  s.seek("val paddr = Input(UInt()) val resp = Output(new Bundle {");
  vector<string> fields;
  while (s.take("val")) {
    fields.push_back(s.id() + ": U1");
    s.expect("= Bool()");
  }
  s.expect("}) }) val legal_address = manager.findSafe(io.paddr).reduce(_||_)"
           "def fastCheck(member:TLManagerParameters => Boolean) ="
           "legal_address && manager.fastProperty(io.paddr,member,(b:Boolean) "
           "=> b.B)");
  record(p, "PmaResult", fields);
  record(p, "PmaIO", {"flip paddr: U", "resp: PmaResult"});
  Module m(p, key, key, "io", "PmaIO");
  Emit g{m, {}};
  auto contains = [&](string prefix, uint64_t base, int64_t mask) {
    auto t = "_" + prefix + "_T";
    auto x = g.def(t, "xor(io.paddr," + u(base) + ")");
    auto z = g.def(t, "cvt(" + x + ")");
    auto signedMask =
        "(" + to_string(mask) + ").S(" +
        to_string(std::bit_width(uint64_t(mask < 0 ? ~mask : mask)) + 1) +
        ".W)";
    auto v = g.def(t, "and(" + z + "," + signedMask + ")");
    auto a = g.def(t, "asSInt(" + v + ")");
    return g.def(t, "eq(" + a + ",(0).S(1.W))");
  };
  vector<string> select;
  for (auto &r : regions)
    select.push_back(contains("legal_address", r.base, -int64_t(r.mask + 1)));
  m.def("_legal_address_WIRE", "Wire(" + vec(select.size()) + ")");
  for (unsigned i = 0; i < select.size(); ++i)
    m.assign(index("_legal_address_WIRE", i), select[i]);
  m.def("legal_address", "or(_legal_address_WIRE[0],_legal_address_WIRE[1])");
  std::set<string> seen;
  while (s.take("io.resp.")) {
    auto field = s.id();
    require(seen.insert(field).second, "duplicate PMA field");
    s.expect(":= fastCheck(");
    if (!s.take("_."))
      s.expect(
          "Seq(RegionType.PUT_EFFECTS,RegionType.GET_EFFECTS) contains _.");
    auto property = s.id();
    s.expect(")");
    auto check = [&](const diplomacy::Region &r) -> bool {
      if (property == "supportsAcquireB")
        return r.acquireB.max;
      if (property == "supportsGet")
        return r.get.max;
      if (property == "supportsPutFull")
        return r.putFull.max;
      if (property == "supportsPutPartial")
        return r.putPartial.max;
      if (property == "supportsLogical" || property == "supportsArithmetic")
        return false;
      if (property == "executable")
        return r.executable;
      if (property == "regionType")
        return r.kind == "GET_EFFECTS" || r.kind == "PUT_EFFECTS";
      throw std::runtime_error("unsupported PMA property " + property);
    };
    string name = "io_resp_" + field, t = "_" + name + "_T", v;
    if (check(regions[0]) == check(regions[1])) {
      contains(name, 0, 0);
      v = u(check(regions[0]));
    } else {
      vector<string> sels, values;
      for (auto &r : regions)
        sels.push_back(contains(name, r.base, regions[1].base));
      for (unsigned i = 0; i < sels.size(); ++i)
        values.push_back(g.def(t, "mux(" + sels[i] + "," +
                                      u(check(regions[i])) + "," + zero + ")"));
      auto ored = g.def(t, "or(" + values[0] + "," + values[1] + ")");
      v = g.def("_" + name + "_WIRE", "Wire(U1)");
      m.assign(v, ored);
    }
    m.assign("io.resp." + field, g.def(t, "and(legal_address," + v + ")"));
  }
  s.expect("}");
  require(seen.size() == fields.size(), "incomplete PMA fields");
}
} // namespace
void buildPMA(Program &p, const Tree &t, const Boundary &b) {
  permissions(p, t, b);
}

void arraysClasses(std::set<string> &keys, const Boundary &) {
  keys.insert({data, meta, "PMAChecker"});
}

void buildArrays(Program &p, const Tree &tree, const Boundary &b,
                 const Value &tile) {
  auto &core = tile.at("core"), &dc = tile.at("dcache");
  require(core.at("numDCacheBanks").asInt() == 1,
          "expected duplicated data array");
  require(dc.at("dataECC").type == "None" && dc.at("tagECC").type == "None" &&
              dc.at("blockBytes").asInt() ==
                  int(b.from("dcache.node").probeBytes),
          "unsupported ECC or block size");
  const auto path = tree.boom / "lsu/dcache.scala";
  const string lanesName =
      tree.boom.filename() == "v3" ? "memWidth" : "lsuWidth";
  int sets = dc.at("nSets").asInt(), ways = dc.at("nWays").asInt(),
      row = dc.at("rowBits").asInt(), word = core.at("xLen").asInt(),
      lanes = core.at(lanesName).asInt(), block = dc.at("blockBytes").asInt();
  require(sets == 64 && ways == 8 && row == 128 && block == 64 && word == 64 &&
              lanes > 0 && lanes <= 4,
          "unsupported array shape");
  Scala src(readSource(path));
  src.seek("val meta = Seq.fill(" + lanesName +
           ") { Module(new L1MetadataArray(onReset "
           "_)) }");
  src.seek("val data = Module(if (boomParams.numDCacheBanks == 1) new "
           "BoomDuplicatedDataArray else new BoomBankedDataArray)");

  LinkContext links;
  links.sourceNames = true;
  links.traits.insert("HasL1HellaCacheParameters");
  for (auto type : {"L1DataReadReq", "L1DataWriteReq"})
    links.types[type] = {type, {}};
  buildLinked(
      p, path, data,
      {{lanesName, lanes},
       {"nSets", sets},
       {"nWays", ways},
       {"refillCycles", block * 8 / row},
       {"rowWords", row / word},
       {"encDataBits", word},
       {"encRowBits", row},
       {"rowOffBits", int(std::bit_width(unsigned(row / 8 - 1)))},
       {"dcacheSinglePorted",
        lanesName == "lsuWidth" && core.at("dcacheSinglePorted").asBool()}},
      links);

  // BOOM passes its method as a closure. Bind it in the source scope
  // where the companion objects for metadata and coherence are declared.
  links.types.clear();
  for (auto type :
       {"ClientMetadata", "L1Metadata", "L1MetaReadReq", "L1MetaWriteReq"})
    links.types[type] = {type, {}};
  links.dependencies = {tree.rocket / "tilelink/Metadata.scala"};
  links.methods.push_back({path, "BoomNonBlockingDCacheModule", "onReset"});
  buildLinked(p, tree.rocket / "rocket/HellaCache.scala", meta,
              {{"nWays", ways}, {"nSets", sets}}, links);
  permissions(p, tree, b);
}
} // namespace native::upstream
