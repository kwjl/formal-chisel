// Rocket Chip's blocking L1D, using the SRAM and arbiter constructors in
// rocket/DCache.scala. See ../boom-licenses for the Rocket Chip notices.
#include "rocket_cache.h"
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
  auto bytes = word / ecc, words = row / word,
       indexes = sets * block / (row / 8);
  auto untag = std::bit_width(block * sets - 1);
  Scala s(readSource(tree.rocket / "rocket/DCache.scala"));
  s.seek("class DCacheDataReq");
  s.seek("{ val addr=UInt(untagBits.W) val write=Bool() val "
         "wdata=UInt((encBits * rowBytes / eccBytes).W)"
         "val wordMask=UInt((rowBytes/subWordBytes).W) val "
         "eccMask=UInt((wordBytes/eccBytes).W) val way_en=UInt(nWays.W) }");
  record(p, "DCacheDataReq",
         {"addr: " + bits(untag), "write: U1", "wdata: " + bits(row),
          "wordMask: " + bits(words), "eccMask: " + bits(bytes),
          "way_en: " + bits(ways)});
  s.seek("class DCacheDataArray");
  s.seek("val io=IO(new Bundle { val req=Flipped(Valid(new DCacheDataReq)) "
         "val resp=Output(Vec(nWays,UInt((req.bits.wdata.getWidth).W))) })");
  record(p, "RocketValidDataReq", {"valid: U1", "bits: DCacheDataReq"});
  record(p, "RocketArrayIO",
         {"flip req: RocketValidDataReq",
          "resp: Vec(" + to_string(ways) + ", " + bits(row) + ")"});
  Module m(p, "DCacheDataArray", "DCacheDataArray", "io", "RocketArrayIO");
  auto bit = [&](string name, string value, unsigned i, unsigned width = 1) {
    m.def(name, "bits(" + value + ", " + to_string(i + width - 1) + ", " +
                    to_string(i) + ")");
    return name;
  };
  auto id = [](const string &root, unsigned i) {
    return root + "_" + to_string(i);
  };
  s.seek("val eccMask=if(eccBits==subWordBits)Seq(true.B)else "
         "io.req.bits.eccMask.asBools "
         "val wMask=if(nWays==1)eccMask else(0 until "
         "nWays).flatMap(i=>eccMask.map(_ && io.req.bits.way_en(i)))");
  for (unsigned j = 0; j < bytes; ++j)
    bit(id("eccMask", j), "io.req.bits.eccMask", j);
  for (unsigned j = 0; j < ways * bytes; ++j) {
    auto en = bit(numbered("_wMask_T", j), "io.req.bits.way_en", j / bytes);
    m.def(id("wMask", j), "and(" + id("eccMask", j % bytes) + ", " + en + ")");
  }
  s.expect(
      "val wWords=io.req.bits.wdata.grouped(encBits*(subWordBits/eccBits)) val "
      "addr=io.req.bits.addr >> rowOffBits "
      "val "
      "data_arrays=Seq.tabulate(rowBits/"
      "subWordBits){i=>DescribedSRAM(name=s\"${tileParams.baseName}_dcache_"
      "data_arrays_${i}\","
      "desc=\"DCache Data Array\",size=nSets * cacheBlockBytes / rowBytes, "
      "data=Vec(nWays*(subWordBits/eccBits),UInt(encBits.W)))}");
  for (unsigned i = 0; i < words; ++i)
    bit(id("wWords", i), "io.req.bits.wdata", i * word, word);
  m.def("addr", "shr(io.req.bits.addr, " +
                    to_string(std::bit_width(row / 8 - 1)) + ")");
  auto ty = "Vec(" + to_string(ways * bytes) + ", " + bits(ecc) + ")";
  string mem = base + "_dcache_data_arrays";
  for (unsigned i = 0; i < words; ++i)
    m.def(id(mem, i), "SyncReadMem(" + to_string(indexes) + ", " + ty + ")");
  s.expect(
      "val rdata=for((array,i)<-data_arrays.zipWithIndex)yield {"
      "val "
      "valid=io.req.valid&&((data_arrays.size==1).B||io.req.bits.wordMask(i)) "
      "when(valid&&io.req.bits.write){"
      "val wMaskSlice=(0 until "
      "wMask.size).filter(j=>i%(wordBits/subWordBits)==(j%(wordBytes/"
      "eccBytes))/(subWordBytes/eccBytes)).map(wMask(_))"
      "val wData=wWords(i).grouped(encBits) array.write(addr,VecInit((0 until "
      "nWays).flatMap(i=>wData)),wMaskSlice) }"
      "val data=array.read(addr,valid&& !io.req.bits.write) "
      "data.grouped(subWordBits/eccBits).map(_.asUInt).toSeq }"
      "(io.resp zip rdata.transpose).foreach "
      "{case(resp,data)=>resp:=data.asUInt} }");
  for (unsigned i = 0; i < words; ++i) {
    auto n = [&](const string &root) { return numbered("rdata_" + root, i); };
    auto mask =
        bit(numbered("_rdata_valid_T", i * 2), "io.req.bits.wordMask", i);
    auto any = numbered("_rdata_valid_T", i * 2 + 1),
         write = numbered("_rdata_T", i);
    m.def(any, "or(0.U(1.W), " + mask + ")");
    m.def(n("valid"), "and(io.req.valid, " + any + ")");
    m.def(write, "and(" + n("valid") + ", io.req.bits.write)");
    m.emit("when (" + write + ") {");
    for (unsigned j = 0; j < bytes; ++j)
      bit(n(id("wData", j)), id("wWords", i), j * ecc, ecc);
    auto data = numbered("_rdata_WIRE", i);
    m.def(data, "Wire(" + ty + ")");
    for (unsigned j = 0; j < ways * bytes; ++j)
      m.assign(index(data, j), n(id("wData", j % bytes)));
    m.def(n("MPORT"), "memPort(" + id(mem, i) + ", write, addr, clock)");
    for (unsigned j = 0; j < ways * bytes; ++j) {
      m.emit("when (" + id("wMask", j) + ") {");
      m.assign(index(n("MPORT"), j), index(data, j));
      m.emit("}");
    }
    m.emit("}");
    auto rd = numbered("_rdata_data_T", 2 * i),
         enable = numbered("_rdata_data_T", 2 * i + 1),
         address = numbered("_rdata_data_WIRE", i);
    m.def(rd, "eq(io.req.bits.write, 0.U(1.W))");
    m.def(enable, "and(" + n("valid") + ", " + rd + ")");
    m.def(address, "Wire(" + bits(std::bit_width(indexes - 1)) + ")");
    m.assign(address, "DontCare");
    m.emit("when (" + enable + ") {");
    m.assign(address, "addr");
    m.def(n("data"),
          "memPort(" + id(mem, i) + ", read, " + address + ", clock)");
    m.emit("}");
    for (unsigned w = 0; w < ways; ++w) {
      auto cat = [&](auto &self, unsigned j, unsigned count,
                     string prefix) -> string {
        if (count == 1)
          return index(n("data"), j);
        auto lo = self(self, j, count / 2, prefix + "_lo");
        auto hi = self(self, j + count / 2, count / 2, prefix + "_hi");
        auto out = count == bytes ? id(id("rdata", i), w)
                                  : numbered(prefix, i * ways + w);
        m.def(out, "cat(" + hi + ", " + lo + ")");
        return out;
      };
      cat(cat, w * bytes, bytes, "rdata");
    }
  }
  for (unsigned w = 0; w < ways; ++w) {
    auto tmp = id("_io_resp", w) + "_T";
    m.def(tmp, "cat(" + id("rdata_1", w) + ", " + id("rdata_0", w) + ")");
    m.assign(index("io.resp", w), tmp);
  }
  s.seek("class DCacheMetadataReq");
  s.seek("{ val write=Bool() val addr=UInt(vaddrBitsExtended.W) val "
         "idx=UInt(idxBits.W) val way_en=UInt(nWays.W) "
         "val data=UInt(cacheParams.tagCode.width(new "
         "L1Metadata().getWidth).W) }");
  record(p, "DCacheMetadataReq",
         {"write: U1", "addr: " + bits(13 + 9 * core.at("pgLevels").asInt()),
          "idx: " + bits(std::bit_width(sets - 1)), "way_en: " + bits(ways),
          "data: " + bits(port.addressBits - untag + 2)});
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
