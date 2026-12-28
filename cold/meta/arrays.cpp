#include "arrays.h"
#include <bit>

namespace native::upstream {
namespace {
const string data = "BoomDuplicatedDataArray", meta = "L1MetadataArray";
string u(unsigned n, unsigned width = 0) {
  return to_string(n) + ".U(" +
         to_string(width ? width : std::max<unsigned>(1, std::bit_width(n))) +
         ".W)";
}
const string zero = u(0), one = u(1);

struct Emit {
  Module &m;
  std::map<string, unsigned> ids;
  string def(const string &id, const string &rhs) {
    auto name = numbered(id, ids[id]++);
    m.def(name, rhs);
    return name;
  }
  string bit(const string &name, const string &v, unsigned i) {
    return def(name,
               "bits(" + v + "," + to_string(i) + "," + to_string(i) + ")");
  }
  string read(const string &prefix, const string &mem, const string &addr,
              const string &en, unsigned width) {
    auto wire = def(prefix + "_WIRE", "Wire(" + bits(width) + ")");
    m.assign(wire, "DontCare");
    m.emit("when (" + en + ") {");
    m.assign(wire, addr);
    auto port = def(prefix.empty() ? "MPORT" : prefix.substr(1) + "_MPORT",
                    "memPort(" + mem + ",read," + wire + ",clock)");
    m.emit("}");
    return port;
  }
  void write(const string &mem, const string &addr, const string &value,
             const vector<string> &mask) {
    auto port = def("MPORT", "memPort(" + mem + ",write," + addr + ",clock)");
    for (unsigned i = 0; i < mask.size(); ++i) {
      m.emit("when (" + mask[i] + ") {");
      m.assign(index(port, i), index(value, i));
      m.emit("}");
    }
  }
};

struct Cache {
  unsigned sets, ways, row, word, lanes, block;
  bool single;
};

void dataArray(Program &p, Scala s, const Cache &c) {
  s.seek("abstract class AbstractBoomDataArray");
  s.seek("val read = Input(Vec(lsuWidth,Valid(new L1DataReadReq)))"
         "val write = Input(Valid(new L1DataWriteReq))"
         "val resp = Output(Vec(lsuWidth,Vec(nWays,Bits(encRowBits.W))))"
         "val s1_nacks = Output(Vec(lsuWidth,Bool()))");
  s.seek("class BoomDuplicatedDataArray");
  s.seek("val waddr = io.write.bits.addr >> rowOffBits "
         "for (j <- 0 until lsuWidth) { val raddr = io.read(j).bits.addr >> "
         "rowOffBits "
         "for (w <- 0 until nWays) { val array = DescribedSRAM(");
  s.expect(
      "name = s\"array_${w}_${j}\", desc = \"Non-blocking DCache Data Array\","
      "size = nSets * refillCycles, data = Vec(rowWords, Bits(encDataBits.W)))"
      "when (io.write.bits.way_en(w) && io.write.valid) {"
      "val data = VecInit((0 until rowWords) map (i => "
      "io.write.bits.data(encDataBits*(i+1)-1,encDataBits*i)))"
      "array.write(waddr,data,io.write.bits.wmask.asBools) }"
      "if (dcacheSinglePorted) io.resp(j)(w) := "
      "RegNext(array.read(raddr,io.read(j).bits.way_en(w) && "
      "io.read(j).valid).asUInt)"
      "else io.resp(j)(w) := "
      "RegNext(array.read(raddr,io.read(j).valid).asUInt) }"
      "io.s1_nacks(j) :=");
  bool nack = s.take("true");
  if (!nack)
    s.expect("false");
  s.expect(".B } }");
  auto lanes = to_string(c.lanes), ways = to_string(c.ways);
  record(p, data + "IO",
         {"flip read: Vec(" + lanes + ", Valid_L1DataReadReq)",
          "flip write: Valid_L1DataWriteReq",
          "resp: Vec(" + lanes + ", Vec(" + ways + ", " + bits(c.row) + "))",
          "s1_nacks: " + vec(c.lanes)});
  Module m(p, data, data, "io", data + "IO");
  Emit g{m, {}};
  unsigned depth = c.sets * (c.block * 8 / c.row), words = c.row / c.word;
  // The write address is a byte offset within the indexed cache.
  auto offset = to_string(std::bit_width(c.row / 8 - 1));
  auto row = "Vec(" + to_string(words) + ", " + bits(c.word) + ")";
  m.def("waddr", "shr(io.write.bits.addr," + offset + ")");
  for (unsigned j = 0; j < c.lanes; ++j) {
    auto read = index("io.read", j);
    auto raddr = g.def("raddr", "shr(" + read + ".bits.addr," + offset + ")");
    for (unsigned w = 0; w < c.ways; ++w) {
      auto mem = g.def("array_" + to_string(w) + "_" + to_string(j),
                       "SyncReadMem(" + to_string(depth) + "," + row + ")");
      auto sel = g.bit("_T", "io.write.bits.way_en", w);
      auto we = g.def("_T", "and(" + sel + ",io.write.valid)");
      m.emit("when (" + we + ") {");
      vector<string> values, mask;
      for (unsigned i = 0; i < words; ++i)
        values.push_back(g.def("_data_T", "bits(io.write.bits.data," +
                                              to_string((i + 1) * c.word - 1) +
                                              "," + to_string(i * c.word) +
                                              ")"));
      auto wire = g.def("data", "Wire(" + row + ")");
      for (unsigned i = 0; i < words; ++i)
        m.assign(index(wire, i), values[i]);
      for (unsigned i = 0; i < words; ++i)
        mask.push_back(g.bit("_T", "io.write.bits.wmask", i));
      g.write(mem, "waddr", wire, mask);
      m.emit("}");
      auto prefix = "_io_resp_" + to_string(j) + "_" + to_string(w);
      auto enable = read + ".valid";
      if (c.single) {
        auto bit = g.bit(prefix + "_T", read + ".bits.way_en", w);
        enable = g.def(prefix + "_T", "and(" + bit + "," + enable + ")");
      }
      auto port = g.read(prefix, mem, raddr, enable, std::bit_width(depth - 1));
      auto value = index(port, 0);
      for (unsigned i = 1; i < words; ++i)
        value =
            g.def(prefix + "_T", "cat(" + index(port, i) + "," + value + ")");
      auto reg = g.def(prefix.substr(1) + "_REG", "Reg(U, clock)");
      m.assign(reg, value);
      m.assign(index(index("io.resp", j), w), reg);
    }
    m.assign(index("io.s1_nacks", j), nack ? one : zero);
  }
}

void metadata(Program &p, const Tree &tree, const Cache &c, unsigned tag) {
  Scala s(readSource(tree.rocket / "rocket/HellaCache.scala"));
  s.seek("class L1MetadataArray");
  s.seek("val rstVal = onReset() val io = IO(new Bundle {"
         "val read = Flipped(Decoupled(new L1MetaReadReq))"
         "val write = Flipped(Decoupled(new L1MetaWriteReq))"
         "val resp = Output(Vec(nWays,rstVal.cloneType)) })");
  s.expect("val rst_cnt = RegInit(0.U(log2Up(nSets+1).W))"
           "val rst = rst_cnt < nSets.U val waddr = "
           "Mux(rst,rst_cnt,io.write.bits.idx)"
           "val wdata = Mux(rst,rstVal,io.write.bits.data).asUInt");
  Scala coherence(readSource(tree.rocket / "tilelink/Metadata.scala"));
  coherence.seek(
      "object ClientStates { val width = 2 def Nothing = 0.U(width.W)");
  coherence.seek("def onReset = ClientMetadata(ClientStates.Nothing)");
  record(p, meta + "IO",
         {"flip read: DecoupledIO_L1MetaReadReq",
          "flip write: DecoupledIO_L1MetaWriteReq",
          "resp: Vec(" + to_string(c.ways) + ", L1Metadata)"});
  Module m(p, meta, meta, "io", meta + "IO");
  Emit g{m, {}};
  auto width = std::bit_width(c.sets);
  m.def("rstVal_meta", "Wire(ClientMetadata)");
  m.assign("rstVal_meta.state", u(0, 2));
  m.def("rstVal", "Wire(L1Metadata)");
  m.assign("rstVal.tag", u(tag));
  m.assign("rstVal.coh", "rstVal_meta");
  m.def("rst_cnt",
        "RegInit(" + bits(width) + ",clock,reset," + u(0, width) + ")");
  m.def("rst", "lt(rst_cnt," + u(c.sets) + ")");
  m.def("waddr", "mux(rst,rst_cnt,io.write.bits.idx)");
  m.def("_wdata_T", "mux(rst,rstVal,io.write.bits.data)");
  m.def("wdata", "cat(_wdata_T.coh.state,_wdata_T.tag)");
  vector<string> mask;
  for (string rw : {"write", "read"}) {
    string name = rw == "write" ? "wmask" : "rmask", t = "_" + name + "_T";
    s.expect("val " + name + " = Mux(rst || (nWays == 1).B, (-1).S, io." + rw +
             ".bits.way_en.asSInt).asBools");
    auto all = g.def(t, "or(rst," + u(c.ways == 1) + ")");
    auto v = g.def(t, "asSInt(io." + rw + ".bits.way_en)");
    auto sel = g.def(t, "mux(" + all + ",(-1).S(1.W)," + v + ")");

    for (unsigned i = 0; i < c.ways; ++i) {
      auto bit = g.bit(name + "_" + to_string(i), sel, i);
      if (rw == "write")
        mask.push_back(bit);
    }
  }
  s.expect(
      "when (rst) { rst_cnt := rst_cnt+1.U } val metabits = rstVal.getWidth "
      "val tag_array = SyncReadMem(nSets,Vec(nWays,UInt(metabits.W)))"
      "val wen = rst || io.write.valid when (wen) { "
      "tag_array.write(waddr,VecInit.fill(nWays)(wdata),wmask) }"
      "io.resp := "
      "tag_array.read(io.read.bits.idx,io.read.fire).map(_.asTypeOf("
      "chiselTypeOf(rstVal)))"
      "io.read.ready := !wen io.write.ready := !rst }");
  m.emit("when (rst) {");
  m.def("_rst_cnt_T", "add(rst_cnt," + one + ")");
  m.def("_rst_cnt_T_1", "tail(_rst_cnt_T,1)");
  m.assign("rst_cnt", "_rst_cnt_T_1");
  m.emit("}");
  unsigned mb = p.bundles.at("L1Metadata").width;
  auto row = "Vec(" + to_string(c.ways) + "," + bits(mb) + ")";
  m.def("tag_array", "SyncReadMem(" + to_string(c.sets) + "," + row + ")");
  m.def("wen", "or(rst,io.write.valid)");
  m.emit("when (wen) {");
  g.def("_WIRE", "Wire(" + row + ")");
  for (unsigned i = 0; i < c.ways; ++i)
    m.assign(index("_WIRE", i), "wdata");
  g.def("_T", "bits(waddr," + to_string(width - 2) + ",0)");
  g.write("tag_array", "_T", "_WIRE", mask);
  m.emit("}");
  auto fire = g.def("_T", "and(io.read.ready,io.read.valid)");
  auto port = g.read("", "tag_array", "io.read.bits.idx", fire, width - 1);
  vector<string> values;
  for (unsigned i = 0; i < c.ways; ++i) {
    auto w = g.def("_WIRE", "Wire(L1Metadata)");
    auto addr = g.def("_WIRE", "Wire(" + bits(mb) + ")");
    m.assign(addr, index(port, i));
    m.assign(w + ".tag",
             g.def("_T", "bits(" + addr + "," + to_string(mb - 3) + ",0)"));
    m.assign(w + ".coh.state",
             g.def("_T", "bits(" + addr + "," + to_string(mb - 1) + "," +
                             to_string(mb - 2) + ")"));
    values.push_back(w);
  }
  for (unsigned i = 0; i < c.ways; ++i)
    m.assign(index("io.resp", i), values[i]);
  for (string rw : {"read", "write"}) {
    string t = "_io_" + rw + "_ready_T";
    m.def(t, "eq(" + string(rw == "read" ? "wen" : "rst") + "," + zero + ")");
    m.assign("io." + rw + ".ready", t);
  }
}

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
  Cache c{
      unsigned(dc.at("nSets").asInt()),      unsigned(dc.at("nWays").asInt()),
      unsigned(dc.at("rowBits").asInt()),    64,
      unsigned(core.at("lsuWidth").asInt()), b.from("dcache.node").probeBytes,
      core.at("dcacheSinglePorted").asBool()};
  require(c.sets == 64 && c.ways == 8 && c.row == 128 && c.block == 64 &&
              c.lanes > 0 && c.lanes <= 4,
          "unsupported array shape");
  Scala src(readSource(tree.boom / "lsu/dcache.scala"));
  dataArray(p, src, c);
  src.seek("def onReset = L1Metadata(");
  auto tag = program_detail::integer(src.next());
  require(tag >= 0 && tag < 1 << 20, "invalid metadata reset tag");
  src.expect(".U,ClientMetadata.onReset) val meta = Seq.fill(lsuWidth) { "
             "Module(new L1MetadataArray(onReset _)) }");
  src.seek("val data = Module(if (boomParams.numDCacheBanks == 1) new "
           "BoomDuplicatedDataArray else new BoomBankedDataArray)");
  metadata(p, tree, c, tag);
  permissions(p, tree, b);
}
} // namespace native::upstream
