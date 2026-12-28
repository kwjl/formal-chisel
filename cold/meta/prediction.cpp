#include "prediction.h"
#include "regfile.h"
#include <bit>

namespace native::upstream {
namespace {
unsigned number(Scala &s) {
  int n = program_detail::integer(s.next());
  require(n >= 0 && n < 65536, "invalid predictor constant");
  return n;
}
string u(unsigned n, unsigned width = 0) {
  return to_string(n) + ".U(" +
         to_string(width ? width : std::max<unsigned>(1, std::bit_width(n))) +
         ".W)";
}
string vecOf(unsigned n, const string &t) {
  return "Vec(" + to_string(n) + ", " + t + ")";
}
const string zero = u(0), one = u(1);
unsigned lg(unsigned n) {
  require(n, "invalid log2Ceil");
  return std::bit_width(n - 1);
}
string tmp(const string &name) {
  return name.empty() ? "_T" : "_" + name + "_T";
}

// Chisel expression helpers. Prefixes are supplied by the enclosing Scala
// binding. Names allocated in a loop share one module-local counter.
struct Emit {
  Module &m;
  std::map<string, unsigned> ids;
  explicit Emit(Module &module) : m(module) {}
  string fresh(const string &name) { return numbered(name, ids[name]++); }
  string def(const string &name, const string &rhs) {
    auto n = fresh(name);
    m.def(n, rhs);
    return n;
  }
  string op(const string &name, const string &opcode, const string &a,
            const string &b = "", const string &c = "") {
    return def(name, opcode + "(" + a + (b.empty() ? "" : "," + b) +
                         (c.empty() ? "" : "," + c) + ")");
  }
  string slice(const string &name, const string &src, unsigned hi,
               unsigned lo) {
    return op(name, "bits", src, to_string(hi), to_string(lo));
  }
  string resize(const string &t, const string &a, unsigned width) {
    return slice(t, op(t, "or", a, u(0, width)), width - 1, 0);
  }
  string bit(const string &name, const string &src, unsigned i) {
    return slice(name, src, i, i);
  }
  string inv(const string &name, const string &src) {
    return op(name, "eq", src, zero);
  }
  string reg(const string &name, const string &type) {
    return op(name, "Reg", type, "clock");
  }
  string next(const string &name, const string &src, const string &type = "U") {
    auto r = reg(name, type);
    m.assign(r, src);
    return r;
  }
  string init(const string &name, unsigned width, unsigned value = 0) {
    return def(name, "RegInit(" + bits(width) + ", clock, reset, " +
                         u(value, width) + ")");
  }
  string inc(const string &t, const string &src, const string &v = one,
             bool subtract = false) {
    return op(t, "tail", op(t, subtract ? "sub" : "add", src, v), "1");
  }
  string wire(const string &name, const string &type,
              const string &value = "") {
    auto v = op(name, "Wire", type);
    if (!value.empty())
      m.assign(v, value);
    return v;
  }
  string fill(const string &name, const string &type,
              const vector<string> &values) {
    auto v = wire(name, vecOf(values.size(), type));
    for (unsigned i = 0; i < values.size(); ++i)
      m.assign(index(v, i), values[i]);
    return v;
  }
  vector<string> bools(const string &t, const string &v, unsigned n) {
    vector<string> a;
    for (unsigned i = 0; i < n; ++i)
      a.push_back(bit(t, v, i));
    return a;
  }
  string pack(const string &t, const vector<string> &xs,
              const string &name = "") {
    require(!xs.empty(), "cannot concatenate zero predictor inputs");
    if (xs.size() == 1)
      return xs.front();
    auto mid = xs.begin() + xs.size() / 2;
    string root;
    if (!name.empty())
      root = name + "_";
    else if (t != "_T")
      root = t.substr(1, t.size() - 3) + "_";
    auto lo = pack(t, {xs.begin(), mid}, root + "lo");
    auto hi = pack(t, {mid, xs.end()}, root + "hi");
    return op(name.empty() ? t : name, "cat", hi, lo);
  }
  vector<string> elems(const string &x, unsigned n, const string &suffix = "") {
    vector<string> v;
    for (unsigned i = 0; i < n; ++i)
      v.push_back(index(x, i) + suffix);
    return v;
  }
  string reduce(const string &t, const string &x, unsigned n,
                const string &name = "") {
    string result = index(x, 0);
    for (unsigned i = 1; i < n; ++i)
      result =
          op(i == n - 1 && !name.empty() ? name : t, "or", result, index(x, i));
    return result;
  }
  void when(const string &v) { m.emit("when (" + v + ") {"); }
  void otherwise() { m.emit("} else {"); }
  void end() { m.emit("}"); }
  void reset(unsigned rows) {
    init("doing_reset", 1, 1);
    init("reset_idx", lg(rows));
    m.assign("reset_idx", inc("_reset_idx_T", "reset_idx", "doing_reset"));
    when(op("_T", "eq", "reset_idx", u(rows - 1)));
    m.assign("doing_reset", zero);
    end();
  }
  string read(const string &name, const string &mem, const string &addr,
              const string &enable, unsigned width, unsigned actual,
              bool named = false) {
    auto w = wire(name.empty() ? "_WIRE" : "_" + name + "_WIRE", bits(actual),
                  "DontCare");
    when(enable);
    m.assign(w, addr);
    auto idx = width < actual ? slice(tmp(name), w, width - 1, 0) : w;
    auto v = def(name.empty() ? "MPORT"
                 : named      ? name + "_MPORT"
                              : name,
                 "memPort(" + mem + ",read," + idx + ",clock)");
    end();
    return v;
  }
  void write(const string &mem, const string &addr, const string &value,
             const vector<string> &mask) {
    auto p = def("MPORT", "memPort(" + mem + ",write," + addr + ",clock)");
    for (unsigned i = 0; i < mask.size(); ++i) {
      when(mask[i]);
      m.assign(index(p, i), index(value, i));
      end();
    }
  }
};

struct Table {
  unsigned rows, hist, tag;
};
string tableKey(unsigned i) {
  return i ? "TageTable_Variant" + to_string(i + 1) : "TageTable";
}

struct TageParams {
  vector<Table> tables;
  unsigned period;
  bool single = false, separate = false;
  explicit TageParams(Scala s) {
    s.seek(
        "case class BoomTageParams(tableInfo: Seq[Tuple3[Int,Int,Int]]=Seq(");
    do {
      s.expect("(");
      auto rows = number(s);
      s.expect(",");
      auto hist = number(s);
      s.expect(",");
      auto tag = number(s);
      s.expect(")");
      require(std::has_single_bit(rows) && rows >= 2 && hist > 0 &&
                  hist <= 64 && tag > 0 && tag <= 32,
              "invalid TageTable dimensions");
      tables.push_back({rows, hist, tag});
    } while (s.take(","));
    s.expect("), uBitPeriod: Int =");
    period = number(s);
    separate = !s.take(",singlePorted:Boolean =");
    if (!separate) {
      single = s.take("true");
      if (!single)
        s.expect("false");
    }
    s.expect(")");
    require(tables.size() == 6 && std::has_single_bit(period) && period > 1,
            "expected six TAGE tables and power-of-two uBitPeriod");
    s.seek(
        "val tt = params.tableInfo map { case (n,l,s) => { val t = Module(new "
        "TageTable(n,s,l,params.uBitPeriod");
    if (!separate)
      s.expect(",params.singlePorted");
    s.expect("))");
  }
};

void table(Program &p, Scala s, const TageParams &params, unsigned i,
           unsigned bank, unsigned fetch) {
  auto [rows, hist, tag] = params.tables[i];
  unsigned ib = lg(rows), ub = lg(params.period), eb = tag + 4;
  s.seek("class TageTable");
  s.seek("val nWrBypassEntries =");
  unsigned bypass = number(s);
  require(bypass == 2, "requires two TAGE bypass entries");
  s.expect("val io = IO(new Bundle");
  s.skipBlock();
  s.expect(") def compute_folded_hist(hist: UInt,l:Int) = {"
           "val nChunks = (histLength + l - 1) / l "
           "val hist_chunks = (0 until nChunks) map {i => "
           "hist(min((i+1)*l,histLength)-1,i*l)}"
           "hist_chunks.reduce(_^_) }");
  s.seek(
      "val idx_history = compute_folded_hist(hist,log2Ceil(nRows))"
      "val idx = (unhashed_idx ^ idx_history)(log2Ceil(nRows)-1,0)"
      "val tag_history = compute_folded_hist(hist,tagSz)"
      "val tag = ((unhashed_idx >> log2Ceil(nRows)) ^ tag_history)(tagSz-1,0)");
  s.seek("Mux(!taken,Mux(ctr === 0.U,0.U,ctr - 1.U),Mux(ctr === 7.U,7.U,ctr + "
         "1.U))");
  s.seek("val doing_reset = RegInit(true.B) val reset_idx = "
         "RegInit(0.U(log2Ceil(nRows).W))");
  s.seek("class TageEntry extends Bundle {val valid = Bool() val tag = "
         "UInt(tagSz.W) val ctr = UInt(3.W)}");
  string entry = tableKey(i) + "Entry";
  record(p, entry, {"valid: U1", "tag: " + bits(tag), "ctr: U3"});
  Module m(p, tableKey(i), "TageTable", "io",
           params.separate ? "Bundle_18" : "Bundle_16");
  Emit g(m);
  g.reset(rows);
  auto hash = [&](const string &idx, const string &key, const string &pc,
                  const string &history) {
    auto unhashed = g.op("_T", "shr", pc, to_string(lg(fetch)));
    for (bool isTag : {false, true}) {
      unsigned width = isTag ? tag : ib;
      string label = isTag ? "tag_history" : "idx_history";
      vector<string> chunks;
      for (unsigned j = 0; j < hist; j += width)
        chunks.push_back(g.slice(width >= hist ? label
                                               : label + "_hist_chunks_" +
                                                     to_string(j / width),
                                 history, std::min(hist, j + width) - 1, j));
      auto fold = chunks.front();
      for (unsigned j = 1; j < chunks.size(); ++j)
        fold = g.op(j + 1 == chunks.size() ? label : tmp(label), "xor", fold,
                    chunks[j]);
      string name = isTag ? "tag" : "idx";
      auto x =
          isTag ? g.op(tmp(name), "shr", unhashed, to_string(ib)) : unhashed;
      auto v = g.op(tmp(name), "xor", x, fold);
      g.slice(isTag ? key : idx, v, width - 1, 0);
    }
  };
  s.seek("val (s1_hashed_idx,s1_tag) = "
         "compute_tag_and_hash(fetchIdx(io.f1_req_pc),io.f1_req_ghist)");
  hash("s1_hashed_idx", "s1_tag", "io.f1_req_pc", "io.f1_req_ghist");
  string us, mem;
  if (params.separate) {
    // BOOM v3 keeps the two usefulness bits in independent memories.
    for (string id : {"hi_us", "lo_us"}) {
      s.expect("val " + id + " = SyncReadMem(nRows,Vec(bankWidth,Bool()))");
      g.op(id, "SyncReadMem", to_string(rows), vec(bank));
    }
    s.expect(
        "val table = SyncReadMem(nRows,Vec(bankWidth,UInt(tageEntrySz.W)))");
    mem = g.op("table", "SyncReadMem", to_string(rows), vecOf(bank, bits(eb)));
    s.seek("val s2_tag = RegNext(s1_tag) val s2_req_rtage = "
           "VecInit(table.read(s1_hashed_idx, "
           "io.f1_req_valid).map(_.asTypeOf(new TageEntry)))");
    g.next("s2_tag", "s1_tag");
    auto port = g.read("s2_req_rtage", mem, "s1_hashed_idx", "io.f1_req_valid",
                       ib, ib, true);
    vector<string> loaded;
    for (auto &lane : g.elems(port, bank)) {
      auto v = g.wire("_s2_req_rtage_WIRE", entry);
      auto raw = g.wire("_s2_req_rtage_WIRE", bits(eb), lane);
      m.assign(v + ".ctr", g.slice("_s2_req_rtage_T", raw, 2, 0));
      m.assign(v + ".tag", g.slice("_s2_req_rtage_T", raw, tag + 2, 3));
      m.assign(v + ".valid", g.bit("_s2_req_rtage_T", raw, tag + 3));
      loaded.push_back(v);
    }
    auto result = g.wire("s2_req_rtage", vecOf(bank, entry));
    for (unsigned w = 0; w < bank; ++w)
      m.connect(entry, index(result, w), loaded[w]);
    for (string part : {"hi", "lo"}) {
      auto id = "s2_req_r" + part + "us";
      s.expect("val " + id + "=" + part +
               "_us.read(s1_hashed_idx,io.f1_req_valid)");
      g.read(id, part + "_us", "s1_hashed_idx", "io.f1_req_valid", ib, ib);
    }
  } else {
    s.expect("val us = SyncReadMem(nRows,Vec(bankWidth*2,Bool()))"
             "val table = SyncReadMem(nRows,Vec(bankWidth,UInt(tageEntrySz.W)))"
             "us.suggestName(s\"tage_u_${histLength}\") "
             "table.suggestName(s\"tage_table_${histLength}\")");
    us = g.op("tage_u_" + to_string(hist), "SyncReadMem", to_string(rows),
              vec(bank * 2));
    mem = g.op("tage_table_" + to_string(hist), "SyncReadMem", to_string(rows),
               vecOf(bank, bits(eb)));
    g.next("s2_tag", "s1_tag");
    g.wire("s2_req_rtage", vecOf(bank, entry));
    g.wire("s2_req_rus", vec(bank * 2));
  }
  s.seek("val s2_req_rhits = VecInit(s2_req_rtage.map(e => e.valid && e.tag "
         "=== s2_tag && !doing_reset))");
  vector<string> hits;
  for (auto &v : g.elems("s2_req_rtage", bank)) {
    string t = "_s2_req_rhits_T";
    auto hit = g.op(t, "eq", v + ".tag", "s2_tag");
    hit = g.op(t, "and", v + ".valid", hit);
    hits.push_back(g.op(t, "and", hit, g.inv(t, "doing_reset")));
  }
  g.fill("s2_req_rhits", "U1", hits);
  for (unsigned w = 0; w < bank; ++w) {
    if (params.separate) {
      auto r = index("io.f3_resp", w);
      string name = "io_f3_resp_" + to_string(w);
      m.assign(r + ".valid",
               g.next(name + "_valid_REG", index("s2_req_rhits", w), "U1"));
      auto value = g.op("_" + name + "_bits_u_T", "cat",
                        index("s2_req_rhius", w), index("s2_req_rlous", w));
      m.assign(r + ".bits.u", g.next(name + "_bits_u_REG", value));
      m.assign(r + ".bits.ctr", g.next(name + "_bits_ctr_REG",
                                       index("s2_req_rtage", w) + ".ctr"));
      continue;
    }
    auto r = index("io.f2_resp", w);
    m.assign(r + ".valid", index("s2_req_rhits", w));
    m.assign(r + ".bits.u",
             g.op("_io_f2_resp_" + to_string(w) + "_bits_u_T", "cat",
                  index("s2_req_rus", w * 2 + 1), index("s2_req_rus", w * 2)));
    m.assign(r + ".bits.ctr", index("s2_req_rtage", w) + ".ctr");
  }
  s.seek("val clear_u_ctr = "
         "RegInit(0.U((log2Ceil(uBitPeriod)+log2Ceil(nRows)+1).W))");
  string ctr = "clear_u_ctr";
  g.init(ctr, ub + ib + 1);
  g.when("doing_reset");
  m.assign(ctr, one);
  g.otherwise();
  m.assign(ctr, g.inc(tmp(ctr), ctr));
  g.end();
  g.inv("doing_clear_u", g.slice("_doing_clear_u_T", ctr, ub - 1, 0));
  vector<string> duplicated;
  if (params.separate) {
    for (string part : {"hi", "lo"}) {
      auto name = "doing_clear_u_" + part;
      s.seek("val " + name +
             "=doing_clear_u && "
             "clear_u_ctr(log2Ceil(uBitPeriod)+log2Ceil(nRows))===");
      auto level = number(s);
      s.expect(".U");
      auto selected =
          g.op(tmp(name), "eq", g.bit(tmp(name), ctr, ib + ub), u(level));
      g.op(name, "and", "doing_clear_u", selected);
    }
    g.op("clear_u_idx", "shr", ctr, to_string(ub));
  } else {
    for (string v : {"clear_u_hi", "clear_u_lo"})
      g.op(v, "eq", g.bit(tmp(v), ctr, ub + ib), u(v == "clear_u_hi"));
    g.op("clear_u_idx", "shr", ctr, to_string(ub));
    vector<string> alternating;
    for (unsigned j = 0; j < bank * 2; ++j) {
      alternating.push_back(j % 2 ? "clear_u_hi" : "clear_u_lo");
      duplicated.push_back(index("io.update_u_mask", j / 2));
    }
    auto clear = g.fill("_clear_u_mask_WIRE", "U1", alternating);
    g.pack("_clear_u_mask_T", g.elems(clear, bank * 2), "clear_u_mask");
  }
  s.seek("val (update_idx,update_tag) = "
         "compute_tag_and_hash(fetchIdx(io.update_pc),io.update_hist)");
  hash("update_idx", "update_tag", "io.update_pc", "io.update_hist");
  g.wire("update_wdata", vecOf(bank, entry));
  if (params.separate) {
    s.expect(
        "val update_wdata=Wire(Vec(bankWidth,new TageEntry)) "
        "table.write(Mux(doing_reset,reset_idx,update_idx), "
        "Mux(doing_reset,VecInit(Seq.fill(bankWidth){0.U(tageEntrySz.W)}),"
        "VecInit(update_wdata.map(_.asUInt))),"
        "Mux(doing_reset,~(0.U(bankWidth.W)),io.update_mask.asUInt).asBools)");
    auto addr = g.op("_T", "mux", "doing_reset", "reset_idx", "update_idx");
    auto reset = g.fill("_WIRE", bits(eb), vector<string>(bank, u(0, eb)));
    vector<string> packed;
    for (auto &v : g.elems("update_wdata", bank))
      packed.push_back(g.pack("_T", {v + ".ctr", v + ".tag", v + ".valid"}));
    auto values = g.fill("_WIRE", bits(eb), packed);
    auto data = g.op("_T", "mux", "doing_reset", reset, values);
    auto mask = [&](const string &test, const string &input) {
      auto all = g.op("_T", "not", u(0, bank));
      auto flags = g.pack("_T", g.elems(input, bank));
      return g.bools("_T", g.op("_T", "mux", test, all, flags), bank);
    };
    g.write(mem, addr, data, mask("doing_reset", "io.update_mask"));
    for (string part : {"hi", "lo"}) {
      auto id = "update_" + part + "_wdata", clear = "doing_clear_u_" + part;
      s.expect("val " + id + "=Wire(Vec(bankWidth,Bool())) " + part +
               "_us.write("
               "Mux(doing_reset,reset_idx,Mux(" +
               clear +
               ",clear_u_idx,update_idx)),"
               "Mux(doing_reset || " +
               clear + ",VecInit((0.U(bankWidth.W)).asBools)," + id +
               "),"
               "Mux(doing_reset || " +
               clear +
               ",~(0.U(bankWidth.W)),io.update_u_mask.asUInt).asBools)");
      g.wire(id, vec(bank));
      auto writeIdx =
          g.op("_T", "mux", "doing_reset", "reset_idx",
               g.op("_T", "mux", clear, "clear_u_idx", "update_idx"));
      auto resetU = g.op("_T", "or", "doing_reset", clear);
      auto init = g.fill("_WIRE", "U1", vector<string>(bank, zero));
      auto payload = g.op("_T", "mux", resetU, init, id);
      auto bits =
          mask(g.op("_T", "or", "doing_reset", clear), "io.update_u_mask");
      g.write(part + "_us", g.slice("_T", writeIdx, ib - 1, 0), payload, bits);
    }
  } else {
    s.expect("val update_wdata = Wire(Vec(bankWidth,new TageEntry)) val wen = "
             "WireInit(doing_reset || io.update_mask.reduce(_||_))");
    auto we = g.op("_wen_T", "or", "doing_reset",
                   g.reduce("_wen_T", "io.update_mask", bank));
    g.wire("wen", "U1", we);
    auto read = [&](string dst, string memory, string enable) {
      string valid = "io.f1_req_valid";
      if (params.single)
        valid = g.op(tmp(dst), "and", g.inv(tmp(dst), enable), valid);
      return g.read(dst, memory, "s1_hashed_idx", valid, ib, ib);
    };
    auto rdata = read("rdata", mem, "wen");
    g.when(g.op("_T", "and", g.next("REG", "wen", "U1"), u(params.single)));
    auto invalid = g.wire("_WIRE", vecOf(bank, entry));
    for (auto &v : g.elems(invalid, bank)) {
      m.assign(v + ".ctr", u(0, 3));
      m.assign(v + ".tag", u(0, tag));
      m.assign(v + ".valid", zero);
    }
    m.assign("s2_req_rtage", invalid);
    g.otherwise();
    vector<string> loaded;
    for (auto &v : g.elems(rdata, bank)) {
      auto x = g.wire("_WIRE", entry);
      auto in = g.wire("_WIRE", bits(eb), v);
      m.assign(x + ".ctr", g.slice("_T", in, 2, 0));
      m.assign(x + ".tag", g.slice("_T", in, tag + 2, 3));
      m.assign(x + ".valid", g.bit("_T", in, tag + 3));
      loaded.push_back(x);
    }
    auto loadedWire = g.wire("_WIRE", vecOf(bank, entry));
    for (unsigned j = 0; j < bank; ++j)
      m.connect(entry, index(loadedWire, j), loaded[j]);
    m.assign("s2_req_rtage", loadedWire);
    g.end();
    g.when("wen");
    g.op("widx", "mux", "doing_reset", "reset_idx", "update_idx");
    auto resets =
        g.fill("_wdata_WIRE", bits(eb), vector<string>(bank, u(0, eb)));
    vector<string> packed;
    for (auto &v : g.elems("update_wdata", bank))
      packed.push_back(
          g.pack("_wdata_T", {v + ".ctr", v + ".tag", v + ".valid"}));
    auto payload = g.fill("_wdata_WIRE", bits(eb), packed);
    g.op("wdata", "mux", "doing_reset", resets, payload);
    auto full = g.op("_wmask_T", "not", u(0, bank));
    auto updates = g.pack("_wmask_T", g.elems("io.update_mask", bank));
    g.op("wmask", "mux", "doing_reset", full, updates);
    g.write(mem, "widx", "wdata", g.bools("_T", "wmask", bank));
    g.end();
    s.seek("val update_u_mask = VecInit((0 until bankWidth*2) map {i => "
           "io.update_u_mask(i/2)})");
    g.fill("update_u_mask", "U1", duplicated);
    auto needs = g.op("_update_u_wen_T", "or", "doing_reset", "doing_clear_u");
    auto mask = g.reduce("_update_u_wen_T", "update_u_mask", bank * 2);
    g.wire("update_u_wen", "U1", g.op("_update_u_wen_T", "or", needs, mask));
    m.assign("s2_req_rus", read("u_rdata", us, "update_u_wen"));
    g.when("update_u_wen");
    auto widx = g.op(
        "widx", "mux", "doing_reset", "reset_idx",
        g.op("_widx_T", "mux", "doing_clear_u", "clear_u_idx", "update_idx"));
    auto reset = g.op("_wdata_T", "or", "doing_reset", "doing_clear_u");
    auto low = g.fill("_wdata_WIRE", "U1", vector<string>(bank * 2, zero));
    auto uv = g.pack("_wdata_T", g.elems("io.update_u", bank));
    auto updated =
        g.fill("_wdata_WIRE", "U1", g.bools("_wdata_T", uv, bank * 2));
    auto wd = g.op("wdata", "mux", reset, low, updated);
    auto all = g.op("_wmask_T", "not", u(0, bank * 2));
    auto flags = g.pack("_wmask_T", g.elems("update_u_mask", bank * 2));
    auto wm =
        g.op("wmask", "mux", "doing_reset", all,
             g.op("_wmask_T", "mux", "doing_clear_u", "clear_u_mask", flags));
    auto enables = g.bools("_T", wm, bank * 2);
    g.write(us, g.slice("_T", widx, ib - 1, 0), wd, enables);
    g.end();
  }
  s.seek("val wrbypass_tags = Reg(Vec(nWrBypassEntries,UInt(tagSz.W)))");
  g.reg("wrbypass_tags", vecOf(bypass, bits(tag)));
  g.reg("wrbypass_idxs", vecOf(bypass, bits(ib)));
  g.reg("wrbypass", vecOf(bypass, vecOf(bank, "U3")));
  g.init("wrbypass_enq_idx", lg(bypass));
  vector<string> bypassHits;
  for (unsigned j = 0; j < bypass; ++j) {
    string t = "_wrbypass_hits_T";
    auto valid = g.inv(t, "doing_reset");
    auto ok = g.op(t, "and", valid,
                   g.op(t, "eq", index("wrbypass_tags", j), "update_tag"));
    bypassHits.push_back(g.op(
        t, "and", ok, g.op(t, "eq", index("wrbypass_idxs", j), "update_idx")));
  }
  g.fill("wrbypass_hits", "U1", bypassHits);
  g.reduce("_wrbypass_hit_T", "wrbypass_hits", bypass, "wrbypass_hit");
  g.op("wrbypass_hit_idx", "mux", "wrbypass_hits[0]", zero, one);
  s.seek(
      "update_wdata(w).ctr := Mux(io.update_alloc(w),Mux(io.update_taken(w),");
  unsigned allocTaken = number(s);
  s.expect(".U,");
  unsigned allocNot = number(s);
  s.expect(".U)");
  for (unsigned w = 0; w < bank; ++w) {
    string t = "_update_wdata_" + to_string(w) + "_ctr_T",
           taken = index("io.update_taken", w);
    auto alloc = g.op(t, "mux", taken, u(allocTaken), u(allocNot));
    auto update = [&](string value) {
      auto nt = g.inv(t, taken);
      auto floor = g.inv(t, value);
      auto dec = g.op(t, "mux", floor, zero, g.inc(t, value, one, true));
      auto ceil = g.op(t, "eq", value, u(7));
      auto inc = g.op(t, "mux", ceil, u(7), g.inc(t, value));
      return g.op(t, "mux", nt, dec, inc);
    };
    auto bypassed = update(index("wrbypass[wrbypass_hit_idx]", w));
    auto previous = update(index("io.update_old_ctr", w));
    auto next = g.op(t, "mux", "wrbypass_hit", bypassed, previous);
    auto v = index("update_wdata", w);
    m.assign(v + ".ctr",
             g.op(t, "mux", index("io.update_alloc", w), alloc, next));
    m.assign(v + ".valid", one);
    m.assign(v + ".tag", "update_tag");
    if (params.separate)
      for (string part : {"hi", "lo"}) {
        auto id = "update_" + part + "_wdata";
        m.assign(index(id, w), g.bit(tmp(id + "_" + to_string(w)),
                                     index("io.update_u", w), part == "hi"));
      }
  }
  s.seek("when (io.update_mask.reduce(_||_)) { when "
         "(wrbypass_hits.reduce(_||_)) {");
  g.when(g.reduce("_T", "io.update_mask", bank));
  g.when(g.reduce("_T", "wrbypass_hits", bypass));
  for (bool hit : {true, false}) {
    if (!hit)
      g.otherwise();
    string id = hit ? "wrbypass_hit_idx" : "wrbypass_enq_idx";
    m.assign("wrbypass[" + id + "]",
             g.fill("_WIRE", "U3", g.elems("update_wdata", bank, ".ctr")));
  }
  m.assign("wrbypass_tags[wrbypass_enq_idx]", "update_tag");
  m.assign("wrbypass_idxs[wrbypass_enq_idx]", "update_idx");
  m.assign("wrbypass_enq_idx",
           g.bit("_wrbypass_enq_idx_T",
                 g.inc("_wrbypass_enq_idx_T", "wrbypass_enq_idx"), 0));
  g.end();
  g.end();
}
const string loopColumn = "LoopBranchPredictorColumn",
             loopBank = "LoopBranchPredictorBank";

// Evaluate Chisel's side-effecting when/elsewhen trees. Each operation is
// emitted before entering the conditional it controls. Data are assigned in
// source order to preserve Chisel's last-enabled-connect semantics.
struct Conditional {
  Scala &s;
  Emit &g;
  unsigned idxBits;
  std::map<string, string> alias;
  string atom(const string &t) {
    if (s.take("!"))
      return g.inv(t, atom(t));
    if (s.take("(")) {
      auto v = expr(t);
      s.expect(")");
      return v;
    }
    if (s.take("Mux(")) {
      auto c = expr(t);
      s.expect(",");
      auto l = expr(t);
      s.expect(",");
      auto r = expr(t);
      s.expect(")");
      return g.op(t, "mux", c, l, r);
    }
    if (!s.peek().empty() &&
        std::isdigit(static_cast<unsigned char>(s.peek()[0]))) {
      auto v = number(s);
      s.expect(".U");
      return u(v);
    }
    auto v = s.ref();
    auto root = v.substr(0, v.find('.'));
    if (alias.contains(root))
      return alias.at(root) + v.substr(root.size());
    require(root == "io" || root == "tag" || root == "tag_match" ||
                root == "ctr_match" || root == "doing_reset" ||
                root.starts_with("f2_") || root.starts_with("f3_") ||
                root.starts_with("f4_"),
            "unknown loop predictor input " + v);
    return v;
  }
  string expr(const string &t, unsigned level = 0) {
    auto v = atom(t);
    static const std::map<string, std::pair<unsigned, string>> ops = {
        {"&&", {2, "and"}},  {"||", {1, "or"}}, {"===", {3, "eq"}},
        {"=/=", {3, "neq"}}, {"+", {4, "add"}}, {"-", {4, "sub"}}};
    while (true) {
      auto it = ops.find(string(s.peek()));
      if (it == ops.end() || it->second.first <= level)
        break;
      s.next();
      auto &[prec, op] = it->second;
      auto rhs = expr(t, prec);
      v = g.op(t, op, v, rhs);
      if (op == "add" || op == "sub")
        v = g.op(t, "tail", v, "1");
    }
    return v;
  }
  void block() {
    s.expect("{");
    while (!s.take("}")) {
      if (s.take("when")) {
        conditional();
        continue;
      }
      string dst = s.ref(), prefix = dst;
      if (dst == "entries") {
        s.expect("(");
        auto pos = s.ref();
        s.expect(")");
        dst += "[" + g.resize("_T", pos, idxBits) + "]";
        if (s.take(".")) {
          auto field = s.id();
          dst += "." + field;
          prefix += "_" + field;
        }
      }
      s.expect(":=");
      std::replace(prefix.begin(), prefix.end(), '.', '_');
      if (s.take("wentry"))
        g.m.assign(dst, "wentry");
      else
        g.m.assign(dst, expr(tmp(prefix)));
    }
  }
  void conditional() {
    s.expect("(");
    auto test = expr("_T");
    s.expect(")");
    g.when(test);
    block();
    if (s.take(".otherwise")) {
      g.otherwise();
      block();
    } else if (s.take(".elsewhen")) {
      g.otherwise();
      conditional();
    }
    g.end();
  }
};

void loop(Program &p, Scala base, Scala s, unsigned bank, bool v3) {
  s.seek("class LoopBranchPredictorBank");
  s.seek("val tagSz =");
  unsigned tag = number(s);
  s.expect("override val nSets =");
  unsigned rows = number(s), ib = lg(rows);
  require(tag == 10 && rows > 1 && std::has_single_bit(rows),
          "invalid loop predictor size");
  s.seek(
      "class LoopBranchPredictorColumn extends Module { val io=IO(new Bundle");
  s.skipBlock();
  s.expect(")");
  s.expect("val doing_reset = RegInit(true.B) val "
           "reset_idx=RegInit(0.U(log2Ceil(nSets).W))"
           "reset_idx := reset_idx + doing_reset when (reset_idx === "
           "(nSets-1).U) { doing_reset := false.B }");
  {
    Module m(p, loopColumn, loopColumn, "io", v3 ? "Bundle_16" : "Bundle_14");
    Emit g(m);
    g.reset(rows);
    Conditional eval{s, g, ib, {}};
    s.expect("val entries = Reg(Vec(nSets,new LoopEntry)) val f2_entry = "
             "WireInit(entries(io.f2_req_idx))");
    g.reg("entries", vecOf(rows, "LoopEntry"));
    auto i = g.resize("_f2_entry_T", "io.f2_req_idx", ib);
    g.wire("f2_entry", "LoopEntry", "entries[" + i + "]");
    s.expect("when");
    eval.conditional();
    s.expect("val f3_entry = RegNext(f2_entry)"
             "val f3_scnt = Mux(io.update_repair && io.update_idx === "
             "RegNext(io.f2_req_idx),io.update_meta.s_cnt,f3_entry.s_cnt)"
             "val f3_tag = "
             "RegNext(io.f2_req_idx(tagSz+log2Ceil(nSets)-1,log2Ceil(nSets)))");
    g.next("f3_entry", "f2_entry", "LoopEntry");
    auto delay = g.next("f3_scnt_REG", "io.f2_req_idx");
    auto same = g.op("_f3_scnt_T", "eq", "io.update_idx", delay);
    auto repair = g.op("_f3_scnt_T", "and", "io.update_repair", same);
    g.op("f3_scnt", "mux", repair, "io.update_meta.s_cnt", "f3_entry.s_cnt");
    g.next("f3_tag", g.slice("_f3_tag_T", "io.f2_req_idx", tag + ib - 1, ib));
    for (int i = 0; i < 2; ++i) {
      auto lhs = s.ref();
      s.expect(":=");
      m.assign(lhs, s.ref());
    }
    s.expect("when");
    eval.conditional();
    for (int i = 0; i < 5; ++i) {
      s.expect("val");
      auto name = s.id();
      s.expect("=RegNext(");
      bool twice = s.take("RegNext(");
      auto x = s.ref();
      s.expect(")");
      if (twice) {
        s.expect(")");
        x = g.next(name + "_REG", x);
      }
      g.next(name, x,
             name == "f4_entry"  ? "LoopEntry"
             : name == "f4_fire" ? "U1"
                                 : "U");
    }
    s.expect("when");
    eval.conditional();
    s.expect("val entry=entries(io.update_idx) val "
             "tag=io.update_idx(tagSz+log2Ceil(nSets)-1,log2Ceil(nSets))"
             "val tag_match=entry.tag === tag val ctr_match=entry.p_cnt === "
             "io.update_meta.s_cnt val wentry=WireInit(entry)");
    auto entry = "entries[" + g.resize("_entry_T", "io.update_idx", ib) + "]";
    eval.alias["entry"] = entry;
    g.slice("tag", "io.update_idx", tag + ib - 1, ib);
    g.op("tag_match", "eq", entry + ".tag", "tag");
    g.op("ctr_match", "eq", entry + ".p_cnt", "io.update_meta.s_cnt");
    g.wire("wentry", "LoopEntry", entry);
    s.expect("when");
    eval.conditional();
    s.expect("when (doing_reset) { entries(reset_idx) := (0.U).asTypeOf(new "
             "LoopEntry) } }");
    g.when("doing_reset");
    auto w = g.wire("_entries_WIRE", "LoopEntry");
    for (string f : {"s_cnt", "p_cnt", "age", "conf", "tag"})
      m.assign(w + "." + f, u(0, (f == "age" || f == "conf") ? 3 : 10));
    m.assign("entries[reset_idx]", w);
    g.end();
  }
  s.expect("val columns = Seq.fill(bankWidth) { Module(new "
           "LoopBranchPredictorColumn) }"
           "val mems=Nil val f3_meta=Wire(Vec(bankWidth,new LoopMeta))"
           "override val metaSz=f3_meta.asUInt.getWidth "
           "val update_meta=s1_update.bits.meta.asTypeOf(Vec(bankWidth,new "
           "LoopMeta))"
           "for(w <- 0 until bankWidth) {");
  Module m(p, loopBank, loopBank, "io", "PredictorIO");
  bankBase(m, base, bank * 4, bank * 2);
  Emit g(m);
  for (unsigned i = 0; i < bank; ++i)
    m.instantiate("columns_" + to_string(i), loopColumn);
  g.wire("f3_meta", vecOf(bank, "LoopMeta"));
  g.pack("_T", g.elems("f3_meta", bank, ".s_cnt"));
  g.wire("update_meta", vecOf(bank, "LoopMeta"));
  auto meta =
      g.wire("_update_meta_WIRE", bits(bank * 10), "s1_update.bits.meta");
  for (unsigned i = 0; i < bank; ++i)
    m.assign(index("update_meta", i) + ".s_cnt",
             g.slice("_update_meta_T", meta, i * 10 + 9, i * 10));
  for (unsigned i = 0; i < bank; ++i) {
    auto col = "columns_" + to_string(i), port = col + ".io.";
    auto f2 = index("io.resp_in[0].f2", i), f3 = index("io.resp_in[0].f3", i);
    m.assign(port + "f2_req_valid", "s2_valid");
    m.assign(port + "f2_req_idx", "s2_idx");
    auto t = "_" + col + "_io_f3_req_fire_T";
    auto enable = g.op(t, "and", "s3_valid", g.bit(t, "s3_mask", i));
    enable = g.op(t, "and", enable, "io.f3_fire");
    auto branch = g.op(t, "and", f2 + ".predicted_pc.valid", f2 + ".is_br");
    auto reg = g.next(col + "_io_f3_req_fire_REG", branch, "U1");
    m.assign(port + "f3_req_fire", g.op(t, "and", enable, reg));
    m.assign(port + "f3_pred_in", f3 + ".taken");
    m.assign(index("io.resp.f3", i) + ".taken", port + "f3_pred");
    for (string kind : {"mispredict", "repair"}) {
      auto tmpName = "_" + col + "_io_update_" + kind + "_T";
      auto v = g.op(tmpName, "and", "s1_update.valid",
                    g.bit(tmpName, "s1_update.bits.br_mask", i));
      v = g.op(tmpName, "and", v, "s1_update.bits.is_" + kind + "_update");
      if (kind == "mispredict")
        v = g.op(tmpName, "and", v, "s1_update.bits.cfi_mispredicted");
      m.assign(port + "update_" + kind, v);
    }
    m.assign(port + "update_idx", "s1_update_idx");
    m.assign(port + "update_resolve_dir", "s1_update.bits.cfi_taken");
    m.connect("LoopMeta", port + "update_meta", index("update_meta", i));
    m.assign(index("f3_meta", i), port + "f3_meta");
  }
  s.seek(
      "f3_meta(w) := columns(w).io.f3_meta } io.f3_meta := f3_meta.asUInt }");
  m.assign("io.f3_meta",
           g.pack("_io_f3_meta_T", g.elems("f3_meta", bank, ".s_cnt")));
}
const string tageBank = "TageBranchPredictorBank", update = "s1_update.bits.";
string commit(Emit &g, const string &t) {
  auto invalid = g.op(t, "or", update + "is_mispredict_update",
                      update + "is_repair_update");
  auto btb = g.op(t, "neq", update + "btb_mispredicts", zero);
  return g.inv(t, g.op(t, "or", invalid, btb));
}
string priority(Emit &g, const string &name, const string &mask, unsigned n) {
  auto t = tmp(name);
  auto bits = g.bools(t, mask, n);
  string v = u(n - 1);
  for (unsigned i = n - 1; i-- > 0;)
    v = g.op(i ? t : name, "mux", bits[i], u(i), v);
  return v;
}
string lower(Emit &g, const string &t, const string &id, unsigned width) {
  auto oh = g.op(t, "dshl", one, id);
  vector<string> terms;
  for (unsigned i = 0; i < width; ++i)
    terms.push_back(g.op(t, "dshr", oh, u(i)));
  auto mask = terms[0];
  for (unsigned i = 1; i < width; ++i)
    mask = g.op(t, "or", mask, terms[i]);
  return mask;
}
string replicate(Emit &g, const string &t, unsigned n, const string &bit) {
  return g.op(t, "mux", bit, u((1u << n) - 1, n), u(0, n));
}
void tageComponent(Program &p, Scala base, Scala s, unsigned bank, unsigned n,
                   const fs::path &path) {
  Module m(p, tageBank, tageBank, "io", "PredictorIO");
  bankBase(m, base, bank * 4, bank * 2);
  Emit g(m);
  s.seek("class TageBranchPredictorBank");
  s.seek("val f3_meta=Wire(new TageMeta) override val "
         "metaSz=f3_meta.asUInt.getWidth");
  g.wire("f3_meta", "TageMeta");
  // AsUInt packs Vec index zero and the last Bundle field into low bits.
  struct Part {
    string field;
    unsigned width;
  };
  vector<Part> parts = {{"allocate", 4},
                        {"provider_ctr", 3},
                        {"provider_u", 2},
                        {"alt_differs", 1},
                        {"provider", 4}};
  auto meta = [&](string name) {
    vector<string> comp;
    for (unsigned j = 0; j < parts.size(); ++j) {
      auto &part = parts[j];
      vector<string> values;
      for (auto x : g.elems("f3_meta." + part.field, bank)) {
        if (part.width == 4)
          x = g.op(tmp(name), "cat", x + ".valid", x + ".bits");
        values.push_back(x);
      }
      comp.push_back(g.pack(tmp(name), values));
    }
    return g.pack(tmp(name), comp);
  };
  meta("");
  s.seek("val tt=params.tableInfo map { case (n,l,s) => { val t=Module(new "
         "TageTable(n,s,l,params.uBitPeriod");
  s.take(",params.singlePorted");
  s.expect(
      ")) t.io.f1_req_valid:=RegNext(io.f0_valid) t.io.f1_req_pc:=RegNext(");
  const bool align = s.take("bankAlign(");
  s.expect("io.f0_pc");
  if (align)
    s.expect(")");
  s.expect(") t.io.f1_req_ghist:=io.f1_ghist");
  vector<string> tables;
  for (unsigned i = 0; i < n; ++i) {
    string id = "tt_" + to_string(i) + "_1", io = id + ".io.";
    m.instantiate(id, tableKey(i));
    tables.push_back(io);
    m.assign(io + "f1_req_valid",
             g.next("t_io_f1_req_valid_REG", "io.f0_valid", "U1"));
    string t = "_t_io_f1_req_pc_T";
    auto pc =
        !align
            ? string("io.f0_pc")
            : g.op(t, "not",
                   g.op(t, "or", g.op(t, "not", "io.f0_pc"), u(bank * 2 - 1)));
    m.assign(io + "f1_req_pc", g.next("t_io_f1_req_pc_REG", pc));
    m.assign(io + "f1_req_ghist", "io.f1_ghist");
  }
  s.seek("val mems=tt.map(_._2).flatten val");
  auto stage = s.id();
  require(stage == "f2_resps" || stage == "f3_resps",
          "unsupported TAGE response stage");
  const bool pipelined = stage == "f2_resps";
  auto output = stage.substr(0, stage.size() - 1);
  s.expect("=VecInit(tables.map(_.io." + output + "))");
  auto resp = vecOf(n, vecOf(bank, "Valid_TageResp"));
  g.wire(stage, resp);
  for (unsigned i = 0; i < n; ++i)
    m.assign(index(stage, i), tables[i] + output);
  if (pipelined) {
    s.expect("val f3_resps=RegNext(f2_resps)");
    g.next("f3_resps", "f2_resps", resp);
  }
  s.expect(
      "val s1_update_meta=s1_update.bits.meta.asTypeOf(new TageMeta)"
      "val s1_update_mispredict_mask=UIntToOH(s1_update.bits.cfi_idx.bits) & "
      "Fill(bankWidth,s1_update.bits.cfi_mispredicted)");
  g.wire("s1_update_meta", "TageMeta");
  auto packed = g.wire("_s1_update_meta_WIRE",
                       bits(p.bundles.at("TageMeta").width), update + "meta");
  unsigned off = 0;
  for (auto &[field, width] : parts) {
    for (unsigned i = 0; i < bank; ++i) {
      auto dest = index("s1_update_meta." + field, i);
      auto part = [&](string suffix, unsigned sz) {
        m.assign(dest + suffix,
                 g.slice("_s1_update_meta_T", packed, off + sz - 1, off));
        off += sz;
      };
      if (width == 4) {
        part(".bits", 3);
        part(".valid", 1);
      } else
        part("", width);
    }
  }
  string mismatch = "s1_update_mispredict_mask";
  auto oh = g.op(tmp(mismatch), "dshl", one, update + "cfi_idx.bits");
  auto fill = replicate(g, tmp(mismatch), bank, update + "cfi_mispredicted");
  g.op(mismatch, "and", oh, fill);
  string prefix = "s1_update_";
  for (string part : {"mask", "u_mask"}) {
    auto name = prefix + part, ty = vecOf(n, vec(bank));
    auto clear = g.wire("_" + name + "_WIRE", ty);
    for (unsigned j = 0; j < n; ++j)
      for (unsigned k = 0; k < bank; ++k)
        m.assign(index(index(clear, j), k), zero);
    g.wire(name, ty, clear);
  }
  vector<std::pair<string, unsigned>> fields = {
      {"taken", 1}, {"old_ctr", 3}, {"alloc", 1}, {"u", 2}};
  for (auto &[v, w] : fields)
    g.wire(prefix + v, vecOf(n, vecOf(bank, bits(w))));
  for (auto &[v, w] : fields)
    for (unsigned j = 0; j < n; ++j)
      for (unsigned k = 0; k < bank; ++k)
        m.assign(index(index(prefix + v, j), k), "DontCare");
  // Execute the direct-response provider fold in its original Scala scope.
  // The pipelined variant uses the delayed second provider instead.
  elab::Factory factory(p);
  elab::Code direct;
  if (!pipelined) {
    factory.source = elab::Source(path);
    auto cls = elab::classBody(factory.source.root, "TageBranchPredictorBank");
    while (!cls.empty()) {
      auto line = elab::statement(cls);
      if (line.size() != 3 || line[0].text != "for" || line[2].text != "{")
        continue;
      auto body = elab::Code(line[2].args);
      if (body.size() > 1 && body[0].text == "var" &&
          body[1].text == "altpred") {
        auto rem = body;
        while (!rem.empty()) {
          auto st = elab::statement(rem);
          if (st.size() > 1 && st[1].text == "allocatable_slots") {
            direct = body.first(st.data() - body.data());
            break;
          }
        }
      }
    }
    require(!direct.empty(), "missing TAGE provider fold");
  } else
    s.seek(
        "for (w <- 0 until bankWidth) { var s2_provided=false.B var "
        "s2_provider=0.U var s2_alt_provided=false.B var s2_alt_provider=0.U "
        "for (i <- 0 until tageNTables) { val hit=f2_resps(i)(w).valid "
        "s2_alt_provided=s2_alt_provided || (s2_provided && hit) "
        "s2_provided=s2_provided || hit "
        "s2_alt_provider=Mux(hit,s2_provider,s2_alt_provider) "
        "s2_provider=Mux(hit,i.U,s2_provider) }");
  s.seek("val alloc_lfsr=random.LFSR(tageNTables max 2)");
  s.expect("val first_entry=PriorityEncoder(allocatable_slots) val "
           "masked_entry=PriorityEncoder(allocatable_slots & alloc_lfsr)");
  for (unsigned w = 0; w < bank; ++w) {
    string meta = index("f3_meta.provider", w);
    string validRef = meta + ".valid", indexRef = meta + ".bits", t;
    if (!pipelined) {
      elab::Eval vm(factory, {{"w", int(w)},
                              {"tageNTables", int(n)},
                              {"io", elab::sig("io")},
                              {"f3_meta", elab::sig("f3_meta")},
                              {"f3_resps", elab::sig("f3_resps")}});
      vm.module = &m;
      vm.names.swap(g.ids);
      vm.ports = {"resp_in",    "resp",       "taken",    "f3",
                  "ctr",        "u",          "provider", "provider_ctr",
                  "provider_u", "alt_differs"};
      auto pred = index("io.resp_in[0].f3", w) + ".taken";
      vm.env[pred] = elab::sig(pred, 1);
      for (unsigned i = 0; i < n; ++i)
        vm.packed.insert(index(index("f3_resps", i), w) + ".bits.ctr");
      vm.block(direct);
      vm.names.swap(g.ids);
      indexRef = vm.var("provider").signal();
      validRef = vm.var("provided").signal();
    } else {
      string provided = zero, provider = zero, other = zero, alternate = zero;
      for (unsigned j = 0; j < n; ++j) {
        auto hit = index(index("f2_resps", j), w) + ".valid";
        other = g.op("_T", "or", other, g.op("_T", "and", provided, hit));
        provided = g.op("_T", "or", provided, hit);
        alternate = g.op("_T", "mux", hit, provider, alternate);
        provider = g.op("_T", "mux", hit, u(j), provider);
      }
      auto valid = g.next("s3_provided", provided, "U1");
      auto which = g.next("s3_provider", provider);
      auto altvalid = g.next("s3_alt_provided", other, "U1");
      g.next("s3_alt_provider", alternate);
      auto pred = g.next(
          "prov", index("f2_resps[" + provider + "]", w) + ".bits", "TageResp");
      auto alt = g.next(
          "alt", index("f2_resps[" + alternate + "]", w) + ".bits", "TageResp");
      auto t = "_io_resp_f3_" + to_string(w) + "_taken_T";
      auto weak = g.op(t, "eq", pred + ".ctr", u(3));
      weak = g.op(t, "or", weak, g.op(t, "eq", pred + ".ctr", u(4)));
      auto prev = index("io.resp_in[0].f3", w) + ".taken";
      auto fallback = g.op(t, "mux", altvalid, g.bit(t, alt + ".ctr", 2), prev);
      auto pick = g.op(t, "mux", weak, fallback, g.bit(t, pred + ".ctr", 2));
      auto dst = index("io.resp.f3", w) + ".taken";
      m.assign(dst, g.op(t, "mux", valid, pick, prev));

      m.assign(meta + ".valid", valid);
      m.assign(meta + ".bits", which);
      t = "_f3_meta_alt_differs_" + to_string(w) + "_T";
      auto diff = g.op(t, "neq", g.bit(t, alt + ".ctr", 2), dst);
      m.assign(index("f3_meta.alt_differs", w), g.op(t, "and", altvalid, diff));
      m.assign(index("f3_meta.provider_u", w), pred + ".u");
      m.assign(index("f3_meta.provider_ctr", w), pred + ".ctr");
    }
    t = "_allocatable_slots_T";
    vector<string> slots;
    for (unsigned i = 0; i < n; ++i) {
      auto r = index(index("f3_resps", i), w);
      auto miss = g.inv(t, r + ".valid");
      slots.push_back(g.op(t, "and", miss, g.inv(t, r + ".bits.u")));
    }
    auto wire = g.fill("_allocatable_slots_WIRE", "U1", slots);
    auto available = g.pack(t, g.elems(wire, n));
    auto mask = lower(g, t, indexRef, 1u << lg(n));
    auto used = g.op(t, "and", mask, replicate(g, t, n, validRef));
    auto free =
        g.op("allocatable_slots", "and", available, g.op(t, "not", used));
    auto lfsr = g.fresh("alloc_lfsr_prng");
    m.instantiate(lfsr, "MaxPeriodFibonacciLFSR_Variant2");
    m.assign(lfsr + ".io.seed.valid", zero);
    for (unsigned i = 0; i < n; ++i)
      m.assign(index(lfsr + ".io.seed.bits", i), "DontCare");
    m.assign(lfsr + ".io.increment", one);
    auto bits =
        g.pack("_alloc_lfsr_T", g.elems(lfsr + ".io.out", n), "alloc_lfsr");
    auto first = priority(g, "first_entry", free, 1u << lg(n));
    auto masked =
        priority(g, "masked_entry", g.op("_masked_entry_T", "and", free, bits),
                 1u << lg(n));
    auto enabled = g.bit("_alloc_entry_T",
                         g.op("_alloc_entry_T", "dshr", free, masked), 0);
    auto entry = g.op("alloc_entry", "mux", enabled, masked, first);
    auto alloc = index("f3_meta.allocate", w);
    m.assign(alloc + ".valid",
             g.op("_f3_meta_allocate_" + to_string(w) + "_valid_T", "neq", free,
                  zero));
    m.assign(alloc + ".bits", entry);
    t = "_update_was_taken_T";
    auto condition = g.op(t, "and", update + "cfi_idx.valid",
                          g.op(t, "eq", update + "cfi_idx.bits", u(w)));
    auto taken =
        g.op("update_was_taken", "and", condition, update + "cfi_taken");
    auto enabledBr = g.op("_T", "and", g.bit("_T", update + "br_mask", w),
                          "s1_update.valid");
    g.when(g.op("_T", "and", enabledBr, commit(g, "_T")));
    auto slot = index("s1_update_meta.provider", w);
    g.when(slot + ".valid");
    auto put = [&](const string &field, const string &value) {
      m.assign(index(prefix + field + "[" + slot + ".bits]", w), value);
    };
    put("mask", one);
    put("u_mask", one);
    t = "_new_u_T";
    auto bad = g.bit(t, mismatch, w);
    auto same = g.inv(t, index("s1_update_meta.alt_differs", w));
    auto old = index("s1_update_meta.provider_u", w);
    auto bottom = g.inv(t, old);
    auto dec = g.op(t, "mux", bottom, zero, g.inc(t, old, one, true));
    auto top = g.op(t, "eq", old, u(3));
    auto inc = g.op(t, "mux", top, u(3), g.inc(t, old));
    put("u", g.op("new_u", "mux", same, old, g.op(t, "mux", bad, dec, inc)));
    put("taken", taken);
    put("old_ctr", index("s1_update_meta.provider_ctr", w));
    put("alloc", zero);
    g.end();
    g.end();
  }
  s.seek("when(s1_update.valid && s1_update.bits.is_commit_update && "
         "s1_update.bits.cfi_mispredicted && s1_update.bits.cfi_idx.valid)");
  auto en = g.op("_T", "and", "s1_update.valid", commit(g, "_T"));
  en = g.op("_T", "and", en, update + "cfi_mispredicted");
  g.when(g.op("_T", "and", en, update + "cfi_idx.valid"));
  string ix = "[" + update + "cfi_idx.bits]",
         target = "s1_update_meta.allocate" + ix;
  g.when(target + ".valid");
  auto put = [&](string field, string v) {
    m.assign(prefix + field + "[" + target + ".bits]" + ix, v);
  };
  put("mask", one);
  put("taken", update + "cfi_taken");
  put("alloc", one);
  put("u_mask", one);
  put("u", zero);
  g.otherwise();
  auto source = "s1_update_meta.provider" + ix;
  auto prior = lower(g, "_decr_mask_T", source + ".bits", 1u << lg(n));
  g.op("decr_mask", "mux", source + ".valid",
       g.op("_decr_mask_T", "not", prior), zero);
  for (unsigned j = 0; j < n; ++j) {
    g.when(g.bit("_T", "decr_mask", j));
    m.assign(index("s1_update_u_mask", j) + ix, one);
    m.assign(index("s1_update_u", j) + ix, zero);
    g.end();
  }
  g.end();
  g.end();
  s.seek("for(i<-0 until tageNTables){for(w<-0 until bankWidth){");
  vector<string> outs;
  while (!s.take("}")) {
    s.expect("tables(i).io.");
    auto field = s.id();
    s.expect("(w):= RegNext(s1_" + field + "(i)(w))");
    outs.push_back(field);
  }
  s.expect("tables(i).io.update_pc:=RegNext(s1_update.bits.pc) "
           "tables(i).io.update_hist:=RegNext(s1_update.bits.ghist) } "
           "io.f3_meta:=f3_meta.asUInt }");
  for (unsigned i = 0; i < n; ++i) {
    string root = "tt_" + to_string(i) + "_1_io_";
    for (unsigned w = 0; w < bank; ++w)
      for (auto &field : outs) {
        auto ty = field == "update_mask" || field == "update_taken" ||
                          field == "update_alloc"
                      ? "U1"
                      : "U";
        auto reg = g.next(root + field + "_" + to_string(w) + "_REG",
                          index(index("s1_" + field, i), w), ty);
        m.assign(index(tables[i] + field, w), reg);
      }
    for (string field : {"pc", "hist"})
      m.assign(tables[i] + "update_" + field,
               g.next(root + "update_" + field + "_REG",
                      update + (field == "pc" ? "pc" : "ghist")));
  }
  m.assign("io.f3_meta", meta("io_f3_meta"));
}
const string bimBank = "BIMBranchPredictorBank";

bool param(Scala &s, const string &name) {
  s.expect(name + ":Boolean=");
  if (s.take("true"))
    return true;
  s.expect("false");
  return false;
}
string onehot(Emit &g, const string &t, const string &w,
              const vector<string> &sels, const vector<string> &data,
              const string &ty) {
  vector<string> masked;
  for (unsigned j = 0; j < sels.size(); ++j)
    masked.push_back(g.op(t, "mux", sels[j], data[j], zero));
  string v = masked.front();
  for (unsigned j = 1; j < masked.size(); ++j)
    v = g.op(t, "or", v, masked[j]);
  return g.wire(w, ty, v);
}
// Run the upstream local def in the calling expression's lexical name scope.
string bimValue(elab::Factory &factory, const string &cls, Emit &g,
                const string &name, const string &old, const string &taken) {
  auto body = elab::classBody(factory.source.root, cls);
  auto fn = elab::definition(body, "bimWrite", "def");
  require(fn.size() == 1 && fn[0].text == "{", "expected bimWrite block");
  auto lines = elab::Code(fn[0].args);
  elab::Eval vm(factory, {{"v", elab::sig(old)}, {"taken", elab::sig(taken)}});
  vm.module = &g.m;
  vm.names.swap(g.ids);
  while (!lines.empty()) {
    auto line = elab::statement(lines);
    if (lines.empty()) {
      auto result = vm.expr(line, name).signal();
      vm.names.swap(g.ids);
      return result;
    }
    elab::Reader reader{line};
    reader.need("val");
    auto id = reader.next().text;
    reader.need("=");
    auto key = name + "_" + id;
    vm.env[id] = vm.expr(reader.code, key, key);
  }
  elab::reject("empty bimWrite");
}

void bim(Program &p, Scala base, const fs::path &file, unsigned bank) {
  Scala s(readSource(file));
  elab::Factory factory(p, file);
  s.seek("case class BoomBIMParams(nSets:Int=");
  auto sets = number(s);
  bool banked = s.take(",");
  unsigned cols = 1;
  bool single = false, slow = false;
  if (banked) {
    s.expect("nCols:Int=");
    cols = number(s);
    s.expect(",");
    single = param(s, "singlePorted");
    s.expect(",");
    require(!param(s, "useFlops"), "requires SRAM BIM");
    s.expect(",");
    slow = param(s, "slow");
  }
  s.expect(")");
  require(std::has_single_bit(sets) && std::has_single_bit(cols) &&
              cols < sets && (!banked || cols > 1) && cols <= 16,
          "invalid BIM dimensions");
  auto rows = sets / cols;
  s.seek("class BIMBranchPredictorBank");
  s.seek("val nWrBypassEntries=2");

  s.seek("val s2_meta=Wire(new BIMMeta) override val "
         "metaSz=s2_meta.asUInt.getWidth");
  Module m(p, bimBank, bimBank, "io", "PredictorIO");
  bankBase(m, base, bank * 4, bank * 2);
  Emit g(m);
  g.wire("s2_meta", "BIMMeta");
  g.pack("_T", g.elems("s2_meta.bims", bank));
  g.reset(rows);
  auto row = vecOf(bank, "U2");
  string rd = "s2_req_rdata", t = tmp(rd), data;
  if (!banked) {
    s.seek("val data=SyncReadMem(nSets,Vec(bankWidth,UInt(2.W)))");
    data = g.op("data", "SyncReadMem", to_string(rows), row);
    s.seek("val s2_req_rdata=RegNext(data.read(s0_idx,s0_valid))");
    g.next(rd,
           g.read(rd, data, "s0_idx", "io.f0_valid", lg(rows),
                  40 - lg(bank * 4), true),
           row);
  } else {
    s.seek("val s0_col_mask=UIntToOH(s0_idx(log2Ceil(nCols)-1,0)) & "
           "Fill(nCols,s0_valid)"
           "val s1_col_mask=RegNext(s0_col_mask)");
    auto slice = g.slice("_s0_col_mask_T", "s0_idx", lg(cols) - 1, 0);
    auto select = g.op("_s0_col_mask_T", "dshl", one, slice);
    g.op("s0_col_mask", "and", select,
         replicate(g, "_s0_col_mask_T", cols, "io.f0_valid"));
    g.next("s1_col_mask", "s0_col_mask");
    g.op("s0_col_idx", "shr", "s0_idx", to_string(lg(cols)));
    g.next("s1_col_idx", "s0_col_idx");
    g.wire(rd + "_all", vecOf(cols, row));
    auto selectReg = g.next(rd + "_REG", "s1_col_mask");
    auto selects = g.bools(t, selectReg, cols);
    g.wire(rd, row);
    for (unsigned i = 0; i < bank; ++i) {
      auto data = g.elems(rd + "_all", cols, "[" + to_string(i) + "]");
      m.assign(index(rd, i),
               onehot(g, t, "_s2_req_rdata_WIRE", selects, data, "U2"));
    }
  }
  auto publish = [&](unsigned i) {
    auto f2 = index("io.resp.f2", i) + ".taken";
    auto r = index("s2_resp", i);
    if (!slow)
      m.assign(f2, r);
    m.assign(index("io.resp.f3", i) + ".taken",
             g.next("io_resp_f3_" + to_string(i) + "_taken_REG",
                    banked ? r : f2, "U1"));
  };
  auto publishMeta = [&]() {
    m.assign("io.f3_meta",
             g.next("io_f3_meta_REG",
                    g.pack("_io_f3_meta_T", g.elems("s2_meta.bims", bank))));
  };
  g.wire("s2_resp", vec(bank));
  s.seek("s2_resp(w) := s2_valid && s2_req_rdata(w)(1) && !doing_reset "
         "s2_meta.bims(w) := s2_req_rdata(w)");
  if (banked)
    s.expect("if(!params.slow){io.resp.f2(w).taken:=s2_resp(w)}"
             "io.resp.f3(w).taken:=RegNext(s2_resp(w)) } "
             "io.f3_meta:=RegNext(s2_meta.asUInt)");
  for (unsigned i = 0; i < bank; ++i) {
    string t = "_s2_resp_" + to_string(i) + "_T";
    auto pred = g.op(t, "and", "s2_valid", g.bit(t, index(rd, i), 1));
    auto r = index("s2_resp", i);
    m.assign(r, g.op(t, "and", pred, g.inv(t, "doing_reset")));
    m.assign(index("s2_meta.bims", i), index(rd, i));
    if (banked)
      publish(i);
  }
  if (banked)
    publishMeta();
  g.wire("s1_update_wdata", row);
  g.wire("s1_update_wmask", vec(bank));
  g.wire("s1_update_meta", "BIMMeta");
  auto meta = g.wire("_s1_update_meta_WIRE", bits(bank * 2), update + "meta");
  for (unsigned i = 0; i < bank; ++i)
    m.assign(index("s1_update_meta.bims", i),
             g.slice("_s1_update_meta_T", meta, 2 * i + 1, 2 * i));
  if (banked) {
    auto col =
        g.slice("_s1_update_col_mask_T", "s1_update_idx", lg(cols) - 1, 0);
    g.op("s1_update_col_mask", "dshl", one, col);
    g.op("s1_update_col_idx", "shr", "s1_update_idx", to_string(lg(cols)));
  } else
    s.seek("val s1_update_index=s1_update_idx");
  g.reg("wrbypass_idxs", vecOf(2, bits(lg(sets))));
  g.reg("wrbypass", vecOf(2, row));
  g.init("wrbypass_enq_idx", 1);
  vector<string> hits;
  t = "_wrbypass_hits_T";
  for (unsigned i = 0; i < 2; ++i) {
    auto enabled = g.inv(t, "doing_reset");
    auto addr = g.slice(t, "s1_update_idx", lg(sets) - 1, 0);
    hits.push_back(g.op(t, "and", enabled,
                        g.op(t, "eq", index("wrbypass_idxs", i), addr)));
  }
  g.fill("wrbypass_hits", "U1", hits);
  g.op("wrbypass_hit", "or", "wrbypass_hits[0]", "wrbypass_hits[1]");
  g.op("wrbypass_hit_idx", "mux", "wrbypass_hits[0]", zero, one);
  s.seek("for(w<-0 until bankWidth) { s1_update_wmask(w):=false.B "
         "s1_update_wdata(w):=DontCare"
         " val update_pc=s1_update.bits.pc + (w<<1).U "
         "when(s1_update.bits.br_mask(w) || (s1_update.bits.cfi_idx.valid && "
         "s1_update.bits.cfi_idx.bits===w.U)) {");
  for (unsigned w = 0; w < bank; ++w) {
    m.assign(index("s1_update_wmask", w), zero);
    m.assign(index("s1_update_wdata", w), "DontCare");
    g.op("update_pc", "tail",
         g.op("_update_pc_T", "add", update + "pc", u(w * 2)), "1");
    auto cfi = [&](const string &t) {
      return g.op(t, "and", update + "cfi_idx.valid",
                  g.op(t, "eq", update + "cfi_idx.bits", u(w)));
    };
    auto mask = g.bit("_T", update + "br_mask", w);
    g.when(g.op("_T", "or", mask, cfi("_T")));
    t = "_was_taken_T";
    auto match = cfi(t);
    auto branch =
        g.op(t, "and", update + "cfi_is_br", g.bit(t, update + "br_mask", w));
    branch = g.op(t, "and", branch, update + "cfi_taken");
    auto taken = g.op("was_taken", "and", match,
                      g.op(t, "or", branch, update + "cfi_is_jal"));
    auto old = g.op("old_bim_value", "mux", "wrbypass_hit",
                    index("wrbypass[wrbypass_hit_idx]", w),
                    index("s1_update_meta.bims", w));
    m.assign(index("s1_update_wmask", w), one);
    string name = "s1_update_wdata_" + to_string(w);
    m.assign(index("s1_update_wdata", w),
             bimValue(factory, bimBank, g, name, old, taken));
    g.end();
  }
  if (!banked) {
    s.seek("when(doing_reset || (s1_update.valid && "
           "s1_update.bits.is_commit_update)) { data.write("
           "Mux(doing_reset,reset_idx,s1_update_index),Mux(doing_reset,VecInit("
           "Seq.fill(bankWidth){");
    unsigned init = number(s);
    require(init < 4, "invalid BIM initialization");
    s.expect(".U}),s1_update_wdata),Mux(doing_reset,(~(0.U(bankWidth.W))),s1_"
             "update_wmask.asUInt).asBools)}");
    string t = "_T";
    auto write = g.op(t, "and", "s1_update.valid", commit(g, t));
    g.when(g.op(t, "or", "doing_reset", write));
    auto wi = g.op(t, "mux", "doing_reset", "reset_idx", "s1_update_idx");
    auto reset = g.fill("_WIRE", "U2", vector<string>(bank, u(init)));
    auto wd = g.op(t, "mux", "doing_reset", reset, "s1_update_wdata");
    auto all = g.op(t, "not", u(0, bank));
    auto packed = g.pack(t, g.elems("s1_update_wmask", bank));
    auto wm = g.op(t, "mux", "doing_reset", all, packed);
    auto enables = g.bools(t, wm, bank);
    g.write(data, g.resize(t, wi, lg(rows)), wd, enables);
    g.end();
  } else {
    s.seek(
        "val (ren,ridx)=if(params.slow)(s1_col_mask(c),s1_col_idx) else "
        "(s0_col_mask(c),s0_col_idx)"
        "val wen=WireInit(doing_reset || (s1_update.valid && "
        "s1_update.bits.is_commit_update && s1_update_col_mask(c) && !ren))");
    s.seek(
        "val data=SyncReadMem(nSetsPerCol,Vec(bankWidth,UInt(2.W))) "
        "data.suggestName(s\"bim_col_${c}\")"
        "val r=if(params.singlePorted) data.read(ridx,ren && !wen) else "
        "data.read(ridx,ren) rdata:=r "
        "when(wen){val widx=Mux(doing_reset,reset_idx,s1_update_col_idx) val "
        "wdata=Mux(doing_reset,VecInit(Seq.fill(bankWidth){");
    unsigned init = number(s);
    s.expect(".U}),s1_update_wdata)");
    require(init < 4, "invalid BIM initialization");
    for (unsigned c = 0; c < cols; ++c) {
      auto rdata = g.wire("rdata", row);
      for (auto &x : g.elems(rdata, bank))
        m.assign(x, "DontCare");
      string stage = slow ? "s1" : "s0";
      auto ren = g.bit("ren", stage + "_col_mask", c);
      auto ridx = stage + "_col_idx";
      string t = "_wen_T";
      auto write = g.op(t, "and", "s1_update.valid", commit(g, t));
      write = g.op(t, "and", write, g.bit(t, "s1_update_col_mask", c));
      write = g.op(t, "and", write, g.inv(t, ren));
      auto wen = g.wire("wen", "U1", g.op(t, "or", "doing_reset", write));
      m.assign(index(rd + "_all", c), slow ? rdata : g.next("REG", rdata, row));
      auto mem =
          g.op("bim_col_" + to_string(c), "SyncReadMem", to_string(rows), row);
      auto read = single ? g.op("_r_T", "and", ren, g.inv("_r_T", wen)) : ren;
      m.assign(rdata, g.read("r", mem, ridx, read, lg(rows),
                             40 - lg(bank * 4) - lg(cols)));
      g.when(wen);
      auto wi =
          g.op("widx", "mux", "doing_reset", "reset_idx", "s1_update_col_idx");
      auto reset = g.fill("_wdata_WIRE", "U2", vector<string>(bank, u(init)));
      auto wd = g.op("wdata", "mux", "doing_reset", reset, "s1_update_wdata");
      auto all = g.op("_wmask_T", "not", u(0, bank));
      auto packed = g.pack("_wmask_T", g.elems("s1_update_wmask", bank));
      auto wm = g.op("wmask", "mux", "doing_reset", all, packed);
      auto enables = g.bools("_T", wm, bank);
      g.write(mem, g.resize("_T", wi, lg(rows)), wd, enables);
      g.end();
    }
  }
  s.seek("when(s1_update_wmask.reduce(_||_) && s1_update.valid && "
         "s1_update.bits.is_commit_update){when(wrbypass_hit)");
  auto enabled = g.op("_T", "and", g.reduce("_T", "s1_update_wmask", bank),
                      "s1_update.valid");
  g.when(g.op("_T", "and", enabled, commit(g, "_T")));
  g.when("wrbypass_hit");
  m.assign("wrbypass[wrbypass_hit_idx]", "s1_update_wdata");
  g.otherwise();
  m.assign("wrbypass[wrbypass_enq_idx]", "s1_update_wdata");
  m.assign("wrbypass_idxs[wrbypass_enq_idx]", "s1_update_idx");
  m.assign("wrbypass_enq_idx",
           g.bit("_wrbypass_enq_idx_T",
                 g.inc("_wrbypass_enq_idx_T", "wrbypass_enq_idx"), 0));
  g.end();
  g.end();
  if (!banked) {
    s.seek("for(w<-0 until bankWidth){io.resp.f2(w).taken:=s2_resp(w) "
           "io.resp.f3(w).taken:=RegNext(io.resp.f2(w).taken)} "
           "io.f3_meta:=RegNext(s2_meta.asUInt)");
    for (unsigned i = 0; i < bank; ++i)
      publish(i);
    publishMeta();
  }
}
const string btbBank = "BTBBranchPredictorBank";
string signedLiteral(unsigned i) {
  return "(" + to_string(i) + ").S(" + to_string(std::bit_width(i) + 1) + ".W)";
}
string signedAdd(Emit &g, const string &t, const string &x, const string &y,
                 bool sub = false) {
  return g.op(t, "asSInt", g.inc(t, x, y, sub));
}
string shiftedPC(Emit &g, const string &t, const string &pc, unsigned w,
                 const string &offset) {
  auto base = g.op(t, "asSInt", pc);
  auto pos = signedAdd(g, t, base, signedLiteral(w * 2));
  return g.op(t, "asUInt", signedAdd(g, t, pos, offset));
}

// Both predictor banks query a Vec of tags per instruction and choose
// a way by priority on hits, otherwise by XOR-folding the concatenated tags.
std::pair<vector<string>, vector<string>> btbHits(Emit &g, unsigned bank,
                                                  unsigned ways, unsigned tag,
                                                  const string &metadata,
                                                  const string &request) {
  vector<string> ohs, hits, ids;
  for (unsigned i = 0; i < bank; ++i) {
    vector<string> vecHits;
    string t = "_s1_hit_ohs_T";
    for (unsigned w = 0; w < ways; ++w)
      vecHits.push_back(g.op(t, "eq", index(index(metadata, w), i) + ".tag",
                             g.slice(t, request, tag - 1, 0)));
    ohs.push_back(g.fill("_s1_hit_ohs_WIRE", "U1", vecHits));
  }
  g.fill("s1_hit_ohs", vec(ways), ohs);
  for (unsigned i = 0; i < bank; ++i)
    hits.push_back(g.reduce("_s1_hits_T", index("s1_hit_ohs", i), ways,
                            "s1_hits_" + to_string(i)));
  for (unsigned i = 0; i < bank; ++i) {
    string id = u(ways - 1);
    for (unsigned j = ways - 1; j-- > 0;)
      id = g.op(j ? "_s1_hit_ways_T" : "s1_hit_ways_" + to_string(i), "mux",
                index(index("s1_hit_ohs", i), j), u(j), id);
    ids.push_back(id);
  }
  return {hits, ids};
}
void btbAllocate(Emit &g, unsigned bank, unsigned ways, unsigned tag,
                 const string &metadata, const string &request,
                 const vector<string> &hits) {
  vector<string> rowsOfTags;
  for (unsigned j = 0; j < ways; ++j)
    rowsOfTags.push_back(g.fill("_alloc_way_r_metas_WIRE", bits(tag),
                                g.elems(index(metadata, j), bank, ".tag")));
  auto wires =
      g.fill("_alloc_way_r_metas_WIRE", vecOf(bank, bits(tag)), rowsOfTags);
  vector<string> tags;
  string t = "_alloc_way_r_metas_T";
  for (unsigned j = 0; j < ways; ++j)
    tags.push_back(g.pack(t, g.elems(index(wires, j), bank)));
  auto all = g.pack(t, tags);
  auto packed =
      g.op("alloc_way_r_metas", "cat", all, g.slice(t, request, tag - 1, 0));
  vector<string> chunks;
  unsigned stride = lg(ways), width = tag * (ways * bank + 1);
  for (unsigned i = 0; i < width; i += stride)
    chunks.push_back(g.slice("alloc_way_chunks_" + to_string(i / stride),
                             packed, std::min(i + stride, width) - 1, i));
  string folded = chunks.front();
  for (unsigned i = 1; i < chunks.size(); ++i)
    folded = g.op(i + 1 == chunks.size() ? "alloc_way" : "_alloc_way_T", "xor",
                  folded, chunks[i]);
  t = "_s1_meta_write_way_T";
  auto hit = hits.front();
  for (unsigned i = 1; i < bank; ++i)
    hit = g.op(t, "or", hit, hits[i]);
  vector<string> masked;
  for (unsigned w = 0; w < bank; ++w)
    masked.push_back(g.pack(t, g.elems(index("s1_hit_ohs", w), ways)));
  auto mask = masked.front();
  for (unsigned i = 1; i < bank; ++i)
    mask = g.op(t, "or", mask, masked[i]);
  auto bools = g.bools(t, mask, ways);
  string way = u(ways - 1);
  for (unsigned i = ways - 1; i-- > 0;)
    way = g.op(t, "mux", bools[i], u(i), way);
  g.m.assign("s1_meta.write_way", g.op(t, "mux", hit, way, folded));
}

void btb(Program &p, Scala base, Scala s, unsigned bank) {
  s.seek("case class BoomBTBParams(nSets:Int=");
  auto rows = number(s);
  s.expect(",nWays:Int=");
  auto ways = number(s);
  s.expect(",offsetSz:Int=");
  auto off = number(s);
  s.expect(",extendedNSets:Int=");
  auto ext = number(s);
  bool local = s.take(",");
  bool flops = local && param(s, "useFlops");
  s.expect(")");
  require(!flops && ways == 2 && off == 13 && rows == 128 && ext >= 1 &&
              ext <= rows && std::has_single_bit(ext),
          "unsupported BTB layout");
  unsigned ib = lg(rows), addr = 40, tag = addr - ib - lg(bank * 4);
  s.seek("class BTBBranchPredictorBank");
  s.seek(
      "val s1_meta = Wire(new BTBPredictMeta) val f3_meta = "
      "RegNext(RegNext(s1_meta))"
      "io.f3_meta:=f3_meta.asUInt override val metaSz=s1_meta.asUInt.getWidth");
  Module m(p, btbBank, btbBank, "io", "PredictorIO");
  bankBase(m, base, bank * 4, bank * 2);
  Emit g(m);
  g.wire("s1_meta", "BTBPredictMeta");
  g.next("f3_meta", g.next("f3_meta_REG", "s1_meta", "BTBPredictMeta"),
         "BTBPredictMeta");
  m.assign("io.f3_meta", "f3_meta.write_way");
  g.reset(rows);
  auto readBank = [&](const string &name, const string &mem, bool metadata) {
    string t = tmp(name), wire = name.empty() ? "_WIRE" : "_" + name + "_WIRE";
    auto read = g.read(name, mem, "s0_idx", "io.f0_valid", ib,
                       addr - lg(bank * 4), true);
    string ty = metadata ? "BTBMeta" : "BTBEntry";
    vector<string> vals;
    for (unsigned i = 0; i < bank; ++i) {
      auto v = g.wire(wire, ty);
      auto src = g.wire(wire, bits((metadata ? tag : off) + 1), index(read, i));
      if (metadata) {
        m.assign(v + ".tag", g.slice(t, src, tag - 1, 0));
        m.assign(v + ".is_br", g.bit(t, src, tag));
      } else {
        m.assign(v + ".extended", g.bit(t, src, 0));
        m.assign(v + ".offset", g.op(t, "asSInt", g.slice(t, src, off, 1)));
      }
      vals.push_back(v);
    }
    auto vec = g.wire(wire, vecOf(bank, ty));
    for (unsigned i = 0; i < bank; ++i)
      m.connect(ty, index(vec, i), vals[i]);
    return vec;
  };
  vector<string> metas, btbs;
  string e;
  if (local) {
    s.seek("val s1_req_rmeta=Wire(Vec(nWays,Vec(bankWidth,new BTBMeta)))"
           "val s1_req_rbtb=Wire(Vec(nWays,Vec(bankWidth,new BTBEntry)))"
           "val s1_req_rebtb=Wire(UInt(vaddrBitsExtended.W))"
           "val s1_req_tag=s1_idx >> log2Ceil(nSets)");
    g.wire("s1_req_rmeta", vecOf(ways, vecOf(bank, "BTBMeta")));
    g.wire("s1_req_rbtb", vecOf(ways, vecOf(bank, "BTBEntry")));
    g.wire("s1_req_rebtb", bits(addr));
  } else {
    s.seek("val "
           "meta=Seq.fill(nWays){SyncReadMem(nSets,Vec(bankWidth,UInt("
           "btbMetaSz.W)))}"
           "val "
           "btb=Seq.fill(nWays){SyncReadMem(nSets,Vec(bankWidth,UInt("
           "btbEntrySz.W)))}"
           "val ebtb=SyncReadMem(extendedNSets,UInt(vaddrBitsExtended.W))");
    for (bool metadata : {true, false}) {
      auto &mems = metadata ? metas : btbs;
      for (unsigned w = 0; w < ways; ++w)
        mems.push_back(g.op(string(metadata ? "meta_" : "btb_") + to_string(w),
                            "SyncReadMem", to_string(rows),
                            vecOf(bank, bits((metadata ? tag : off) + 1))));
    }
    e = g.op("ebtb", "SyncReadMem", to_string(ext), bits(addr));
    s.seek(
        "val s1_req_rbtb=VecInit(btb.map "
        "{b=>VecInit(b.read(s0_idx,s0_valid).map(_.asTypeOf(new BTBEntry)))})"
        "val s1_req_rmeta=VecInit(meta.map "
        "{m=>VecInit(m.read(s0_idx,s0_valid).map(_.asTypeOf(new BTBMeta)))})"
        "val s1_req_rebtb=ebtb.read(s0_idx,s0_valid)"
        "val s1_req_tag=s1_idx >> log2Ceil(nSets)");
    for (bool metadata : {false, true}) {
      string dest = metadata ? "s1_req_rmeta" : "s1_req_rbtb";
      vector<string> ports;
      for (auto &mem : metadata ? metas : btbs)
        ports.push_back(readBank(dest, mem, metadata));
      g.fill(dest, vecOf(bank, metadata ? "BTBMeta" : "BTBEntry"), ports);
    }
    g.read("s1_req_rebtb", e, "s0_idx", "io.f0_valid", lg(ext),
           addr - lg(bank * 4));
  }
  g.op("s1_req_tag", "shr", "s1_idx", to_string(ib));
  g.wire("s1_resp", vecOf(bank, "Valid_U40"));
  g.wire("s1_is_br", vec(bank));
  g.wire("s1_is_jal", vec(bank));
  s.seek("val s1_hit_ohs=VecInit((0 until bankWidth) map { i => VecInit((0 "
         "until nWays) map {w=>"
         "s1_req_rmeta(w)(i).tag === s1_req_tag(tagSz-1,0)})})"
         "val s1_hits=s1_hit_ohs.map {oh=>oh.reduce(_||_)}"
         "val s1_hit_ways=s1_hit_ohs.map {oh=>PriorityEncoder(oh)}");
  auto [hits, ids] = btbHits(g, bank, ways, tag, "s1_req_rmeta", "s1_req_tag");
  if (local) {
    g.wire("s1_targs", vecOf(ways, vecOf(bank, bits(addr))));
    s.seek(
        "val entry_btb=WireInit(s1_req_rbtb(b)(w))"
        "s1_targs(b)(w):=Mux(entry_btb.extended,s1_req_rebtb,(s1_pc.asSInt + "
        "(w<<1).S + entry_btb.offset).asUInt)");
  } else {
    s.seek("val entry_meta=s1_req_rmeta(s1_hit_ways(w))(w) val "
           "entry_btb=s1_req_rbtb(s1_hit_ways(w))(w)"
           "s1_resp(w).valid:= !doing_reset && s1_valid && s1_hits(w)"
           "s1_resp(w).bits:=Mux(entry_btb.extended,s1_req_rebtb,(s1_pc.asSInt+"
           "(w<<1).S+entry_btb.offset).asUInt)");
  }
  s.seek("when(RegNext(s1_hits(w))){");
  for (unsigned w = 0; w < bank; ++w) {
    auto id = to_string(w);
    if (local)
      for (unsigned j = 0; j < ways; ++j) {
        auto entry =
            g.wire("entry_btb", "BTBEntry", index(index("s1_req_rbtb", j), w));
        auto t = "_s1_targs_" + to_string(j) + "_" + id + "_T";
        auto target = shiftedPC(g, t, "s1_pc", w, entry + ".offset");
        m.assign(index(index("s1_targs", j), w),
                 g.op(t, "mux", entry + ".extended", "s1_req_rebtb", target));
      }
    auto entry = index("s1_req_rmeta[" + ids[w] + "]", w);
    auto resp = index("s1_resp", w), t = "_s1_resp_" + id + "_valid_T";
    auto valid = g.op(t, "and", g.inv(t, "doing_reset"), "s1_valid");
    m.assign(resp + ".valid", g.op(t, "and", valid, hits[w]));
    if (local)
      m.assign(resp + ".bits", index("s1_targs[" + ids[w] + "]", w));
    else {
      auto selected = index("s1_req_rbtb[" + ids[w] + "]", w);
      t = tmp("s1_resp_" + id + "_bits");
      auto target = shiftedPC(g, t, "s1_pc", w, selected + ".offset");
      m.assign(resp + ".bits",
               g.op(t, "mux", selected + ".extended", "s1_req_rebtb", target));
    }
    for (string kind : {"br", "jal"}) {
      auto test = "s1_is_" + kind;
      t = tmp(test + "_" + id);
      auto enable = g.op(t, "and", g.inv(t, "doing_reset"), resp + ".valid");
      auto branch = entry + ".is_br";
      m.assign(index(test, w), g.op(t, "and", enable,
                                    kind == "br" ? branch : g.inv(t, branch)));
    }
    for (string stage : {"f1", "f2", "f3"})
      if (local || stage != "f1")
        m.assign(index("io.resp." + stage, w),
                 index("io.resp_in[0]." + stage, w));
    for (unsigned j = 2; j <= 3; ++j) {
      auto enable = g.next("REG", hits[w], "U1");
      if (j == 3)
        enable = g.next("REG", enable, "U1");
      g.when(enable);
      string base = index("io.resp.f" + to_string(j), w);
      auto prev = index("io.resp.f2", w);
      for (string field : {"predicted_pc", "is_br", "is_jal"}) {
        auto v = j == 3                    ? prev + "." + field
                 : field == "predicted_pc" ? resp
                                           : index("s1_" + field, w);
        auto ty = field == "predicted_pc" ? "Valid_U40" : "U1";
        auto name =
            "io_resp_f" + to_string(j) + "_" + id + "_" + field + "_REG";
        if (j == 3 && field == "predicted_pc") {
          auto r = g.reg(name, ty);
          m.connect(ty, r, v);
          m.assign(base + "." + field, r);
        } else
          m.assign(base + "." + field, g.next(name, v, ty));
      }
      auto jal = g.next("REG", index("s1_is_jal", w), "U1");
      if (j == 3)
        jal = g.next("REG", jal, "U1");
      g.when(jal);
      m.assign(base + ".taken", one);
      g.end();
      g.end();
    }
  }
  s.seek(
      "val alloc_way=if(nWays>1){val "
      "r_metas=Cat(VecInit(s1_req_rmeta.map{w=>VecInit(w.map(_.tag))}).asUInt,"
      "s1_req_tag(tagSz-1,0))"
      "val l=log2Ceil(nWays) val nChunks=(r_metas.getWidth + l - 1)/l "
      "val chunks=(0 until nChunks) map "
      "{i=>r_metas(min((i+1)*l,r_metas.getWidth)-1,i*l)} chunks.reduce(_^_) }");
  btbAllocate(g, bank, ways, tag, "s1_req_rmeta", "s1_req_tag", hits);
  string t;
  g.wire("s1_update_meta", "BTBPredictMeta");
  auto input = g.wire("_s1_update_meta_WIRE", bits(lg(ways)), update + "meta");
  m.assign("s1_update_meta.write_way",
           g.slice("_s1_update_meta_T", input, lg(ways) - 1, 0));
  s.seek("val max_offset_value=Cat(0.B,~(0.U((offsetSz-1).W))).asSInt "
         "val min_offset_value=Cat(1.B,(0.U((offsetSz-1).W))).asSInt "
         "val new_offset_value=(s1_update.bits.target.asSInt - "
         "(s1_update.bits.pc + (s1_update.bits.cfi_idx.bits << 1)).asSInt)");
  auto high = g.op("_max_offset_value_T", "not", u(0, off - 1));
  g.op("max_offset_value", "asSInt",
       g.op("_max_offset_value_T", "cat", zero, high));
  g.op("min_offset_value", "asSInt",
       g.op("_min_offset_value_T", "cat", one, u(0, off - 1)));
  t = "_new_offset_value_T";
  auto target = g.op(t, "asSInt", update + "target");
  auto offset = g.op(t, "shl", update + "cfi_idx.bits", "1");
  auto source = g.op(t, "asSInt", g.inc(t, update + "pc", offset));
  g.op("new_offset_value", "asSInt", g.inc(t, target, source, true));
  t = "_offset_is_extended_T";
  auto above = g.op(t, "gt", "new_offset_value", "max_offset_value");
  g.op("offset_is_extended", "or", above,
       g.op(t, "lt", "new_offset_value", "min_offset_value"));
  g.wire("s1_update_wbtb_data", "BTBEntry");
  m.assign("s1_update_wbtb_data.extended", "offset_is_extended");
  m.assign("s1_update_wbtb_data.offset", "new_offset_value");
  t = "_s1_update_wbtb_mask_T";
  auto sel = g.op(t, "dshl", one, update + "cfi_idx.bits");
  auto enabled = g.op(t, "and", update + "cfi_idx.valid", "s1_update.valid");
  enabled = g.op(t, "and", enabled, update + "cfi_taken");
  enabled = g.op(t, "and", enabled, commit(g, t));
  g.op("s1_update_wbtb_mask", "and", sel, replicate(g, t, bank, enabled));
  t = "_s1_update_wmeta_mask_T";
  auto any = g.op(t, "or", "s1_update_wbtb_mask", update + "br_mask");
  auto done =
      replicate(g, t, bank, g.op(t, "and", "s1_update.valid", commit(g, t)));
  auto wrong = g.op(t, "and", replicate(g, t, bank, "s1_update.valid"),
                    update + "btb_mispredicts");
  g.op("s1_update_wmeta_mask", "and", any, g.op(t, "or", done, wrong));
  g.wire("s1_update_wmeta_data", vecOf(bank, "BTBMeta"));
  for (unsigned w = 0; w < bank; ++w) {
    auto name = "s1_update_wmeta_data_" + to_string(w);
    t = tmp(name + "_tag");
    auto mis = g.bit(t, update + "btb_mispredicts", w);
    auto dest = index("s1_update_wmeta_data", w);
    m.assign(dest + ".tag",
             g.op(t, "mux", mis, zero,
                  g.op(t, "shr", "s1_update_idx", to_string(ib))));
    m.assign(dest + ".is_br",
             g.bit(tmp(name + "_is_br"), update + "br_mask", w));
  }
  if (local) {
    s.seek("if(params.useFlops)");
    s.skipBlock();
    s.expect("else {for(w<-0 until nWays){val meta=SyncReadMem(nSets, "
             "Vec(bankWidth, UInt(btbMetaSz.W)))"
             "val btb=SyncReadMem(nSets,Vec(bankWidth,UInt(btbEntrySz.W)))"
             "meta.suggestName(s\"btb_meta_way_${w}\") "
             "btb.suggestName(s\"btb_data_way_${w}\")");
  } else {
    s.seek("for(w<-0 until nWays){when(doing_reset || s1_update_meta.write_way "
           "=== w.U || (w==0 && nWays==1).B){btb(w).write(");
    s.seek("meta(w).write(");
  }
  for (unsigned w = 0; w < ways; ++w) {
    string md, data;
    if (local) {
      string idx = to_string(w);
      md = g.op("btb_meta_way_" + idx, "SyncReadMem", to_string(rows),
                vecOf(bank, bits(tag + 1)));
      data = g.op("btb_data_way_" + idx, "SyncReadMem", to_string(rows),
                  vecOf(bank, bits(off + 1)));
      for (bool metadata : {true, false}) {
        string dest = metadata ? "s1_req_rmeta" : "s1_req_rbtb";
        m.assign(index(dest, w), readBank("", metadata ? md : data, metadata));
      }
    } else {
      md = metas[w];
      data = btbs[w];
    }
    t = "_T";
    auto guard = g.op(t, "or", "doing_reset",
                      g.op(t, "eq", "s1_update_meta.write_way", u(w)));
    g.when(g.op(t, "or", guard, u(ways == 1)));
    for (bool metadata : {false, true}) {
      auto width = (metadata ? tag : off) + 1;
      auto wi = g.op(t, "mux", "doing_reset", "reset_idx", "s1_update_idx");
      auto clear =
          g.fill("_WIRE", bits(width), vector<string>(bank, u(0, width)));
      vector<string> values;
      for (unsigned j = 0; j < bank; ++j) {
        if (metadata) {
          auto v = index("s1_update_wmeta_data", j);
          values.push_back(g.op(t, "cat", v + ".is_br", v + ".tag"));
        } else
          values.push_back(g.op(t, "cat",
                                g.op(t, "asUInt", "s1_update_wbtb_data.offset"),
                                "s1_update_wbtb_data.extended"));
      }
      auto value = g.op(t, "mux", "doing_reset", clear,
                        g.fill("_WIRE", bits(width), values));
      auto mask =
          g.op(t, "mux", "doing_reset", g.op(t, "not", u(0, bank)),
               metadata ? "s1_update_wmeta_mask" : "s1_update_wbtb_mask");
      auto enables = g.bools(t, mask, bank);
      g.write(metadata ? md : data, g.resize(t, wi, ib), value, enables);
    }
    g.end();
  }
  if (local) {
    s.seek(
        "val ebtb=SyncReadMem(extendedNSets,UInt(vaddrBitsExtended.W)) "
        "ebtb.suggestName(s\"btb_ebtb\")"
        "s1_req_rebtb:=ebtb.read(s0_idx,s0_valid) "
        "when(s1_update_wbtb_mask=/=0.U "
        "&& "
        "offset_is_extended){ebtb.write(s1_update_idx,s1_update.bits.target)}");
    e = g.op("btb_ebtb", "SyncReadMem", to_string(ext), bits(addr));
    m.assign("s1_req_rebtb", g.read("s1_req_rebtb", e, "s0_idx", "io.f0_valid",
                                    lg(ext), addr - lg(bank * 4), true));
  } else {
    s.seek(
        "when(s1_update_wbtb_mask=/=0.U && "
        "offset_is_extended){ebtb.write(s1_update_idx,s1_update.bits.target)}");
  }
  g.when(g.op("_T", "and", g.op("_T", "neq", "s1_update_wbtb_mask", zero),
              "offset_is_extended"));
  auto port =
      g.def("MPORT", "memPort(" + e + ",write," +
                         g.resize("_T", "s1_update_idx", lg(ext)) + ",clock)");
  m.assign(port, update + "target");
  g.end();
}
const string faBank = "FA2MicroBTBBranchPredictorBank";
void microBTB(Program &p, Scala base, const Tree &tree, unsigned bank) {
  using elab::Code;
  using elab::sig;
  using elab::Val;
  const string cls = "FAMicroBTBBranchPredictorBank";
  auto file = tree.boom / "ifu/bpd/faubtb.scala";
  Scala s(readSource(file));
  s.seek("case class BoomFAMicroBTBParams(nWays:Int=");
  auto ways = number(s);
  s.expect(",offsetSz:Int=");
  auto off = number(s);
  require(std::has_single_bit(ways) && ways > 1 && ways <= 64 && off == 13,
          "invalid micro BTB dimensions");
  unsigned tag = 40 - lg(bank * 4), idx = lg(ways);
  Module m(p, cls, cls, "io", "PredictorIO");
  bankBase(m, base, bank * 4, bank * 2);
  Emit g(m);
  s.seek("val s1_meta=Wire(new MicroBTBPredictMeta) override val "
         "metaSz=s1_meta.asUInt.getWidth");
  g.wire("s1_meta", "MicroBTBPredictMeta");
  auto pack = [&](string t) {
    return g.op(t, "cat", g.pack(t, g.elems("s1_meta.hits", bank)),
                "s1_meta.write_way");
  };
  pack("_T");
  s.expect("val meta=RegInit((0.U).asTypeOf(Vec(nWays,Vec(bankWidth,new "
           "MicroBTBMeta))))"
           "val btb=Reg(Vec(nWays,Vec(bankWidth,new MicroBTBEntry)))");
  auto table = vecOf(ways, vecOf(bank, "MicroBTBMeta"));
  auto init = g.wire("_meta_WIRE", table);
  for (unsigned i = 0; i < ways; ++i)
    for (auto &entry : g.elems(index(init, i), bank)) {
      m.assign(entry + ".ctr", u(0, 2));
      m.assign(entry + ".tag", u(0, tag));
      m.assign(entry + ".is_br", zero);
    }
  m.def("meta", "RegInit(" + table + ",clock,reset," + init + ")");
  g.reg("btb", vecOf(ways, vecOf(bank, "MicroBTBEntry")));
  s.seek("val s1_req_tag=s1_idx val "
         "s1_resp=Wire(Vec(bankWidth,Valid(UInt(vaddrBitsExtended.W))))");
  g.wire("s1_resp", vecOf(bank, "Valid_U40"));
  for (string name : {"s1_taken", "s1_is_br", "s1_is_jal"}) {
    s.expect("val " + name + "=Wire(Vec(bankWidth,Bool()))");
    g.wire(name, vec(bank));
  }
  s.seek("val s1_hit_ohs=VecInit((0 until bankWidth) map { i=> VecInit((0 "
         "until nWays) map {w=> meta(w)(i).tag === s1_req_tag(tagSz-1,0)})})"
         "val s1_hits=s1_hit_ohs.map {oh=>oh.reduce(_||_)}"
         "val s1_hit_ways=s1_hit_ohs.map {oh=>PriorityEncoder(oh)}");
  auto [hits, ids] = btbHits(g, bank, ways, tag, "meta", "s1_idx");
  elab::Factory factory(p, file);
  auto body = elab::classBody(factory.source.root, cls);
  vector<Code> loops;
  while (!body.empty()) {
    auto st = elab::statement(body);
    if (st.front().text == "for")
      loops.push_back(st);
  }
  require(loops.size() == 3, "unexpected micro BTB loops");
  elab::Eval vm(factory, {{"bankWidth", int(bank)}});
  vm.module = &m;
  vm.ports = {"offset", "is_br", "is_jal",  "valid",     "predicted_pc",
              "taken",  "f1",    "f2",      "f3",        "resp",
              "hits",   "ctr",   "cfi_idx", "cfi_taken", "cfi_is_jal",
              "pc",     "target"};
  for (auto key : {"io", "meta", "btb", "s1_meta", "s1_resp", "s1_valid",
                   "s1_taken", "s1_is_br", "s1_is_jal", "s1_pc", "s1_update"})
    vm.env[key] = sig(key);
  vm.env["s1_hits"] = vm.env["s1_hit_ways"] = Val(Val::List);
  for (unsigned w = 0; w < bank; ++w) {
    vm.env["s1_hits"].seq.push_back(sig(hits[w]));
    vm.env["s1_hit_ways"].seq.push_back(sig(ids[w]));
    vm.packed.insert(index("meta[" + ids[w] + "]", w) + ".ctr");
    for (string f : {"f1", "f2"})
      vm.vectors[index("io.resp." + f, w)] = "BranchPrediction";
  }
  vm.connect = [&](const string &dest, const string &src) {
    if (!vm.vectors.contains(src))
      return false;
    m.connect(vm.vectors.at(src), dest, src);
    return true;
  };
  vm.names.swap(g.ids);
  vm.block(loops[0]);
  vm.names.swap(g.ids);
  s.seek(
      "val alloc_way={val "
      "r_metas=Cat(VecInit(meta.map(e=>VecInit(e.map(_.tag)))).asUInt,s1_idx("
      "tagSz-1,0))"
      "val l=log2Ceil(nWays) val nChunks=(r_metas.getWidth+l-1)/l val "
      "chunks=(0 until nChunks) map "
      "{i=>r_metas(min((i+1)*l,r_metas.getWidth)-1,i*l)} chunks.reduce(_^_)}");
  btbAllocate(g, bank, ways, tag, "meta", "s1_idx", hits);
  vm.names.swap(g.ids);
  vm.block(loops[1]);
  vm.names.swap(g.ids);
  s.seek(
      "io.f3_meta:=RegNext(RegNext(s1_meta.asUInt)) val "
      "s1_update_cfi_idx=s1_update.bits.cfi_idx.bits "
      "val s1_update_meta=s1_update.bits.meta.asTypeOf(new "
      "MicroBTBPredictMeta) val s1_update_write_way=s1_update_meta.write_way");
  m.assign("io.f3_meta",
           g.next("io_f3_meta_REG",
                  g.next("io_f3_meta_REG", pack("_io_f3_meta_T"))));
  g.wire("s1_update_meta", "MicroBTBPredictMeta");
  auto input =
      g.wire("_s1_update_meta_WIRE", bits(idx + bank), update + "meta");
  m.assign("s1_update_meta.write_way",
           g.slice("_s1_update_meta_T", input, idx - 1, 0));
  for (unsigned w = 0; w < bank; ++w)
    m.assign(index("s1_update_meta.hits", w),
             g.bit("_s1_update_meta_T", input, w + idx));
  s.seek("val max_offset_value=(~(0.U)((offsetSz-1).W)).asSInt val "
         "min_offset_value=Cat(1.B,(0.U)((offsetSz-1).W)).asSInt");
  g.op("max_offset_value", "asSInt",
       g.op("_max_offset_value_T", "not", u(0, off - 1)));
  g.op("min_offset_value", "asSInt",
       g.op("_min_offset_value_T", "cat", one, u(0, off - 1)));
  vm.names.swap(g.ids);
  auto src = elab::classBody(factory.source.root, cls);
  auto offset = vm.expr(elab::definition(src, "new_offset_value"),
                        "new_offset_value", "new_offset_value")
                    .signal();
  vm.names.swap(g.ids);
  g.wire("s1_update_wbtb_data", "MicroBTBEntry");
  m.assign("s1_update_wbtb_data.offset", offset);
  string cfi = update + "cfi_idx.bits", valid = update + "cfi_idx.valid",
         taken = update + "cfi_taken";
  string t = "_s1_update_wbtb_mask_T";
  auto sel = g.op(t, "dshl", one, cfi);
  auto enabled = g.op(t, "and", valid, "s1_update.valid");
  enabled = g.op(t, "and", enabled, taken);
  enabled = g.op(t, "and", enabled, commit(g, t));
  g.op("s1_update_wbtb_mask", "and", sel, replicate(g, t, bank, enabled));
  t = "_s1_update_wmeta_mask_T";
  auto any = g.op(t, "or", "s1_update_wbtb_mask", update + "br_mask");
  g.op("s1_update_wmeta_mask", "and", any,
       replicate(g, t, bank, g.op(t, "and", "s1_update.valid", commit(g, t))));
  s.seek(
      "when(s1_update.valid && s1_update.bits.cfi_taken && "
      "s1_update.bits.cfi_idx.valid && s1_update.bits.is_commit_update){"
      "btb(s1_update_write_way)(s1_update_cfi_idx).offset:=new_offset_value}");
  t = "_T";
  enabled = g.op(t, "and", "s1_update.valid", taken);
  enabled = g.op(t, "and", enabled, valid);
  g.when(g.op(t, "and", enabled, commit(g, t)));
  m.assign("btb[s1_update_meta.write_way][" + cfi + "].offset", offset);
  g.end();
  s.seek("for(w<-0 until bankWidth){when(s1_update.valid && "
         "s1_update.bits.is_commit_update && "
         "(s1_update.bits.br_mask(w)||(s1_update_cfi_idx===w.U && "
         "s1_update.bits.cfi_taken && s1_update.bits.cfi_idx.valid))){");
  auto write = elab::Code(loops[2].back().args);
  auto takenExpr = elab::definition(write.back().args, "was_taken");
  vm.env["s1_update_cfi_idx"] = sig(cfi);
  for (unsigned w = 0; w < bank; ++w) {
    auto enable = g.op(t, "and", "s1_update.valid", commit(g, t));
    auto mask = g.bit(t, update + "br_mask", w);
    auto hit = g.op(t, "and", g.op(t, "eq", cfi, u(w)), taken);
    hit = g.op(t, "and", hit, valid);
    g.when(g.op(t, "and", enable, g.op(t, "or", mask, hit)));
    vm.env["w"] = int(w);
    vm.names.swap(g.ids);
    auto was = vm.expr(takenExpr, "was_taken", "was_taken").signal();
    vm.names.swap(g.ids);
    auto dst = index("meta[s1_update_meta.write_way]", w);
    auto name = "meta_" + to_string(w);
    m.assign(dst + ".is_br",
             g.bit(tmp(name + "_is_br"), update + "br_mask", w));
    m.assign(dst + ".tag", "s1_update_idx");
    name += "_ctr";
    auto key = tmp(name);
    auto miss = g.inv(key, index("s1_update_meta.hits", w));
    auto cold = g.op(key, "mux", was, u(3), zero);
    auto changed = bimValue(factory, cls, g, name, dst + ".ctr", was);
    m.assign(dst + ".ctr", g.op(key, "mux", miss, cold, changed));
    g.end();
  }
}

void faubtb2(Program &p, Scala base, const fs::path &file, unsigned bank) {
  Scala s(readSource(file));
  elab::Factory factory(p, file);
  s.seek("case class BoomFA2MicroBTBParams(nWays:Int=");
  unsigned ways = number(s);
  s.expect(",tagSz:Int=");
  unsigned tag = number(s);
  s.expect(",");
  bool dual = param(s, "useDualEntries");
  require(tag == 12 && ways > 2 && ways <= 32,
          "unsupported micro BTB dimensions");
  s.seek("class FA2MicroBTBBranchPredictorBank");

  s.seek("val s1_meta=Wire(new MicroBTBPredictMeta) override val "
         "metaSz=s1_meta.asUInt.getWidth "
         "val valids=RegInit(VecInit(0.U(nWays.W).asBools))"
         "val meta=Reg(Vec(nWays,new MicroBTBMeta)) val "
         "btb=Reg(Vec(nWays,Vec(if(useDualEntries) 2 else "
         "1,UInt(vaddrBitsExtended.W))))");
  Module m(p, faBank, faBank, "io", "PredictorIO");
  bankBase(m, base, bank * 4, bank * 2);
  Emit g(m);
  g.wire("s1_meta", "MicroBTBPredictMeta");
  auto init = g.fill("_valids_WIRE", "U1", vector<string>(ways, zero));
  g.def("valids", "RegInit(" + vec(ways) + ",clock,reset," + init + ")");
  g.reg("meta", vecOf(ways, "MicroBTBMeta"));
  unsigned entries = dual ? 2 : 1;
  g.reg("btb", vecOf(ways, vecOf(entries, "U40")));
  g.wire("s1_resp", vecOf(bank, "Valid_U40"));
  for (string field : {"taken", "is_br", "is_jal"})
    g.wire("s1_" + field, vec(bank));
  s.seek("val s1_hit_oh=(0 until nWays) map {w=>valids(w) && meta(w).tag === "
         "s1_req_tag(tagSz-1,0)}"
         "val s1_hit=s1_hit_oh.reduce(_||_) && s1_valid "
         "val s1_hit_meta=Mux1H(s1_hit_oh,meta) val "
         "s1_hit_btb=Mux1H(s1_hit_oh,btb)");
  auto match = [&](bool updating) {
    string name = updating ? "s1_update_hit" : "s1_hit";
    vector<string> hits;
    auto t = tmp(name + "_oh");
    for (unsigned i = 0; i < ways; ++i) {
      auto cmp =
          g.op(t, "eq", index("meta", i) + ".tag",
               g.slice(t, updating ? "s1_update_idx" : "s1_idx", tag - 1, 0));
      string valid = index("valids", i);
      hits.push_back(g.op(name + "_oh_" + to_string(i), "and",
                          updating ? cmp : valid, updating ? valid : cmp));
    }
    string hit = hits.front();
    for (unsigned i = 1; i < ways; ++i)
      hit = g.op(updating && i + 1 == ways ? name : tmp(name), "or", hit,
                 hits[i]);
    if (!updating)
      g.op(name, "and", hit, "s1_valid");
    return hits;
  };
  auto hits = match(false);
  g.wire("s1_hit_meta", "MicroBTBMeta");
  for (auto &[path, flip] : p.bundles.at("MicroBTBMeta").leaves) {
    auto width = path == ".tag"       ? tag
                 : path == ".ctr"     ? 2
                 : path == ".cfi_idx" ? lg(bank)
                                      : bank;
    m.assign("s1_hit_meta" + path,
             onehot(g, "_s1_hit_meta_T", "_s1_hit_meta_WIRE", hits,
                    g.elems("meta", ways, path), bits(width)));
  }
  g.wire("s1_hit_btb", vecOf(entries, "U40"));
  for (unsigned j = 0; j < entries; ++j)
    m.assign(index("s1_hit_btb", j),
             onehot(g, "_s1_hit_btb_T", "_s1_hit_btb_WIRE", hits,
                    g.elems("btb", ways, "[" + to_string(j) + "]"), "U40"));
  s.expect("for(w<-0 until bankWidth){val is_cfi=s1_hit_meta.cfi_idx===w.U "
           "s1_resp(w).valid:=s1_hit && ((is_cfi && s1_hit_meta.br_mask(w)) || "
           "s1_hit_meta.jal_mask(w))"
           "s1_resp(w).bits:=(if(useDualEntries) "
           "s1_hit_btb(s1_hit_meta.br_mask(w)) else s1_hit_btb(0))");
  for (unsigned w = 0; w < bank; ++w) {
    auto id = to_string(w);
    auto cfi = g.op("is_cfi", "eq", "s1_hit_meta.cfi_idx", u(w));
    auto resp = index("s1_resp", w);
    auto t = "_s1_resp_" + id + "_valid_T";
    auto br = g.op(t, "and", cfi, g.bit(t, "s1_hit_meta.br_mask", w));
    auto hit = g.op(t, "or", br, g.bit(t, "s1_hit_meta.jal_mask", w));
    m.assign(resp + ".valid", g.op(t, "and", "s1_hit", hit));
    m.assign(resp + ".bits", dual ? "s1_hit_btb[" +
                                        g.bit("_s1_resp_" + id + "_bits_T",
                                              "s1_hit_meta.br_mask", w) +
                                        "]"
                                  : "s1_hit_btb[0]");
    for (string kind : {"br", "jal"}) {
      auto name = "s1_is_" + kind;
      t = tmp(name + "_" + id);
      m.assign(index(name, w),
               g.op(t, "and", "s1_hit",
                    g.bit(t, "s1_hit_meta." + kind + "_mask", w)));
    }
    t = "_s1_taken_" + id + "_T";
    auto take =
        g.op(t, "or", index("s1_is_jal", w), g.bit(t, "s1_hit_meta.ctr", 1));
    m.assign(index("s1_taken", w), g.op(t, "and", "s1_hit", take));
  }
  m.assign("s1_meta.hit", "s1_hit");
  s.seek("for(w<-0 until bankWidth){io.resp.f1(w).predicted_pc:=s1_resp(w) "
         "io.resp.f1(w).is_br:=s1_is_br(w)"
         "io.resp.f1(w).is_jal:=s1_is_jal(w) io.resp.f1(w).taken:=s1_taken(w)"
         "io.resp.f2(w):=RegNext(io.resp.f1(w)) "
         "io.resp.f3(w):=RegNext(io.resp.f2(w)) }"
         "io.f3_meta:=RegNext(RegNext(s1_meta.asUInt))");
  for (unsigned w = 0; w < bank; ++w) {
    auto f1 = index("io.resp.f1", w);
    m.assign(f1 + ".predicted_pc", index("s1_resp", w));
    for (string f : {"is_br", "is_jal", "taken"})
      m.assign(f1 + "." + f, index("s1_" + f, w));
    for (unsigned j = 2; j <= 3; ++j) {
      auto r = g.reg("io_resp_f" + to_string(j) + "_" + to_string(w) + "_REG",
                     "BranchPrediction");
      m.connect("BranchPrediction", r,
                index("io.resp.f" + to_string(j - 1), w));
      m.assign(index("io.resp.f" + to_string(j), w), r);
    }
  }
  m.assign("io.f3_meta",
           g.next("io_f3_meta_REG",
                  g.next("io_f3_meta_REG", "s1_meta.hit", "U1"), "U1"));
  s.expect("val s1_update_hit_oh=(0 until nWays) map "
           "{w=>meta(w).tag===s1_update_idx(tagSz-1,0) && valids(w)}"
           "val s1_update_hit=s1_update_hit_oh.reduce(_||_)"
           "val "
           "s1_update_write_way=Mux(s1_update_hit,OHToUInt(s1_update_hit_oh),"
           "LFSR(16))");
  auto updateHits = match(true);
  string name = "s1_update_write_way", t = tmp(name);
  auto flags = g.pack(t, updateHits);
  // OHToUInt recursively ORs the upper and lower halves. Pad the
  // shorter upper half implicitly, as Chisel does on binary operators.
  vector<string> highBits;
  for (unsigned n = ways; n > 2;) {
    auto split = 1u << (lg(n) - 1);
    auto hi = g.slice(name + "_hi", flags, n - 1, split);
    auto lo = g.slice(name + "_lo", flags, split - 1, 0);
    highBits.push_back(g.op(t, "orr", hi));
    flags = g.op(t, "or", hi, lo);
    n = split;
  }
  auto select = g.bit(t, flags, 1);
  for (auto it = highBits.rbegin(); it != highBits.rend(); ++it)
    select = g.op(t, "cat", *it, select);
  auto lfsr = name + "_prng";
  m.instantiate(lfsr, "MaxPeriodFibonacciLFSR");
  m.assign(lfsr + ".io.seed.valid", zero);
  for (unsigned i = 0; i < 16; ++i)
    m.assign(index(lfsr + ".io.seed.bits", i), "DontCare");
  m.assign(lfsr + ".io.increment", one);
  auto rand = g.pack(t, g.elems(lfsr + ".io.out", 16));
  g.op(name, "mux", "s1_update_hit", select, rand);
  s.expect(
      "when(s1_update.valid && "
      "s1_update.bits.is_commit_update){when(s1_update.bits.cfi_idx.valid){"
      "if(useDualEntries) "
      "btb(s1_update_write_way)(s1_update.bits.cfi_is_br):=s1_update.bits."
      "target "
      "else btb(s1_update_write_way)(0):=s1_update.bits.target "
      "valids(s1_update_write_way):=true.B}");
  string valid = update + "cfi_idx.valid", indexBits = update + "cfi_idx.bits",
         taken = update + "cfi_taken";
  g.when(g.op("_T", "and", "s1_update.valid", commit(g, "_T")));
  g.when(valid);
  auto pos = [&](const string &prefix) {
    return "[" + g.slice(tmp(prefix), name, lg(ways) - 1, 0) + "]";
  };
  m.assign("btb" + pos("") + "[" + (dual ? update + "cfi_is_br" : "0") + "]",
           update + "target");
  m.assign("valids" + pos(""), one);
  g.end();
  auto old = "meta" + pos("rmeta");
  g.wire("wmeta", "MicroBTBMeta");
  m.assign("wmeta.tag", "s1_update_idx");
  g.when(g.inv("_T", "s1_update_hit"));
  m.assign("wmeta.br_mask", update + "br_mask");
  t = "_wmeta_ctr_T";
  m.assign("wmeta.ctr",
           g.op(t, "mux", g.op(t, "and", valid, taken), u(3), zero));
  auto jal = [&]() {
    string t = "_wmeta_jal_mask_T";
    auto bit = g.op(t, "dshl", one, indexBits);
    auto isjal = g.op(t, "or", update + "cfi_is_jal", update + "cfi_is_jalr");
    auto mask = replicate(g, t, bank, g.op(t, "and", valid, isjal));
    return g.op(t, "and", bit, mask);
  };
  m.assign("wmeta.jal_mask", jal());
  g.otherwise();
  m.assign("wmeta.br_mask", g.op("_wmeta_br_mask_T", "or", old + ".br_mask",
                                 update + "br_mask"));
  auto matchCFI = g.op(t, "eq", indexBits, old + ".cfi_idx");
  auto incr = bimValue(factory, faBank, g, "wmeta_ctr", old + ".ctr", taken);
  auto updateCtr =
      g.op(t, "mux", matchCFI, incr, g.op(t, "mux", taken, u(3), zero));
  auto mask =
      g.bit(t, g.op(t, "dshr", update + "br_mask", old + ".cfi_idx"), 0);
  auto dec = bimValue(factory, faBank, g, "wmeta_ctr", old + ".ctr", zero);
  m.assign("wmeta.ctr", g.op(t, "mux", valid, updateCtr,
                             g.op(t, "mux", mask, dec, old + ".ctr")));
  m.assign("wmeta.jal_mask",
           g.op("_wmeta_jal_mask_T", "or", old + ".jal_mask", jal()));
  g.end();
  m.assign("wmeta.cfi_idx",
           g.op("_wmeta_cfi_idx_T", "mux", valid, indexBits, old + ".cfi_idx"));
  g.when(g.op("_T", "or", valid, g.op("_T", "neq", update + "br_mask", zero)));
  m.assign("meta" + pos(""), "wmeta");
  g.end();
  g.end();
}

const string predictorName = "BranchPredictor";

string clean(string name) {
  for (char &c : name)
    if (c == '.' || c == '[')
      c = '_';
  name.erase(std::remove(name.begin(), name.end(), ']'), name.end());
  return name;
}
void predictor(Program &p, const Tree &tree, const Value &core, unsigned bank,
               unsigned block) {
  auto source = readSource(tree.boom / "ifu/bpd/predictor.scala");
  Scala s(source), front(readSource(tree.boom / "ifu/frontend.scala"));
  require(core.at("localHistoryNSets").asInt() == 0 && block == 64,
          "unsupported banked history layout");
  front.seek("def histories(bank:Int)");
  front.seek("Mux(new_saw_branch_taken,old_history<<1|1.U,Mux(new_saw_branch_"
             "not_taken,old_history<<1,old_history))");
  front.seek(
      "def bank(addr: UInt) = if(nBanks==2)addr(log2Ceil(bankBytes)) else 0.U");
  front.seek("def bankAlign(addr: UInt)= ~(~addr | (bankBytes-1).U)");
  front.seek("def nextBank(addr: UInt)=bankAlign(addr)+bankBytes.U");
  front.seek("val "
             "end_mask=Mux(mayNotBeDualBanked(addr),Fill(fetchWidth/"
             "2,1.U),Fill(fetchWidth,1.U))"
             "((1<<fetchWidth)-1).U << shamt & end_mask");
  s.seek("class BranchPredictor(implicit p:Parameters)");
  s.seek(
      "val banked_predictors=(0 until nBanks) map (b=>{val m=Module(if(useBPD) "
      "new ComposedBranchPredictorBank else new NullBranchPredictorBank)");
  bool v3 = tree.boom.filename() == "v3";
  Module m(p, predictorName, predictorName, "io",
           v3 ? "Bundle_22" : "Bundle_20");
  Emit g(m);
  string bp = "banked_predictors_", lh = "banked_lhist_providers_";
  auto port = [&](string root, unsigned i) {
    return root + to_string(i) + ".io.";
  };
  for (unsigned i = 0; i < 2; ++i)
    m.instantiate(bp + to_string(i), "ComposedBranchPredictorBank");
  s.seek(
      "val "
      "banked_lhist_providers=Seq.fill(nBanks){Module(if(localHistoryNSets>0) "
      "new LocalBranchPredictorBank else new NullLocalBranchPredictorBank)}");
  for (unsigned i = 0; i < 2; ++i)
    m.instantiate(lh + to_string(i), "NullLocalBranchPredictorBank");
  unsigned bytes = bank * 2, fetch = bank * 2;
  auto isFirst = [&](const string &pc) {
    return g.inv("_T", g.bit("_T", pc, lg(bytes)));
  };
  auto align = [&](const string &t, string pc, bool advance) {
    auto lo = g.op(t, "not", pc);
    auto base = g.op(t, "not", g.op(t, "or", lo, u(bytes - 1)));
    return advance ? g.inc(t, base, u(bytes)) : base;
  };
  auto last = [&](string t, string pc) {
    auto chunk = g.slice(t, pc, lg(block) - 1, lg(bytes));
    return g.op(t, "and", one, g.op(t, "eq", chunk, u(block / bytes - 1)));
  };
  auto histories = [&](string t, string base, bool second) {
    auto old = base + "old_history";
    if (!second)
      return old;
    auto taken = g.op(t, "or", g.op(t, "shl", old, "1"), one);
    auto nt = g.op(t, "mux", base + "new_saw_branch_not_taken",
                   g.op(t, "shl", old, "1"), old);
    return g.op(t, "mux", base + "new_saw_branch_taken", taken, nt);
  };
  auto mask = [&](string dst, string pc) {
    string t = tmp(dst);
    auto idx = g.slice(dst + "_idx", pc, lg(fetch), 1);
    auto shift = g.slice(dst + "_shamt", idx, lg(fetch) - 2, 0);
    auto mt = tmp(dst + "_end_mask");
    auto limited = last(mt, pc);
    auto single = replicate(g, mt, bank, one);
    auto end = g.op(dst + "_end_mask", "mux", limited, single,
                    replicate(g, mt, fetch, one));
    return g.op(t, "and", g.op(t, "dshl", u((1u << fetch) - 1), shift), end);
  };
  s.expect("if(nBanks==1)");
  s.skipBlock();
  s.expect("else {require(nBanks==2)");
  for (unsigned i = 0; i < 2; ++i) {
    s.expect(
        "banked_predictors(" + to_string(i) +
        ").io.resp_in(0):=(0.U).asTypeOf(new BranchPredictionBankResponse)");
    auto dst = port(bp, i) + "resp_in[0]";
    auto w = g.wire("_" + clean(dst) + "_WIRE", "BranchPredictionBankResponse");
    for (auto &[f, flip] : p.bundles.at("BranchPredictionBankResponse").leaves)
      m.assign(w + f, u(0, f.ends_with(".bits") ? 40 : 1));
    m.connect("BranchPredictionBankResponse", dst, w);
  }
  for (unsigned i = 0; i < 2; ++i)
    m.assign(port(bp, i) + "f1_lhist", port(lh, i) + "f1_lhist");
  s.seek("when(bank(io.f0_req.bits.pc)===0.U){");
  string pc = "io.f0_req.bits.pc";
  g.when(isFirst(pc));
  for (unsigned start = 0; start < 2; ++start) {
    if (start) {
      s.expect("}.otherwise{");
      g.otherwise();
    }
    while (s.peek() != "}") {
      auto root = s.id();
      s.expect("(");
      auto i = number(s);
      s.expect(").io.");
      auto field = s.id();
      s.expect(":=");
      require(
          (root == "banked_predictors" || root == "banked_lhist_providers") &&
              i < 2,
          "unexpected predictor connection");
      auto dst = port(root + "_", i) + field;
      auto name = clean(dst), t = tmp(name);
      string v;
      if (s.take("io.f0_req.valid")) {
        v = "io.f0_req.valid";
        if (s.take("&& !mayNotBeDualBanked(io.f0_req.bits.pc)"))
          v = g.op(t, "and", v, g.inv(t, last(t, pc)));
      } else if (s.take("io.f0_req.bits.pc"))
        v = pc;
      else if (s.take("bankAlign(io.f0_req.bits.pc)"))
        v = align(t, pc, false);
      else if (s.take("nextBank(io.f0_req.bits.pc)"))
        v = align(t, pc, true);
      else if (s.take("fetchMask(io.f0_req.bits.pc)"))
        v = mask(name, pc);
      else {
        s.expect("~(0.U(bankWidth.W))");
        v = g.op(t, "not", u(0, bank));
      }
      m.assign(dst, v);
    }
  }
  g.end();
  s.expect("} when(RegNext(bank(io.f0_req.bits.pc)===0.U)){");
  g.when(g.next("REG", isFirst(pc), "U1"));
  for (unsigned start = 0; start < 2; ++start) {
    if (start) {
      s.expect("}.otherwise{");
      g.otherwise();
    }
    for (unsigned i = 0; i < 2; ++i) {
      s.expect("banked_predictors(" + to_string(i) +
               ").io.f1_ghist:=RegNext(io.f0_req.bits.ghist.histories(");
      auto which = number(s);
      s.expect("))");
      auto dst = port(bp, i) + "f1_ghist", name = clean(dst);
      auto history = histories(tmp(name), "io.f0_req.bits.ghist.", which);
      m.assign(dst, g.next(name + "_REG", history));
    }
  }
  g.end();
  s.expect(
      "} } for (i<-0 until nBanks) "
      "{banked_lhist_providers(i).io.f3_taken_br:=banked_predictors(i).io.resp."
      "f3.map(p=>p.is_br && p.predicted_pc.valid && p.taken).reduce(_||_)}");
  for (unsigned i = 0; i < 2; ++i) {
    auto dst = port(lh, i) + "f3_taken_br", t = tmp(clean(dst));
    vector<string> taken;
    for (auto &v : g.elems(port(bp, i) + "resp.f3", bank))
      taken.push_back(g.op(
          t, "and", g.op(t, "and", v + ".is_br", v + ".predicted_pc.valid"),
          v + ".taken"));
    auto first = taken.front();
    for (unsigned j = 1; j < bank; ++j)
      first = g.op(t, "or", first, taken[j]);
    m.assign(dst, first);
  }
  s.expect("if(nBanks==1)");
  s.skipBlock();
  s.expect("else{require(nBanks==2)");
  for (unsigned i = 0; i < 2; ++i) {
    auto name = "b" + to_string(i) + "_fire";
    auto fire = port(bp, i) + "f0_valid";
    for (unsigned j = 0; j < 3; ++j)
      fire = g.next(name + "_REG", fire, "U1");
    g.op(name, "and", "io.f3_fire", fire);
  }
  for (auto root : {bp, lh})
    for (unsigned i = 0; i < 2; ++i)
      m.assign(port(root, i) + "f3_fire", "b" + to_string(i) + "_fire");
  for (auto root : {bp, lh})
    for (unsigned i = 0; i < 2; ++i) {
      string field = root == bp ? "meta" : "lhist";
      m.assign(index("io.resp.f3." + field, i), port(root, i) + "f3_" + field);
    }
  s.seek("when (bank(io.resp.f1.pc)===0.U)");
  for (string stage : {"f1", "f2", "f3"}) {
    auto dst = "io.resp." + stage;
    if (stage != "f1")
      s.expect("when(bank(" + dst + ".pc)===0.U)");
    g.when(isFirst(dst + ".pc"));
    for (unsigned start = 0; start < 2; ++start) {
      if (start) {
        s.expect(".otherwise");
        g.otherwise();
      }
      s.expect("{for(i<-0 until bankWidth){");
      vector<unsigned> banks;
      for (unsigned j = 0; j < 2; ++j) {
        s.expect(dst + ".preds(" + (j ? "i+bankWidth" : "i") +
                 "):=banked_predictors(");
        banks.push_back(number(s));
        s.expect(").io.resp." + stage + "(i)");
      }
      s.expect("}}");
      for (unsigned i = 0; i < bank; ++i)
        for (unsigned j = 0; j < 2; ++j)
          m.assign(index(dst + ".preds", i + j * bank),
                   index(port(bp, banks[j]) + "resp." + stage, i));
    }
    g.end();
  }
  s.expect("}");
  for (unsigned i = 0; i < 3; ++i) {
    auto dst = s.ref();
    s.expect(":=RegNext(");
    auto src = s.ref();
    s.expect(")");
    m.assign(dst, g.next(clean(dst) + "_REG", src));
  }
  for (unsigned i = 0; i < 4; ++i) {
    auto dst = s.ref();
    s.expect(":=DontCare");
    for (unsigned j = 0; j < 2; ++j)
      m.assign(index(dst, j), "DontCare");
  }
  s.expect("for(i<-0 until nBanks){");
  vector<std::pair<string, string>> pairs;
  while (!s.take("}")) {
    auto name = s.id();
    s.expect("(i).");
    auto dst = s.ref();
    s.expect(":=");
    auto src = s.ref();
    if (s.take("(i)"))
      src += "[i]";
    pairs.emplace_back(name + "_" + string("#") + "." + dst, src);
  }
  for (unsigned i = 0; i < 2; ++i)
    for (auto [dest, src] : pairs) {
      dest.replace(dest.find('#'), 1, to_string(i));
      if (src.ends_with("[i]"))
        src = index(src.substr(0, src.size() - 3), i);
      m.assign(dest, src);
    }
  s.expect("if(nBanks==1)");
  s.skipBlock();
  s.expect("else{require(nBanks==2) when(bank(io.update.bits.pc)===0.U)");
  string up = "io.update.bits.", uv = "io.update.valid", cfi = up + "cfi_idx.";
  pc = up + "pc";
  g.when(isFirst(pc));
  for (unsigned start = 0; start < 2; ++start) {
    if (start)
      g.otherwise();
    auto second = "b" + to_string(1 - start) + "_update_valid", t = tmp(second),
         pending = uv;
    if (start)
      pending = g.op(t, "and", uv, g.inv(t, last(t, pc)));
    auto none = g.inv(t, cfi + "valid");
    auto later = g.op(t, "geq", cfi + "bits", u(bank));
    g.op(second, "and", pending, g.op(t, "or", none, later));
    for (string field : {"valid", "pc"})
      for (unsigned j = 0; j < 2; ++j) {
        auto dest = port(lh, j ^ start) + "update." + field;
        t = tmp(clean(dest));
        if (field == "pc")
          m.assign(dest, align(t, pc, j));
        else {
          auto mask = g.slice(t, up + "br_mask", (j + 1) * bank - 1, j * bank);
          m.assign(dest,
                   g.op(t, "and", j ? second : uv, g.op(t, "neq", mask, zero)));
        }
      }
    for (string field : {"valid", "pc", "br_mask", "btb_mispredicts",
                         "cfi_idx.valid", "ghist"})
      for (unsigned j = 0; j < 2; ++j) {
        string dest = port(bp, j ^ start) + "update." +
                      (field == "valid" ? "" : "bits.") + field;
        t = tmp(clean(dest));
        string value;
        if (field == "valid")
          value = j ? second : uv;
        else if (field == "pc")
          value = (j || v3) ? align(t, pc, j) : pc;
        else if (field == "cfi_idx.valid")
          value = g.op(t, "and", cfi + "valid",
                       g.op(t, j ? "geq" : "lt", cfi + "bits", u(bank)));
        else if (field == "ghist")
          value = histories(t, up + "ghist.", j);
        else
          value = j ? g.op(t, "shr", up + field, to_string(bank)) : up + field;
        m.assign(dest, value);
      }
  }
  g.end();
  s.seek("when(io.update.valid){when(io.update.bits.cfi_is_br && "
         "io.update.bits.cfi_idx.valid){assert(io.update.bits.br_mask(io."
         "update.bits.cfi_idx.bits))");
  g.when(uv);
  g.when(g.op("_T", "and", up + "cfi_is_br", cfi + "valid"));
  auto predicate =
      g.bit("_T", g.op("_T", "dshr", up + "br_mask", cfi + "bits"), 0);
  g.when(g.inv("_T", g.op("_T", "asUInt", "reset")));
  g.when(g.inv("_T", predicate));
  auto at = source.find("assert(io.update.bits.br_mask");
  require(at != string::npos, "missing banked predictor assertion");
  auto line =
      to_string(1 + std::count(source.begin(), source.begin() + at, '\n'));
  m.def("printf",
        "printf(clock,\"Assertion failed\\n    at predictor.scala:" + line +
            " " + source.substr(at, source.find('\n', at) - at) + "\\n\")");
  g.end();
  m.def("assert", "assert(clock," + predicate + ",\"\")");
  g.end();
  g.end();
  g.end();
}
} // namespace

void predictionClasses(std::set<string> &keys, const Boundary &) {
  keys.insert({predictorName, faBank, btbBank, bimBank, loopBank, loopColumn,
               tageBank});
  for (unsigned i = 0; i < 6; ++i)
    keys.insert(tableKey(i));
}
void buildPrediction(Program &p, const Tree &tree, const Boundary &,
                     const Value &tile) {
  auto &core = tile.at("core");
  unsigned width = core.at("fetchWidth").asInt();
  require(width == 8 && tile.at("icache").at("fetchBytes").asInt() == 16 &&
              core.at("globalHistoryLength").asInt() == 64 &&
              core.at("localHistoryLength").asInt() == 1 &&
              core.at("bpdMaxMetaLength").asInt() == 120,
          "incompatible linked Large BOOM predictor interface");
  Scala base(readSource(tree.boom / "ifu/bpd/predictor.scala"));
  base.seek("abstract class BranchPredictorBank");
  base.seek("def nInputs =");
  auto inputs = number(base);
  bankIO(p, base,
         {{"nInputs", inputs},
          {"vaddrBitsExtended", 40},
          {"bankWidth", int(width / 2)},
          {"bpdMaxMetaLength", core.at("bpdMaxMetaLength").asInt()},
          {"globalHistoryLength", core.at("globalHistoryLength").asInt()},
          {"localHistoryLength", core.at("localHistoryLength").asInt()}});
  bool v3 = tree.boom.filename() == "v3";
  bim(p, base, tree.boom / "ifu/bpd/bim.scala", width / 2);
  btb(p, base, Scala(readSource(tree.boom / "ifu/bpd/btb.scala")), width / 2);
  if (v3)
    microBTB(p, base, tree, width / 2);
  else {
    faubtb2(p, base, tree.boom / "ifu/bpd/faubtb2.scala", width / 2);
  }
  predictor(p, tree, core, width / 2,
            tile.at("icache").at("blockBytes").asInt());
  loop(p, base, Scala(readSource(tree.boom / "ifu/bpd/loop.scala")), width / 2,
       v3);
  Scala tage(readSource(tree.boom / "ifu/bpd/tage.scala"));
  TageParams params(tage);
  tageComponent(p, base, tage, width / 2, params.tables.size(),
                tree.boom / "ifu/bpd/tage.scala");
  for (unsigned i = 0; i < params.tables.size(); ++i)
    table(p, tage, params, i, width / 2, width * 2);
}
} // namespace native::upstream
