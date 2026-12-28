#include "library.h"
#include "queue.h"
#include <bit>

// Chisel library intrinsics. The enclosing BOOM/Rocket classes still have
// linked bodies, so the generated names must satisfy their module references.
namespace native::upstream {
namespace {
unsigned decimal(Scala &s) {
  auto token = s.next();
  require(token.size() <= 5 &&
              token.find_first_not_of("0123456789") == string::npos,
          "expected a small nonnegative Int, got " + token);
  return std::stoul(token);
}

bool flag(Scala &s) {
  if (s.take("true"))
    return true;
  s.expect("false");
  return false;
}

unsigned logWidth(int count) {
  require(count > 0, "nonpositive generator cardinality");
  return std::bit_width(unsigned(count - 1));
}

} // namespace

// Match chisel3.util.Arbiter: low indices have priority. The last input
// supplies bits and chosen in the don't-care case of no valid requests.
void arbiter(Program &p, const string &key, const string &payload, unsigned n) {
  require(n && n <= 65536, "unsupported Arbiter size");
  auto io = key + "_IO", channel = key + "_Decoupled";
  record(p, channel, {"flip ready: U1", "valid: U1", "bits: " + payload});
  record(p, io,
         {"flip in: Vec(" + to_string(n) + ", " + channel + ")",
          "out: " + channel, "chosen: " + bits(logWidth(n))});
  Module a(p, key, key, "io", io);
  for (unsigned i = n; i-- > 0;) {
    auto port = index("io.in", i);
    if (i != n - 1)
      a.emit("when (" + port + ".valid) {");
    a.assign("io.chosen",
             to_string(i) + ".U(" +
                 to_string(std::max<unsigned>(1, std::bit_width(i))) + ".W)");
    a.assign("io.out.bits", port + ".bits");
    if (i != n - 1)
      a.emit("}");
  }
  vector<string> prefix{"io.in[0].valid"}, grant{"1.U(1.W)"};
  for (unsigned i = 1; i + 1 < n; ++i) {
    auto name = numbered("_grant_T", i - 1);
    a.def(name, "or(" + prefix.back() + ", " + index("io.in", i) + ".valid)");
    prefix.push_back(name);
  }
  for (unsigned i = 1; i < n; ++i) {
    grant.push_back(numbered("grant", i));
    a.def(grant.back(), "eq(" + prefix[i - 1] + ", 0.U(1.W))");
  }
  for (unsigned i = 0; i < n; ++i) {
    auto name = "_io_in_" + to_string(i) + "_ready_T";
    a.def(name, "and(" + grant[i] + ", io.out.ready)");
    a.assign(index("io.in", i) + ".ready", name);
  }
  a.def("_io_out_valid_T", "eq(" + grant.back() + ", 0.U(1.W))");
  a.def("_io_out_valid_T_1",
        "or(_io_out_valid_T, " + index("io.in", n - 1) + ".valid)");
  a.assign("io.out.valid", "_io_out_valid_T_1");
}

// The Chisel XOR feedback tap sets used by the cache and predictor.
// Indices here are zero-based, in the order of the hardware Vec.
void fibonacci(Program &p, const string &key, unsigned n) {
  static const std::map<unsigned, vector<unsigned>> taps{
      {6, {4, 5}}, {7, {5, 6}}, {16, {10, 12, 13, 15}}};
  require(taps.contains(n),
          "unsupported MaxPeriodFibonacciLFSR width " + to_string(n));
  auto seed = key + "_Valid", io = key + "_IO";
  record(p, seed, {"valid: U1", "bits: " + vec(n)});
  record(p, io, {"flip seed: " + seed, "flip increment: U1", "out: " + vec(n)});
  Module r(p, key, "MaxPeriodFibonacciLFSR", "io", io);
  r.def("_state_WIRE", "Wire(" + vec(n) + ")");
  for (unsigned i = 0; i < n; ++i)
    r.assign(index("_state_WIRE", i), i ? "0.U(1.W)" : "1.U(1.W)");
  r.def("state", "RegInit(" + vec(n) + ", clock, reset, _state_WIRE)");
  r.emit("when (io.increment) {");
  const auto &points = taps.at(n);
  string feedback = index("state", points.front());
  for (unsigned i = 1; i < points.size(); ++i) {
    auto name = numbered("_T", i - 1);
    r.def(name, "xor(" + feedback + ", " + index("state", points[i]) + ")");
    feedback = name;
  }
  r.assign("state[0]", feedback);
  for (unsigned i = 1; i < n; ++i)
    r.assign(index("state", i), index("state", i - 1));
  r.emit("}");
  r.emit("when (io.seed.valid) {");
  for (unsigned i = 0; i < n; ++i)
    r.assign(index("state", i), index("io.seed.bits", i));
  r.emit("}");
  r.assign("io.out", "state");
}

namespace {
unsigned tageTables(Scala &tage) {
  tage.seek(
      "case class BoomTageParams(tableInfo: Seq[Tuple3[Int,Int,Int]] = Seq(");
  unsigned count = 0;
  do {
    tage.expect("(");
    decimal(tage);
    tage.expect(",");
    decimal(tage);
    tage.expect(",");
    decimal(tage);
    tage.expect(")");
    ++count;
  } while (tage.take(","));
  tage.expect(")");
  tage.seek("val tageNTables = params.tableInfo.size");
  tage.seek("val alloc_lfsr = random.LFSR(tageNTables max");
  unsigned minimum = decimal(tage);
  tage.expect(")");
  return std::max(count, minimum);
}
} // namespace

void libraryClasses(std::set<string> &keys, const Boundary &b) {
  // Linkage of the pinned Large BOOM specialization. Constructor arguments
  // are evaluated separately below, so incompatible edits fail at the link.
  keys.insert({"Arbiter1_Bool",
               "Arbiter2_BranchPredictionUpdate",
               "Arbiter2_L1DataWriteReq",
               "Arbiter2_L1MetaWriteReq",
               "Arbiter2_TLBundleC_" + b.from("dcache.node").shortName(),
               "Arbiter2_Wakeup",
               "Arbiter2_WritebackReq",
               "Arbiter3_BoomL1DataReadReq",
               "Arbiter3_ExeUnitResp",
               "Arbiter3_UInt5",
               "Arbiter3_Valid_PTWReq",
               "Arbiter4_BoomDCacheReqInternal",
               "Arbiter4_ExeUnitResp",
               "Arbiter4_L1DataWriteReq",
               "Arbiter4_L1MetaReadReq",
               "Arbiter4_L1MetaWriteReq",
               "Arbiter4_WritebackReq",
               "Arbiter5_BoomDCacheResp",
               "Arbiter6_BoomL1MetaReadReq",
               "Queue1_BranchPredictionBundle",
               "Queue1_BranchPredictionBundle_Variant2",
               "Queue1_FetchBundle",
               "Queue2_BranchPredictionUpdate",
               "Queue4_STQEntry",
               "MaxPeriodFibonacciLFSR",
               "MaxPeriodFibonacciLFSR_Variant2",
               "MaxPeriodFibonacciLFSR_Variant3"});
}

void buildLibrary(Program &p, const Tree &tree, const Boundary &b,
                  const Value &tile) {
  const auto &cfg = tile.at("dcache"), &core = tile.at("core");
  Scala dcache(readSource(tree.boom / "lsu/dcache.scala"));
  Scala mshrs(readSource(tree.boom / "lsu/mshrs.scala"));
  Scala lsu(readSource(tree.boom / "lsu/lsu.scala"));
  Scala frontend(readSource(tree.boom / "ifu/frontend.scala"));
  Scala exu(readSource(tree.boom / "exu/core.scala"));
  Scala fp(readSource(tree.boom / "exu/fp-pipeline.scala"));
  Scala ptw(readSource(tree.rocket / "rocket/PTW.scala"));
  Scala tileSource(readSource(tree.boom / "common/tile.scala"));
  tileSource.seek("val ptwPorts = ListBuffer(");
  unsigned ports = 0;
  do {
    tileSource.ref();
    ++ports;
  } while (tileSource.take(","));
  tileSource.expect(")");
  tileSource.seek("new PTW(ptwPorts.length)");
  ptw.seek("class PTW(n: Int)");

  // In this system the RoCC sequence is empty. The other feature flags
  // are supplied directly by the UniqueExeUnit constructor.
  exu.seek("new UniqueExeUnit(hasCSR =");
  bool csr = flag(exu);
  exu.expect(",hasRocc = usingRoCC, hasMul = true, hasDiv =");
  bool divide = flag(exu);
  std::map<string, bool> features{
      {"hasDiv", divide}, {"hasCSR", csr}, {"hasRocc", false}};
  auto arb = [&](Scala &s, const string &site) {
    s.seek("val " + site + " =");
    if (s.take("Seq.fill("))
      s.expect("lsuWidth) {");
    s.expect("Module(new Arbiter(");
    string name, payload;
    if (s.take("new")) {
      name = payload = s.id();
      if (name == "TLBundleC" || name == "WritebackReq") {
        s.expect("(edge.bundle)");
        if (name == "TLBundleC")
          name += "_" + b.from("dcache.node").shortName();
      } else if (name == "ExeUnitResp") {
        unsigned width = core.at("xLen").asInt();
        if (!s.take("(xLen)")) {
          s.expect("(fLen + 1)");
          width = core.at("fpu").at("fLen").asInt() + 1;
        }
        // The linked type table shares a source-level name between the
        // recoded FP response and the integer response. Bind by data width.
        auto field = program_detail::field("data", false) +
                     parseType(bits(width), p.bundles).encoded;
        if (p.bundles.at(payload).encoded.find(field) == string::npos)
          payload += "_2";
        require(p.bundles.at(payload).encoded.find(field) != string::npos,
                "unlinked ExeUnitResp width " + to_string(width));
      }
    } else if (s.take("Bool()")) {
      name = "Bool";
      payload = "U1";
    } else if (s.take("Valid(new PTWReq)")) {
      name = payload = "Valid_PTWReq";
    } else {
      s.expect("UInt(log2Ceil(ftqSz).W)");
      auto width = logWidth(core.at("ftq").at("nEntries").asInt());
      name = "UInt" + to_string(width);
      payload = bits(width);
    }
    s.expect(",");
    unsigned n = 0;
    do {
      if (s.take("cfg.nMSHRs"))
        n += cfg.at("nMSHRs").asInt();
      else if (s.take("nIOMSHRs"))
        n += cfg.at("nMMIOs").asInt();
      else if (s.take("n"))
        n += ports;
      else if (s.take("(if (unq_exe_unit.")) {
        bool enabled = features.at(s.id());
        s.expect(")");
        unsigned yes = decimal(s);
        s.expect("else");
        unsigned no = decimal(s);
        s.expect(")");
        n += enabled ? yes : no;
      } else
        n += decimal(s);
    } while (s.take("+"));
    s.expect("))");
    auto key = "Arbiter" + to_string(n) + "_" + name;
    require(p.classes.contains(key) && p.classes.at(key).ports.empty(),
            "unlinked or duplicated Arbiter specialization at " + site + ": " +
                key);
    arbiter(p, key, payload, n);
  };
  for (auto site : {"metaWriteArb", "metaReadArb", "dataWriteArb",
                    "dataReadArb", "wbArb", "lsu_release_arb"})
    arb(dcache, site);
  for (auto site : {"meta_write_arb", "meta_read_arb", "wb_req_arb",
                    "replay_arb", "resp_arb", "refill_arb", "mmio_alloc_arb"})
    arb(mshrs, site);
  arb(ptw, "arb");
  arb(fp, "ll_wbarb");
  arb(exu, "ftq_arb");

  auto queue = [&](Scala &s, const string &site, const string &variant = "") {
    s.seek("val " + site + " =");
    if (s.take("withReset(")) {
      s.expect("reset.asBool ||");
      s.id();
      s.expect("){");
    }
    s.expect("Module(new Queue(new");
    auto payload = s.id();
    s.expect(",");
    auto depth = decimal(s);
    bool pipe = false, flow = false;
    if (s.take(",")) {
      s.expect("pipe =");
      pipe = flag(s);
      s.expect(", flow =");
      flow = flag(s);
    }
    s.expect("))");
    auto key = "Queue" + to_string(depth) + "_" + payload + variant;
    require(p.classes.contains(key),
            "unlinked Queue specialization at " + site + ": " + key);
    buildQueue(p, key, payload, "DecoupledIO_" + payload, depth, pipe, flow,
               true);
  };
  queue(lsu, "stq_execute_queue");
  arb(lsu, "wakeupArbs");
  queue(frontend, "f3");
  queue(frontend, "f3_bpd_queue");
  queue(frontend, "f4_btb_corrections");
  queue(frontend, "f4");
  queue(frontend, "f4_bpd_queue", "_Variant2");
  arb(frontend, "bpd_update_arbiter");

  Scala icache(readSource(tree.boom / "ifu/icache.scala"));
  Scala faubtb(readSource(tree.boom / "ifu/bpd/faubtb2.scala"));
  Scala tage(readSource(tree.boom / "ifu/bpd/tage.scala"));
  icache.seek("else LFSR(");
  auto replacement = decimal(icache);
  icache.expect(",refill_fire)");
  faubtb.seek("LFSR(");
  require(decimal(faubtb) == replacement,
          "cache and BTB replacement LFSRs differ");
  faubtb.expect(")");
  fibonacci(p, "MaxPeriodFibonacciLFSR", replacement);
  fibonacci(p, "MaxPeriodFibonacciLFSR_Variant2", tageTables(tage));
  exu.seek("random.LFSR(maxPregSz)");
  auto registers = std::max(core.at("numIntPhysRegisters").asInt(),
                            core.at("numFpPhysRegisters").asInt());
  fibonacci(p, "MaxPeriodFibonacciLFSR_Variant3", logWidth(registers));
  arb(exu, "ll_arb");
}
} // namespace native::upstream
