#include "network.h"
#include "rocket_tile.h"
#include <bit>

namespace native::upstream {
namespace {
using diplomacy::Edge;

const string unused = "BundleBridgeNexus_NoOutput";
const string trace = "BundleBridgeNexus_TraceAux";
string slave(const string &tile) {
  return "TLXbar_SlaveXbar_" + tile + "_i0_o0_a1d8s1k1z1u";
}

string boolExpr(Scala &s) {
  bool bit = s.take("true");
  if (!bit)
    s.expect("false");
  s.expect(".B");
  return bit ? "1.U(1.W)" : "0.U(1.W)";
}

void bridges(Program &p, Scala s, const Value &params) {
  s.seek("val mmioAddressPrefixNexusNode = BundleBridgeNexus[UInt](");
  s.seek("mmioAddressPrefixNexusNode :=* "
         "BundleBridgeNameNode(\"mmio_address_prefix\")");
  // No input or consumer at this boundary.
  Module prefix(p, unused, unused, "auto", "BundleMap", false);
  if (p.top == "BoomTile")
    p.directives[prefix.cls.name].inlineModule = true;

  s.seek("val traceAuxNexusNode = BundleBridgeNexus[TraceAux](default = "
         "Some(() => {"
         "val aux = Wire(new TraceAux)");
  record(p, "TraceAuxOutput", {"out: TraceAux"});
  Module aux(p, trace, trace, "auto", "TraceAuxOutput", false);
  if (p.top == "BoomTile")
    p.directives[aux.cls.name].inlineModule = true;
  auto makeDefault = [&](Scala &body, const string &wire) {
    aux.def(wire, "Wire(TraceAux)");
    std::set<string> fields{"stall", "enable"};
    while (body.take("aux .")) {
      auto field = body.id();
      require(fields.erase(field), "unexpected TraceAux field");
      body.expect(":=");
      aux.assign(wire + "." + field, boolExpr(body));
    }
    require(fields.empty(), "missing TraceAux default");
    body.expect("aux }))");
  };
  // BundleBridge evaluates the thunk for type discovery and once more
  // when connecting the output of the zero-input broadcast.
  auto discover = s;
  makeDefault(discover, "x1_bundleOut_x_sourceOpt");
  aux.wire("nodeOut", "TraceAux");
  aux.assign("auto.out", "nodeOut");
  makeDefault(s, "defaultWireOpt");
  aux.assign("nodeOut", "defaultWireOpt");
  s.seek("traceAuxSinkNode := traceAuxNexusNode :=* "
         "BundleBridgeNameNode(\"trace_aux\")");
  s.seek("val bpwatchSourceNode = BundleBridgeSource(() => "
         "Vec(tileParams.core.nBreakpoints,"
         " new BPWatch(traceRetireWidth)))");
  s.expect("val bpwatchNexusNode = BundleBroadcast[Vec[BPWatch]]()");
  s.seek("BundleBridgeNameNode(\"bpwatch\") :*= bpwatchNexusNode := "
         "bpwatchSourceNode");
  auto count = params.at("core").at("nBreakpoints").asInt();
  bool rocket = params.type == "RocketTileParams";
  require(count == (rocket ? 1 : 0), rocket ? "expected one Rocket watchpoint"
                                            : "BOOM requires no watchpoints");
  string watch =
      "Vec(" + to_string(count) + (rocket ? ", BPWatch_2)" : ", BPWatch)");
  record(p, "WatchBridgeInput", {"flip in: " + watch});
  Module bp(p, unused + "_Variant2", unused, "auto", "WatchBridgeInput", false);
  if (p.top == "BoomTile")
    p.directives[bp.cls.name].inlineModule = true;
  bp.wire("nodeIn", watch);
  bp.assign("nodeIn", "auto.in");
}

struct Width {
  const Edge &edge;
  unsigned index;
  string name() const { return "TLWidthWidget" + to_string(edge.beatBytes); }
  string key() const {
    return name() + (index ? "_Variant" + to_string(index + 1) : "");
  }
};

vector<Width> widgets(const Boundary &b) {
  vector<Width> result;
  std::map<unsigned, unsigned> variant;
  for (auto &out : b.edges) {
    if (!out.source.starts_with("widget"))
      continue;
    auto in = std::find_if(b.edges.begin(), b.edges.end(),
                           [&](auto &e) { return e.sink == out.source; });
    require(in != b.edges.end() && in->beatBytes == out.beatBytes &&
                in->shortName() == out.shortName(),
            "requires equal-width TLWidthWidget");
    result.push_back({out, variant[out.beatBytes]++});
  }
  return result;
}

// TLBundle.opt{B,C,E}.getOrElse materializes a new zeroed Decoupled
// on each access. Its leaves follow bits packing order, including ready.
string optionalChannel(Module &m, const Edge &e, const string &ch,
                       unsigned &counter) {
  require(!e.hasBCE && (ch == "b" || ch == "c" || ch == "e"),
          "unexpected optional channel");
  string zero = numbered("_WIRE", counter++),
         wire = numbered("_WIRE", counter++);
  string type = "Decoupled_TLBundle" + string(1, char(ch[0] - 'a' + 'A')) +
                "_" + e.shortName();
  std::map<string, unsigned> widths = {{".bits.param", ch == "b" ? 2u : 3u},
                                       {".bits.opcode", 3},
                                       {".bits.address", e.addressBits},
                                       {".bits.size", e.sizeBits},
                                       {".bits.mask", e.beatBytes},
                                       {".bits.source", e.sourceBits},
                                       {".bits.data", e.dataBits},
                                       {".bits.sink", e.sinkBits},
                                       {".bits.corrupt", 1},
                                       {".valid", 1},
                                       {".ready", 1}};
  m.def(zero, "Wire(" + type + ")");
  auto &leaves = m.program.bundles.at(type).leaves;
  for (auto i = leaves.begin(); i != leaves.end(); ++i)
    m.assign(zero + i->first, "0.U(" + to_string(widths.at(i->first)) + ".W)");
  m.def(wire, "Wire(" + type + ")");
  for (auto field : {".bits", ".valid", ".ready"})
    m.assign(wire + field, zero + field);
  return wire;
}

void widget(Program &p, Scala s, const Width &w) {
  const auto &edge = w.edge;
  string bus = "Bus_" + edge.shortName();
  record(p, bus + "_Anon", {"flip anon_in: " + bus, "anon_out: " + bus});
  Module m(p, w.key(), w.name(), "auto", bus + "_Anon");
  if (p.top == "BoomTile")
    p.directives[m.cls.name].inlineModule = true;
  m.wire("anonOut", bus);
  m.wire("anonIn", bus);
  m.assign("auto.anon_out", "anonOut");
  m.assign("anonIn", "auto.anon_in");
  s.seek("override lazy val desiredName = s\"TLWidthWidget$innerBeatBytes\"");
  s.seek("def splice[T <: TLDataChannel]");
  s.seek("if (edgeIn.manager.beatBytes == edgeOut.manager.beatBytes) {");
  Scala pass = s;
  auto splice = [&](bool active) {
    s.expect("splice(");
    auto endpoint = [&]() {
      bool input = s.take("edgeIn");
      if (!input)
        s.expect("edgeOut");
      s.expect(input ? ", in." : ", out.");
      auto channel = s.id();
      s.expect(",");
      return std::pair{input, channel};
    };
    auto [forward, ch] = endpoint();
    auto [reverse, dst] = endpoint();
    s.expect("sourceMap)");
    require(ch == dst && forward != reverse &&
                (forward ? ch == "a" || ch == "c" : ch == "b" || ch == "d"),
            "invalid TileLink splice");
    if (!active)
      return;
    auto body = pass;
    auto port = [&]() {
      bool source = body.take("in");
      if (!source)
        body.expect("out");
      body.expect(".");
      return string(source == forward ? "anonIn." : "anonOut.") + ch + "." +
             body.id();
    };
    while (!body.take("}")) {
      auto lhs = port();
      body.expect(":=");
      auto rhs = port();
      if (!forward && lhs.ends_with(".bits")) {
        auto type = "TLBundle" + string(1, char(ch[0] - 'a' + 'A')) + "_" +
                    edge.shortName();
        for (auto &[field, _] : p.bundles.at(type).leaves)
          m.assign(lhs + field, rhs + field);
      } else
        m.assign(lhs, rhs);
    }
  };
  s.seek("(node.in zip node.out) foreach");
  s.seek("else Mux(bypass, a_sel, sources(source)) }");
  splice(true);
  splice(true);
  s.expect("if (edgeOut.manager.anySupportAcquireB && "
           "edgeIn.client.anySupportProbe) {");
  splice(edge.hasBCE);
  splice(edge.hasBCE);
  auto side = [&]() -> string {
    if (s.take("in."))
      return "anonIn.";
    s.expect("out.");
    return "anonOut.";
  };
  while (!s.take("}")) {
    auto dest = side();
    auto field = s.ref();
    s.expect(":=");
    auto src = side();
    s.expect(field);
    if (edge.hasBCE)
      m.assign(dest + field, src + field);
  }
  s.expect("else {");
  unsigned counter = 0;
  while (!s.take("}")) {
    side();
    auto channel = s.id();
    s.expect(".");
    auto field = s.id();
    s.expect(":=");
    auto value = boolExpr(s);
    if (!edge.hasBCE)
      m.assign(optionalChannel(m, edge, channel, counter) + "." + field, value);
  }
}

string master(const Boundary &b, const string &tile) {
  return "TLXbar_MasterXbar_" + tile + "_i2_o1_" +
         b.from("tlMasterXbar.node").shortName();
}

string lit(unsigned n, unsigned width = 0) {
  return to_string(n) + ".U(" +
         to_string(width ? width : std::max<unsigned>(1u, std::bit_width(n))) +
         ".W)";
}
const string zero = lit(0), one = lit(1);

struct Network {
  Module &m;
  std::map<string, unsigned> counters;
  string node(const string &name, const string &op, const string &a,
              const string &b = "", const string &c = "") {
    auto label = numbered(name, counters[name]++);
    m.def(label, op + "(" + a + (b.empty() ? "" : "," + b) +
                     (c.empty() ? "" : "," + c) + ")");
    return label;
  }
  string inside(string name, string id, unsigned start, unsigned end,
                const string &result) {
    if (end == 1)
      return node(result, "eq", id, lit(start));
    unsigned n = std::bit_width(end - 1), mask = (1u << n) - 1;
    string u = "_" + name + "_uncommonBits", t = "_" + name + "_T";
    auto z = node(u + "_T", "or", id, lit(0, n));
    auto low = node(name + "_uncommonBits", "bits", z, to_string(n - 1), "0");
    auto hi = node(t, "shr", id, to_string(n));
    auto eq = node(t, "eq", hi, lit(start >> n));
    auto ge = node(t, "leq", lit(start & mask), low);
    auto ok = node(t, "and", eq, ge);
    auto le = node(t, "leq", low, lit(mask));
    return node(result, "and", ok, le);
  }
  string beats(const string &name, const string &port, const Edge &e,
               char channel) {
    if (channel == 'E')
      return zero;
    string hi = to_string(std::bit_width(e.maxTransfer - 1) - 1);
    string prefix = "_" + name + "_decode_T", t = "_" + name + "_opdata_T";
    auto x = lit(e.maxTransfer - 1, std::bit_width(e.maxTransfer - 1));
    x = node(prefix, "dshl", x, port + ".bits.size");
    x = node(prefix, "bits", x, hi, "0");
    x = node(prefix, "not", x);
    auto decode = node(name + "_decode", "shr", x,
                       to_string(std::bit_width(e.beatBytes - 1)));
    bool negate = channel == 'A' || channel == 'B';
    auto bit = negate ? "2" : "0";
    auto op = node(negate ? t : name + "_opdata", "bits", port + ".bits.opcode",
                   bit, bit);
    if (negate)
      op = node(name + "_opdata", "eq", op, zero);
    if (channel == 'B' || (channel == 'C' && !e.hasBCE))
      op = zero;
    return node(name + "_" + to_string(counters[name]++), "mux", op, decode,
                zero);
  }
};

// Evaluate the multi-source case in TLArbiter.apply. The BOOM master port
// arbitrates two A producers. Other channels have at most one producer.
void roundRobin(Network &g, const Tree &tree, const Edge &edge,
                const vector<string> &src, const vector<string> &beats) {
  auto &m = g.m;
  const auto source = readSource(tree.rocket / "tilelink/Arbiter.scala");
  Scala a(source);
  a.seek("val roundRobin: Policy = (width, valids, select) => if (width == 1) "
         "1.U(1.W) else {");
  a.expect("val valid = valids(width-1,0) assert (valid === valids)");
  a.expect("val mask = RegInit(((BigInt(1) << width)-1).U(width-1,0))");
  a.expect("val filter = Cat(valid & ~mask,valid)");
  a.expect(
      "val unready = (rightOR(filter,width*2,width) >> 1) | (mask << width)");
  a.expect("val readys = ~((unready >> width) & unready(width-1,0))");
  a.expect("when (select && valid.orR) { mask := leftOR(readys & valid, width) "
           "} readys(width-1,0) }");
  a.seek("val beatsLeft = RegInit(0.U) val idle = beatsLeft === 0.U val latch "
         "= idle && sink.ready");
  a.expect("val valids = sourcesIn.map(_.valid) val readys = "
           "VecInit(policy(valids.size, Cat(valids.reverse), latch).asBools)");
  auto assertion = [&](string pred, string match, string prefix = "") {
    auto at = source.find(match);
    require(at != string::npos, "missing TLArbiter assertion");
    auto line =
        to_string(1 + std::count(source.begin(), source.begin() + at, '\n'));
    auto msg = source.substr(at, source.find('\n', at) - at);
    auto t = prefix.empty() ? "_T" : "_" + prefix + "T";
    auto enabled = g.node(t, "eq", g.node(t, "asUInt", "reset"), zero);
    m.emit("when (" + enabled + ") {");
    auto failure = g.node(t, "eq", pred, zero);
    m.emit("when (" + failure + ") {");
    m.def(numbered(prefix + "printf", g.counters[prefix + "printf"]++),
          "printf(clock,\"Assertion failed\\n    at Arbiter.scala:" + line +
              " " + msg + "\\n\")");
    m.emit("}");
    m.def(numbered(prefix + "assert", g.counters[prefix + "assert"]++),
          "assert(clock," + pred + ",\"\")");
    m.emit("}");
  };
  auto vecInit = [&](const string &name, const string &lo, const string &hi) {
    m.def(name, "Wire(" + vec(2) + ")");
    m.assign(index(name, 0), lo);
    m.assign(index(name, 1), hi);
  };
  string low = src[0] + ".valid", high = src[1] + ".valid", sink = "out[0].a";
  m.def("beatsLeft", "RegInit(U, clock, reset, " + zero + ")");
  g.node("idle", "eq", "beatsLeft", zero);
  g.node("latch", "and", "idle", sink + ".ready");
  string t = "_readys_T";
  auto cat = g.node(t, "cat", high, low);
  auto valid = g.node("readys_valid", "bits", cat, "1", "0");
  assertion(g.node(t, "eq", valid, cat), "assert (valid === valids)",
            "readys_");
  string mask = "readys_mask";
  m.def(mask, "RegInit(U2, clock, reset," + lit(3) + ")");
  auto f = g.node("_readys_filter_T", "not", mask);
  f = g.node("_readys_filter_T", "and", valid, f);
  f = g.node("readys_filter", "cat", f, valid);
  string u = "_readys_unready_T";
  auto r = g.node(u, "or", f, g.node(u, "shr", f, "1"));
  r = g.node(u, "shr", g.node(u, "bits", r, "3", "0"), "1");
  r = g.node("readys_unready", "or", r, g.node(u, "shl", mask, "2"));
  string rr = "_readys_readys_T";
  auto hi = g.node(rr, "shr", r, "2");
  auto lo = g.node(rr, "bits", r, "1", "0");
  auto ready = g.node("readys_readys", "not", g.node(rr, "and", hi, lo));
  auto choose = g.node(t, "and", "latch", g.node(t, "orr", valid));
  m.emit("when (" + choose + ") {");
  string mt = "_readys_mask_T";
  auto selected = g.node(mt, "and", ready, valid);
  auto upper = g.node(mt, "bits", g.node(mt, "shl", selected, "1"), "1", "0");
  m.assign(mask,
           g.node(mt, "bits", g.node(mt, "or", selected, upper), "1", "0"));
  m.emit("}");
  auto rd = g.node(t, "bits", ready, "1", "0");
  auto r0 = g.node(t, "bits", rd, "0", "0");
  auto r1 = g.node(t, "bits", rd, "1", "1");
  vecInit("readys", r0, r1);
  a.expect(
      "val winner = VecInit((readys zip valids) map { case (r,v) => r&&v })");
  auto w0 = g.node("_winner_T", "and", "readys[0]", low);
  auto w1 = g.node("_winner_T", "and", "readys[1]", high);
  vecInit("winner", w0, w1);
  a.seek("val prefixOR = winner.scanLeft(false.B)(_||_).init");
  a.expect("assert((prefixOR zip winner) map { case (p,w) => !p || !w } reduce "
           "{_ && _})"
           "assert (!valids.reduce(_||_) || winner.reduce(_||_))");
  auto prefix = g.node("prefixOR_1", "or", zero, "winner[0]");
  g.node("_prefixOR_T", "or", prefix, "winner[1]");
  auto disjoint = [&](const string &prefix, unsigned i) {
    auto p = g.node("_T", "eq", prefix, zero);
    auto w = g.node("_T", "eq", index("winner", i), zero);
    return g.node("_T", "or", p, w);
  };
  auto d0 = disjoint(zero, 0), d1 = disjoint(prefix, 1);
  assertion(g.node("_T", "and", d0, d1), "assert((prefixOR zip winner)");
  auto none = g.node("_T", "eq", g.node("_T", "or", low, high), zero);
  auto win = g.node("_T", "or", "winner[0]", "winner[1]");
  assertion(g.node("_T", "or", none, win), "assert (!valids.reduce");
  a.seek("val maskedBeats = (winner zip beatsIn) map { case (w,b) => "
         "Mux(w,b,0.U) }");
  a.expect("val initBeats = maskedBeats.reduce(_ | _) beatsLeft := Mux(latch, "
           "initBeats, beatsLeft - sink.fire)");
  for (unsigned i = 0; i < 2; ++i)
    g.node("maskedBeats_" + to_string(i), "mux", index("winner", i), beats[i],
           zero);
  auto init = g.node("initBeats", "or", "maskedBeats_0", "maskedBeats_1");
  string bt = "_beatsLeft_T";
  auto fire = g.node(bt, "and", sink + ".ready", sink + ".valid");
  auto remaining =
      g.node(bt, "tail", g.node(bt, "sub", "beatsLeft", fire), "1");
  m.assign("beatsLeft", g.node(bt, "mux", "latch", init, remaining));
  vecInit("_state_WIRE", zero, zero);
  m.def("state", "RegInit(" + vec(2) + ",clock,reset,_state_WIRE)");
  m.assign("state", g.node("muxState", "mux", "idle", "winner", "state"));
  g.node("allowed", "mux", "idle", "readys", "state");
  for (unsigned i = 0; i < 2; ++i)
    m.assign(src[i] + ".ready", g.node("_filtered_0_ready_T", "and",
                                       sink + ".ready", index("allowed", i)));
  a.seek("sink.valid := Mux(idle, valids.reduce(_||_), Mux1H(state,valids))");
  a.expect("sink.bits :<= Mux1H(muxState, sourcesIn.map(_.bits))");
  auto mux1h = [&](string base, string state, string field, string type) {
    auto t = base + "_T", w = base + "_WIRE";
    auto l = g.node(t, "mux", index(state, 0), src[0] + field, zero);
    auto h = g.node(t, "mux", index(state, 1), src[1] + field, zero);
    auto value = g.node(t, "or", l, h);
    auto wire = numbered(w, g.counters[w]++);
    m.def(wire, "Wire(" + type + ")");
    m.assign(wire, value);
    return wire;
  };
  string vt = "_out_0_a_valid_T";
  auto any = g.node(vt, "or", low, high);
  auto old = mux1h("_out_0_a_valid", "state", ".valid", "U1");
  m.assign(sink + ".valid", g.node(vt, "mux", "idle", any, old));
  auto data = "TLBundleA_" + edge.shortName();
  string wire = "_out_0_a_bits_WIRE";
  m.def(wire, "Wire(" + data + ")");
  ++g.counters[wire];
  std::map<string, unsigned> widths = {{".corrupt", 1},
                                       {".mask", edge.beatBytes},
                                       {".data", edge.dataBits},
                                       {".address", edge.addressBits},
                                       {".source", edge.sourceBits},
                                       {".size", edge.sizeBits},
                                       {".param", 3},
                                       {".opcode", 3}};
  for (auto &[field, _] : m.program.bundles.at(data).leaves) {
    if (field == ".address")
      for (string empty : {".echo", ".user"}) {
        auto tmp = numbered(wire, g.counters[wire]++);
        m.def(tmp, "Wire(BundleMap)");
        m.assign(wire + empty, tmp);
      }
    m.assign(wire + field, mux1h("_out_0_a_bits", "muxState", ".bits" + field,
                                 bits(widths.at(field))));
  }
  m.connect(data, sink + ".bits", wire);
}
void masterXbar(Program &p, const Tree &tree, const Boundary &b,
                const string &tile) {
  // The two-client, one-manager case has one reachable address route.
  // Only the cache supporting probes participates in channels B,C,E.
  if (tile == "BoomTile")
    b.requireLargeBoom();
  Scala edges(readSource(tree.rocket / "tilelink/Edges.scala"));
  edges.seek("def hasData(x: TLChannel): Bool = { val opdata = x match {");
  edges.expect(
      "case a: TLBundleA => !a.opcode(2) case b: TLBundleB => !b.opcode(2) "
      "case c: TLBundleC => c.opcode(0) case d: TLBundleD => d.opcode(0) "
      "case e: TLBundleE => false.B }");
  edges.seek("def numBeats1(x: TLChannel)");
  edges.seek("val decode = UIntToOH1(size(bundle), maxLgSize) >> "
             "log2Ceil(manager.beatBytes)"
             " Mux(hasData(bundle), decode, 0.U)");
  Scala source(readSource(tree.rocket / "tilelink/Xbar.scala"));
  source.seek("class TLXbar(policy: TLArbiter.Policy = TLArbiter.roundRobin,");

  source.seek(
      "val connectAIO = reachableIO val connectBIO = probeIO val connectCIO = "
      "releaseIO val connectDIO = reachableIO val connectEIO = releaseIO");
  const auto &o = b.from("tlMasterXbar.node");
  const Edge *ins[2] = {};
  for (auto &edge : b.edges)
    if (edge.sink == o.source) {
      require(edge.sinkPort < 2 && !ins[edge.sinkPort],
              "unexpected master crossbar port");
      ins[edge.sinkPort] = &edge;
    }
  require(ins[0] && ins[1] && ins[0]->hasBCE && !ins[1]->hasBCE && o.hasBCE,
          "BOOM master requires one coherent and one uncached input");
  string bus = "Bus_" + o.shortName();
  string io = "MasterXbarPorts";
  record(p, io,
         {"flip anon_in_1: Bus_" + ins[1]->shortName(),
          "flip anon_in_0: Bus_" + ins[0]->shortName(), "anon_out: " + bus});
  Module m(p, master(b, tile), master(b, tile), "auto", io);
  for (unsigned i = 0; i < 2; ++i)
    m.wire(numbered("anonIn", i), "Bus_" + ins[i]->shortName());
  m.wire("anonOut", bus);
  m.assign("auto.anon_out", "anonOut");
  for (unsigned i = 0; i < 2; ++i)
    m.assign(numbered("anonIn", i), "auto.anon_in_" + to_string(i));
  Network g{m, {}};
  unsigned wires = 0;
  auto dec = [&](char channel) {
    return "Decoupled_TLBundle" + string(1, channel) + "_" + o.shortName();
  };
  auto ch = [](char channel) { return string(1, char(channel - 'A' + 'a')); };
  auto forward = [](char c) { return c != 'B' && c != 'D'; };
  auto active = [&](unsigned i, char c) {
    return c == 'A' || c == 'D' || ins[i]->hasBCE;
  };
  for (bool input : {true, false}) {
    string side = input ? "in" : "out";
    unsigned n = input ? 2 : 1;
    source.seek("val " + side + " = Wire(Vec(io_" + side +
                ".size, TLBundle(wide_bundle)))");
    m.def(side, "Wire(Vec(" + to_string(n) + ", " + bus + "))");
    for (unsigned i = 0; i < n; ++i) {
      auto &e = input ? *ins[i] : o;
      for (char c : string("ABCDE")) {
        auto inner = index(side, i) + "." + ch(c);
        auto outer = (input ? numbered("anonIn", i) : "anonOut") + "." + ch(c);
        if (input && !active(i, c)) {
          m.emit("invalidate(" + dec(c) + "," + inner + ")");
          auto dead = optionalChannel(m, e, ch(c), wires);
          m.emit("invalidate(Decoupled_TLBundle" + string(1, c) + "_" +
                 e.shortName() + "," + dead + ")");
          m.assign(inner + (forward(c) ? ".valid" : ".ready"),
                   forward(c) ? zero : one);
          m.assign(optionalChannel(m, e, ch(c), wires) +
                       (forward(c) ? ".ready" : ".valid"),
                   forward(c) ? one : zero);
          continue;
        }
        bool inward = input == forward(c);
        auto dst = inward ? inner : outer, src = inward ? outer : inner;
        m.connect(dec(c), dst, src);
        if (input ? c != 'E' : (c == 'D' || c == 'E')) {
          string id = input ? "source" : "sink", field = ".bits." + id;
          auto off = input ? e.sourceOffset : e.sinkOffset;
          auto width = input ? e.sourceBits : e.sinkBits;
          auto size = input ? e.endSourceId : e.endSinkId;
          auto nm = "_" +
                    (inward ? side + "_" + to_string(i)
                            : (input ? numbered("anonIn", i) : "anonOut")) +
                    "_" + ch(c) + "_bits_" + id + "_T";
          auto v = inward      ? g.node(nm, "or", src + field, lit(off))
                   : size <= 1 ? zero
                               : g.node(nm, "bits", src + field,
                                        to_string(width - 1), "0");
          m.assign(dst + field, v);
        }
      }
    }
  }
  std::map<char, vector<string>> select, beats, ports;
  source.seek(
      "def unique(x: Vector[Boolean]): Bool = (x.filter(x=>x).size <= 1).B");
  for (char c : string("ACBDE")) {
    bool addr = c == 'A' || c == 'C';
    string name = "request" + string(1, c) + (forward(c) ? "IO" : "OI");
    source.expect("val " + name + " =");
    if (addr)
      source.expect("(connect" + string(1, c) + "IO zip address" +
                    string(1, c) +
                    ") map { case (c,i) => outputPortFns(c).map { o => "
                    "unique(c) || o(i) } }");
    else if (c == 'E')
      source.expect("in.map { i => outputIdRanges.map { o => "
                    "o.contains(i.e.bits.sink) } }");
    else
      source.expect("out.map { o => inputIdRanges.map { i => i.contains(o." +
                    ch(c) + ".bits.source) } }");
    for (unsigned i = 0; i < 2; ++i) {
      auto port =
          (forward(c) ? index("in", i) : "out[0]") + "." + ch(c) + ".bits.";
      string value, result = name + (forward(c) ? "_" + to_string(i) + "_0"
                                                : "_0_" + to_string(i));
      if (addr) {
        auto t = "_" + name + "_T";
        auto v = g.node(t, "xor", port + "address", zero);
        v = g.node(t, "cvt", v);
        v = g.node(t, "and", v, "(0).S(1.W)");
        v = g.node(t, "asSInt", v);
        v = g.node(t, "eq", v, "(0).S(1.W)");
        value = g.node(result, "or", one, v);
      } else if (c == 'E')
        value =
            g.inside(name, port + "sink", o.sinkOffset, o.endSinkId, result);
      else
        value = g.inside(name, port + "source", ins[i]->sourceOffset,
                         ins[i]->endSourceId, result);
      select[c].push_back(value);
    }
  }
  for (char c : string("ABCDE")) {
    string name = "beats" + string(1, c) + (forward(c) ? "I" : "O");
    string side = forward(c) ? "i" : "o";
    source.expect("val " + name + " = (" +
                  (forward(c) ? "in zip edgesIn" : "out zip edgesOut") +
                  ") map { case (" + side + ",e) => e.numBeats1(" + side + "." +
                  ch(c) + ".bits) }");
    for (unsigned i = 0; i < (forward(c) ? 2u : 1u); ++i)
      beats[c].push_back(
          g.beats(name, (forward(c) ? index("in", i) : "out[0]") + "." + ch(c),
                  forward(c) ? *ins[i] : o, c));
  }
  for (char c : string("ABCDE")) {
    string name = "ports" + string(1, c) + (forward(c) ? "OI" : "IO"),
           prefix = "_" + name + "_filtered";
    string side = forward(c) ? "i" : "o";
    source.expect("val " + name + " = transpose((" +
                  (forward(c) ? "in" : "out") + " zip request" + string(1, c) +
                  (forward(c) ? "IO" : "OI") + ") map { case (" + side +
                  ", r) => TLXbar.fanout(" + side + "." + ch(c) + ",r," +
                  (forward(c) ? "edgesOut" : "edgesIn") +
                  ".map(_.params(ForceFanoutKey)." + ch(c) + ")) })");
    unsigned n = forward(c) ? 1 : 2;
    for (unsigned i = 0; i < (forward(c) ? 2u : 1u); ++i) {
      string src = (forward(c) ? index("in", i) : "out[0]") + "." + ch(c);
      auto dst = numbered(name + "_filtered", i);
      m.def(dst, "Wire(Vec(" + to_string(n) + ", " + dec(c) + "))");
      vector<string> ready;
      for (unsigned j = 0; j < n; ++j) {
        auto path = index(dst, j);
        ports[c].push_back(path);
        if (forward(c))
          m.assign(path + ".bits", src + ".bits");
        else
          m.connect("TLBundle" + string(1, c) + "_" + o.shortName(),
                    path + ".bits", src + ".bits");
        auto valid = prefix + "_" + to_string(j) + "_valid_T";
        auto enabled = g.node(valid, "or", select[c][i + j], lit(n == 1));
        m.assign(path + ".valid",
                 g.node(valid, "and", src + ".valid", enabled));
      }
      string base = "_" + name + "_out_0_" + ch(c) + "_ready_",
             req = base + "T";
      for (unsigned j = 0; j < n; ++j) {
        auto r = index(dst, j) + ".ready";
        if (n > 1)
          r = g.node(req, "mux", select[c][j], r, zero);
        ready.push_back(r);
      }
      if (n > 1) {
        auto value = g.node(req, "or", ready[0], ready[1]);
        m.def(base + "WIRE", "Wire(U1)");
        m.assign(base + "WIRE", value);
        m.assign(src + ".ready", base + "WIRE");
      } else
        m.assign(src + ".ready", ready[0]);
    }
  }
  source.expect("for (o <- 0 until out.size) { TLArbiter(policy)(out(o).a, "
                "filter(beatsAI zip portsAOI(o), connectAOI(o)):_*)");
  source.seek("def fanout[T <: TLChannel]");
  source.seek("filtered(i).valid := input.valid && (select(i) || (select.size "
              "== 1).B) } "
              "input.ready := Mux1H(select, filtered.map(_.ready))");
  roundRobin(g, tree, o, ports['A'], beats['A']);
  for (char c : string("CE"))
    m.assign("out[0]." + ch(c), ports[c][0]);
  for (char c : string("CE"))
    m.assign(ports[c][1] + ".ready", zero);
  for (unsigned i = 0; i < 2; ++i) {
    for (char c : string("BD")) {
      if (active(i, c))
        m.assign(index("in", i) + "." + ch(c), ports[c][i]);
      else
        m.emit("invalidate(TLBundle" + string(1, c) + "_" + o.shortName() +
               "," + index("in", i) + "." + ch(c) + ".bits)");
    }
    if (!active(i, 'B'))
      m.assign(ports['B'][i] + ".ready", zero);
  }
}
void slaveXbar(Program &p, const Tree &tree, const string &tile) {
  Scala hierarchy(
      readSource(tree.rocket / "subsystem/HierarchicalElement.scala"));
  hierarchy.seek("val tlSlaveXbar = LazyModule(new TLXbar(nameSuffix = "
                 "Some(s\"SlaveXbar_$desiredName\")))");
  Scala params(readSource(tree.rocket / "tilelink/Parameters.scala"));
  params.seek(
      "val emptyBundleParams = TLBundleParameters(addressBits=1, dataBits=8,"
      "sourceBits=1,sinkBits=1,sizeBits=1,echoFields=Nil,requestFields=Nil,"
      "responseFields=Nil,hasBCE=false)");
  Scala x(readSource(tree.rocket / "tilelink/Xbar.scala"));
  x.seek("val wide_bundle = TLBundleParameters.union((node.in ++ "
         "node.out).map(_._2.bundle))");
  x.seek("TLXbar.circuit(policy, node.in, node.out)");
  Module m(p, slave(tile), slave(tile), "auto", "BundleMap");
  for (string side : {"in", "out"}) {
    x.seek("val " + side + " = Wire(Vec(io_" + side +
           ".size, TLBundle(wide_bundle)))");
    m.def(side, "Wire(Vec(0, TLBundle_4))");
  }
}
void addNetwork(std::set<string> &generated, const Boundary &b,
                const string &tile) {
  generated.insert(
      {unused, trace, unused + "_Variant2", slave(tile), master(b, tile)});
  for (auto w : widgets(b))
    generated.insert(w.key());
}
void emitNetwork(Program &p, const Tree &tree, const Boundary &b,
                 const Value &params, const string &tile) {
  bridges(p, Scala(readSource(tree.rocket / "tile/BaseTile.scala")), params);
  Scala s(readSource(tree.rocket / "tilelink/WidthWidget.scala"));
  for (auto w : widgets(b))
    widget(p, s, w);
  slaveXbar(p, tree, tile);
  masterXbar(p, tree, b, tile);
}
} // namespace

void networkClasses(std::set<string> &keys, const Boundary &b) {
  addNetwork(keys, b, "BoomTile");
}
void buildNetwork(Program &p, const Tree &tree, const Boundary &b,
                  const Value &params) {
  emitNetwork(p, tree, b, params, "BoomTile");
}
void rocketNetworkClasses(std::set<string> &keys, const Boundary &b) {
  addNetwork(keys, b, "RocketTile");
}
void buildRocketNetwork(Program &p, const Tree &tree, const Boundary &b,
                        const Value &params) {
  emitNetwork(p, tree, b, params, "RocketTile");
}
} // namespace native::upstream
