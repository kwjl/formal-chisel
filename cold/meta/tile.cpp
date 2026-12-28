#include "generator.h"
#include "rocket_tile.h"
#include <numeric>

namespace native::upstream {
namespace {

// The crossbar maps and flattens the inbound interrupt vectors in binding
// order. Keeping the fan-in and widths separate matters for local interrupts.
void interruptXbar(Program &p, const Tree &tree, const Boundary &b,
                   const string &name) {
  Scala in(readSource(tree.rocket / "interrupts/Xbar.scala"));
  in.seek("class IntXbar");
  in.seek("class Impl extends LazyRawModuleImp(this) { override def "
          "desiredName = s");
  auto format = in.next();
  require(format == R"("IntXbar_i${intnode.in.size}_o${intnode.out.size}")",
          "unsupported interrupt crossbar naming");
  in.expect("val");
  auto cat = in.id();
  in.expect("= intnode.in.map { case (");
  auto port = in.id();
  in.expect(",");
  auto edge = in.id();
  in.expect(") => " + port + ".take(" + edge + ".source.num) }.flatten");
  in.expect("intnode.out.foreach { case (");
  auto out = in.id();
  in.expect(", _) => " + out + " := " + cat + " } }");
  vector<string> fields;
  for (size_t i = b.interrupts.size(); i--;)
    fields.push_back("flip anon_in_" + to_string(i) + ": " +
                     vec(b.interrupts[i]));
  fields.push_back("anon_out: " + vec(b.interruptBits));
  record(p, "InterruptEdges", fields);
  Module x(p, name, name, "auto", "InterruptEdges", false);
  for (unsigned i = 0; i < b.interrupts.size(); ++i)
    x.wire(numbered("anonIn", i), vec(b.interrupts[i]));
  x.wire("anonOut", vec(b.interruptBits));
  x.assign("auto.anon_out", "anonOut");
  for (unsigned i = 0; i < b.interrupts.size(); ++i)
    x.assign(numbered("anonIn", i), "auto.anon_in_" + to_string(i));
  unsigned k = 0;
  for (unsigned i = 0; i < b.interrupts.size(); ++i)
    for (unsigned j = 0; j < b.interrupts[i]; ++j)
      x.assign(index("anonOut", k++), index(numbered("anonIn", i), j));
  require(k == b.interruptBits, "crossbar width mismatch");
}

// The same bridge constructor handles the hart ID and reset vector. The
// number of visible outputs is the number of downstream sink bindings.
string broadcast(Program &p, unsigned width, unsigned sinks) {
  string type = bits(width), name = "BundleBridgeNexus_UInt" + to_string(width);
  vector<string> edges = {"flip in: " + type};
  auto port = [sinks](unsigned i) {
    return sinks == 1 ? string("out") : "out_" + to_string(i);
  };
  auto node = [](unsigned i) {
    return i == 0 ? string("nodeOut") : "x" + to_string(i) + "_nodeOut";
  };
  for (unsigned i = sinks; i--;)
    edges.push_back(port(i) + ": " + type);
  record(p, name + "Ports", edges);
  Module m(p, name, name, "auto", name + "Ports", false);
  if (p.top == "BoomTile")
    p.directives[m.cls.name].inlineModule = true;
  m.wire("nodeIn", type);
  for (unsigned i = 0; i < sinks; ++i)
    m.wire(node(i), type);
  for (unsigned i = 0; i < sinks; ++i)
    m.assign("auto." + port(i), node(i));
  m.assign("nodeIn", "auto.in");
  for (unsigned i = 0; i < sinks; ++i)
    m.assign(node(i), "nodeIn");
  return name;
}

void interrupts(Module &m, const Tree &tree, const Boundary &b,
                const string &base) {
  Scala s(readSource(tree.rocket / "tile/Interrupts.scala"));
  s.seek("def decodeCoreInterrupts(");
  string param = s.id();
  s.seek("{");
  std::map<string, vector<string>> groups;
  while (s.take("val")) {
    if (s.take("(")) {
      s.expect("interrupts, _) = intSinkNode.in(0)");
      break;
    }
    string group = s.id();
    s.expect("=");
    auto &v = groups[group];
    if (s.take(param + ".lip"))
      continue; // no local extension pins in this specialization
    bool optional = s.take("if");
    if (optional)
      s.expect("(" + param + ".seip.isDefined)");
    s.expect("Seq(");
    do {
      s.expect(param + ".");
      v.push_back(base + "." + s.id());
      s.take(".get");
    } while (s.take(","));
    s.expect(")");
    if (optional)
      s.expect("else Nil");
  }
  s.expect("(");
  unsigned offset = 0;
  do {
    auto id = s.id();
    require(groups.contains(id), "unknown interrupt group " + id);
    for (const auto &dst : groups[id])
      m.assign(dst, index("intSinkNodeIn", offset++));
  } while (s.take("++"));
  s.expect(").zip(interrupts).foreach { case(c, i) => c := i } }");
  require(offset == b.interruptBits, "interrupt decoder and edge disagree");
}

// The pinned system has the PTW as its sole HellaCache client. The number
// of requestors is computed from the ordered list in BoomTileModuleImp.
void hellaArbiter(Program &p, const Tree &tree, size_t n) {
  Scala s(readSource(tree.rocket / "rocket/HellaCacheArbiter.scala"));
  s.seek(
      "class HellaCacheArbiter(n:Int)(implicit p:Parameters) extends Module {"
      "val io = IO(new Bundle {"
      "val requestor = Flipped(Vec(n,new HellaCacheIO))"
      "val mem = new HellaCacheIO }) if(n == 1) {");
  require(n == 1, "multiple HellaCache clients require arbitration");
  record(p, "NativeHellaCachePorts",
         {"flip requestor: Vec(1, HellaCacheIO)", "mem: HellaCacheIO"});
  Module a(p, "HellaCacheArbiter", "HellaCacheArbiter", "io",
           "NativeHellaCachePorts");
  auto dst = s.ref();
  s.expect("<> io.requestor.head } else");
  a.assign(dst, "io.requestor[0]");
  s.skipBlock();
  s.expect("}");
}

// Interpret the ordered constructor, list, connection and bulk assignment
// statements in BoomTileModuleImp. RoCCs are absent in the pinned Config.
// Reject other hardware statements instead of silently using ported wiring.
void implementation(Module &m, const Tree &tree, const Boundary &b) {
  Scala s(readSource(tree.boom / "common/tile.scala"));
  s.seek("class BoomTileModuleImp(outer: BoomTile) extends "
         "BaseTileModuleImp(outer) {");
  std::map<string, vector<string>> lists;
  auto resolve = [](const string &ref) {
    if (ref == "outer.traceSourceNode.bundle")
      return string("traceSourceNodeOut");
    if (ref == "outer.bpwatchSourceNode.bundle")
      return string("bpwatchSourceNodeOut");
    if (ref == "outer.hartIdSinkNode.bundle")
      return string("hartIdSinkNodeIn");
    if (ref.starts_with("outer.")) {
      auto end = ref.find(".module.");
      require(end != string::npos, "unknown tile node " + ref);
      return ref.substr(6, end - 6) + ref.substr(end + 7);
    }
    return ref;
  };
  while (!s.take("val frontendStr = outer.frontend.module.toString")) {
    if (s.take("val")) {
      auto name = s.id();
      s.expect("=");
      if (s.take("ListBuffer")) {
        auto &v = lists[name];
        s.take("[HellaCacheIO]");
        s.expect("(");
        if (!s.take(")")) {
          do {
            v.push_back(resolve(s.ref()));
          } while (s.take(","));
          s.expect(")");
        }
      } else {
        s.expect("Module(new");
        auto type = s.id();
        if (type == "BoomCore")
          s.expect("(outer.roccCSRs)(outer.p)");
        else if (type == "LSU")
          s.expect("()(outer.p,outer.dcache.module.edge)");
        else if (type == "PTW" || type == "HellaCacheArbiter") {
          s.expect("(");
          auto list = s.id();
          s.expect(".length)(");
          if (type == "PTW")
            s.expect("outer.dcache.node.edges.out(0),");
          s.expect("outer.p)");
          if (type == "PTW")
            require(lists.at(list).size() == 3, "unsupported PTW port count");
          else
            hellaArbiter(m.program, tree, lists.at(list).size());
        } else
          s.fail("unsupported tile module " + type);
        s.expect(")");
        m.instantiate(name, type);
      }
    } else if (s.take("outer.reportWFI(None)")) {
      m.assign("wfiNodeOut[0]", "0.U(1.W)");
    } else if (s.take("outer.decodeCoreInterrupts(")) {
      interrupts(m, tree, b, s.ref());
      s.expect(")");
    } else if (s.take("if (outer.roccs.size > 0)")) {
      s.skipBlock();
    } else {
      auto left = resolve(s.ref());
      if (s.take("+=:")) {
        auto &list = lists.at(s.id());
        list.insert(list.begin(), left);
        continue;
      }
      if (!s.take("<>"))
        s.expect(":=");
      auto right = resolve(s.ref());
      if (right.ends_with(".toSeq")) {
        const auto &list = lists.at(right.substr(0, right.size() - 6));
        for (unsigned i = 0; i < list.size(); ++i)
          m.assign(index(left, i), list[i]);
      } else if (right == "DontCare" && left == "bpwatchSourceNodeOut") {
        // A zero-length Vec has no leaves.
      } else if (right == "DontCare" && left.ends_with(".io.rocc"))
        m.emit("invalidate(RoCCCoreIO, " + left + ")");
      else
        m.assign(left, right);
    }
  }
  // Only the human-readable description follows the connections.
  s.expect(
      "val coreStr = core.toString val boomTileStr = (BoomCoreStringPrefix(s");
  s.next();
  s.expect(") + \"\\n\" + frontendStr + coreStr + \"\\n\") override def "
           "toString: String = boomTileStr print(boomTileStr) }");
}

// Diplomacy Materialization. TileLink reverse channels and Decoupled.ready
// flow in the opposite direction to valid and bits.
void linkTL(Module &m, const string &dst, const string &src) {
  for (auto ch : {"e", "d", "c", "b", "a"}) {
    auto a = dst + "." + ch, b = src + "." + ch;
    if (*ch == 'b' || *ch == 'd')
      m.assign(b, a);
    else {
      m.assign(a + ".bits", b + ".bits");
      m.assign(a + ".valid", b + ".valid");
      m.assign(b + ".ready", a + ".ready");
    }
  }
}

string local(const string &dir, unsigned i) {
  return i == 0 ? "int_local" + dir : numbered("x1_int_local" + dir, i - 1);
}

Module tileBoundary(Program &p, const Tree &tree, const Boundary &b,
                    const Value &params, bool rocket) {
  string xbar = "IntXbar_i" + to_string(b.interrupts.size()) + "_o1";
  interruptXbar(p, tree, b, xbar);
  string id = broadcast(p, b.hartIdBits, 1);
  string reset = broadcast(p, b.resetVectorBits, 2);
  auto clkWidth = to_string(b.beatBytes);
  auto outer = b.shortName(), d = b.from("dcache.node").shortName(),
       i = b.from("frontend.masterNode").shortName();
  string name = rocket ? "RocketTile" : "BoomTile",
         bus = rocket ? "Bus_" + outer : "TLBundle_3";
  string trace = rocket ? "RocketTraceBundle" : "TraceBundle";
  require(outer == (rocket ? "a32d128s2k4z4c" : "a32d128s4k4z4c") &&
              d == (rocket ? "a32d128s1k4z4c" : "a32d128s3k4z4c") &&
              i == "a32d128s1k4z4u",
          "unsupported cache and crossbar interfaces");
  auto count = params.at("core").at("nBreakpoints").asInt();
  require(count == (rocket ? 1 : 0), "unsupported breakpoint count");

  vector<string> fields = {"buffer_out: " + bus, "wfi_out: Vec(1, U1)",
                           "cease_out: Vec(1, U1)", "halt_out: Vec(1, U1)"};
  for (size_t n = b.interrupts.size(); n--;)
    fields.push_back("flip int_local_in_" + to_string(n) + ": " +
                     vec(b.interrupts[n]));
  fields.insert(fields.end(),
                {"trace_core_source_out: TraceCoreInterface",
                 "trace_source_out: " + trace,
                 "flip reset_vector_in: " + bits(b.resetVectorBits),
                 "flip hartid_in: " + bits(b.hartIdBits)});
  record(p, "TileBoundary", fields);
  Module m(p, name, name, "auto", "TileBoundary", true, true);
  m.instantiate("tlMasterXbar",
                "TLXbar_MasterXbar_" + name + "_i2_o1_" + outer);
  m.instantiate("tlSlaveXbar",
                "TLXbar_SlaveXbar_" + name + "_i0_o0_a1d8s1k1z1u");
  m.instantiate("intXbar", xbar, false);
  m.instantiate("broadcast", id, false);
  m.instantiate("broadcast_1", reset, false);
  m.instantiate("nexus", "BundleBridgeNexus_NoOutput", false);
  m.instantiate("nexus_1", "BundleBridgeNexus_TraceAux", false);
  m.instantiate("broadcast_2", "BundleBridgeNexus_NoOutput_Variant2", false);
  if (!rocket) {
    m.instantiate("buffer", "TLBuffer_" + outer);
    m.instantiate("buffer_1", "TLBuffer_" + d);
  }
  m.instantiate("widget", "TLWidthWidget" + clkWidth);
  m.instantiate("dcache", rocket ? "DCache" : "BoomNonBlockingDCache");
  m.instantiate("frontend", rocket ? "Frontend" : "BoomFrontend");
  if (!rocket)
    m.instantiate("buffer_2", "TLBuffer_" + i);
  m.instantiate("widget_1", "TLWidthWidget" + clkWidth + "_Variant2");
  if (rocket) {
    m.instantiate("fragmenter", "TLFragmenter");
    m.instantiate("widget_2",
                  "TLWidthWidget" +
                      to_string(params.at("core").at("xLen").asInt() / 8));
    m.instantiate("buffer", "TLBuffer_" + outer);
  } else
    m.instantiate("buffer_3", "TLBuffer_" + outer + "_Variant2");
  m.identity("tlOtherMastersNode", bus);
  for (auto &[sink, bridge, t] : vector<std::tuple<string, string, string>>{
           {"hartId", "hartid", bits(b.hartIdBits)},
           {"resetVector", "reset_vector", bits(b.resetVectorBits)}}) {
    m.wire(sink + "SinkNodeIn", t);
    m.identity(bridge, t);
  }
  m.wire("traceSourceNodeOut", trace);
  m.wire("traceCoreSourceNodeOut", "TraceCoreInterface");
  m.wire("bundleIn_x_sourceOpt", "TraceAux", "0.U(1.W)");
  m.wire("traceAuxSinkNodeIn", "TraceAux");
  m.wire("bpwatchSourceNodeOut",
         rocket ? "Vec(1, BPWatch_2)" : "Vec(0, BPWatch)");
  for (auto dir : {"Out", "In"})
    for (unsigned n = 0; n < b.interrupts.size(); ++n)
      m.wire(local(dir, n), vec(b.interrupts[n]));
  for (unsigned n = 0; n < b.interrupts.size(); ++n)
    m.assign(local("Out", n), local("In", n));
  m.wire("intSinkNodeIn", vec(b.interruptBits));
  for (auto pin : {"halt", "cease", "wfi"})
    m.wire(string(pin) + "NodeOut", vec(1));
  if (rocket) {
    m.assign("buffer.auto.in", "tlOtherMastersNodeOut");
    linkTL(m, "tlOtherMastersNodeIn", "tlMasterXbar.auto.anon_out");
  } else {
    m.identity("masterNode", "TLBundle_3");
    m.identity("dCacheTap", "TLBundle");
    m.assign("masterNodeIn", "tlOtherMastersNodeOut");
    m.assign("buffer.auto.in", "tlMasterXbar.auto.anon_out");
  }
  m.assign("intSinkNodeIn", "intXbar.auto.anon_out");
  m.assign("hartIdSinkNodeIn", "broadcast.auto.out");
  m.assign("broadcast.auto.in", "hartidOut");
  m.assign("resetVectorSinkNodeIn", "broadcast_1.auto.out_0");
  m.assign("frontend.auto.reset_vector_sink_in", "broadcast_1.auto.out_1");
  m.assign("broadcast_1.auto.in", "reset_vectorOut");
  m.assign("traceAuxSinkNodeIn", "nexus_1.auto.out");
  for (int n = 0; n < count; ++n)
    m.assign(index("broadcast_2.auto.in", n), index("bpwatchSourceNodeOut", n));
  for (unsigned n = 0; n < b.interrupts.size(); ++n)
    for (unsigned j = 0; j < b.interrupts[n]; ++j)
      m.assign(index("intXbar.auto.anon_in_" + to_string(n), j),
               index(local("Out", n), j));
  if (rocket)
    m.assign("tlMasterXbar.auto.anon_in_0", "widget.auto.anon_out");
  else {
    m.assign("buffer_3.auto.in", "masterNodeOut");
    linkTL(m, "tlOtherMastersNodeIn", "buffer.auto.out");
    m.assign("tlMasterXbar.auto.anon_in_0", "dCacheTapOut");
    linkTL(m, "dCacheTapIn", "buffer_1.auto.out");
    m.assign("buffer_1.auto.in", "widget.auto.anon_out");
  }
  m.assign("widget.auto.anon_in", "dcache.auto.out");
  m.assign("widget_1.auto.anon_in", "frontend.auto.icache_master_out");
  if (rocket)
    m.assign("tlMasterXbar.auto.anon_in_1", "widget_1.auto.anon_out");
  else {
    m.assign("tlMasterXbar.auto.anon_in_1", "buffer_2.auto.out");
    m.assign("buffer_2.auto.in", "widget_1.auto.anon_out");
  }
  m.assign("hartidIn", "auto.hartid_in");
  m.assign("reset_vectorIn", "auto.reset_vector_in");
  m.assign("auto.trace_source_out", "traceSourceNodeOut");
  m.assign("auto.trace_core_source_out", "traceCoreSourceNodeOut");
  for (unsigned n = 0; n < b.interrupts.size(); ++n)
    m.assign(local("In", n), "auto.int_local_in_" + to_string(n));
  for (auto pin : {"halt", "cease", "wfi"})
    m.assign("auto." + string(pin) + "_out", string(pin) + "NodeOut");
  linkTL(m, "auto.buffer_out",
         rocket ? "buffer.auto.out" : "buffer_3.auto.out");
  return m;
}
} // namespace

void buildTile(Program &p, const Tree &tree, const Boundary &b,
               const Value &params) {
  auto m = tileBoundary(p, tree, b, params, false);
  implementation(m, tree, b);
}
Module buildRocketBoundary(Program &p, const Tree &tree, const Boundary &b,
                           const Value &params) {
  return tileBoundary(p, tree, b, params, true);
}
void rocketInterrupts(Module &m, const Tree &tree, const Boundary &b,
                      const string &port) {
  interrupts(m, tree, b, port);
}
} // namespace native::upstream
