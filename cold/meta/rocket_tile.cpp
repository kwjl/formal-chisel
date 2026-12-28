#include "rocket_tile.h"
#include "units.h"
#include <bit>

// Constructors mixed into RocketTileModuleImp. Keep LazyModule nodes in
// declaration order and Chisel modules in mixin initialization order.
namespace native::upstream {
namespace {
const string zero = "0.U(1.W)";
string constant(unsigned n, unsigned width = 0) {
  return to_string(n) + ".U(" +
         to_string(width ? width : std::max<unsigned>(1, std::bit_width(n))) +
         ".W)";
}
string resolve(string path) {
  if (path == "outer.traceSourceNode.bundle")
    return "traceSourceNodeOut";
  if (path == "outer.bpwatchSourceNode.bundle")
    return "bpwatchSourceNodeOut";
  if (path == "outer.hartIdSinkNode.bundle")
    return "hartIdSinkNodeIn";
  if (path == "outer.traceAuxSinkNode.bundle.stall")
    return "traceAuxSinkNodeIn.stall";
  if (path.starts_with("outer.")) {
    auto end = path.find(".module.");
    require(end != string::npos, "unknown RocketTile node " + path);
    return path.substr(6, end - 6) + path.substr(end + 7);
  }
  return path;
}
void connection(Module &m, Scala &s) {
  auto dst = resolve(s.ref());
  if (!s.take("<>"))
    s.expect(":=");
  auto src = resolve(s.ref());
  m.assign(dst, src);
}

void notifications(Module &m, Scala &s, const Tree &tree) {
  Scala irq(readSource(tree.rocket / "tile/Interrupts.scala"));
  s.expect("outer.reportHalt(List(outer.dcache.module.io.errors))");
  irq.seek("halt_and_catch_fire(0):=could_halt.map(RegEnable(true.B,false.B,_))"
           ".getOrElse(");
  auto flag = [&]() {
    bool x = irq.take("true");
    if (!x)
      irq.expect("false");
    irq.expect(".B");
    return constant(x);
  };
  m.assign("haltNodeOut[0]", flag());
  irq.seek("reportHalt(errors.flatMap(_.uncorrectable).map(_.valid)."
           "reduceOption(_||_))");
  s.expect("outer.reportCease(outer.rocketParams.core.clockGate.option("
           "!outer.dcache.module.io.cpu.clock_enabled && "
           "!outer.frontend.module.io.cpu.clock_enabled && "
           "!ptw.io.dpath.clock_enabled && core.io.cease))");
  irq.seek("val(cease,_)=ceaseNode.out(0) cease(0):=could_cease.map");
  irq.skipBlock();
  irq.expect(".getOrElse(");
  m.assign("ceaseNodeOut[0]", flag());
  s.expect("outer.reportWFI(Some(");
  auto src = s.ref();
  s.expect("))");
  irq.seek("wfi(0):=could_wfi.map(RegNext(_,init=");
  auto init = flag();
  irq.expect(")).getOrElse(false.B)");
  m.def("wfiNodeOut_0_REG", "RegInit(U1,clock,reset," + init + ")");
  m.assign("wfiNodeOut_0_REG", src);
  m.assign("wfiNodeOut[0]", "wfiNodeOut_0_REG");
}

void fpMixin(Module &m, const string &source) {
  Scala s(source);
  s.seek("trait HasFpuOpt { this:RocketTileModuleImp=>val");
  auto name = s.id();
  s.expect("=outer.tileParams.core.fpu.map(params=>Module(new "
           "FPU(params)(outer.p)))");
  m.instantiate(name, "FPU");
  s.expect(
      name +
      ".foreach{fpu=> val nRoCCFPUPorts=outer.roccs.count(_.usesFPU)"
      "val nFPUPorts=nRoCCFPUPorts+outer.rocketParams.core.useVector.toInt "
      "if(nFPUPorts>0)");
  s.skipBlock();
  s.expect("else{");
  while (!s.take("}")) {
    s.expect("fpu.");
    auto dst = name + "." + s.ref();
    s.expect(":=");
    if (s.take("DontCare"))
      m.emit("invalidate(FPInput," + dst + ")");
    else {
      bool on = s.take("true");
      if (!on)
        s.expect("false");
      s.expect(".B");
      m.assign(dst, constant(on));
    }
  }
  s.expect("}}");
}

void implementation(Module &m, const Tree &tree, const Boundary &b) {
  auto &p = m.program;
  auto source = readSource(tree.rocket / "tile/RocketTile.scala");
  Scala root(source), dc(readSource(tree.rocket / "rocket/HellaCache.scala")),
      ptw(readSource(tree.rocket / "rocket/PTW.scala")),
      front(readSource(tree.rocket / "rocket/Frontend.scala"));
  root.seek("nDCachePorts+=");
  unsigned n = std::stoul(root.next());
  root.expect("+ (dtim_adapter.isDefined).toInt + "
              "rocketParams.core.vector.map(_.useDCache.toInt).getOrElse(0)");
  ptw.seek("trait CanHavePTW extends HasTileParameters with HasHellaCache");
  ptw.seek("var nPTWPorts=");
  unsigned nPTW = std::stoul(ptw.next());
  ptw.expect("nDCachePorts+=usingPTW.toInt");
  ++n;
  front.seek("nPTWPorts+=");
  nPTW += std::stoul(front.next());
  dc.seek("trait HasHellaCache {");
  dc.seek("InModuleBody {");
  auto path = resolve("outer." + dc.ref());
  dc.expect(":= DontCare }");
  m.emit("invalidate(RocketTLBPort," + path + ")");
  fpMixin(m, source);
  dc.seek("val dcachePorts=ListBuffer[HellaCacheIO]() val dcacheArb=Module(new "
          "HellaCacheArbiter(outer.nDCachePorts)(outer.p))");
  require(n == 2 && nPTW == 2, "unsupported Rocket cache client count");
  hellaArbiter(p, tree, n);
  m.instantiate("dcacheArb", "HellaCacheArbiter");
  connection(m, dc);
  ptw.seek("val ptwPorts=ListBuffer(");
  std::map<string, vector<string>> ports;
  ports["ptwPorts"].push_back(resolve(ptw.ref()));
  ptw.expect(") val ptw=Module(new "
             "PTW(outer.nPTWPorts)(outer.dcache.node.edges.out(0),outer.p)) "
             "ptw.io.mem<>DontCare");
  m.instantiate("ptw", "PTW");
  m.emit("invalidate(HellaCacheIO,ptw.io.mem)");
  ptw.expect("if(outer.usingPTW){dcachePorts+=");
  ports["dcachePorts"].push_back(resolve(ptw.ref()));
  ptw.expect("}");
  front.seek("trait HasICacheFrontendModule extends CanHavePTWModule");
  front.seek("ptwPorts+=");
  ports["ptwPorts"].push_back(resolve(front.ref()));
  root.seek(
      "class RocketTileModuleImp(outer:RocketTile)extends "
      "BaseTileModuleImp(outer)"
      "with HasFpuOpt with HasLazyRoCCModule with HasICacheFrontendModule {"
      "val core=Module(new Rocket(outer)(outer.p)) outer.vector_unit.foreach");
  m.instantiate("core", "Rocket");
  root.skipBlock();
  connection(m, root);
  root.expect("if(outer.rocketParams.traceParams.isDefined)");
  root.skipBlock();
  root.expect("else{");
  connection(m, root);
  root.expect("}");
  notifications(m, root, tree);
  root.expect("outer.decodeCoreInterrupts(");
  rocketInterrupts(m, tree, b, root.ref());
  root.expect(")");
  root.expect("outer.bus_error_unit.foreach");
  root.skipBlock();
  root.expect("core.io.interrupts.nmi.foreach");
  root.skipBlock();
  connection(m, root);
  connection(m, root);
  connection(m, root);
  root.expect("require(core.io.hartid.getWidth>=outer.hartIdSinkNode.bundle."
              "getWidth,s");
  root.next();
  root.expect(")");
  connection(m, root);
  root.expect("dcachePorts+=");
  ports["dcachePorts"].push_back(root.ref());
  root.expect("fpuOpt foreach {fpu=>");
  auto dst = root.ref();
  root.expect(":<>=fpu.io.waiveAs[FPUCoreIO](_.cp_req,_.cp_resp)}");
  m.connect("FPUCoreIO", dst, "fpuOpt.io");
  root.expect("if(fpuOpt.isEmpty)");
  root.skipBlock();
  root.expect("outer.vector_unit foreach");
  root.skipBlock();
  connection(m, root);
  root.expect("if(outer.roccs.size>0)");
  root.skipBlock();
  root.expect("else{");
  while (!root.take("}")) {
    auto lhs = root.ref();
    root.expect(":=");
    if (root.take("false.B"))
      m.assign(lhs, zero);
    else if (root.take("true.B"))
      m.assign(lhs, constant(1));
    else {
      root.expect("DontCare");
      if (lhs.ends_with(".resp.bits"))
        m.emit("invalidate(RoCCResponse," + lhs + ")");
      else
        m.assign(lhs, "DontCare");
    }
  }
  root.expect("core.io.rocc.mem:=DontCare outer.dtim_adapter.foreach");
  m.emit("invalidate(HellaCacheIO,core.io.rocc.mem)");
  root.skipBlock();
  root.expect("val h=dcachePorts.size val c=core.dcacheArbPorts val "
              "o=outer.nDCachePorts");
  require(ports.at("dcachePorts").size() == n &&
              ports.at("ptwPorts").size() == nPTW,
          "incomplete Rocket requestor bindings");
  for (string key : {"c", "o"}) {
    root.expect("require(h==" + key + ",s");
    root.next();
    root.expect(")");
  }
  while (!root.take("}")) {
    auto lhs = root.ref();
    root.expect("<>");
    auto &list = ports.at(root.id());
    root.expect(".toSeq");
    for (unsigned i = 0; i < list.size(); ++i)
      m.assign(index(lhs, i), list[i]);
  }
}

void annotations(Program &p, const Tree &tree, const Boundary &b) {
  string json = "[";
  auto add = [&](string kind, string target) {
    if (json.size() > 1)
      json += ",";
    json += "{\"class\":\"" + kind + "\",\"target\":\"" + target + "\"}";
  };
  auto inlineModule = [&](const string &id) {
    add("firrtl.passes.InlineAnnotation", "RocketTile." + id);
  };
  auto keep = [&](const string &name, const string &path) {
    add("firrtl.transforms.DontTouchAnnotation",
        "~RocketTile|" + name + ">" + path);
  };
  for (auto w : {b.hartIdBits, b.resetVectorBits})
    inlineModule("BundleBridgeNexus_UInt" + to_string(w));
  for (string id : {"NoOutput", "TraceAux", "NoOutput_1"})
    inlineModule("BundleBridgeNexus_" + id);
  auto width = "TLWidthWidget" + to_string(b.beatBytes);
  inlineModule(width);
  Scala cache(readSource(tree.rocket / "rocket/HellaCache.scala"));
  for (string type : {"Valid_HellaCacheResp", "HellaCacheWriteData"}) {
    cache.seek("dontTouch(");
    auto path = cache.ref();
    cache.expect(")");
    for (auto &[field, _] : p.bundles.at(type).leaves)
      keep("DCache", path + field);
  }
  Scala dc(readSource(tree.rocket / "rocket/DCache.scala"));
  dc.seek("trait InlineInstance");
  dc.seek("firrtl.passes.InlineAnnotation(self.toNamed)");
  dc.seek("val pma_checker=Module(new TLB(");
  dc.seek("with InlineInstance)");
  inlineModule("DTLB_1");
  for (auto key : {"metaArb", "dataArb"}) {
    dc.seek("val " + string(key) + "=Module(new Arbiter(new ");
    auto type = dc.id();
    dc.expect(",");
    auto n = dc.next();
    dc.expect(") with InlineInstance)");
    inlineModule("Arbiter" + n + "_" + type);
  }
  for (unsigned i = 0; i < 2; ++i) {
    dc.seek("dontTouch(");
    keep("DCache", dc.ref());
    dc.expect(")");
  }
  Scala ic(readSource(tree.rocket / "rocket/ICache.scala"));
  ic.seek("dontTouch(");
  keep("ICache", ic.ref());
  ic.expect(")");
  inlineModule(width + "_1");
  inlineModule("TLWidthWidget8");
  inlineModule("TLBuffer_" + b.shortName());
  p.annotations = json + "]";
}
} // namespace

void rocketTileClasses(std::set<string> &keys, const Boundary &b) {
  rocketNetworkClasses(keys, b);
  keys.insert({"RocketTile", "HellaCacheArbiter", "TLFragmenter",
               "TLWidthWidget8", "TLBuffer_" + b.shortName(),
               "IntXbar_i" + to_string(b.interrupts.size()) + "_o1",
               "BundleBridgeNexus_UInt" + to_string(b.hartIdBits),
               "BundleBridgeNexus_UInt" + to_string(b.resetVectorBits)});
}
void buildBreakpointUnit(Program &p, const Tree &tree, const Boundary &b,
                         const Value &tile) {
  auto &core = tile.at("core");
  auto n = core.at("nBreakpoints").asInt();
  require(n >= 1 && n <= 16 && b.addressBits == 32 &&
              !core.at("useBPWatch").asBool() &&
              core.at("xLen").asInt() == 64 &&
              core.at("pgLevels").asInt() == 3 &&
              !core.at("scontextWidth").asInt() &&
              !core.at("mcontextWidth").asInt(),
          "unsupported Rocket breakpoint parameters");
  Scala use(readSource(tree.rocket / "rocket/RocketCore.scala"));
  use.seek("Module(new BreakpointUnit(nBreakpoints))");
  breakpointUnit(p, tree, core);
}

void buildRocketTile(Program &p, const Tree &tree, const Boundary &b,
                     const Value &tile) {
  auto &core = tile.at("core"), &dc = tile.at("dcache");
  require(
      tile.type == "RocketTileParams" && core.at("xLen").asInt() == 64 &&
          core.at("retireWidth").asInt() == 1 && core.at("useVM").asBool() &&
          core.at("fpu").type == "FPUParams" &&
          core.at("vector").type == "None" && !core.at("clockGate").asBool() &&
          dc.at("dataECC").type == "None" && dc.at("tagECC").type == "None" &&
          dc.at("scratch").type == "None" &&
          !dc.at("separateUncachedResp").asBool() &&
          tile.at("traceParams").type == "None" &&
          tile.at("beuAddr").type == "None" &&
          tile.at("blockerCtrlAddr").type == "None" &&
          tile.at("icache").at("itimAddr").type == "None" && b.hartIdBits == 10,
      "unsupported RocketTile options");
  buildRocketBuffers(p, tree, b);
  buildRocketNetwork(p, tree, b, tile);
  auto &ic = tile.at("icache");
  require(ic.at("dataECC").type == "None" && ic.at("tagECC").type == "None",
          "unsupported Rocket ICache ECC");
  // The unused ITIM slave has no connected edge. Diplomacy still
  // constructs connectTLSlave's fragmenter and width widget.
  Scala base(readSource(tree.rocket / "tile/BaseTile.scala"));
  base.seek(
      "def connectTLSlave(xbarNode:TLOutwardNode,node:TLNode,bytes:Int):Unit={"
      "DisableMonitors { implicit p=> "
      "(Seq(node,TLFragmenter(bytes,cacheBlockBytes,earlyAck=EarlyAck.PutFulls)"
      ")"
      "++(xBytes!=bytes).option(TLWidthWidget(xBytes))).foldRight(xbarNode)(_ "
      ":*= _) }}");
  Scala front(readSource(tree.rocket / "rocket/Frontend.scala"));
  front.seek("connectTLSlave(frontend.slaveNode,tileParams.core.fetchBytes)");
  require(tile.at("icache").at("fetchBytes").asInt() !=
              core.at("xLen").asInt() / 8,
          "missing Rocket slave width adapter");
  for (string key : {"TLFragmenter", "TLWidthWidget8"})
    Module(p, key, key, "auto", "BundleMap");
  auto m = buildRocketBoundary(p, tree, b, tile);
  implementation(m, tree, b);
  annotations(p, tree, b);
}
} // namespace native::upstream
