#include "rocket_tile.h"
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
string flat(string s) {
  for (auto &c : s)
    if (c == '.' || c == '[')
      c = '_';
  std::erase(s, ']');
  return s;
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

// BPControl and BP carry Scala functions, so a value read through a
// receiver must be evaluated anew on every invocation.
struct Breakpoints : Module {
  unsigned count, maskMax;
  std::map<string, unsigned> serial;
  std::map<string, string> bindings, methods;
  string target;
  Breakpoints(Program &p, unsigned n)
      : Module(p, "BreakpointUnit", "BreakpointUnit", "io",
               "RocketBreakpointIO"),
        count(n) {}
  string stem() { return target.empty() ? "_T" : "_" + target + "_T"; }
  string op(const string &code, const string &x, const string &y = "",
            const string &z = "", const string &id = "") {
    auto key = id.empty() ? stem() : id;
    auto out = numbered(key, serial[key]++);
    def(out, code + "(" + x + (y.empty() ? "" : ", " + y) +
                 (z.empty() ? "" : ", " + z) + ")");
    return out;
  }
  string named(const string &id, const string &x) {
    auto &n = serial[stem()];
    if (n && numbered(stem(), n - 1) == x &&
        cls.body.back().starts_with("val " + x + " = ")) {
      --n;
      auto out = numbered(id, serial[id]++);
      cls.body.back().replace(4, x.size(), out);
      return out;
    }
    return x;
  }
  string pack(const vector<string> &v, const string &id, unsigned first,
              unsigned n) {
    if (n == 1)
      return v.at(first);
    auto lo = pack(v, id + "_lo", first, n / 2);
    auto hi = pack(v, id + "_hi", first + n / 2, n - n / 2);
    return op("cat", hi, lo, "", id == target ? "" : id);
  }
  string atom(Scala &s) {
    if (s.take("false.B") || s.take("0.U"))
      return zero;
    if (s.take("true.B") || s.take("1.U"))
      return constant(1);
    if (s.take("!"))
      return op("eq", atom(s), zero);
    if (s.take("~"))
      return op("not", atom(s));
    if (s.take("(")) {
      auto x = expr(s);
      s.expect(")");
      return x;
    }
    if (s.take("Cat(")) {
      vector<string> v;
      do {
        v.push_back(expr(s));
      } while (s.take(","));
      std::reverse(v.begin(), v.end());
      auto bits = pack(v, target, 0, v.size());
      s.expect(")(");
      auto idx = expr(s);
      s.expect(")");
      return op("bits", op("dshr", bits, idx), "0", "0");
    }
    if (s.take("Mux(")) {
      auto test = expr(s);
      s.expect(",");
      auto a = expr(s);
      s.expect(",");
      auto b = expr(s);
      s.expect(")");
      return op("mux", test, a, b);
    }
    if (s.take("mask()")) {
      Scala mask(methods.at("mask"));
      mask.expect("(0 until control.maskMax-1).scanLeft(");
      vector<string> terms{expr(mask)};
      mask.expect(")((m,i)=>");
      auto body = mask;
      auto old = bindings;
      for (unsigned i = 0; i + 1 < maskMax; i++) {
        mask = body;
        bindings["m"] = terms.back();
        bindings["i"] = to_string(i);
        terms.push_back(expr(mask));
      }
      mask.expect(").asUInt");
      bindings = old;
      return pack(terms, target, 0, terms.size());
    }
    auto key = s.ref();
    if (key == "bp.contextMatch") {
      s.expect("(io.mcontext,io.scontext)");
      return op("and", constant(1), constant(1));
    }
    if (methods.contains(key)) {
      auto env = bindings;
      s.expect("(");
      auto arg = expr(s);
      s.expect(")");
      if (key == "bp.control.enabled") {
        bindings["mstatus"] = arg;
        for (string mode : {"m", "h", "s", "u"})
          bindings[mode] = bindings.at("control") + "." + mode;
      } else
        bindings["x"] = arg;
      Scala method(methods.at(key));
      auto value = expr(method);
      require(method.peek().empty(), "unsupported BP method " + key);
      bindings = env;
      return value;
    }
    auto i = key.find('.');
    auto obj = key.substr(0, i);
    require(bindings.contains(obj), "unknown BP reference " + key);
    auto out = bindings.at(obj) + (i == string::npos ? "" : key.substr(i));
    if (s.take("(")) {
      auto idx = s.next();
      if (bindings.contains(idx))
        idx = bindings.at(idx);
      s.expect(")");
      if (obj == "bpw")
        return out + "[" + idx + "]";
      return op("bits", out, idx, idx);
    }
    return out;
  }
  string expr(Scala &s, int prec = 0) {
    static const std::map<string_view, std::pair<int, string>> ops{
        {"||", {0, "or"}},  {"|", {0, "or"}},   {"^", {1, "xor"}},
        {"&&", {2, "and"}}, {"===", {3, "eq"}}, {">=", {4, "geq"}}};
    auto x = atom(s);
    while (ops.contains(s.peek())) {
      auto [rank, code] = ops.at(s.peek());
      if (rank < prec)
        break;
      s.next();
      x = op(code, x, expr(s, rank + 1));
    }
    return x;
  }
  void statements(Scala &s) {
    while (!s.peek().empty() && s.peek() != "(" && s.peek() != "}") {
      target.clear();
      if (s.take("when(")) {
        emit("when (" + expr(s) + ") {");
        s.expect("){");
        statements(s);
        s.expect("}");
        emit("}");
      } else if (s.take("val")) {
        target = s.id();
        s.expect("=");
        bindings[target] = named(target, expr(s));
      } else if (!s.take(";")) {
        auto dst = atom(s);
        s.expect(":=");
        target = flat(dst);
        assign(dst, expr(s));
      }
    }
  }
  void run(Scala s) {
    s.seek("def maskMax=");
    maskMax = std::stoul(s.next());
    require(maskMax >= 2 && maskMax < 40, "invalid BP mask length");
    s.expect("def enabled(mstatus:MStatus)=");
    methods["bp.control.enabled"] = s.before("}");
    s.seek("class BP(implicit p:Parameters)");
    s.seek("def contextMatch(mcontext:UInt,scontext:UInt)="
           "(if(coreParams.mcontextWidth>0)(!textra.mselect||(mcontext(textra."
           "mvalueBits-1,0)===textra.mvalue))else true.B)&&"
           "(if(coreParams.scontextWidth>0)(!textra.sselect||(scontext(textra."
           "svalueBits-1,0)===textra.svalue))else true.B)"
           "def mask(dummy:Int=0)=");
    methods["mask"] = s.before("def");
    for (string key :
         {"pow2AddressMatch", "rangeAddressMatch", "addressMatch"}) {
      s.expect("def " + key + "(x:UInt)=");
      methods[key == "addressMatch" ? "bp." + key : key] =
          s.before(key == "addressMatch" ? "}" : "def");
    }
    s.seek("class BreakpointUnit(n:Int)");
    s.seek("val bpwatch=Output(Vec(n,new BPWatch(1)))})");
    bindings["io"] = "io";
    statements(s);
    s.expect("(io.bpwatch zip io.bp).foldLeft((");
    vector<string> carry;
    do {
      carry.push_back(expr(s));
    } while (s.take(","));
    s.expect(")){case((");
    vector<string> keys;
    do {
      keys.push_back(s.id());
    } while (s.take(","));
    require(keys.size() == carry.size(), "breakpoint foldLeft arity");
    s.expect("),(bpw,bp))=>");
    auto body = s;
    for (unsigned lane = 0; lane < count; lane++) {
      s = body;
      for (unsigned i = 0; i < keys.size(); i++)
        bindings[keys[i]] = carry[i];
      bindings["bpw"] = index("io.bpwatch", lane);
      bindings["bp"] = index("io.bp", lane);
      bindings["control"] = bindings.at("bp") + ".control";
      bindings["address"] = bindings.at("bp") + ".address";
      statements(s);
      target.clear();
      s.expect("(");
      for (unsigned i = 0; i < keys.size(); i++) {
        if (i)
          s.expect(",");
        carry[i] = expr(s);
      }
      s.expect(")}");
    }
    s.expect("}");
  }
};

struct Hella : Module {
  unsigned n, tag;
  std::map<string, unsigned> ids;
  Hella(Program &p, unsigned count)
      : Module(p, "HellaCacheArbiter", "HellaCacheArbiter", "io",
               "RocketHellaPorts"),
        n(count), tag(std::bit_width(n - 1)) {}
  string op(string key, string code, string x, string y, string z = "") {
    auto out = numbered(key, ids[key]++);
    def(out, code + "(" + x + "," + y + (z.empty() ? "" : "," + z) + ")");
    return out;
  }
  string client(unsigned i) { return index("io.requestor", i); }
  void when(string x) { emit("when (" + x + ") {"); }
  void reductions(Scala &s) {
    for (unsigned j = 0; j < 2; ++j) {
      auto dst = s.ref();
      s.expect(":=io.requestor.map(_.");
      auto path = "." + s.ref();
      s.expect(").reduce(_||_)");
      string out = client(0) + path;
      for (unsigned i = 1; i < n; ++i)
        out = op("_" + flat(dst) + "_T", "or", out, client(i) + path);
      assign(dst, out);
    }
    s.expect("io.requestor(0).req.ready:=io.mem.req.ready "
             "for(i<-1 until "
             "n)io.requestor(i).req.ready:=io.requestor(i-1).req.ready && "
             "!io.requestor(i-1).req.valid");
    assign(client(0) + ".req.ready", "io.mem.req.ready");
    for (unsigned i = 1; i < n; ++i) {
      auto dst = client(i) + ".req.ready", key = "_" + flat(dst) + "_T",
           prev = client(i - 1) + ".req.";
      assign(dst, op(key, "and", prev + "ready",
                     op(key, "eq", prev + "valid", zero)));
    }
  }
  void requests(Scala &s) {
    s.expect(
        "for(i<-n-1 to 0 by -1){val req=io.requestor(i).req "
        "def connect_s0()={io.mem.req.bits:=req.bits "
        "io.mem.req.bits.tag:=Cat(req.bits.tag,i.U(log2Up(n).W)) s1_id:=i.U}");
    vector<vector<std::pair<string, string>>> connect(3);
    for (unsigned j = 1; j <= 2; ++j) {
      s.expect("def connect_s" + to_string(j) + "()={");
      while (!s.take("}")) {
        auto lhs = s.ref();
        s.expect(":=io.requestor(i).");
        connect[j].emplace_back(lhs, "." + s.ref());
      }
    }
    s.expect("if(i==n-1){connect_s0() connect_s1() connect_s2()}else{"
             "when(req.valid){connect_s0()} when(s1_id===i.U){connect_s1()} "
             "when(s2_id===i.U){connect_s2()}}}");
    for (unsigned i = n; i--;) {
      auto req = client(i) + ".req";
      for (unsigned stage = 0; stage < 3; ++stage) {
        if (i != n - 1)
          when(stage
                   ? op("_T", "eq", "s" + to_string(stage) + "_id", constant(i))
                   : req + ".valid");
        if (!stage) {
          assign("io.mem.req.bits", req + ".bits");
          assign("io.mem.req.bits.tag",
                 op("_io_mem_req_bits_tag_T", "cat", req + ".bits.tag",
                    constant(i, tag)));
          assign("s1_id", constant(i));
        } else
          for (auto &[dst, path] : connect[stage])
            assign(dst, client(i) + path);
        if (i != n - 1)
          emit("}");
      }
    }
  }
  void responses(Scala &s) {
    s.expect(
        "io.mem.uncached_resp.foreach(_.ready:=false.B) for(i<-0 until n){");
    auto body = s;
    for (unsigned i = 0; i < n; ++i) {
      s = body;
      s.expect("val resp=io.requestor(i).resp val "
               "tag_hit=io.mem.resp.bits.tag(log2Up(n)-1,0)===i.U");
      auto port = client(i), resp = port + ".resp";
      string read = "io.mem.resp.bits.tag";
      auto hit = op("tag_hit", "eq",
                    op("_tag_hit_T", "bits", read, to_string(tag - 1), "0"),
                    constant(i));
      while (!s.take("io.requestor(i).uncached_resp.map")) {
        string path;
        if (s.take("resp"))
          path = resp;
        else {
          s.expect("io.requestor(i)");
          path = port;
        }
        s.expect(".");
        auto dst = path + "." + s.ref(), key = "_" + flat(dst) + "_T";
        s.expect(":=");
        auto src = s.ref();
        if (s.take("&& tag_hit"))
          src = op(key, "and", src, hit);
        else if (s.take("&& s2_id===i.U"))
          src = op(key, "and", src, op(key, "eq", "s2_id", constant(i)));
        else if (s.take(">> log2Up(n)"))
          src = op(key, "shr", src, to_string(tag));
        assign(dst, src);
      }
      s.skipBlock();
      s.expect("}");
    }
  }
  void run(Scala &s) {
    s.expect(
        "class HellaCacheArbiter(n:Int)(implicit p:Parameters)extends Module{"
        "val io=IO(new Bundle{val requestor=Flipped(Vec(n,new HellaCacheIO)) "
        "val mem=new HellaCacheIO}) if(n==1)");
    require(n > 1, "expected multiple HellaCache clients");
    s.skipBlock();
    s.expect("else { val s1_id=Reg(UInt()) val s2_id=RegNext(s1_id)");
    def("s1_id", "Reg(U,clock)");
    def("s2_id", "Reg(U,clock)");
    assign("s2_id", "s1_id");
    reductions(s);
    requests(s);
    responses(s);
    s.expect("}}");
  }
};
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
  record(p, "RocketHellaPorts",
         {"flip requestor: Vec(" + to_string(n) + ", HellaCacheIO)",
          "mem: HellaCacheIO"});
  Scala arb(readSource(tree.rocket / "rocket/HellaCacheArbiter.scala"));
  arb.seek("import org.chipsalliance.cde.config.Parameters");
  Hella(p, n).run(arb);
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
void rocketTLBTypes(Program &p, const Tree &tree, const Boundary &b,
                    const Value &tile) {
  auto &core = tile.at("core");
  unsigned vaddr = 12 + 9 * core.at("pgLevels").asInt() + 1;
  auto sizeBits = [](unsigned bytes) {
    return std::bit_width(unsigned(std::bit_width(bytes - 1)));
  };
  auto size = sizeBits(core.at("xLen").asInt() / 8);
  require(size == sizeBits(tile.at("icache").at("fetchBytes").asInt()),
          "Rocket instruction and data TLB sizes disagree");
  Scala source(readSource(tree.rocket / "rocket/TLB.scala")),
      constants(readSource(tree.rocket / "rocket/Consts.scala"));
  constants.seek("val M_SZ=");
  auto cmd = bits(std::stoul(constants.next()));
  for (string name : {"TLBReq", "TLBResp"}) {
    source.seek("class " + name + "(lgMaxSize:Int");
    source.seek("extends CoreBundle()(p){");
    vector<string> fields;
    while (source.take("val")) {
      auto key = source.id();
      source.expect("=");
      string type;
      if (source.take("Bool()"))
        type = "U1";
      else if (source.take("UInt(log2Ceil(lgMaxSize+1).W)"))
        type = bits(size);
      else if (source.take("UInt(vaddrBitsExtended.W)"))
        type = bits(vaddr);
      else if (source.take("UInt(paddrBits.W)"))
        type = bits(b.addressBits);
      else if (source.take("Bits(M_SZ.W)") || source.take("UInt(M_SZ.W)"))
        type = cmd;
      else if (source.take("UInt(PRV.SZ.W)"))
        type = "U2";
      else {
        source.expect("new TLBExceptions");
        type = "TLBExceptions";
      }
      fields.push_back(key + ": " + type);
    }
    source.expect("}");
    record(p, "Rocket" + name, fields);
  }
  record(p, "RocketDecoupledTLBReq",
         {"flip ready: U1", "valid: U1", "bits: RocketTLBReq"});
  Scala d(readSource(tree.rocket / "rocket/DCache.scala"));
  d.seek("class DCacheTLBPort(implicit p:Parameters)extends CoreBundle()(p){"
         "val req=Flipped(Decoupled(new TLBReq(coreDataBytes.log2))) val "
         "s1_resp=Output(new TLBResp(coreDataBytes.log2)) val "
         "s2_kill=Input(Bool())}");
  record(p, "RocketTLBPort",
         {"flip req: RocketDecoupledTLBReq", "s1_resp: RocketTLBResp",
          "flip s2_kill: U1"});
  record(p, "RocketTLBIO",
         {"flip req: RocketDecoupledTLBReq", "resp: RocketTLBResp",
          "flip sfence: Valid_SFenceReq", "ptw: TLBPTWIO", "flip kill: U1"});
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
  auto src = readSource(tree.rocket / "rocket/Breakpoint.scala");
  Scala io(src);
  io.seek("class BreakpointUnit(n:Int)");
  io.seek("val io=IO(new Bundle{");
  vector<string> fields;
  while (io.take("val")) {
    auto name = io.id();
    io.expect("=");
    bool input = io.take("Input(");
    if (!input)
      io.expect("Output(");
    string t;
    if (io.take("new MStatus()"))
      t = "MStatus";
    else if (io.take("Vec(n,new BP)"))
      t = "Vec(" + to_string(n) + ", BP)";
    else if (io.take("Vec(n,new BPWatch(1))"))
      t = "Vec(" + to_string(n) + ", BPWatch_2)";
    else if (io.take("UInt(vaddrBits.W)"))
      t = "U39";
    else if (io.take("UInt(coreParams.")) {
      t = bits(core.at(io.id()).asInt());
      io.expect(".W)");
    } else {
      io.expect("Bool()");
      t = "U1";
    }
    io.expect(")");
    fields.push_back((input ? "flip " : "") + name + ": " + t);
  }
  io.expect("})");
  record(p, "RocketBreakpointIO", fields);
  Breakpoints(p, n).run(Scala(src));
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
  rocketTLBTypes(p, tree, b, tile);
  auto &ic = tile.at("icache");
  require(ic.at("dataECC").type == "None" && ic.at("tagECC").type == "None",
          "unsupported Rocket ICache ECC");
  Scala errors(readSource(tree.rocket / "rocket/ICache.scala"));
  errors.seek("class ICacheErrors");
  errors.seek("val bus=Valid(UInt(paddrBits.W))");
  record(p, "RocketICacheErrors", {"bus: Valid_U32"});
  record(p, "RocketTraceBundle",
         {"insns: Vec(" + to_string(core.at("retireWidth").asInt()) +
              ", TracedInstruction)",
          "time: " + bits(core.at("xLen").asInt())});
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
