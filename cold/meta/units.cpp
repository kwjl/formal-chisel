#include "generator.h"

namespace native::upstream {
namespace {
// A subset of Chisel connections shared by small utility modules and
// pipelined functional units. The ported consumers supply the IO types.
// A last-stage lookup is elaborated after reading the pipeline depth.
struct Wiring {
  Module &m;
  int stages;
  void connect(Scala &s) {
    auto dst = s.ref();
    s.expect(":=");
    auto src = s.take("0") ? "0" : s.ref();
    if (src == "true.B" || src == "false.B")
      src = src == "true.B" ? "1.U(1.W)" : "0.U(1.W)";
    else if (src == "0") {
      s.expect(".U");
      src = "0.U(1.W)";
    } else if (s.take("(numStages - 1).")) {
      require(stages > 0, "unbound pipeline latency");
      src = index(src, stages - 1) + "." + s.ref();
    }
    if (dst == "io.prefetch.bits" && src == "DontCare")
      m.emit("invalidate(BoomDCacheReq, " + dst + ")");
    else if (dst == "pipe.io.req")
      m.connect("Valid_FuncUnitReq", dst, src);
    else if (dst == "pipe.io.brupdate")
      m.connect("BrUpdateInfo", dst, src);
    else if (dst == "fpu.io.req.bits.uop")
      m.connect("MicroOp", dst, src);
    else
      m.assign(dst, src);
  }
  void body(Scala &s, bool fp) {
    while (!s.take("}")) {
      if (!s.take("val")) {
        connect(s);
        continue;
      }
      auto name = s.id();
      s.expect("=");
      if (s.take("p(tile.TileKey).core.fpu.get.dfmaLatency")) {
        require(fp && name == "numStages", "unexpected latency source");
        continue;
      }
      s.expect("Module(new");
      auto type = s.id();
      if (type == "FPU")
        s.expect("()");
      else if (type == "PipelinedMultiplier")
        s.expect("(xLen,numStages)");
      else if (type == "BranchKillablePipeline") {
        s.expect("(new FuncUnitReq(dataWidth),numStages)");
        if (fp)
          type += "_Variant3";
      } else
        s.fail("unsupported execution-unit constructor " + type);
      s.expect(")");
      m.instantiate(name, type);
    }
  }
};

void functional(Program &p, const string &source, const Value &core, bool fp) {
  Scala s(source);
  string name = fp ? "FPUUnit" : "PipelinedMulUnit";
  int stages = fp ? core.at("fpu").at("dfmaLatency").asInt()
                  : core.at("imulLatency").asInt();
  Module m(p, name, name, "io", fp ? "Bundle_43" : "Bundle_34");
  Wiring wiring{m, stages};
  s.seek("abstract class FunctionalUnit(");
  s.seek("val io = IO(new Bundle");
  s.skipBlock();
  s.expect(")");
  wiring.body(s, fp);
  s.seek("class " + name);
  if (!fp)
    s.expect("(numStages:Int,dataWidth:Int)");
  s.expect("(implicit p: Parameters) extends FunctionalUnit(");
  s.expect(fp ? "dataWidth=65,needsFcsr=true" : "dataWidth=dataWidth");
  s.expect(") {");
  wiring.body(s, fp);
}
} // namespace

void buildUnits(Program &p, const Tree &tree, const Value &core) {
  auto source =
      readSource(tree.boom / "exu/execution-units/functional-unit.scala");
  functional(p, source, core, false);
  functional(p, source, core, true);
  auto defaults = [&](const fs::path &file, const string &name,
                      const string &io, const string &base) {
    Scala s(readSource(file));
    s.seek("class " + name + "(");
    s.seek("extends " + base + " {");
    Module m(p, name, name, "io", io);
    Wiring{m, 0}.body(s, false);
  };
  defaults(tree.boom / "ifu/bpd/local.scala", "NullLocalBranchPredictorBank",
           "Bundle_18", "AbstractLocalBranchPredictorBank");
  defaults(tree.boom / "lsu/prefetcher.scala", "NullPrefetcher", "Bundle_3",
           "DataPrefetcher");
  require(core.at("nBreakpoints").asInt() == 0,
          "active breakpoints require additional comparators");
  Scala s(readSource(tree.rocket / "rocket/Breakpoint.scala"));
  s.seek("class BreakpointUnit(n:Int)");
  s.seek("val io = IO(new Bundle");
  s.skipBlock();
  s.expect(")");
  Module bp(p, "BreakpointUnit", "BreakpointUnit", "io", "Bundle_28");
  while (s.peek() == "io")
    Wiring{bp, 0}.connect(s);
  // n == 0 means no iterations of the zip/fold over the watchpoints.
  s.expect("(io.bpwatch zip io.bp).foldLeft((true.B,true.B,true.B))");
  s.skipBlock();
  s.expect("}");
}
} // namespace native::upstream
