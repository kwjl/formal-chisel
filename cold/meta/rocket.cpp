#include "rocket.h"
#include "../native/generic.h"
#include "csr.h"
#include "library.h"

namespace native::upstream {
void rocketFPUTypes(Program &p, const Tree &t, const Boundary &b,
                    const Value &core) {
  Scala s(readSource(t.rocket / "tile/FPU.scala"));
  std::map<string, int> widths{{"xLen", core.at("xLen").asInt()},
                               {"hartIdLen", b.hartIdBits},
                               {"fLen", core.at("fpu").at("fLen").asInt()}};
  s.seek("val RM_SZ =");
  widths["FPConstants.RM_SZ"] = program_detail::integer(s.next());
  s.seek("val FLAGS_SZ =");
  widths["FPConstants.FLAGS_SZ"] = program_detail::integer(s.next());
  s.seek("class FPUCoreIO(implicit p: Parameters) extends CoreBundle()(p) {");
  vector<string> fields;
  while (s.take("val")) {
    auto field = s.id();
    s.expect("=");
    auto dir = s.id();
    s.expect("(");
    require(dir == "Input" || dir == "Output" || dir == "Valid",
            "unexpected FPU direction");
    string type;
    if (s.take("new")) {
      type = s.id();
      s.expect("()");
    } else if (s.take("Bool()"))
      type = "U1";
    else {
      if (!s.take("UInt"))
        s.expect("Bits");
      s.expect("(");
      auto width = s.next();
      if (width == "FPConstants") {
        s.expect(".");
        width += "." + s.id();
      }
      type = bits(widths.contains(width) ? widths.at(width)
                                         : program_detail::integer(width));
      s.expect(".W)");
    }
    s.expect(")");
    if (dir == "Valid")
      type = "Valid_" + type;
    fields.push_back((dir == "Input" ? "flip " : "") + field + ": " + type);
  }
  record(p, "FPUCoreIO", fields);
  s.expect("} class FPUIO(implicit p:Parameters) extends FPUCoreIO()(p) {");
  while (s.take("val")) {
    auto key = s.id();
    s.expect("=");
    bool flip = s.take("Flipped(");
    s.expect("Decoupled(new");
    auto payload = s.id();
    s.expect("())");
    if (flip)
      s.expect(")");
    auto type = "RocketDecoupled" + payload;
    record(p, type, {"flip ready: U1", "valid: U1", "bits: " + payload});
    fields.push_back((flip ? "flip " : "") + key + ": " + type);
  }
  s.expect("}");
  record(p, "RocketFPUIO", fields);
}

static void timeoutModule(Program &p, const Tree &t, const string &source) {
  auto plus = readSource(t.rocket / "util/PlusArg.scala");
  auto resource =
      readSource(t.rocket.parent_path() / "resources/vsrc/plusarg_reader.v");
  appendBlackBoxResource(p, "plusarg_reader", resource);
  auto &box = p.classes.at("plusarg_reader");
  int width = 0;
  box = compilePlusArg(p, plus, source, resource, &width);
  Scala caller(source), s(plus);
  caller.seek("if (rocketParams.haveSimTimeout) PlusArg.timeout(");
  caller.seek("docstring =");
  auto msg = caller.next();
  caller.expect(")(csr.io.time)");
  s.seek("class PlusArgTimeout");
  s.seek("val count=Input(UInt(width.W)) }) val max=Module(new "
         "plusarg_reader(format,default,docstring,width)).io.out "
         "when(max>0.U){assert(io.count<max,s\"Timeout exceeded: $docstring\") "
         "} }");
  auto pos = plus.find("assert (io.count");
  require(pos != string::npos && msg.starts_with('"') && msg.ends_with('"'),
          "invalid PlusArg timeout message");
  auto line = 1 + std::count(plus.begin(), plus.begin() + pos, '\n');
  record(p, "TimeoutPort", {"flip count: " + bits(width)});
  Module m(p, "PlusArgTimeout", "PlusArgTimeout", "io", "TimeoutPort");
  m.instantiate("plusarg_reader", "plusarg_reader", false);
  m.def("_T", "gt(plusarg_reader.out, 0.U(1.W))");
  m.emit("when (_T) {");
  m.def("_T_1", "lt(io.count, plusarg_reader.out)");
  m.def("_T_2", "asUInt(reset)");
  m.def("_T_3", "eq(_T_2, 0.U(1.W))");
  m.emit("when (_T_3) {");
  m.def("_T_4", "eq(_T_1, 0.U(1.W))");
  m.emit("when (_T_4) {");
  m.def("printf", "printf(clock, \"Assertion failed: Timeout exceeded: " +
                      msg.substr(1, msg.size() - 2) +
                      "\\n    at PlusArg.scala:" + to_string(line) +
                      " assert (io.count < max, s\\\"Timeout exceeded: "
                      "$docstring\\\")\\n\")");
  m.emit("}");
  m.def("assert", "assert(clock, _T_1, \"\")");
  m.emit("}");
  m.emit("}");
}

void fpuDecode(Program &p, const Tree &t, const Value &core,
               vector<CsrProof> *proofs) {
  auto &cfg = core.at("fpu");
  bool half = cfg.at("minFLen").asInt() == 16;
  require((half || cfg.at("minFLen").asInt() == 32) &&
              cfg.at("fLen").asInt() == 64 && core.at("vector").type == "None",
          "unsupported floating point decode");
  Scala src(readSource(t.rocket / "tile/FPU.scala"));
  src.seek("class FPUDecoder");
  src.seek("val inst=Input(Bits(32.W)) val sigs=Output(new FPUCtrlSigs()) })");
  record(p, "RocketFPUDecoderIO", {"flip inst: U32", "sigs: FPUCtrlSigs"});
  Module m(p, "FPUDecoder", "FPUDecoder", "io", "RocketFPUDecoderIO");
  auto instructions = instructionPatterns(t);
  std::map<string, string> tags{{"X", "?"}, {"X2", "??"}, {"N", "0"},
                                {"Y", "1"}, {"S", "00"},  {"I", "01"},
                                {"D", "01"}};
  if (half) {
    tags["H"] = "00";
    tags["S"] = "01";
    tags["I"] = tags["D"] = "10";
  }
  vector<unsigned> widths;
  auto column = [&](bool first) {
    string bits;
    src.expect("List(");
    unsigned i = 0;
    do {
      auto field = tags.at(src.id());
      if (first)
        widths.push_back(field.size());
      require(widths.at(i++) == field.size(),
              "inconsistent FPU decoder fields");
      bits += field;
    } while (src.take(","));
    src.expect(")");
    return bits;
  };
  src.seek("val default=");
  auto defaults = column(true);
  std::map<string, string> rows;
  auto groups = half ? vector<string>{"h", "f", "d", "fcvt_hd"}
                     : vector<string>{"f", "d"};
  for (auto &group : groups) {
    src.seek("val " + group + ":Array[(BitPat,List[BitPat])]=Array(");
    do {
      auto id = src.id();
      src.expect("->");
      require(rows.emplace(instructions.at(id), column(false)).second,
              "duplicate FP opcode");
    } while (src.take(","));
    src.expect(")");
  }
  src.seek(half ? "case(16,64)=> h ++ f ++ d ++ fcvt_hd"
                : "case(32,64)=> f ++ d");
  src.seek("val decoder=DecodeLogic(io.inst,default,insns) val s=io.sigs val "
           "sigs=Seq(");
  std::map<string, unsigned> names;
  auto word =
      emitPLA(m, names, "decoder_decoded", "io.inst", rows, defaults, proofs);
  vector<string> fields;
  auto hi = defaults.size();
  for (auto w : widths) {
    if (!fields.empty())
      src.expect(",");
    src.expect("s.");
    m.def("decoder_" + to_string(fields.size()), "bits(" + word + ", " +
                                                     to_string(hi - 1) + ", " +
                                                     to_string(hi - w) + ")");
    fields.push_back(src.id());
    hi -= w;
  }
  src.expect(") sigs zip decoder map {case(s,d)=>s:=d}");
  for (unsigned i = 0; i < fields.size(); ++i)
    m.assign("io.sigs." + fields[i], "decoder_" + to_string(i));
  native::expandPLA(m.cls.body);
}
void buildRocketShared(Program &p, const Tree &t, const Value &core) {
  int xlen = core.at("xLen").asInt();
  auto source = readSource(t.rocket / "rocket/RocketCore.scala");
  auto &alu = p.classes.at("RocketALU");
  auto consts = readSource(t.rocket / "rocket/Consts.scala");
  alu.scala = readSource(t.rocket / "rocket/ALU.scala") + "\n" + consts;
  alu.params = {
      {"xLen", xlen},
      {"useZbs", core.at("useZbs").asBool()},
      {"useZbb", core.at("useZbb").asBool()},
      {"usingConditionalZero", core.at("useConditionalZero").asBool()}};
  auto &amo = p.classes.at("AMOALU");
  amo.scala = readSource(t.rocket / "rocket/AMOALU.scala") + "\n" + consts;
  amo.params = {{"operandBits", xlen}};
  Scala s(source);
  s.seek("class LLWB extends Bundle { val data = UInt(xLen.W) val tag = UInt(");
  int width = program_detail::integer(s.next());
  s.expect(".W) } val ll_arb = Module(new Arbiter(new LLWB,");
  int n = program_detail::integer(s.next());
  s.expect("))");
  record(p, "LLWB", {"data: " + bits(xlen), "tag: " + bits(width)});
  Scala ptw(readSource(t.rocket / "rocket/PTW.scala"));
  ptw.seek("val arb = Module(new Arbiter(Valid(new PTWReq), n))");
  aggregate(p, "Valid_PTWReq");
  arbiters(p, t,
           {{"Arbiter" + to_string(n) + "_LLWB", {string("LLWB"), n}},
            {"Arbiter2_Valid_PTWReq", {string("Valid_PTWReq"), 2}}});
  Scala ic(readSource(t.rocket / "rocket/ICache.scala"));
  ic.seek("val v0=LFSR(");
  fibonacci(
      p, t,
      {{"MaxPeriodFibonacciLFSR", {int(program_detail::integer(ic.next()))}}});
  ic.expect(",refill_fire)");
  require(core.at("haveSimTimeout").asBool(),
          "expected Rocket simulation timeout");
  timeoutModule(p, t, source);
  fpuDecode(p, t, core);
}
void rocketCoreTypes(Program &p, const Tree &tree, const Boundary &b,
                     const Value &tile) {
  auto &core = tile.at("core");
  Scala s(readSource(tree.rocket / "rocket/RocketCore.scala"));
  s.seek("val io=IO(new CoreBundle()(p){");
  vector<string> fields;
  while (s.take("val")) {
    auto id = s.id();
    s.expect("=");
    if (id == "vector") {
      s.expect("if(usingVector) Some(Flipped(new VectorCoreIO)) else None");
      require(core.at("vector").type == "None",
              "unsupported Rocket vector port");
      continue;
    }
    if (id == "trace_core_ingress") {
      s.expect("if(rocketParams.enableTraceCoreIngress)Some(Output(new "
               "TraceCoreInterface(traceIngressParams)))else None");
      require(!core.at("enableTraceCoreIngress").asBool(),
              "unsupported Rocket trace ingress");
      continue;
    }
    bool flip = s.take("Input(") || s.take("Flipped(");
    bool wrap = flip || s.take("Output(");
    string type;
    if (s.take("UInt(hartIdLen.W)"))
      type = bits(b.hartIdBits);
    else if (s.take("UInt(resetVectorLen.W)"))
      type = bits(b.resetVectorBits);
    else if (s.take("Bool()"))
      type = "U1";
    else if (s.take("Vec(coreParams.nBreakpoints,new "
                    "BPWatch(coreParams.retireWidth))")) {
      require(core.at("retireWidth").asInt() == 1,
              "unsupported Rocket retire width");
      type =
          "Vec(" + to_string(core.at("nBreakpoints").asInt()) + ", BPWatch_2)";
    } else {
      s.expect("new");
      type = s.id();
      if (type == "FrontendIO" || type == "TraceBundle")
        type = "Rocket" + type;
      else if (type == "CoreInterrupts")
        s.expect(
            "(tileParams.asInstanceOf[RocketTileParams].beuAddr.isDefined)");
      else if (type == "RoCCCoreIO")
        s.expect("(nTotalRoCCCSRs)");
      else
        s.take("()");
    }
    if (wrap)
      s.expect(")");
    fields.push_back((flip ? "flip " : "") + id + ": " + type);
  }
  s.expect("})");
  record(p, "RocketCoreIO", fields);
}
} // namespace native::upstream
