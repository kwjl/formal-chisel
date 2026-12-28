// FPUModule's host-side Pipe values retain the Scala lambda body so latency
// masks, scoreboarding and writeback all evaluate the same predicate.
struct Pipe {
  string unit;
  int id, lat;
  Scala cond;
};
vector<Pipe> pipes;
int maxLatency = 0;
string pipeCondition(const Pipe &p, const string &ctrl) {
  auto pred = p.cond;
  names["c"] = ctrl;
  auto result = expr(pred);
  pred.expect(",");
  return result;
}
string pipeExpr(Scala &s) {
  if (s.take("useClockGating.B"))
    return flag(ctx.core.at("clockGate").asBool());
  if (s.take("consistent(")) {
    auto x = ref(s);
    s.expect(")");
    auto save = target;
    unswizzle("unswizzled", x);
    target = "prevOK";
    auto prev =
        bind(fresh(target),
             op("or", op("eq", op("andr", select(x, 64, 60)), zero), one));
    target = "curOK";
    auto notNaN = op("eq", op("andr", select(x, 63, 61)), zero);
    auto bit = select(x, 60);
    auto cur =
        bind(fresh(target),
             op("or", notNaN, op("eq", bit, op("andr", select(x, 51, 32)))));
    target = save;
    return op("and", prev, cur);
  }
  if (s.take("pipes.forall(_.lat==pipes.head.lat).B"))
    return flag(std::all_of(pipes.begin(), pipes.end(), [&](auto &p) {
      return p.lat == pipes.front().lat;
    }));
  if (s.take("useScoreboard(")) {
    bool request = s.take("_._1.cond(mem_ctrl)");
    if (!request)
      s.expect("x=>wbInfo(0).pipeid===x._2.U");
    s.expect(")");
    vector<string> values{zero};
    for (auto &p : pipes)
      if (p.lat > 3)
        values.push_back(request ? pipeCondition(p, "mem_ctrl")
                                 : op("eq", "wbInfo[0].pipeid", lit(p.id)));
    return reduce(values);
  }
  bool mask = s.take("latencyMask(");
  if (!mask)
    s.expect("pipeid(");
  auto ctrl = ref(s);
  int offset = 0;
  if (mask) {
    s.expect(",");
    offset = number(s);
  }
  s.expect(")");
  vector<string> values;
  for (auto &p : pipes) {
    require(p.lat >= offset && p.lat < 32, "invalid writeback latency");
    auto condition = pipeCondition(p, ctrl);
    values.push_back(
        op("mux", condition, lit(mask ? 1u << (p.lat - offset) : p.id), zero));
  }
  return reduce(values);
}
string pipeResult(Scala &s) {
  auto field = s.id();
  s.expect("):Seq[UInt])(");
  auto idx = ref(s);
  s.expect(")");
  string result;
  for (auto &p : pipes) {
    auto path = p.unit + ".io.out.bits." + field;
    result = p.id ? op("mux", op("eq", idx, lit(p.id)), path, result) : path;
  }
  return result;
}
void rocketInput(Scala f, const string &unit, const string &format) {
  auto old = scope;
  scope = unit + "_io_in_bits";
  f.expect("val req=Wire(new FPInput) val tag=");
  auto req = qualified("req");
  def(req, "Wire(FPInput)");
  names["req"] = req;
  names["tag"] = ref(f);
  f.expect("req.viewAsSupertype(new Bundle with "
           "HasFPUCtrlSigs):#=ex_ctrl.viewAsSupertype(new Bundle with "
           "HasFPUCtrlSigs)");
  connect("FPUCtrlSigs", req, "ex_ctrl");
  connection(f);
  for (int i = 0; i < 3; i++) {
    auto dst = ref(f);
    f.expect(":=unbox(");
    auto data = ref(f);
    f.expect(",");
    auto tag = ref(f);
    f.expect(",minT)");
    target = flatten(dst);
    assign(dst, unbox(data, tag, format));
  }
  while (!f.take("req }"))
    rocketStmt(f);
  connect("FPInput", unit + ".io.in.bits", req);
  scope = old;
}
void rocketPipes(Scala &s) {
  s.expect(
      "case class Pipe(p:Module,lat:Int,cond:(FPUCtrlSigs)=>Bool,res:FPResult) "
      "val pipes=List(");
  auto pipe = [&]() {
    s.expect("Pipe(");
    auto unit = s.id();
    s.expect("," + unit + ".latency,(c:FPUCtrlSigs)=>");
    auto latency = ctx.core.at("fpu").at(unit + "Latency").asInt();
    pipes.push_back({unit, int(pipes.size()), latency, s});
    maxLatency = std::max(maxLatency, latency);
    s.seek("," + unit + ".io.out.bits)");
  };
  do {
    pipe();
  } while (s.take(","));
  s.expect(")++(fLen>32).option({");
  while (s.peek() != "Pipe")
    rocketStmt(s);
  pipe();
  s.expect("})++(minFLen==16).option(");
  s.skipBlock();
  s.expect(")");
  s.seek("pipes.map(p=>Mux(p.cond(c),(1<<p.lat-offset).U,0.U)).reduce(_|_) }");
  s.seek("pipes.zipWithIndex.map(p=>Mux(p._1.cond(c),p._2.U,0.U)).reduce(_|_) "
         "val maxLatency=pipes.map(_.lat).max");
  ints["maxLatency"] = maxLatency;
}
Scala inputMethod{""};
void rocketBlock(Scala &s) {
  s.expect("{");
  while (!s.take("}"))
    rocketStmt(s);
}
void rocketVal(Scala &s) {
  auto name = s.id();
  s.expect("=");
  target = qualified(name);
  auto id = fresh(target);
  if (s.take("Module(new")) {
    auto cls = s.id();
    if (cls == "FPUFMAPipe") {
      s.expect("(cfg.");
      auto latency = ctx.core.at("fpu").at(s.id()).asInt();
      s.expect(",FType.");
      auto fmt = s.id();
      s.expect(")");
      cls += "_l" + to_string(latency) + (fmt == "S" ? "_f32" : "_f64");
    } else if (cls == "IntToFP" || cls == "FPToFP") {
      s.expect("(cfg." + name + "Latency)");
    }
    s.expect(")");
    instantiate(id, cls);
  } else if (s.take("withReset(divSqrt_killed){Module(new "
                    "hardfloat.DivSqrtRecFN_small(t.exp,t.sig,0))}")) {
    auto cls = ints.at("t") ? "DivSqrtRecFM_small_e11_s53"
                            : "DivSqrtRecFM_small_e8_s24";
    instantiate(id, cls, false);
    assign(id + ".clock", "clock");
    assign(id + ".reset", "divSqrt_killed");
  } else if (s.take("List.fill(")) {
    auto n = number(s);
    s.expect(")(Reg(UInt()))");
    for (unsigned i = 0; i < n; i++) {
      auto local = id + "_" + to_string(i);
      sequences[name].push_back(local);
      def(local, "Reg(U, clock)");
    }
  } else if (s.take("Seq.fill(")) {
    auto n = number(s);
    s.expect(")(WireInit(new CoreMonitorBundle(xLen,fLen),DontCare))");
    for (unsigned i = 0; i < n; i++) {
      auto local = id + "_" + to_string(i);
      sequences[name].push_back(local);
      wire(local, "CoreMonitorBundle");
    }
  } else if (s.take("Mem(")) {
    auto depth = number(s);
    s.expect(",Bits((fLen+1).W))");
    def(id, "Mem(" + to_string(depth) + ", " + bits(ints.at("fLen") + 1) + ")");
  } else if (s.take("ex_ra.map(a=>regfile(a))")) {
    for (auto &addr : sequences.at("ex_ra")) {
      auto &out = sequences[name];
      auto local = name + "_" + to_string(out.size());
      auto idx = select(op("or", addr, lit(0, 5)), 4, 0);
      def(local, "memPort(regfile, infer, " + idx + ", clock)");
      out.push_back(local);
    }
  } else if (s.take("RegInit(0.U((maxLatency-1).W))")) {
    def(id, "RegInit(" + bits(maxLatency - 1) + ", clock, reset, " +
                lit(0, maxLatency - 1) + ")");
  } else if (s.take("RegInit(false.B)")) {
    def(id, "RegInit(U1, clock, reset, " + zero + ")");
  } else if (s.take("Reg(Vec(maxLatency-1,new WBInfo))")) {
    def(id, "Reg(Vec(" + to_string(maxLatency - 1) + ", RocketWBInfo), clock)");
    arrays.insert(id);
  } else if (s.take("Reg(Bool())"))
    def(id, "Reg(U1, clock)");
  else if (s.take("Reg(UInt(")) {
    auto n = numberExpr(s);
    s.expect(".W))");
    def(id, "Reg(" + bits(n) + ", clock)");
  } else if (s.take("WireDefault(")) {
    auto x = expr(s);
    s.expect(")");
    def(id, "Wire(U1)");
    assign(id, x);
  } else if (s.take("WireInit(")) {
    auto x = expr(s);
    s.expect(")");
    def(id, "Wire(FPUCtrlSigs)");
    assign(id, x);
  } else if (s.take("Wire(")) {
    string ty;
    if (s.take("new FPUCtrlSigs"))
      ty = "FPUCtrlSigs";
    else if (s.take("UInt(log2Up(floatTypes.size).W)"))
      ty = "U1";
    else if (s.take("UInt(FPConstants.FLAGS_SZ.W)"))
      ty = "U5";
    else {
      s.expect("UInt(");
      ty = bits(numberExpr(s));
      s.expect(".W)");
    }
    s.expect(")");
    def(id, "Wire(" + ty + ")");
  } else if (s.peek() == "RegEnable" || s.peek() == "RegNext") {
    bool gate = s.next() == "RegEnable";
    s.expect("(");
    auto input = expr(s);
    string extra;
    if (s.take(","))
      extra = expr(s);
    s.expect(")");
    static const Symbols types{
        {"ex_reg_inst", "U32"},         {"mem_reg_inst", "U32"},
        {"ex_reg_ctrl", "FPUCtrlSigs"}, {"wb_ctrl", "FPUCtrlSigs"},
        {"mem_ctrl", "FPUCtrlSigs"},    {"load_wb_typeTag", "U2"},
        {"load_wb_data", "U64"},        {"load_wb_tag", "U5"},
        {"wb_toint_exc", "U5"}};
    if (!types.contains(name)) {
      static const std::set<string> flags{
          "ex_reg_valid", "load_wb",         "mem_cp_valid",  "wb_cp_valid",
          "wb_reg_valid", "write_port_busy", "divSqrt_killed"};
      require(flags.contains(name), "unrecognized FPU register " + name);
    }
    auto ty = types.contains(name) ? types.at(name) : "U1";
    if (!gate && !extra.empty())
      def(id, "RegInit(" + ty + ", clock, reset, " + extra + ")");
    else
      def(id, "Reg(" + ty + ", clock)");
    if (gate)
      emit("when (" + extra + ") {");
    assign(id, input);
    if (gate)
      emit("}");
  } else
    id = bind(id, expr(s));
  names[name] = id;
}
void rocketStmt(Scala &s) {
  if (s.take("val"))
    return rocketVal(s);
  if (s.take("when(")) {
    target = scope;
    auto cond = expr(s);
    s.expect(")");
    emit("when (" + cond + ") {");
    rocketBlock(s);
    emit("}");
    return;
  }
  if (s.take("ccover(")) {
    target.clear();
    expr(s);
    s.expect(",");
    s.next();
    s.expect(",");
    s.next();
    s.expect(")");
    return;
  }
  if (s.take("atLine")) {
    line = number(s);
    assertion(s);
    return;
  }
  if (s.take("for(")) {
    auto local = s.id();
    s.expect("<-");
    int n;
    if (s.take("floatTypes"))
      n = 2;
    else {
      s.expect("0 until");
      n = numberExpr(s);
    }
    s.expect(")");
    auto loop = s;
    for (int i = 0; i < n; i++) {
      s = loop;
      ints[local] = i;
      rocketBlock(s);
    }
    return;
  }
  if (s.take("if(")) {
    if (s.take("cfg.divSqrt)")) {
      rocketBlock(s);
      s.expect("else");
      s.skipBlock();
      return;
    }
    require(s.take("useDebugROB") || s.take("enableCommitLog"),
            "unknown log guard");
    s.expect(")");
    if (s.peek() == "{")
      s.skipBlock();
    else
      s.seek("ieee(wdata))");
    return;
  }
  if (s.take("frfWriteBundle.foreach { i=>")) {
    auto loop = s;
    for (auto &id : sequences.at("frfWriteBundle")) {
      s = loop;
      names["i"] = id;
      while (!s.take("}"))
        rocketStmt(s);
    }
    return;
  }
  if (s.take("regfile(")) {
    auto addr = ref(s);
    s.expect("):=");
    auto port = fresh("MPORT");
    def(port, "memPort(regfile, infer, " + addr + ", clock)");
    assign(port, ref(s));
    return;
  }
  if (s.take("def fuInput(minT:Option[FType]):FPInput=")) {
    inputMethod = s;
    s.skipBlock();
    inputMethod.expect("{");
    return;
  }
  if (s.peek() == "case") {
    rocketPipes(s);
    return;
  }
  if (s.take("class WBInfo extends Bundle {")) {
    s.expect("val rd=UInt(5.W) val typeTag=UInt(log2Up(floatTypes.size).W) val "
             "cp=Bool() val pipeid=UInt(log2Ceil(pipes.size).W) }");
    record(program, "RocketWBInfo",
           {"rd: U5", "typeTag: U1", "cp: U1",
            "pipeid: " + bits(width(pipes.size()))});
    return;
  }
  if (s.take("def useScoreboard")) {
    s.seek("pipes.zipWithIndex.filter(_._1.lat>3).map(x=>f(x)).fold(false.B)(_|"
           "|_)");
    return;
  }
  auto dst = ref(s);
  if (s.take(":<>=io.cp_req.bits.viewAsSupertype(new FPUCtrlSigs)")) {
    connect("FPUCtrlSigs", dst, "io.cp_req.bits");
    return;
  }
  if (!s.take("< >"))
    s.expect(":=");
  if (s.take("fuInput(")) {
    auto unit = dst.substr(0, dst.find('.'));
    string format;
    if (s.take("Some(")) {
      s.expect(unit + ".t)");
      format = unit == "sfma" ? "S" : "D";
    } else
      s.expect("None");
    s.expect(")");
    rocketInput(inputMethod, unit, format);
    return;
  }
  target = flatten(dst);
  if (names.contains("divSqrt") && dst.starts_with(names.at("divSqrt") + "."))
    target = "divSqrt" + flatten(dst.substr(names.at("divSqrt").size()));
  auto val = expr(s);
  if (dst == "ifpu.io.in.bits")
    connect("IntToFPInput", dst, val);
  else if (dst.ends_with(".io.in.bits"))
    connect("FPInput", dst, val);
  else
    assign(dst, val);
}
void rocketFpu() {
  require(ctx.core.at("fpu").at("divSqrt").asBool() &&
              ctx.core.at("debugROB").type == "None" &&
              !ctx.core.at("clockGate").asBool(),
          "unsupported Rocket FPU control parameters");
  rocketFP = true;
  source = "FPU.scala";
  Scala s(ctx.src.text);
  s.seek("class FPU(cfg:FPUParams)");
  s.seek("val io=IO(new FPUIO)");
  port("io", "RocketFPUIO", true);
  Scala boxing(ctx.src.text);
  boxing.seek("def consistent(x:UInt):Bool");
  boxing.seek(
      "val prevOK = !isBox(x,t) || helper(unswizzled,prevT) val curOK= "
      "!t.isNaN(x) || x(t.sig+t.exp-4)===x(t.sig-2,prevT.recodedWidth-1).andR "
      "prevOK && curOK");
  names["S"] = zero;
  names["D"] = one;
  names["typeTagWbOffset"] = lit(2);
  Scala constants(readSource(ctx.tree.hardfloat / "common.scala"));
  constants.seek("def tininess_afterRounding=");
  names["hardfloat.consts.tininess_afterRounding"] = lit(number(constants));
  s.seek("case _=>(false,false) }");
  rocketStmt(s);
  rocketStmt(s);
  s.expect("val gated_clock=if(!useClockGating) clock else "
           "ClockGate(clock,clock_en,\"fpu_clock_gate\")");
  rocketStmt(s);
  rocketStmt(s);
  rocketStmt(s);
  s.expect("coreParams match");
  s.skipBlock();
  while (s.peek() != "class")
    rocketStmt(s);
  s.expect("class FPUImpl");
  rocketBlock(s);
  s.expect("val fpuImpl=withClock(gated_clock){new FPUImpl}");
  finish();
}
