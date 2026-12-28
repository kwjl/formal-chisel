#include "branch.h"
#include <bit>

namespace native::upstream {
namespace {
const string pipeName = "BranchKillablePipeline",
             queueName = "BranchKillableQueue";
const string zero = "0.U(1.W)", one = "1.U(1.W)";
string variant(const string &name, unsigned id) {
  return id == 1 ? name : name + "_Variant" + to_string(id);
}
unsigned integer(Scala &s) {
  auto t = s.next();
  require(t.size() <= 5 && t.find_first_not_of("0123456789") == string::npos,
          "expected a small integer at " + t);
  return std::stoul(t);
}
string literal(unsigned n) {
  return to_string(n) + ".U(" + to_string(std::bit_width(n)) + ".W)";
}
string stem(string name) {
  std::replace(name.begin(), name.end(), '.', '_');
  std::replace(name.begin(), name.end(), '[', '_');
  std::erase(name, ']');
  return name;
}

// Resolve the helpers shared by both generators. The field selected by
// each helper comes from util.scala, including the MicroOp overload.
struct Masks {
  string kill, resolve;
  // v4 passes the flush signal to the mask helper. In v3, the queue
  // evaluates the flush predicate itself and optionally forwards on empty.
  bool hasFlush;
  explicit Masks(Scala &s, bool hasFlush = true) : hasFlush(hasFlush) {
    s.seek("object IsKilledByBranch");
    if (hasFlush)
      s.seek("return apply(brupdate, flush, uop.br_mask)");
    s.seek("return maskMatch(brupdate.b1.");
    kill = s.id();
    if (hasFlush) {
      s.expect(",uop_mask) || flush }");
      s.seek("return apply(brupdate,flush,bundle.uop) }");
    } else {
      s.expect(",uop.br_mask) }");
      s.seek("return maskMatch(brupdate.b1." + kill + ",uop_mask) }");
    }
    s.seek("object GetNewBrMask");
    s.seek("return uop.br_mask & ~brupdate.b1.");
    resolve = s.id();
    s.expect("}");
    s.seek("return br_mask & ~brupdate.b1.");
    s.expect(resolve + " }");
    for (auto &member : {kill, resolve})
      require(member == "mispredict_mask" || member == "resolve_mask",
              "unsupported BrUpdateInfo mask");
    s.seek("object UpdateBrMask");
    s.seek("val out = WireInit(uop) out.br_mask := GetNewBrMask(brupdate,uop) "
           "out }");
    s.seek("val out = WireInit(bundle) out.uop.br_mask := "
           "GetNewBrMask(brupdate,bundle.uop.br_mask) out }");
    s.seek("object maskMatch");
    s.seek("= (msk1 & msk2) =/= 0.U }");
  }
};

// Expression evaluator for the branch-aware Decoupled and Valid generators.
// Emit Chisel nodes in operand order. Assignment targets supply the temporary
// naming scope, including repeated assignments in different when branches.
struct Body : Module {
  const Masks &masks;
  string payload, flush, target;
  unsigned count, i = 0;
  std::map<string, unsigned> serial;
  Body(Program &p, const Masks &m, const string &name, unsigned id,
       const string &type, unsigned n, const string &flush)
      : Module(p, variant(name, id), name, "io", variant(name, id) + "_IO"),
        masks(m), payload(type), flush(flush), count(n) {}
  string fresh(const string &name) { return numbered(name, serial[name]++); }
  string op(const string &fn, const string &a, const string &b = "",
            const string &c = "") {
    auto tmp = fresh("_" + (target.empty() ? "" : target + "_") + "T");
    def(tmp, fn + "(" + a + (b.empty() ? "" : ", " + b) +
                 (c.empty() ? "" : ", " + c) + ")");
    return tmp;
  }
  string ref(Scala &s) {
    auto v = s.ref();
    if (v == "enq_ptr.value")
      return "enq_ptr_value";
    if (v == "deq_ptr.value")
      return "deq_ptr_value";
    if (v == "uop")
      return index("uops", i);
    if (v == "mask")
      return index("uops", i) + ".br_mask";
    if ((v == "uops" || v == "valids") && s.take("(")) {
      if (s.take("i")) {
        auto j = i;
        if (s.take("- 1")) {
          require(j > 0, "pipeline stage underflow");
          --j;
        }
        v = index(v, j);
      } else if (s.take("0"))
        v = index(v, 0);
      else
        v += "[" + ref(s) + "]";
      s.expect(")");
      if (s.take("."))
        v += "." + s.ref();
    }
    return v;
  }
  string newMask(const string &src) {
    auto inv = op("not", "io.brupdate.b1." + masks.resolve);
    return op("and", src.ends_with(".br_mask") ? src : src + ".br_mask", inv);
  }
  string atom(Scala &s) {
    // Dispatch by the first token: avoid re-lexing every pattern at
    // every expression in each unrolled copy of a Scala loop.
    auto first = s.peek();
    if (first == "!") {
      s.next();
      return op("eq", atom(s), zero);
    }
    if (first == "false" || first == "0" || first == "true") {
      s.expect(first == "0" ? "0.U" : first == "true" ? "true.B" : "false.B");
      return first == "true" ? one : zero;
    }
    if (first == "entries") {
      s.expect("entries.asUInt");
      return literal(count);
    }
    if (first == "(") {
      s.next();
      auto a = expr(s);
      s.expect(")");
      return a;
    }
    if (first == "IsKilledByBranch") {
      s.expect("IsKilledByBranch(io.brupdate,");
      string f;
      if (masks.hasFlush) {
        f = atom(s);
        s.expect(",");
      }
      auto mask = ref(s);
      s.expect(")");
      if (mask.ends_with(".bits") && mask != "req.bits")
        mask += ".uop";
      if (!mask.ends_with(".br_mask"))
        mask += ".br_mask";
      auto hit = op("and", "io.brupdate.b1." + masks.kill, mask);
      auto killed = op("neq", hit, zero);
      return f.empty() ? killed : op("or", killed, f);
    }
    if (first == "flush_fn") {
      s.expect("flush_fn(");
      auto u = ref(s);
      s.expect(")");
      return flush.starts_with(".") ? u + flush : flush;
    }
    if (first == "GetNewBrMask") {
      s.expect("GetNewBrMask(io.brupdate,");
      auto src = ref(s);
      s.expect(")");
      return newMask(src);
    }
    if (first == "UpdateBrMask") {
      s.expect("UpdateBrMask(io.brupdate,");
      auto src = ref(s);
      s.expect(")");
      bool bundle = src.ends_with(".bits") && src != "req.bits";
      auto dest = target + "_out";
      auto out = fresh(dest);
      def(out, "Wire(" + (bundle ? payload : "MicroOp") + ")");
      assign(out, src);
      auto field = bundle ? string(".uop") : string();
      auto save = target;
      target = dest + stem(field) + "_br_mask";
      assign(out + field + ".br_mask", newMask(src + field));
      target = save;
      return out;
    }
    if (first == "Mux") {
      s.expect("Mux(");
      auto select = expr(s);
      s.expect(",");
      auto a = expr(s);
      s.expect(",");
      auto b = expr(s);
      s.expect(")");
      return op("mux", select, a, b);
    }
    if (first == "Cat") {
      s.expect("Cat(");
      auto a = expr(s);
      s.expect(",");
      auto b = expr(s);
      s.expect(")");
      return op("cat", a, b);
    }
    auto v = ref(s);
    if (v == "reset.asBool")
      return op("asUInt", "reset");
    if (v.ends_with(".fire")) {
      v.resize(v.size() - 5);
      return op("and", v + ".ready", v + ".valid");
    }
    return v;
  }
  string expr(Scala &s, unsigned level = 0) {
    static constexpr const char *ops[] = {"||", "&&", ">", "+"};
    static constexpr const char *names[] = {"or", "and", "gt", "add"};
    if (level == 4)
      return atom(s);
    auto v = expr(s, level + 1);
    while (s.peek() == ops[level]) {
      s.next();
      auto rhs = expr(s, level + 1);
      v = op(names[level], v, rhs);
      if (level == 3)
        v = op("tail", v, "1");
    }
    return v;
  }
  void set(Scala &s) {
    auto dest = ref(s);
    s.expect(":=");
    target = stem(dest);
    if (dest == "uops[enq_ptr_value].br_mask")
      target = "uops_br_mask";
    assign(dest, expr(s));
  }
  void init(Scala &s) {
    s.expect("val");
    auto name = s.id();
    s.expect("= WireInit(");
    target = name;
    auto v = expr(s);
    s.expect(")");
    def(name, "Wire(U1)");
    assign(name, v);
  }
  // Execute the statements in a Scala block. A when is a hardware
  // conditional, whereas the surrounding for generates independent circuits.
  void statements(Scala &s, unsigned depth = 0) {
    require(depth < 16, "excessive branch generator nesting");
    while (!s.take("}")) {
      if (s.take("when(")) {
        target.clear();
        emit("when (" + expr(s) + ") {");
        s.expect("){");
        statements(s, depth + 1);
        if (s.take(".otherwise {")) {
          emit("} else {");
          statements(s, depth + 1);
        }
        emit("}");
      } else if (s.take("val mask = uops(i).br_mask")) {
        s.expect("val uop = uops(i)");
      } else if (s.take("val")) {
        auto name = s.id();
        s.expect("=");
        if (s.take("Reg(Valid(new MicroOp()))"))
          def(name, "Reg(Valid_MicroOp, clock)");
        else {
          s.expect("Module(new "
                   "freechips.rocketchip.rocket.MulDiv(mulDivParams,width="
                   "dataWidth))");
          instantiate(name, "MulDiv");
        }
      } else {
        set(s);
      }
    }
  }
  void loop(Scala &s) {
    s.expect("for(i <-");
    auto start = integer(s);
    s.expect("until");
    s.expect(payload.starts_with("FuncUnitReq") ? "stages" : "entries");
    s.expect("){");
    // Retain only the body, rather than copying the whole utility file
    // for every generated register or queue slot.
    string tokens;
    for (unsigned depth = 1; depth;) {
      auto t = s.next();
      if (t == "{")
        ++depth;
      if (t == "}")
        --depth;
      tokens += t + " ";
    }
    const Scala body(tokens);
    for (i = start; i < count; ++i) {
      auto instance = body;
      statements(instance);
    }
  }
  void pipeline(Scala s) {
    s.expect("require(stages > 0) val uops = Reg(Vec(stages,Valid(gen)))");
    def("uops",
        "Reg(Vec(" + to_string(count) + ", Valid_" + payload + "), clock)");
    set(s);
    set(s);
    loop(s);
    loop(s);
    set(s);
    s.expect("}");
  }
  void fast(Scala &s) {
    s.expect("val main = Module(new BranchKillableQueue(gen, entries-1, "
             "flush_fn,false))");
    instantiate("main", queueName);
    s.expect("val out_reg = Reg(gen) val out_valid = RegInit(false.B) val "
             "out_uop = Reg(new MicroOp)");
    def("out_reg", "Reg(" + payload + ", clock)");
    def("out_valid", "RegInit(U1, clock, reset, " + zero + ")");
    def("out_uop", "Reg(MicroOp, clock)");
    s.expect("main.io.enq <> io.enq main.io.brupdate := io.brupdate");
    assign("main.io.enq", "io.enq");
    connect("BrUpdateInfo", "main.io.brupdate", "io.brupdate");
    statements(s);
  }
  void advance(Scala &s, unsigned k) {
    string base = k ? "deq_ptr" : "enq_ptr";
    s.expect(base + ".inc() }");
    string ptr = base + "_value", wrap = numbered("wrap", k);
    def(wrap, "eq(" + ptr + ", " + literal(count - 1) + ")");
    target = "value";
    assign(ptr, op("tail", op("add", ptr, one), "1"));
    if (!std::has_single_bit(count)) {
      emit("when (" + wrap + ") {");
      assign(ptr, zero);
      emit("}");
    }
    emit("}");
  }
  void data(const string &dest, const string &source) {
    if (payload != "ExeUnitResp") {
      assign(dest, source);
      return;
    }
    // The recoded response is connected structurally across the memory.
    string previous;
    for (auto &[leaf, _] : aggregate(program, payload).leaves) {
      auto field = leaf.substr(0, leaf.find_first_of(".[", 1));
      if (previous != field)
        assign(dest + field, source + field);
      previous = field;
    }
  }
  void queue(Scala s, bool isFast, bool flow) {
    if (masks.hasFlush) {
      s.expect("if(fastDeq && entries > 1)");
      if (isFast) {
        s.expect("{");
        fast(s);
        return;
      }
      s.skipBlock();
      s.expect("else {");
    }
    s.expect("val ram = Mem(entries,gen) val valids = "
             "RegInit(VecInit(Seq.fill(entries){false.B})) val uops = "
             "Reg(Vec(entries,new MicroOp))");
    def("ram", "Mem(" + to_string(count) + ", " + payload + ")");
    def("_valids_WIRE", "Wire(" + vec(count) + ")");
    for (unsigned j = 0; j < count; ++j)
      assign(index("_valids_WIRE", j), zero);
    def("valids", "RegInit(" + vec(count) + ", clock, reset, _valids_WIRE)");
    def("uops", "Reg(Vec(" + to_string(count) + ", MicroOp), clock)");
    auto w = to_string(std::bit_width(count - 1));
    for (string ptr : {"enq_ptr", "deq_ptr"}) {
      s.expect("val " + ptr + " = Counter(entries)");
      def(ptr + "_value",
          "RegInit(U" + w + ", clock, reset, 0.U(" + w + ".W))");
    }
    s.expect("val maybe_full = RegInit(false.B) val ptr_match = enq_ptr.value "
             "=== deq_ptr.value");
    def("maybe_full", "RegInit(U1, clock, reset, " + zero + ")");
    def("ptr_match", "eq(enq_ptr_value, deq_ptr_value)");
    set(s);
    s.expect("val full = ptr_match && maybe_full");
    def("full", "and(ptr_match, maybe_full)");
    init(s);
    init(s);
    loop(s);
    s.expect("when(do_enq){ ram(enq_ptr.value) := io.enq.bits");
    emit("when (do_enq) {");
    def("MPORT", "memPort(ram, infer, enq_ptr_value, clock)");
    data("MPORT", "io.enq.bits");
    set(s);
    set(s);
    set(s);
    advance(s, 0);
    s.expect("when(do_deq){");
    emit("when (do_deq) {");
    set(s);
    advance(s, 1);
    s.expect("when(do_enq =/= do_deq){");
    target.clear();
    emit("when (" + op("neq", "do_enq", "do_deq") + ") {");
    set(s);
    s.expect("}");
    emit("}");
    set(s);
    s.expect("val out = Wire(gen) out := ram(deq_ptr.value)");
    def("out", "Wire(" + payload + ")");
    def("out_MPORT", "memPort(ram, infer, deq_ptr_value, clock)");
    data("out", "out_MPORT");
    set(s);
    set(s);
    set(s);
    if (!masks.hasFlush) {
      set(s);
      s.expect("if (flow)");
      if (flow) {
        s.expect("{");
        statements(s);
      } else
        s.skipBlock();
      s.expect("private");
    }
    s.expect("val ptr_diff = enq_ptr.value - deq_ptr.value");
    target = "ptr_diff";
    def("ptr_diff",
        "tail(" + op("sub", "enq_ptr_value", "deq_ptr_value") + ", 1)");
    s.expect("if(isPow2(entries))");
    if (!std::has_single_bit(count)) {
      s.skipBlock();
      s.expect("else");
    }
    s.expect("{");
    set(s);
    s.expect("}");
  }
};

// Extract the per-caller closure. Scala uses the default u => true.B for
// execution queues and supplies u => u.uses_ldq at the two MSHR sites.
string closure(Scala &s) {
  auto arg = s.id();
  s.expect("=>");
  if (s.take("true.B"))
    return one;
  if (s.take("false.B"))
    return zero;
  s.expect(arg + ".");
  auto field = s.id();
  require(field == "uses_ldq" || field == "uses_stq",
          "unsupported flush predicate " + field);
  return "." + field;
}

// Source trees may have arbitrary names in worktrees and mutation tests.
bool branchPackageIsV4(Scala s) {
  s.seek("package boom.");
  if (s.take("v4.util"))
    return true;
  s.expect("v3.util");
  return false;
}

struct Generators {
  Program &p;
  Scala util;
  Masks masks;
  Scala queues;
  string defaultFlush;
  bool flow = false;
  explicit Generators(Program &p, const Tree &tree)
      : p(p), util(readSource(tree.boom / "util/util.scala")),
        masks(util, branchPackageIsV4(util)), queues(util) {
    queues.seek("class BranchKillableQueue");
    queues.seek(masks.hasFlush ? "flush_fn: boom.v4.common.MicroOp => Bool ="
                               : "flush_fn: boom.v3.common.MicroOp => Bool =");
    defaultFlush = closure(queues);
    if (masks.hasFlush)
      queues.expect(",fastDeq:Boolean = false)");
    else {
      queues.expect(",flow:Boolean = ");
      flow = queues.take("true");
      if (!flow)
        queues.expect("false");
      queues.expect(")");
    }
    queues.seek(
        "val io = IO(new Bundle {"
        "val enq = Flipped(Decoupled(gen)) val deq = Decoupled(gen)"
        "val brupdate = Input(new BrUpdateInfo()) val flush = Input(Bool())"
        "val empty = Output(Bool()) val count = "
        "Output(UInt(log2Ceil(entries).W)) })");
    if (!masks.hasFlush)
      return;
    util.seek("class BranchKillablePipeline");
    util.seek("val io = IO(new Bundle { val req = Input(Valid(gen)) val flush "
              "= Input(Bool())"
              "val brupdate = Input(new BrUpdateInfo) val resp = "
              "Output(Vec(stages,Valid(gen))) })");
  }
  void queue(unsigned id, const string &payload, unsigned n,
             const string &flush, bool fast, bool flowThrough = false) {
    require(n >= 2 && n <= 4096, "unsupported BranchKillableQueue entries");
    if (fast) {
      require(id == 2, "unlinked recursive BranchKillableQueue");
      queue(id - 1, payload, n - 1, flush, false);
    } else if (masks.hasFlush)
      require(id != 2, "missing recursive BranchKillableQueue");
    auto chan = "DecoupledIO_" + payload;
    record(p, variant(queueName, id) + "_IO",
           {"flip enq: " + chan, "deq: " + chan, "flip brupdate: BrUpdateInfo",
            "flip flush: U1", "empty: U1",
            "count: " + bits(std::bit_width(n - 1))});
    Body(p, masks, queueName, id, payload, n, flush)
        .queue(queues, fast, flowThrough);
  }
  void pipeline(Scala &s, unsigned id, unsigned width, unsigned n,
                const string &arg) {
    s.seek("val pipe = Module(new BranchKillablePipeline(new "
           "FuncUnitReq(dataWidth),");
    if (s.take(arg)) {
      if (s.take("+"))
        n += integer(s);
    } else
      n = integer(s);
    s.expect("))");
    require(n >= 1 && n <= 256, "unsupported BranchKillablePipeline stages");
    require(width == 64 || width == 65, "unsupported FuncUnitReq width");
    string payload = width == 64 ? "FuncUnitReq" : "FuncUnitReq_2";
    auto valid = "Valid_" + payload;
    record(p, variant(pipeName, id) + "_IO",
           {"flip req: " + valid, "flip flush: U1",
            "flip brupdate: BrUpdateInfo",
            "resp: Vec(" + to_string(n) + ", " + valid + ")"});
    Body(p, masks, pipeName, id, payload, n, "").pipeline(util);
  }
};
} // namespace

void functionalStatements(Program &p, const Tree &tree, const string &name,
                          Scala &defaults, Scala &body) {
  Scala util(readSource(tree.boom / "util/util.scala"));
  Masks masks(util);
  Body unit(p, masks, name, 1, "MicroOp", 1, "");
  unit.statements(defaults);
  unit.statements(body);
}

void branchClasses(std::set<string> &keys, const Boundary &) {
  for (unsigned i = 1; i <= 6; ++i)
    keys.insert(variant(queueName, i));
  for (unsigned i = 1; i <= 3; ++i)
    keys.insert(variant(pipeName, i));
}

void buildBranch(Program &p, const Tree &tree, const Boundary &,
                 const Value &tile) {
  Generators gen(p, tree);
  const auto &core = tile.at("core");
  unsigned xlen = core.at("xLen").asInt();
  unsigned imul = core.at("imulLatency").asInt();
  unsigned ifpu = core.at("intToFpLatency").asInt();
  unsigned fma = core.at("fpu").at("dfmaLatency").asInt();
  Scala mshrs(readSource(tree.boom / "lsu/mshrs.scala"));
  auto request = [&](const string &site, unsigned id) {
    mshrs.seek("val " + site + " = Module(new BranchKillableQueue(new");
    auto payload = mshrs.id();
    mshrs.expect(",");
    unsigned n = mshrs.take("cfg.nRPQ") ? tile.at("dcache").at("nRPQ").asInt()
                                        : integer(mshrs);
    mshrs.expect(",");
    auto flush = closure(mshrs);
    bool fast = mshrs.take(", fastDeq=true");
    bool flow = gen.flow;
    if (!gen.masks.hasFlush && mshrs.take(",")) {
      mshrs.take("flow =");
      flow = mshrs.take("true");
      if (!flow)
        mshrs.expect("false");
    }
    mshrs.expect("))");
    gen.queue(id, payload, n, flush, fast, flow);
  };
  if (!gen.masks.hasFlush) {
    request("rpq", 1);
    request("respq", 2);
    Scala exe(
        readSource(tree.boom / "exu/execution-units/execution-unit.scala"));
    auto response = [&](unsigned id, const string &name, const string &latency,
                        unsigned stages) {
      exe.seek("val " + name +
               " = Module(new BranchKillableQueue(new "
               "ExeUnitResp(dataWidth),entries =");
      if (!latency.empty())
        exe.expect(latency + " +");
      auto n = stages + integer(exe);
      exe.expect("))");
      gen.queue(id, "ExeUnitResp", n, gen.defaultFlush, false, gen.flow);
    };
    response(3, "queue", "intToFpLatency", ifpu);
    response(4, "queue", "dfmaLatency", fma);
    response(5, "fp_sdq", "", 0);
    return;
  }
  request("rpq", 2);
  request("respq", 3);
  Scala lsu(readSource(tree.boom / "lsu/lsu.scala"));
  lsu.seek("val retry_queue = Module(new BranchKillableQueue(new");
  auto retry = lsu.id();
  lsu.expect(",");
  auto depth = integer(lsu);
  lsu.expect("))");
  gen.queue(6, retry, depth, gen.defaultFlush, false);

  auto dir = tree.boom / "exu/execution-units";
  Scala exe(readSource(dir / "execution-unit.scala"));
  exe.seek("val imul = Module(new PipelinedMulUnit(imulLatency,xLen))");
  exe.seek("val ifpu = Module(new IntToFPUnit(latency=intToFpLatency))");
  auto response = [&](unsigned id, const string &latency, unsigned stages) {
    exe.seek("val queue = Module(new BranchKillableQueue(new "
             "ExeUnitResp(xLen+1),entries =");
    exe.expect(latency + " +");
    auto n = stages + integer(exe);
    exe.expect("))");
    require(xlen == 64, "unlinked ExeUnitResp width");
    gen.queue(id, "ExeUnitResp", n, gen.defaultFlush, false);
  };
  response(4, "intToFpLatency", ifpu);
  exe.seek("val fpu = Module(new FPUUnit)");
  response(5, "dfmaLatency", fma);
  Scala fn(readSource(dir / "functional-unit.scala"));
  fn.seek("class FPUUnit");
  fn.seek("extends FunctionalUnit(dataWidth =");
  auto width = integer(fn);
  fn.seek("val numStages = p(tile.TileKey).core.fpu.get.dfmaLatency");
  gen.pipeline(fn, 3, width, fma, "numStages");
  fn.seek("class IntToFPUnit(latency: Int)");
  fn.seek("extends FunctionalUnit(dataWidth =");
  width = integer(fn);
  gen.pipeline(fn, 2, width, ifpu, "latency");
  fn.seek("class PipelinedMulUnit(numStages:Int,dataWidth:Int)");
  gen.pipeline(fn, 1, xlen, imul, "numStages");
}
} // namespace native::upstream
