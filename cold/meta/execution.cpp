#include "execution.h"
#include <bit>
#include <sstream>

namespace native::upstream {
namespace {
const string zero = "0.U(1.W)", one = "1.U(1.W)";
using Ints = std::map<string, int>;
using Symbols = std::map<string, string>;
string flag(bool b) { return b ? one : zero; }
string lit(uint64_t value, unsigned width = 0) {
  if (!width)
    width = std::max<unsigned>(1, std::bit_width(value));
  return to_string(value) + ".U(" + to_string(width) + ".W)";
}
string flatten(string name) {
  std::replace(name.begin(), name.end(), '.', '_');
  std::replace(name.begin(), name.end(), '[', '_');
  std::erase(name, ']');
  return name;
}
string variant(const string &type, unsigned i) {
  return i ? type + "_Variant" + to_string(i + 1) : type;
}
bool numeric(string_view s) {
  return !s.empty() && s.size() <= 8 &&
         s.find_first_not_of("0123456789") == string_view::npos;
}
unsigned number(Scala &s) {
  if (!numeric(s.peek()))
    s.fail("expected integer");
  return std::stoul(s.next());
}
unsigned width(int count) {
  require(count > 0, "empty execution vector");
  return std::bit_width(unsigned(count - 1));
}
string vectorType(unsigned n, const string &type) {
  return "Vec(" + to_string(n) + ", " + type + ")";
}

// Preserve source locations for Chisel assert diagnostics. Non-executable
// lines remain available to the lexer for comment and string handling.
struct Source {
  string text;
  vector<string> lines;
  explicit Source(const string &src) {
    std::istringstream stream(src);
    string line;
    while (std::getline(stream, line)) {
      lines.emplace_back(program_detail::trim(line));
      auto pos = line.find("assert");
      if (lines.back().starts_with("assert") ||
          (lines.back().starts_with("when") && pos != string::npos))
        line.insert(pos, "atLine " + to_string(lines.size()) + " ");
      text += line + "\n";
    }
  }
};

struct Context {
  const Tree &tree;
  const Value &core;
  Source src, fn, fp;
  Scala units, imm;
  Symbols constants;
  Ints sizes;
  vector<string> branches;
  string kill, resolve;
  struct FloatingPoint {};
  Context(const Tree &t, const Value &c, FloatingPoint)
      : tree(t), core(c), src(readSource(t.rocket / "tile/FPU.scala")), fn(""),
        fp(""), units(""), imm("") {
    sizes = {{"xLen", c.at("xLen").asInt()},
             {"fLen", c.at("fpu").at("fLen").asInt()},
             {"tile.FPConstants.RM_SZ", 3}};
  }
  explicit Context(const Tree &tree, const Value &core)
      : tree(tree), core(core),
        src(readSource(tree.boom / "exu/execution-units/execution-unit.scala")),
        fn(readSource(tree.boom / "exu/execution-units/functional-unit.scala")),
        fp(readSource(tree.boom / "exu/fp-pipeline.scala")), units(src.text),
        imm(readSource(tree.boom / "util/util.scala")) {
    auto size = [&](const string &id) { return core.at(id).asInt(); };
    sizes = {{"xLen", size("xLen")},
             {"fLen", core.at("fpu").at("fLen").asInt()},
             {"dfmaLatency", core.at("fpu").at("dfmaLatency").asInt()},
             {"maxPregSz", width(std::max(size("numIntPhysRegisters"),
                                          size("numFpPhysRegisters")))},
             {"immPregSz", width(size("numImmPhysRegisters"))},
             {"lsuWidth", size("lsuWidth")},
             {"coreWidth", size("decodeWidth")},
             {"ftqSz", core.at("ftq").at("nEntries").asInt()},
             {"brTagSz", width(size("maxBrCount"))},
             {"vaddrBits", 12 + 9 * size("pgLevels")},
             {"tile.FPConstants.RM_SZ", 3}};
    const vector<string> widths{"memWidth", "unqWidth", "aluWidth", "fpWidth"};
    for (const auto &q : core.at("issueParams").items)
      sizes[widths.at(q.at("iqType").asInt())] = q.at("issueWidth").asInt();
    require(sizes.at("xLen") == 64 && sizes.at("fLen") == 64 &&
                sizes.at("aluWidth") == 3 && sizes.at("memWidth") == 2 &&
                sizes.at("lsuWidth") == 1 && sizes.at("fpWidth") == 1,
            "unsupported linked BOOM execution geometry");
    sizes["latency"] = sizes["intToFpLatency"] = size("intToFpLatency");
    Scala fp(readSource(tree.rocket / "tile/FPU.scala"));
    fp.seek("def qNaN = ((BigInt(7) << (exp + sig - 3)) + (BigInt(1) << (sig - "
            "2))).U(recodedWidth.W)");
    fp.seek("def unsafeConvert(x:UInt,to:FType) = if(this == to) x else {"
            "val sign = x(sig+exp) val fractIn = x(sig-2,0) val expIn = "
            "x(sig+exp-1,sig-1)"
            "val fractOut = fractIn << to.sig >> sig val expOut = { val "
            "expCode = expIn(exp,exp-2)"
            "val commonCase = (expIn + (1 << to.exp).U) - (1 << exp).U "
            "Mux(expCode === 0.U || expCode >= "
            "6.U,Cat(expCode,commonCase(to.exp-3,0)),commonCase(to.exp,0)) }"
            "Cat(sign,expOut,fractOut) }");
    fp.seek("val S = new FType(8,24) val D = new FType(11,53)");
    fp.seek("def D = typeTagGroup(FType.D)");
    require(core.at("fpu").at("minFLen").asInt() == 32,
            "expected single and double precision");
    constants["D"] = one;
    fp.seek("private def isBox(x: UInt,t:FType): Bool = "
            "x(t.sig+t.exp,t.sig+t.exp-4).andR");
    fp.seek("val swizzledNaN = "
            "Cat(x(xt.sig+xt.exp,xt.sig+xt.exp-3),x(xt.sig-2,yt.recodedWidth-1)"
            ".andR,"
            "x(xt.sig+xt.exp-5,xt.sig),y(yt.recodedWidth-2),x(xt.sig-2,yt."
            "recodedWidth-1),"
            "y(yt.recodedWidth-1),y(yt.recodedWidth-3,0)) "
            "Mux(xt.isNaN(x),swizzledNaN,x)");
    fp.seek(
        "val unswizzled = "
        "Cat(x(prevT.sig+prevT.exp-1),x(t.sig-1),x(prevT.sig+prevT.exp-2,0))");
    fp.seek("Mux(oks(tag),floats(tag),maxType.qNaN)");
    fp.seek("floats(typeTag(t)) | Mux(oks(typeTag(t)),0.U,t.qNaN)");
    fp.seek("val opts = floatTypes.map(t => box(x,t)) opts(tag)");
    fp.seek("val maskedNaN = x & ~((BigInt(1) << (t.sig-1)) | (BigInt(1) << "
            "(t.sig+t.exp-4))).U(t.recodedWidth.W)"
            "Mux(t.isNaN(x),maskedNaN,x)");
    Scala consts(readSource(tree.hardfloat / "common.scala"));
    consts.seek("def tininess_afterRounding =");
    constants["hardfloat.consts.tininess_afterRounding"] = lit(number(consts));
    consts.expect(".U");
    sizes["fetchWidth"] = size("fetchWidth");
    auto tokens = scalaTokens(readSource(tree.boom / "common/consts.scala"));
    for (size_t i = 0; i + 3 < tokens.size(); ++i) {
      if (tokens[i] != "val" || tokens[i + 2] != "=" || !numeric(tokens[i + 3]))
        continue;
      auto name = tokens[i + 1];
      int n = std::stoi(tokens[i + 3]);
      if (name.starts_with("FC_") || name == "LONGEST_IMM_SZ" ||
          name == "CFI_SZ")
        sizes[name] = n;
      else if (i + 7 < tokens.size() && tokens[i + 4] == "." &&
               tokens[i + 5] == "U" && tokens[i + 6] == "(" &&
               numeric(tokens[i + 7]))
        constants[name] = lit(n, std::stoul(tokens[i + 7]));
    }
    for (size_t i = 0; i + 7 < tokens.size(); ++i)
      if (tokens[i] == "val" && tokens[i + 7] == "CFI_SZ" &&
          numeric(tokens[i + 3]))
        constants[tokens[i + 1]] =
            lit(std::stoi(tokens[i + 3]), sizes.at("CFI_SZ"));
    Scala scalar(readSource(tree.rocket / "rocket/Consts.scala"));
    scalar.seek("def BR_N =");
    unsigned branchNone = number(scalar);
    scalar.expect(".U(");
    constants["BR_N"] = lit(branchNone, number(scalar));
    Scala dw(readSource(tree.rocket / "rocket/Consts.scala"));
    dw.seek("def DW_32 = false.B");
    dw.seek("def DW_64 = true.B");
    constants["DW_32"] = zero;
    constants["DW_64"] = one;
    Scala alu(readSource(tree.rocket / "rocket/ALU.scala"));
    alu.seek("def FN_ADD =");
    constants["FN_ADD"] = lit(number(alu));
    alu.expect(".U");
    Scala rocket(readSource(tree.rocket / "rocket/Consts.scala"));
    for (auto name : {"M_HFENCEV", "M_HFENCEG"}) {
      rocket.seek("def " + string(name) + " =");
      auto pat = rocket.next();
      require(pat.starts_with("\"b") && pat.back() == '"',
              "unsupported memory op encoding");
      constants[name] =
          lit(std::stoul(pat.substr(2, pat.size() - 3), nullptr, 2),
              pat.size() - 3);
    }
    Scala csr(readSource(tree.rocket / "rocket/CSR.scala"));
    csr.seek("object CSR {");
    csr.seek("val SZ =");
    auto csrWidth = number(csr);
    csr.seek("def N =");
    constants["CSR.N"] = lit(number(csr), csrWidth);
    csr.expect(".U(SZ.W)");
    Scala uop(readSource(tree.boom / "common/micro-op.scala"));
    uop.seek("def is_br = br_type.isOneOf(");
    do {
      branches.push_back(constants.at(uop.id()));
    } while (uop.take(","));
    uop.expect(")");
    uop.seek("def is_sfb_br = br_type =/= B_N && is_sfb && enableSFBOpt.B");
    imm.seek("object IsKilledByBranch");
    imm.seek("return maskMatch(brupdate.b1.");
    kill = imm.id();
    imm.expect(",uop_mask) || flush");
    imm.seek("object GetNewBrMask");
    imm.seek("return uop.br_mask & ~brupdate.b1.");
    resolve = imm.id();
    imm.seek("object ImmGen");
    imm.seek("def apply(i: UInt, isel: UInt): UInt = {");
  }
};

struct Engine : Module {
  const Context &ctx;
  Ints ints;
  Symbols names;
  std::map<string, unsigned> serial;
  std::set<string> arrays;
  vector<std::pair<unsigned, string>> functions;
  string scope, target, ports;
  unsigned nports = 0;
  vector<string> pending;
  string source, vaBody;
  unsigned line = 0;
  Engine(Module &parent, const Context &ctx)
      : Module(parent), ctx(ctx), ints(ctx.sizes), names(ctx.constants) {}
  explicit Engine(Program &p, const Context &ctx, const string &type,
                  unsigned id = 0)
      : Module(p, variant(type, id), type, "io", "U1"), ctx(ctx),
        ints(ctx.sizes), names(ctx.constants), source("execution-unit.scala") {
    ints["id"] = id;
    ints["enableAgenStage"] = ctx.core.fields.contains("enableAgenStage") &&
                              ctx.core.at("enableAgenStage").asBool();
    port("clock", "Clock", false);
    port("reset", "Reset", false);
  }
  void port(const string &id, const string &type, bool output) {
    if (type.starts_with("Valid_") || type.starts_with("DecoupledIO_"))
      aggregate(program, type);
    ports += program_detail::field(id, output) +
             parseType(type, program.bundles).encoded;
    ++nports;
    if (type.starts_with("Vec("))
      arrays.insert(id);
    names[id] = id;
  }
  void finish() { cls.ports = program_detail::word(nports) + ports; }
  string fresh(const string &base) { return numbered(base, serial[base]++); }
  string qualified(const string &id) const {
    return scope.empty() ? id : scope + "_" + id;
  }
  string symbol(const string &id) const {
    auto it = names.find(id);
    return it == names.end() ? id : it->second;
  }
  string temp() const { return target.empty() ? "_T" : "_" + target + "_T"; }
  string op(const string &fn, const string &x, const string &y = "",
            const string &z = "") {
    auto id = fresh(temp());
    def(id, fn + "(" + x + (y.empty() ? "" : ", " + y) +
                (z.empty() ? "" : ", " + z) + ")");
    return id;
  }
  string select(const string &x, int hi, int lo) {
    return op("bits", x, to_string(hi), to_string(lo));
  }
  string select(const string &x, int bit) { return select(x, bit, bit); }
  // Scala val names replace the final anonymous node, including the
  // corresponding slot in the Chisel temporary-name sequence.
  string bind(const string &id, const string &value) {
    auto &next = serial[temp()];
    if (next && value == numbered(temp(), next - 1) && !cls.body.empty() &&
        cls.body.back().starts_with("val " + value + " = ")) {
      cls.body.back().replace(4, value.size(), id);
      --next;
      return id;
    }
    return value;
  }
  string reduce(const vector<string> &v, const string &fn = "or") {
    require(!v.empty(), "empty reduction");
    auto result = v.front();
    for (size_t i = 1; i < v.size(); ++i)
      result = op(fn, result, v[i]);
    return result;
  }
  string oneOf(const string &x, const vector<string> &values) {
    vector<string> tests;
    for (auto &v : values)
      tests.push_back(op("eq", x, v));
    return reduce(tests);
  }
  string extend(const string &arg, int from, int to) {
    require(from > 0 && from <= to && to <= 64, "unsupported sign extension");
    if (from == to)
      return arg;
    auto n = to - from;
    auto sign = select(arg, from - 1);
    auto fill = op("mux", sign, lit((1ull << n) - 1, n), lit(0, n));
    return op("cat", fill, arg);
  }
  int numberExpr(Scala &s) {
    int n;
    if (s.take("(")) {
      n = numberExpr(s);
      s.expect(")");
    } else if (s.take("log2Ceil(")) {
      n = width(numberExpr(s));
      s.expect(")");
    } else if (numeric(s.peek()))
      n = number(s);
    else {
      auto id = s.id();
      if (id == "tile") {
        s.expect(".FPConstants.RM_SZ");
        id += ".FPConstants.RM_SZ";
      }
      if (!ints.contains(id))
        s.fail("unknown Scala integer " + id);
      n = ints.at(id);
    }
    if (s.take("+"))
      n += numberExpr(s);
    else if (s.take("-"))
      n -= numberExpr(s);
    return n;
  }
  string type(Scala &s, bool &out) {
    if (s.take("Input(")) {
      out = false;
      auto a = type(s, out);
      s.expect(")");
      return a;
    }
    if (s.take("Output(")) {
      out = true;
      auto a = type(s, out);
      s.expect(")");
      return a;
    }
    if (s.take("Bool()"))
      return "U1";
    if (s.take("UInt()"))
      return "U";
    if (s.take("UInt(")) {
      int n = numberExpr(s);
      s.expect(".W)");
      return bits(n);
    }
    if (s.take("Vec(")) {
      int n = numberExpr(s);
      s.expect(",");
      auto arg = type(s, out);
      s.expect(")");
      require(n > 0 && n <= 256, "unsupported vector size");
      return vectorType(n, arg);
    }
    if (s.take("Valid(")) {
      auto arg = type(s, out);
      s.expect(")");
      return "Valid_" + arg;
    }
    if (s.take("Decoupled(")) {
      auto arg = type(s, out);
      s.expect(")");
      return "DecoupledIO_" + arg;
    }
    s.expect("new");
    auto id = s.ref();
    id = id.substr(id.rfind('.') + 1);
    if (id == "ExeUnitResp" || id == "FuncUnitReq") {
      s.expect("(");
      s.take("dataWidth=");
      auto width = numberExpr(s);
      s.expect(")");
      require(width == 64 || width == 65,
              "unsupported execution payload width");
      if ((id == "ExeUnitResp") == (width == 64))
        id += "_2";
    } else
      s.take("()");
    return id;
  }
  string update(const string &input, bool wakeup = false) {
    auto save = target;
    auto dest = target + "_out", out = fresh(dest);
    bool funct = cls.base == "FDivSqrtUnit2" || cls.base == "FpPipeline";
    def(out,
        cls.base == "FpPipeline" ? "Wire(ExeUnitResp)"
        : funct ? (wakeup ? "Wire(Valid_FuncUnitReq_2)" : "Wire(FuncUnitReq_2)")
                : (wakeup ? "Wire(Valid_Wakeup)" : "Wire(MicroOp)"));
    assign(out, input);
    auto path = string(wakeup ? ".bits.uop" : funct ? ".uop" : "") + ".br_mask";
    target = dest + flatten(path);
    auto inv = op("not", string(funct ? "io.brupdate.b1." : "io_brupdate.b1.") +
                             ctx.resolve);
    assign(out + path, op("and", input + path, inv));
    if (wakeup) {
      target = dest + "_valid";
      auto live =
          op("eq", killed(input + ".bits.uop", funct ? "io.kill" : "io_kill"),
             zero);
      assign(out + ".valid", op("and", input + ".valid", live));
    }
    target = save;
    return out;
  }
  string killed(const string &input, const string &flush) {
    auto mask = cls.base == "FpPipeline"      ? input + ".uop.br_mask"
                : input == "r_req"            ? "r_req.bits.uop.br_mask"
                : input.ends_with(".br_mask") ? input
                                              : input + ".br_mask";
    auto hit =
        op("and",
           string((cls.base == "FDivSqrtUnit2" || cls.base == "FpPipeline")
                      ? "io.brupdate.b1."
                      : "io_brupdate.b1.") +
               ctx.kill,
           mask);
    return op("or", op("neq", hit, zero), flush);
  }
  string immGen(const string &value, const string &selector) {
    auto save = names;
    auto outer = target;
    names["i"] = value;
    names["isel"] = selector;
    auto s = ctx.imm;
    while (s.take("val")) {
      auto id = s.id();
      s.expect("=");
      target = outer + "_" + id;
      names[id] = bind(target, expr(s));
    }
    s.expect("return Cat(");
    vector<string> args;
    do {
      args.push_back(symbol(s.id()));
    } while (s.take(","));
    s.expect(") }");
    target = outer;
    names = save;
    auto cat = [&](auto &self, size_t start, size_t len,
                   const string &path) -> string {
      if (len == 1) {
        def(path, "asUInt(" + args.at(start) + ")");
        return path;
      }
      size_t split = (len + 1) / 2;
      auto low = self(self, start + split, len - split, path + "_lo");
      auto high = self(self, start, split, path + "_hi");
      if (path == outer)
        return op("cat", high, low);
      def(path, "cat(" + high + ", " + low + ")");
      return path;
    };
    return cat(cat, 0, args.size(), outer);
  }
  bool rocketFP = false;
  std::map<string, vector<string>> sequences;
  string ref(Scala &s) {
    string key = s.id(), v = symbol(key);
    if (key == "exe_units")
      s.expect("(w)");
    if (key == "CSR") {
      s.expect(".N");
      return symbol("CSR.N");
    }
    if (sequences.contains(key) && s.take("(")) {
      v = sequences.at(key).at(numberExpr(s));
      s.expect(")");
    }
    if (arrays.contains(v) && s.take("(")) {
      v = index(v, numberExpr(s));
      s.expect(")");
    }
    while (s.take(".")) {
      auto field = s.id();
      if (cls.base == "FpPipeline" &&
          (field == "ll_wports" || field == "in" || field == "write_ports" ||
           field == "wb")) {
        s.expect("(");
        v = index(v + "." + field, numberExpr(s));
        s.expect(")");
      } else if (field == "get" && cls.base == "FpPipeline") {
      } else if (field == "fire")
        v = op("and", v + ".ready", v + ".valid");
      else if (field == "asBool" && key == "reset")
        v = op("asUInt", v);
      else if (field == "resp" && key == "pipe" && s.take("(")) {
        v = index(v + ".resp", numberExpr(s));
        s.expect(")");
      } else if (field == "viewAsSupertype") {
        s.expect("(new tile.FPUCtrlSigs)");
        v += ".viewAsSupertype";
      } else if (field == "isOneOf") {
        s.expect("(");
        vector<string> choices;
        do {
          choices.push_back(expr(s));
        } while (s.take(","));
        s.expect(")");
        v = oneOf(v, choices);
      } else if (field == "orR")
        v = op("orr", v);
      else if (field == "andR")
        v = op("andr", v);
      else if (field == "asSInt")
        v = op("asSInt", v);
      else if (field == "asUInt") {
      } else if (field == "ftq_info" && s.take("(")) {
        v = index(v + ".ftq_info", number(s));
        s.expect(")");
      } else if (field == "is_jal" || field == "is_jalr")
        v = op("eq", v + ".br_type",
               symbol(field == "is_jal" ? "B_J" : "B_JR"));
      else if (field == "is_br")
        v = oneOf(v + ".br_type", ctx.branches);
      else if (field == "is_sfb_br" || field == "is_sfb_shadow") {
        auto cond = op(field == "is_sfb_br" ? "neq" : "eq", v + ".br_type",
                       symbol("B_N"));
        auto pred = op("and", cond, v + ".is_sfb");
        v = op("and", pred, flag(ctx.core.at("enableSFBOpt").asBool()));
      } else
        v += "." + field;
    }
    if ((rocketFP || cls.base == "FPToInt" || v == "req.in1" || key == "ip" ||
         key == "sum" || key == "rs1" || key == "rs2" || key == "imm_xprlen" ||
         key == "ea" || v.ends_with(".rs1_data") || v.ends_with(".prs1") ||
         v.ends_with(".op2_sel") || v.ends_with(".fu_code") ||
         v.ends_with(".pimm") || v.ends_with(".prs2")) &&
        s.take("(")) {
      int hi = numberExpr(s), lo = hi;
      if (s.take(","))
        lo = numberExpr(s);
      s.expect(")");
      if (v.ends_with(".fu_code"))
        v = index(v, hi);
      else
        v = select(v, hi, lo);
      if (s.take(".isOneOf(")) {
        vector<string> choices;
        do {
          choices.push_back(expr(s));
        } while (s.take(","));
        s.expect(")");
        v = oneOf(v, choices);
      } else if (s.take(".asSInt"))
        v = op("asSInt", v);
      else if (s.take(".orR"))
        v = op("orr", v);
      else
        s.take(".asBool");
    }
    return v;
  }
  bool halfPrecision() const {
    const auto &fpu = ctx.core.at("fpu");
    return fpu.fields.contains("minFLen") && fpu.at("minFLen").asInt() == 16;
  }
  // Lower HardFloat's parameterized rawFloatFromRecFN and fNFromRecFN
  // expressions. Use one implementation for all widths in Rocket's ieee.
  string unrecoded(const string &name, const string &x, int e, int sig) {
    Scala raw(readSource(ctx.tree.hardfloat / "rawFloatFromRecFN.scala"));
    raw.seek("object rawFloatFromRecFN");
    raw.seek("val exp = in(expWidth + sigWidth - 1, sigWidth - 1)"
             "val isZero = exp(expWidth,expWidth-2) ===");
    auto zeroCode = lit(number(raw));
    raw.expect(".U val isSpecial = exp(expWidth,expWidth-1) ===");
    auto specialCode = lit(number(raw));
    raw.expect(".U val out = Wire(new RawFloat(expWidth,sigWidth))"
               "out.isNaN := isSpecial && exp(expWidth-2) out.isInf := "
               "isSpecial && !exp(expWidth-2)"
               "out.isZero := isZero out.sign := in(expWidth+sigWidth) "
               "out.sExp := exp.zext "
               "out.sig := 0.U(1.W) ## !isZero ## in(sigWidth-2,0) out }");
    auto in = name + "_rawIn";
    auto exp = in + "_exp", isZero = in + "_isZero",
         special = in + "_isSpecial";
    target = exp;
    exp = fresh(exp);
    bind(exp, select(x, e + sig - 1, sig - 1));
    target = isZero;
    isZero = fresh(isZero);
    bind(isZero, op("eq", select(exp, e, e - 2), zeroCode));
    target = special;
    special = fresh(special);
    bind(special, op("eq", select(exp, e, e - 1), specialCode));
    auto rawPrefix = in;
    in = fresh(in);
    auto type = halfPrecision() ? (e == 11  ? "RawFloat"
                                   : e == 8 ? "RawFloat_2"
                                            : "RawFloat_3")
                                : (e == 11 ? "RawFloat_2" : "RawFloat_3");
    def(in, string("Wire(") + type + ")");
    target = rawPrefix + "_out_isNaN";
    assign(in + ".isNaN", op("and", special, select(exp, e - 2)));
    target = rawPrefix + "_out_isInf";
    assign(in + ".isInf",
           op("and", special, op("eq", select(exp, e - 2), zero)));
    assign(in + ".isZero", isZero);
    target = rawPrefix + "_out_sign";
    assign(in + ".sign", select(x, e + sig));
    target = rawPrefix + "_out_sExp";
    assign(in + ".sExp", op("cvt", exp));
    target = rawPrefix + "_out_sig";
    auto implicit = op("cat", zero, op("eq", isZero, zero));
    assign(in + ".sig", op("cat", implicit, select(x, sig - 2, 0)));
    Scala logic(readSource(ctx.tree.hardfloat / "fNFromRecFN.scala"));
    logic.seek("val minNormExp = (BigInt(1)<<(expWidth-1)) +");
    auto minExp = (1u << (e - 1)) + number(logic);
    logic.expect(
        "val rawIn = rawFloatFromRecFN(expWidth,sigWidth,in)"
        "val isSubnormal = rawIn.sExp < minNormExp.S val denormShiftDist = 1.U "
        "- rawIn.sExp(log2Up(sigWidth-1)-1,0)"
        "val denormFract = ((rawIn.sig>>1)>>denormShiftDist)(sigWidth-2,0)"
        "val expOut = Mux(isSubnormal,0.U,rawIn.sExp(expWidth-1,0) - "
        "((BigInt(1)<<(expWidth-1)) +");
    auto bias = (1u << (e - 1)) + number(logic);
    logic.expect(").U) | Fill(expWidth,rawIn.isNaN || rawIn.isInf)"
                 "val fractOut = "
                 "Mux(isSubnormal,denormFract,Mux(rawIn.isInf,0.U,rawIn.sig("
                 "sigWidth-2,0)))"
                 "Cat(rawIn.sign,expOut,fractOut) }");
    auto sub = name + "_isSubnormal", dist = name + "_denormShiftDist",
         denorm = name + "_denormFract";
    auto expOut = name + "_expOut", fract = name + "_fractOut";
    target = sub;
    sub = fresh(sub);
    bind(sub, op("lt", in + ".sExp",
                 "(" + to_string(minExp) + ").S(" + to_string(e + 1) + ".W)"));
    target = dist;
    dist = fresh(dist);
    bind(dist,
         op("tail", op("sub", one, select(in + ".sExp", width(sig - 1) - 1, 0)),
            "1"));
    target = denorm;
    denorm = fresh(denorm);
    bind(denorm,
         select(op("dshr", op("shr", in + ".sig", "1"), dist), sig - 2, 0));
    target = expOut;
    expOut = fresh(expOut);
    auto base =
        op("tail", op("sub", select(in + ".sExp", e - 1, 0), lit(bias)), "1");
    auto norm = op("mux", sub, zero, base);
    auto fill = op("mux", op("or", in + ".isNaN", in + ".isInf"),
                   lit((1u << e) - 1, e), lit(0, e));
    bind(expOut, op("or", norm, fill));
    target = fract;
    fract = fresh(fract);
    auto ordinary =
        op("mux", in + ".isInf", zero, select(in + ".sig", sig - 2, 0));
    bind(fract, op("mux", sub, denorm, ordinary));
    target = name;
    auto hi = bind(fresh(name + "_hi"), op("cat", in + ".sign", expOut));
    return bind(fresh(name), op("cat", hi, fract));
  }
  string unswizzle(const string &id, const string &x, int prevWidth = 32,
                   int sig = 53) {
    target = id;
    auto sign = select(x, prevWidth - 1);
    auto upper = select(x, sig - 1);
    auto low = select(x, prevWidth - 2, 0);
    auto hi = bind(fresh(id + "_hi"), op("cat", sign, upper));
    return bind(fresh(id), op("cat", hi, low));
  }
  string ieee(const string &x) {
    Scala fp(readSource(ctx.tree.rocket / "tile/FPU.scala"));
    fp.seek(
        "def ieee(x: UInt, t: FType = maxType): UInt = {"
        "if(typeTag(t)==0){ t.ieee(x) } else { val unrecoded = t.ieee(x)"
        "val prevT = prevType(t) val prevRecoded = Cat(x(prevT.recodedWidth-2),"
        "x(t.sig-1),x(prevT.recodedWidth-3,0)) val prevUnrecoded = "
        "ieee(prevRecoded,prevT)"
        "Cat(unrecoded >> "
        "prevT.ieeeWidth,Mux(t.isNaN(x),prevUnrecoded,unrecoded(prevT."
        "ieeeWidth-1,0))) } }");
    return ieee(x, target, 11, 53);
  }
  string ieee(const string &x, string prefix, int e, int sig) {
    auto bits = e + sig;
    if (bits == (halfPrecision() ? 16 : 32))
      return unrecoded(prefix, x, e, sig);
    auto wide = unrecoded(prefix + "_unrecoded", x, e, sig);
    auto prev = unswizzle(prefix + "_prevRecoded", x, bits / 2, sig);
    auto narrow = ieee(prev, prefix + "_prevUnrecoded", bits == 64 ? 8 : 5,
                       bits == 64 ? 24 : 11);
    target = prefix;
    auto hi = op("shr", wide, to_string(bits / 2));
    auto boxed = op("andr", select(x, bits - 1, bits - 3));
    auto lo = op("mux", boxed, narrow, select(wide, bits / 2 - 1, 0));
    auto out = op("cat", hi, lo);
    return bits == 64 ? out : bind(fresh(prefix), out);
  }
  // FType.unsafeConvert resizes the significand and rebiases the
  // exponent, preserving the special codes in the upper three bits.
  string convert(const string &x, int fromE, int fromS, int toE, int toS,
                 const string &prefix, const string &named = "") {
    if (fromE == toE && fromS == toS)
      return x;
    auto save = target;
    auto sign = prefix + "_sign", frac = prefix + "_fractIn",
         exp = prefix + "_expIn";
    target = sign;
    sign = fresh(sign);
    bind(sign, select(x, fromE + fromS));
    target = frac;
    frac = fresh(frac);
    bind(frac, select(x, fromS - 2, 0));
    target = exp;
    exp = fresh(exp);
    bind(exp, select(x, fromE + fromS - 1, fromS - 1));
    auto fract = prefix + "_fractOut", out = prefix + "_expOut";
    target = fract;
    fract = fresh(fract);
    bind(fract, op("shr", op("shl", frac, to_string(toS)), to_string(fromS)));
    auto code = out + "_expCode";
    target = code;
    code = fresh(code);
    bind(code, select(exp, fromE, fromE - 2));
    auto common = out + "_commonCase";
    target = common;
    common = fresh(common);
    auto sum = op("tail", op("add", exp, lit(1u << toE)), "1");
    bind(common, op("tail", op("sub", sum, lit(1u << fromE)), "1"));
    target = out;
    out = fresh(out);
    auto isZero = op("eq", code, zero);
    auto special = op("or", isZero, op("geq", code, lit(6)));
    auto high = op("cat", code, select(common, toE - 3, 0));
    bind(out, op("mux", special, high, select(common, toE, 0)));
    target = prefix;
    auto upper = bind(fresh(prefix + "_hi"), op("cat", sign, out));
    auto result = op("cat", upper, fract);
    if (!named.empty())
      result = bind(named, result);
    target = save;
    return result;
  }
  string truncIndex(const string &tag) {
    auto save = target;
    target += "_truncIdx";
    auto id = fresh(target);
    bind(id, select(op("or", tag, zero), 0));
    target = save;
    return id;
  }
  string unbox(const string &x, const string &tag, const string &exact = {}) {
    auto outer = target;
    auto prev = outer + "_prev";
    auto raw = unswizzle(prev + "_unswizzled", x);
    string converted;
    if (exact == "S") {
      converted = outer + "_floats_0";
      require(cls.body.back().starts_with("val " + raw + " = "),
              "invalid unswizzle result");
      cls.body.back().replace(4, raw.size(), converted);
    } else
      converted =
          convert(raw, 8, 24, 11, 53, prev + "_prev", outer + "_floats_0");
    target = prev + "_isbox";
    auto isbox = bind(target, op("andr", select(x, 64, 60)));
    target = outer;
    auto ok = bind(outer + "_oks_0", op("and", isbox, one));
    if (exact == "S") {
      convert(x, 11, 53, 8, 24, outer, outer + "_floats_1");
      return op("or", converted,
                op("mux", ok, zero, lit((7ull << 29) + (1ull << 22), 33)));
    }
    if (exact == "D")
      return op("or", x,
                op("mux", one, zero, lit((7ull << 61) + (1ull << 51), 65)));
    auto valid = op("mux", op("eq", truncIndex(tag), one), one, ok);
    auto value = op("mux", op("eq", truncIndex(tag), one), x, converted);
    auto qnan = lit((7ull << 61) + (1ull << 51), 65);
    return op("mux", valid, value, qnan);
  }
  // Chisel Cat visits the lower half before the upper half.
  string concat(const string &id, const vector<string> &items,
                bool anonymous = false) {
    auto rec = [&](auto &self, const string &name, unsigned start,
                   unsigned n) -> string {
      if (n == 1)
        return items.at(start);
      unsigned split = (n + 1) / 2;
      auto lo = self(self, name + "_lo", start + split, n - split);
      auto hi = self(self, name + "_hi", start, split);
      if (anonymous && n == items.size())
        return op("cat", hi, lo);
      auto dst = fresh(name);
      def(dst, "cat(" + hi + ", " + lo + ")");
      return dst;
    };
    return rec(rec, id, 0, items.size());
  }
  string box(const string &x, const string &tag) {
    string outer = target;
    auto bigger = outer + "_opts_bigger";
    target = bigger + "_swizzledNaN";
    vector<string> parts{lit(15),
                         op("andr", lit((1 << 20) - 1)),
                         lit(127),
                         select(x, 31),
                         lit((1 << 20) - 1),
                         select(x, 32),
                         select(x, 30, 0)};
    auto swizzled = concat(target, parts);
    target = bigger;
    auto test = op("andr", lit(7));
    // 65 ones in the recoded D container before replacing its payload.
    unsigned __int128 mask = (static_cast<unsigned __int128>(1) << 65) - 1;
    string all;
    for (; mask; mask /= 10)
      all = char('0' + mask % 10) + all;
    auto wide =
        bind(fresh(bigger), op("mux", test, swizzled, all + ".U(65.W)"));
    target = outer;
    auto narrow = bind(fresh(outer + "_opts_0"), op("or", wide, zero));
    auto selectTag = op("eq",
                        (cls.base == "IntToFPUnit" || cls.base == "FPU" ||
                         cls.base == "FDivSqrtUnit")
                            ? tag
                            : truncIndex(tag),
                        one);
    return op("mux", selectTag, x, narrow);
  }
  string sanitize(const string &x) {
    if (!ints.at("t"))
      return x;
    auto save = target;
    target += "_maskedNaN";
    auto mask = op("not", lit((1ull << 52) | (1ull << 60), 65));
    auto masked = bind(target, op("and", x, mask));
    target = save;
    auto nan = op("andr", select(x, 63, 61));
    return op("mux", nan, masked, x);
  }
  string pipeBit(Scala &s) {
    s.expect("Pipe(");
    auto valid = expr(s);
    s.expect(",");
    auto bit = expr(s);
    s.expect(",");
    int stages = numberExpr(s);
    s.expect(").bits");
    require(stages > 0 && stages < 64,
            "unsupported floating-point pipe length");
    auto name = target;
    for (int j = 0; j < stages; ++j) {
      name += "_pipe";
      def(name + "_v", "RegInit(U1, clock, reset, " + zero + ")");
      assign(name + "_v", valid);
      def(name + "_b", "Reg(U1, clock)");
      emit("when (" + valid + ") {");
      assign(name + "_b", bit);
      emit("}");
      valid = name + "_v";
      bit = name + "_b";
    }
    name += "_out";
    def(name, "Wire(Valid_U1)");
    assign(name + ".valid", valid);
    assign(name + ".bits", bit);
    return name + ".bits";
  }
  // recFNFromFN. Normalize subnormals with the same ascending priority
  // reduction used by countLeadingZeros, then splice the recoded sign,
  // exponent code and normalized fraction.
  string recoded(const string &x, int e, int sig, int subnormalBias,
                 int normalBias) {
    auto save = target, raw = target + "_rawIn";
    auto field = [&](const string &suffix, auto build) {
      target = raw + "_" + suffix;
      auto value = build();
      return bind(fresh(target), value);
    };
    auto sign = field("sign", [&] { return select(x, e + sig - 1); });
    auto exp = field("expIn", [&] { return select(x, e + sig - 2, sig - 1); });
    auto fract = field("fractIn", [&] { return select(x, sig - 2, 0); });
    auto expZero = field("isZeroExpIn", [&] { return op("eq", exp, zero); });
    auto fractZero =
        field("isZeroFractIn", [&] { return op("eq", fract, zero); });
    auto norm = field("normDist", [&] {
      vector<string> terms;
      for (int j = 0; j < sig - 1; ++j)
        terms.push_back(select(fract, j));
      auto count = lit(sig - 2);
      for (int j = 1; j < sig - 1; ++j)
        count = op("mux", terms[j], lit(sig - 2 - j), count);
      return count;
    });
    auto denorm = field("subnormFract", [&] {
      return op("shl", select(op("dshl", fract, norm), sig - 3, 0), "1");
    });
    auto adjusted = field("adjustedExp", [&] {
      auto dist = op("xor", norm, lit((1u << (e + 1)) - 1));
      auto base = op("mux", expZero, dist, exp);
      auto bias = op("mux", expZero, lit(subnormalBias), lit(normalBias));
      auto add = op("or", lit(1u << (e - 1)), bias);
      return op("tail", op("add", base, add), "1");
    });
    auto isZero =
        field("isZero", [&] { return op("and", expZero, fractZero); });
    auto special = field("isSpecial", [&] {
      return op("eq", select(adjusted, e, e - 1), lit(3));
    });
    auto out = fresh(raw);
    def(out, e == 11 ? "Wire(RawFloat_2)" : "Wire(RawFloat_3)");
    target = raw + "_out_isNaN";
    assign(out + ".isNaN", op("and", special, op("eq", fractZero, zero)));
    target = raw + "_out_isInf";
    assign(out + ".isInf", op("and", special, fractZero));
    assign(out + ".isZero", isZero);
    assign(out + ".sign", sign);
    target = raw + "_out_sExp";
    assign(out + ".sExp", op("cvt", select(adjusted, e, 0)));
    target = raw + "_out_sig";
    auto hidden = op("cat", zero, op("eq", isZero, zero));
    assign(out + ".sig", op("cat", hidden, op("mux", expZero, denorm, fract)));
    target = save;
    auto upper =
        op("mux", out + ".isZero", lit(0, 3), select(out + ".sExp", e, e - 2));
    auto nan = op("mux", out + ".isNaN", one, zero);
    auto high = op("cat", out + ".sign", op("or", upper, nan));
    auto allExp = op("cat", high, select(out + ".sExp", e - 3, 0));
    return op("cat", allExp, select(out + ".sig", sig - 2, 0));
  }
  string recode(const string &x, const string &tag) {
    Scala fp(readSource(ctx.tree.rocket / "tile/FPU.scala"));
    fp.seek("def recode(x: UInt,tag:UInt):UInt");
    fp.seek("box(t.recode(x), t, helper(x, prevT), prevT)");
    fp.seek("val boxes = floatTypes.map(t => ((BigInt(1) << maxType.ieeeWidth) "
            "- (BigInt(1) << t.ieeeWidth)).U)"
            "helper(boxes(tag) | x,maxType)");
    Scala raw(readSource(ctx.tree.hardfloat / "rawFloatFromFN.scala"));
    raw.seek("val sign = in(expWidth + sigWidth - 1) val expIn = "
             "in(expWidth+sigWidth-2,sigWidth-1)"
             "val fractIn = in(sigWidth-2,0) val isZeroExpIn = (expIn === 0.U) "
             "val isZeroFractIn = (fractIn === 0.U)"
             "val normDist = countLeadingZeros(fractIn) val subnormFract = "
             "(fractIn << normDist)(sigWidth-3,0) << 1 "
             "val adjustedExp = Mux(isZeroExpIn,normDist ^ ((BigInt(1) << "
             "(expWidth+1))-1).U,expIn) +"
             "((BigInt(1) << (expWidth-1)).U | Mux(isZeroExpIn,");
    int sub = number(raw);
    raw.expect(".U,");
    int normal = number(raw);
    raw.expect(".U)) val isZero = isZeroExpIn && isZeroFractIn val isSpecial = "
               "adjustedExp(expWidth,expWidth-1) === 3.U "
               "val out = Wire(new RawFloat(expWidth,sigWidth)) out.isNaN := "
               "isSpecial && !isZeroFractIn "
               "out.isInf := isSpecial && isZeroFractIn out.isZero := isZero "
               "out.sign := sign "
               "out.sExp := adjustedExp(expWidth,0).zext out.sig := 0.U(1.W) "
               "## !isZero ## Mux(isZeroExpIn,subnormFract,fractIn) out }");
    Scala rec(readSource(ctx.tree.hardfloat / "recFNFromFN.scala"));
    rec.seek("val rawIn = rawFloatFromFN(expWidth,sigWidth,in) rawIn.sign ##"
             "(Mux(rawIn.isZero,0.U(3.W),rawIn.sExp(expWidth,expWidth-2)) | "
             "Mux(rawIn.isNaN,1.U,0.U)) ##"
             "rawIn.sExp(expWidth-3,0) ## rawIn.sig(sigWidth-2,0)");
    auto boxes = op("mux", op("eq", rocketFP ? truncIndex(tag) : tag, one),
                    zero, lit(~uint64_t(0) << 32));
    auto input = op("or", boxes, x);
    auto wide = recoded(input, 11, 53, sub, normal);
    auto narrow = recoded(input, 8, 24, sub, normal);
    auto save = target;
    target += "_swizzledNaN";
    vector<string> parts{select(wide, 64, 61), op("andr", select(wide, 51, 32)),
                         select(wide, 59, 53), select(narrow, 31),
                         select(wide, 51, 32), select(narrow, 32),
                         select(narrow, 30, 0)};
    auto swizzle = concat(target, parts);
    target = save;
    return op("mux", op("andr", select(wide, 63, 61)), swizzle, wide);
  }
  string atom(Scala &s) {
    auto first = s.peek();
    if (rocketFP) {
      if (first == "latencyMask" || first == "pipeid" ||
          first == "useScoreboard" || first == "consistent" ||
          first == "pipes" || first == "useClockGating")
        return pipeExpr(s);
      if (first == "(" && s.take("(pipes.map(_.res."))
        return pipeResult(s);
    }
    if (first == "!" || first == "~") {
      auto unary = s.next();
      auto v = atom(s);
      return unary == "!" ? op("eq", v, zero) : op("not", v);
    }
    if (first == "true" || first == "false") {
      auto b = s.next();
      s.expect(".B");
      return flag(b == "true");
    }
    if (first == "-") {
      s.next();
      auto n = number(s);
      s.expect(".S");
      require(n > 0, "invalid negative literal");
      return "(-" + to_string(n) + ").S(" + to_string(width(n) + 1) + ".W)";
    }
    if (numeric(first)) {
      auto value = number(s);
      if (s.take(".S"))
        return "(" + to_string(value) + ").S(1.W)";
      s.expect(".U");
      if (s.take("(")) {
        auto w = numberExpr(s);
        s.expect(".W)");
        return lit(value, w);
      }
      return lit(value);
    }
    if (first == "(") {
      if (s.take("(1 << id).U"))
        return lit(1u << ints.at("id"));
      if (s.take("(nReaders == 2).B"))
        return flag(ints.at("nReaders") == 2);
      s.expect("(");
      auto v = expr(s);
      s.expect(")");
      if (s.take(".asUInt"))
        v = op("asUInt", v);
      else if (s.take(".orR"))
        v = op("orr", v);
      else if (s.take("(")) {
        int hi = numberExpr(s);
        s.expect(",");
        auto lo = numberExpr(s);
        s.expect(")");
        v = select(v, hi, lo);
      } else
        s.take(".asBool");
      return v;
    }
    if (first == "if") {
      s.expect("if(");
      auto key = s.id();
      s.expect(")");
      require(ints.at(key), "unsupported disabled option " + key);
      auto result = expr(s);
      s.expect("else false.B");
      return result;
    }
    if (first == "IsKilledByBranch") {
      s.expect((cls.base == "FDivSqrtUnit2" || cls.base == "FpPipeline")
                   ? "IsKilledByBranch(io.brupdate,"
                   : "IsKilledByBranch(io_brupdate,");
      auto flush = ref(s);
      s.expect(",");
      auto u = ref(s);
      s.expect(")");
      return killed(u, flush);
    }
    if (first == "UpdateBrMask") {
      s.expect((cls.base == "FDivSqrtUnit2" || cls.base == "FpPipeline")
                   ? "UpdateBrMask(io.brupdate,"
                   : "UpdateBrMask(io_brupdate,");
      bool wake = s.take("io_kill,") || s.take("io.kill,");
      auto u = ref(s);
      s.expect(")");
      return update(u, wake);
    }
    if (first == "unbox") {
      s.expect("unbox(");
      auto x = ref(s);
      s.expect(",");
      auto tag = ref(s);
      s.expect(",None)");
      return unbox(x, tag);
    }
    if (first == "box") {
      s.expect("box(");
      auto x = expr(s);
      s.expect(",");
      auto tag = expr(s);
      s.expect(")");
      return box(x, tag);
    }
    if (first == "sanitizeNaN") {
      s.expect("sanitizeNaN(");
      auto x = ref(s);
      s.expect(",t)");
      return sanitize(x);
    }
    if (first == "typeTag") {
      s.expect("typeTag(t).U");
      return lit(ints.at("t"));
    }
    if (first == "hardfloat") {
      return names.at(s.ref());
    }
    if (first == "Fill") {
      s.expect("Fill(");
      auto n = numberExpr(s);
      s.expect(",");
      auto bit = expr(s);
      s.expect(")");
      require(n > 0 && n < 64, "invalid Fill size");
      return op("mux", bit, lit((1ull << n) - 1, n), lit(0, n));
    }
    if (first == "maxType" && s.take("maxType.isNaN(")) {
      auto x = ref(s);
      s.expect(")");
      return op("andr", select(x, 63, 61));
    }
    if (first == "maxType") {
      s.expect("maxType.unsafeConvert(");
      auto x = ref(s);
      s.expect(",t)");
      if (ints.at("t"))
        return x;
      auto prefix = target;
      return convert(x, 11, 53, 8, 24, prefix);
    }
    if (first == "recode") {
      s.expect("recode(");
      auto x = expr(s);
      s.expect(",");
      auto tag = expr(s);
      s.expect(")");
      return recode(x, tag);
    }
    if (first == "ieee") {
      s.expect("ieee(");
      auto x = ref(s);
      s.expect(")");
      return ieee(x);
    }
    if (first == "AlignPCToBoundary") {
      s.expect("AlignPCToBoundary(");
      auto x = ref(s);
      s.expect(",");
      auto bytes = numberExpr(s);
      s.expect(")");
      return op("not", op("or", op("not", x), lit(bytes - 1)));
    }
    if (first == "MuxLookup") {
      s.expect("MuxLookup(");
      auto key = expr(s);
      s.expect(",");
      auto result = expr(s);
      s.expect(")(Seq(");
      vector<std::pair<string, string>> choices;
      do {
        auto test = expr(s);
        s.expect("->");
        auto value = expr(s);
        choices.emplace_back(test, value);
      } while (s.take(","));
      s.expect("))");
      for (auto &[test, value] : choices) {
        auto match = op("eq", test, key);
        result = op("mux", match, value, result);
      }
      return result;
    }
    if (first == "UIntToOH") {
      s.expect("UIntToOH(");
      auto x = expr(s);
      s.expect("(");
      auto hi = numberExpr(s);
      s.expect(",0))");
      return op("dshl", one, select(x, hi, 0));
    }
    if (first == "encodeVirtualAddress") {
      s.expect("encodeVirtualAddress(");
      auto base = ref(s);
      s.expect(",");
      auto addr = ref(s);
      s.expect(").asSInt");
      auto outer = target;
      auto old = names;
      names["ea"] = addr;
      names["a0"] = base;
      Scala body(vaBody);
      while (body.take("val")) {
        auto id = body.id();
        body.expect("=");
        target = outer + "_" + id;
        auto v = expr(body);
        names[id] = bind(target, v);
      }
      target = outer;
      auto encoded = expr(body);
      names = old;
      return op("asSInt", encoded);
    }
    if (first == "Mux") {
      s.expect("Mux(");
      auto cond = expr(s);
      s.expect(",");
      auto yes = expr(s);
      s.expect(",");
      auto no = expr(s);
      s.expect(")");
      return op("mux", cond, yes, no);
    }
    if (first == "Cat") {
      s.expect("Cat(");
      vector<string> parts;
      do {
        parts.push_back(expr(s));
      } while (s.take(","));
      s.expect(")");
      s.take(".asUInt");
      require(parts.size() >= 2, "malformed Cat");
      return concat(target, parts, true);
    }
    if (first == "Sext") {
      s.expect("Sext(");
      int from;
      if (s.peek() == "ImmGen")
        from = 32;
      else if (s.peek() == "imm_xprlen")
        from = ints.at("xLen");
      else if (s.peek() == "uop_pc")
        from = ints.at("vaddrBits") + 1;
      else if (s.peek() == "effective_address")
        from = ints.at("vaddrBits") + 1;
      else
        from = ints.at("immPregSz");
      auto arg = expr(s);
      s.expect(",");
      auto w = numberExpr(s);
      s.expect(")");
      return extend(arg, from, w);
    }
    if (first == "ImmGen") {
      s.expect("ImmGen(");
      auto raw = ref(s);
      s.expect(",");
      auto sel = ref(s);
      s.expect(")");
      return immGen(raw, sel);
    }
    if (first == "WrapInc") {
      s.expect("WrapInc(");
      auto x = ref(s);
      s.expect(",");
      int n = numberExpr(s);
      s.expect(")");
      require(std::has_single_bit(unsigned(n)),
              "WrapInc requires power of two");
      auto add = op("add", x, one);
      return select(op("tail", add, "1"), width(n) - 1, 0);
    }
    if (first == "rebusied") {
      s.expect("rebusied(");
      auto prs = ref(s);
      s.expect(")");
      vector<string> terms;
      for (int k = 0; k < ints.at("lsuWidth"); ++k) {
        auto r = index("io_arb_rebusys", k);
        auto enabled = op("and", r + ".valid", r + ".bits.rebusy");
        auto pred = op("eq", r + ".bits.uop.pdst", prs);
        terms.push_back(op("and", enabled, pred));
      }
      return reduce(terms);
    }
    if (first == "RegNext") {
      s.expect("RegNext(");
      auto x = expr(s);
      s.expect(")");
      auto key = fresh(target + "_REG");
      string t = "U1";
      if (target == "ll_wbarb_io_in_0_bits")
        t = "ExeUnitResp";
      else if (target == "ll_wbarb_io_in_0_bits_data" && key.ends_with("_1"))
        t = "U1";
      else if (target.ends_with("_bits_uop"))
        t = "MicroOp";
      else if (target.ends_with("_bits_data") ||
               target.ends_with("_bits_addr") || target.ends_with("_bits_asid"))
        t = "U";
      else if (target.starts_with("fast_wakeups_"))
        t = "Valid_Wakeup";
      def(key, "Reg(" + t + ", clock)");
      assign(key, x);
      return key;
    }
    return ref(s);
  }
  string expr(Scala &s, unsigned level = 0) {
    static const std::map<string_view, std::pair<unsigned, string>> operators{
        {"||", {0, "or"}},   {"&&", {1, "and"}}, {"===", {2, "eq"}},
        {"=/=", {2, "neq"}}, {"<", {3, "lt"}},   {">=", {3, "geq"}},
        {"<<", {3, "dshl"}}, {">>", {3, "shr"}}, {"+", {4, "add"}},
        {"-", {4, "sub"}},   {"|", {0, "or"}},   {"^", {1, "xor"}},
        {"&", {2, "and"}}};
    auto value = atom(s);
    while (true) {
      auto it = operators.find(s.peek());
      if (it == operators.end() || it->second.first < level)
        break;
      s.next();
      auto [prec, fn] = it->second;
      if (fn == "shr" ||
          (fn == "dshl" && (s.peek() == "log2Ceil" || s.peek() == "minXLen"))) {
        value =
            op(fn == "shr" ? "shr" : "shl", value, to_string(numberExpr(s)));
        continue;
      }
      auto rhs = expr(s, prec + 1);
      bool sign = target.ends_with("_sum") || target == "jalr_target_xlen";
      value = op(fn, value, rhs);
      if (fn == "and" && target == "jalr_target")
        value = op("asSInt", value);
      if (fn == "add" || fn == "sub") {
        value = op("tail", value, "1");
        if (sign)
          value = op("asSInt", value);
      }
    }
    return value;
  }
  // rrd_bypass_hit maps the producer vector, reduces hit flags twice,
  // then constructs Chisel's one-hot data mux. Width one elides both trees.
  void bypass(Scala &s, const string &hit, const string &data) {
    s.expect("rrd_bypass_hit(");
    auto prs = ref(s);
    s.expect(",");
    auto rdata = ref(s);
    s.expect(")");
    bool fp = cls.base == "FPExeUnit";
    unsigned n =
        fp ? ints.at("fpWidth") : ints.at("coreWidth") + ints.at("lsuWidth");
    string bypasses = fp ? "io_rrd_frf_bypasses" : "io_rrd_irf_bypasses";
    vector<string> hits, values;
    for (unsigned j = 0; j < n; ++j) {
      auto b = index(bypasses, j);
      target = "hits";
      auto match = op("eq", prs, b + ".bits.uop.pdst");
      auto name = n == 1 ? hit : fresh("hits_" + to_string(j));
      def(name, "and(" + b + ".valid, " + match + ")");
      hits.push_back(name);
    }
    target.clear();
    if (n > 1)
      bind(hit, reduce(hits));
    auto any = reduce(hits);
    auto selected = index(bypasses, 0) + ".bits.data";
    if (n > 1) {
      for (unsigned j = 0; j < n; ++j)
        values.push_back(
            op("mux", hits[j], index(bypasses, j) + ".bits.data", zero));
      auto result = reduce(values);
      selected = fresh("_WIRE");
      def(selected, "Wire(" + bits(ints.at("xLen")) + ")");
      assign(selected, result);
    }
    def(data, "mux(" + any + ", " + selected + ", " + rdata + ")");
  }
  void assertion(Scala &s) {
    target = scope;
    s.expect("assert(");
    auto cond = expr(s);
    string message;
    if (s.take(",")) {
      if (rocketFP && s.take("s")) {
        auto text = s.next();
        auto k = text.find("${pipes.map(_.lat)}");
        require(k != string::npos, "unsupported interpolated FPU assertion");
        message = ": " + text.substr(1, k - 1) + "List(";
        for (auto &pipe : pipes)
          message += (pipe.id ? ", " : string()) + to_string(pipe.lat);
        message += ")";
      } else {
        auto msg = s.next();
        message = ": " + msg.substr(1, msg.size() - 2);
      }
    }
    s.expect(")");
    auto reset = op("asUInt", "reset");
    auto active = op("eq", reset, zero);
    emit("when (" + active + ") {");
    auto fail = op("eq", cond, zero);
    emit("when (" + fail + ") {");
    auto code = (source == "functional-unit.scala" ? ctx.fn
                 : source == "fp-pipeline.scala"   ? ctx.fp
                                                   : ctx.src)
                    .lines.at(line - 1);
    require(code.find('"') == string::npos, "unsupported assertion message");
    def(fresh(qualified("printf")),
        "printf(clock, \"Assertion failed" + message + "\\n    at " + source +
            ":" + to_string(line) + " " + code + "\\n\")");
    emit("}");
    def(fresh(qualified("assert")), "assert(clock, " + cond + ", \"\")");
    emit("}");
  }
  void ready(Scala &s) {
    s.expect("get_ready_fu_types");
    s.take("()");
    unsigned n = ints.at("FC_SZ");
    def("_r_WIRE", "Wire(" + vec(n) + ")");
    for (unsigned i = 0; i < n; ++i)
      assign(index("_r_WIRE", i), zero);
    def("r", "Wire(" + vec(n) + ")");
    assign("r", "_r_WIRE");
    for (auto &[code, ready] : functions) {
      require(code < n, "invalid function code");
      emit("when (" + ready + ") {");
      assign(index("r", code), one);
      emit("}");
    }
    assign("io_ready_fu_types", "r");
  }
  void connection(Scala &s) {
    // Keep the local name for Chisel's naming scope even when an IO
    // escapes through Some(payload) under a different outer name.
    string local(s.peek());
    auto dst = ref(s);
    auto pos = dst.find_first_of(".[");
    target = flatten(qualified(local) +
                     (pos == string::npos ? "" : dst.substr(pos)));
    bool bulk = s.take("< >");
    if (!bulk)
      s.expect(":=");
    if (dst == "io_ready_fu_types") {
      ready(s);
      return;
    }
    auto src = expr(s);
    if (dst == "ll_wbarb.io.in[0].bits")
      connect("ExeUnitResp", dst, src);
    else if (dst == "io.wb[1]") {
      assign(dst + ".bits", src + ".bits");
      assign(dst + ".valid", src + ".valid");
    } else if (dst.ends_with(".viewAsSupertype"))
      connect("FPUCtrlSigs", dst.substr(0, dst.rfind('.')), src);
    else if (dst == "ifpu.io.in.bits")
      connect("IntToFPInput", dst, src);
    else if (dst == "pipe.io.req")
      connect("Valid_FuncUnitReq", dst, src);
    else if (dst == "exe_ftq_data" || dst.ends_with(".ftq_info")) {
      for (int j = 0; j < 2; ++j) {
        auto d = index(dst, j), x = index(src, j);
        if (src == "DontCare")
          emit("invalidate(FTQInfo, " + d + ")");
        else {
          string last;
          for (auto &[leaf, _] : program.bundles.at("FTQInfo").leaves) {
            auto start = leaf.starts_with(".entry.") ? 7 : 1;
            auto field = leaf.substr(0, leaf.find_first_of(".[", start));
            if (field != last)
              assign(d + field, x + field);
            last = field;
          }
        }
      }
    } else if (dst == "io_mul_resp") {
      assign(dst + ".bits", src + ".bits");
      assign(dst + ".valid", src + ".valid");
    } else if (dst.ends_with(".io.req.bits"))
      connect("FuncUnitReq", dst, src);
    else if (dst.ends_with(".io.brupdate"))
      connect("BrUpdateInfo", dst, src);
    else if (dst.ends_with(".io.enq.bits"))
      connect("ExeUnitResp", dst, src);
    else if (bulk && !dst.ends_with(".io.enq"))
      connectReadyValid(dst, src);
    else
      assign(dst, src);
  }
  void declaration(Scala &s) {
    vector<string> ids;
    if (s.take("(")) {
      do {
        ids.push_back(s.id());
      } while (s.take(","));
      s.expect(")");
    } else
      ids.push_back(s.id());
    s.expect("=");
    auto name = ids.front();
    if (s.peek() == "if") {
      auto saved = names;
      auto outer = scope;
      if (ids.size() == 1)
        scope = qualified(name);
      pending = ids;
      conditional(s);
      pending.clear();
      scope = outer;
      names = std::move(saved);
      for (auto &id : ids)
        names[id] = id;
      return;
    }
    if (ids.size() == 2) {
      bypass(s, name, ids.back());
      return;
    }
    target = qualified(name);
    bool output = true;
    if (s.take("IO(")) {
      auto t = type(s, output);
      s.expect(")");
      auto portName = name;
      if (!pending.empty()) {
        portName = pending.front();
        pending.erase(pending.begin());
      }
      port(portName, t, output);
      names[name] = portName;
      return;
    }
    names[name] = target;
    if (s.peek() == "Reg" || s.peek() == "Wire") {
      auto op = s.next();
      s.expect("(");
      auto t = type(s, output);
      s.expect(")");
      if (t.starts_with("Vec("))
        arrays.insert(target);
      def(target, op + "(" + t + (op == "Reg" ? ", clock)" : ")"));
    } else if (s.take("WireInit(")) {
      auto init = expr(s);
      s.expect(")");
      def(target, "Wire(U1)");
      assign(target, init);
    } else if (s.take("RegInit(")) {
      auto value = number(s);
      s.expect(".U(");
      auto w = numberExpr(s);
      s.expect(".W))");
      def(target,
          "RegInit(" + bits(w) + ", clock, reset, " + lit(value, w) + ")");
    } else if (s.take("Module(new")) {
      auto klass = s.ref();
      if (klass == "freechips.rocketchip.rocket.ALU") {
        klass = "RocketALU";
        s.expect("()");
      }
      if (klass == "BranchKillablePipeline") {
        s.expect("(new FuncUnitReq(dataWidth),latency)");
        klass += "_Variant2";
      } else if (klass == "tile.IntToFP") {
        s.expect("(intToFpLatency)");
        klass = "IntToFP";
      } else if (klass == "tile.FPToInt")
        klass = "FPToInt";
      else if (klass == "hardfloat.DivSqrtRecFN_small") {
        s.expect("(t.exp,t.sig,0)");
        klass = ints["t"] ? "DivSqrtRecFM_small_e11_s53"
                          : "DivSqrtRecFM_small_e8_s24";
        names[name] = target = fresh(target);
      } else if (klass == "PipelinedMulUnit")
        s.expect("(imulLatency,xLen)");
      else if (klass == "ALUUnit")
        s.expect("(dataWidth=xLen)");
      else if (klass == "IntToFPUnit")
        s.expect("(latency=intToFpLatency)");
      else if (klass == "DivUnit")
        s.expect("(xLen)");
      else if (klass == "BranchKillableQueue") {
        s.expect("(new ExeUnitResp(xLen+1), entries =");
        bool fp = s.take("dfmaLatency");
        if (!fp)
          s.expect("intToFpLatency");
        s.expect("+6)");
        klass += fp ? "_Variant5" : "_Variant4";
      }
      s.expect(")");
      instantiate(target, klass);
    } else if (s.peek() == "Pipe") {
      names[name] = pipeBit(s);
    } else if (name == "exe_imm_data") {
      s.expect("RegNext(");
      auto data = expr(s);
      s.expect(")");
      def(target, "Reg(U, clock)");
      assign(target, data);
    } else if (name == "fastWakeupLatency") {
      ints[name] = numberExpr(s);
      s.expect("require(fastWakeupLatency>=0)");
      require(ints[name] >= 0 && ints[name] <= 16,
              "unsupported FP wakeup distance");
    } else {
      auto val = expr(s);
      names[name] = bind(target, val);
    }
  }
  void conditional(Scala &s) {
    s.expect("if(");
    auto option = s.id();
    int value = ints.at(option);
    bool enabled = s.take("==") ? value == int(number(s)) : bool(value);
    s.expect(")");
    if (enabled) {
      s.expect("{");
      statements(s);
    } else
      s.skipBlock();
    if (s.take("else")) {
      if (enabled)
        s.skipBlock();
      else {
        s.expect("{");
        statements(s);
      }
    }
  }
  void statements(Scala &s) {
    while (!s.take("}")) {
      if (s.take("val"))
        declaration(s);
      else if (s.peek() == "if")
        conditional(s);
      else if (s.take("when(")) {
        target = scope;
        auto test = expr(s);
        s.expect("){");
        emit("when (" + test + ") {");
        statements(s);
        if (s.take(".otherwise {")) {
          emit("} else {");
          statements(s);
        }
        emit("}");
      } else if (s.take("atLine")) {
        line = number(s);
        assertion(s);
      } else if (s.take("fu_types += ((")) {
        unsigned code = ints.at(s.id());
        s.expect(",");
        auto ready = expr(s);
        s.expect(",");
        s.next();
        s.expect("))");
        functions.emplace_back(code, ready);
      } else if (s.take("for(t <- floatTypes){")) {
        string body;
        for (unsigned depth = 1; depth;) {
          auto tok = s.next();
          if (tok == "{")
            ++depth;
          if (tok == "}")
            --depth;
          body += tok + " ";
        }
        for (int i = 0; i < 2; ++i) {
          ints["t"] = i;
          Scala iteration(body);
          statements(iteration);
        }
      } else if (s.take("for(i <- 0 until fastWakeupLatency){")) {
        auto body = s.before("}");
        s.expect("}");
        for (int i = 0; i < ints.at("fastWakeupLatency"); ++i) {
          ints["i"] = i;
          Scala inner(body + " }");
          statements(inner);
        }
      } else if (s.take("def rrd_bypass_hit(prs:UInt,rdata:UInt):(Bool,UInt) = "
                        "{")) {
        auto v = s.take("val hits = io_rrd_irf_bypasses")
                     ? "io_rrd_irf_bypasses"
                     : "io_rrd_frf_bypasses";
        if (string(v) == "io_rrd_frf_bypasses")
          s.expect("val hits = io_rrd_frf_bypasses");
        s.expect("map { b => b.valid && prs === b.bits.uop.pdst }"
                 "(hits.reduce(_||_), Mux(hits.reduce(_||_), Mux1H(hits, " +
                 string(v) + ".map(_.bits.data)),rdata)) }");
      } else if (s.take("def encodeVirtualAddress(a0:UInt,ea:UInt) = "
                        "if(vaddrBitsExtended==vaddrBits){ea}else{")) {
        vaBody = s.before("}");
        s.expect("}");
      } else if (s.take("def rebusied(prs: UInt): Bool = {")) {
        s.expect("io_arb_rebusys.map { r => r.valid && r.bits.rebusy && "
                 "r.bits.uop.pdst === prs }.reduce(_||_) }");
      } else if (s.peek() == "Some" || s.peek() == "None" || s.peek() == "(") {
        bool grouped = s.take("(");
        do {
          if (!s.take("None")) {
            s.expect("Some(");
            auto local = s.id();
            s.expect(")");
            require(names.contains(local), "unknown optional IO " + local);
          }
        } while (s.take(","));
        if (grouped)
          s.expect(")");
        s.expect("}");
        return;
      } else
        connection(s);
    }
  }

  void functional(const Value &tile) {
    source = "functional-unit.scala";
    ints["icBlockBytes"] = tile.at("icache").at("blockBytes").asInt();
    ints["bankBytes"] = tile.at("icache").at("fetchBytes").asInt() / 2;
    port("io", cls.base == "ALUUnit" ? "Bundle_36" : "Bundle_43", true);
    Scala s(ctx.fn.text);
    s.seek("abstract class FunctionalUnit");
    s.seek("val io = IO(new Bundle");
    s.skipBlock();
    s.expect(")");
    statements(s);
    if (cls.base == "IntToFPUnit") {
      s.seek("class IntToFPUnit(latency:Int)(implicit p: Parameters)");
      s.seek("extends FunctionalUnit(dataWidth=65,needsFcsr=true) with "
             "tile.HasFPUParameters {");
      statements(s);
      finish();
      return;
    }
    if (cls.base == "FDivSqrtUnit2") {
      Scala div(readSource(ctx.tree.boom / "exu/execution-units/fdiv.scala"));
      div.seek("class FDivSqrtUnit2(implicit p:Parameters) extends "
               "FunctionalUnit(dataWidth=65,needsFcsr=true) with "
               "tile.HasFPUParameters {");
      statements(div);
      finish();
      return;
    }
    s.seek("class ALUUnit(dataWidth:Int)(implicit p:Parameters) extends "
           "FunctionalUnit(isAluUnit=true,dataWidth=dataWidth)");
    s.seek("with freechips.rocketchip.rocket.constants.ScalarOpConstants {");
    statements(s);
    finish();
  }

  // Invoke the local fuInput function with the exact FMA format or with
  // None to select by tag at run time for FPToInt.
  void fuInput(Scala body, const string &unit, const string &format) {
    scope = unit + "_io_in_bits";
    body.expect("val req=Wire(new tile.FPInput) val tag=");
    auto req = qualified("req");
    names["req"] = req;
    def(req, "Wire(FPInput)");
    names["tag"] = ref(body);
    connection(body);
    connection(body);
    for (int i = 1; i <= 3; ++i) {
      auto dst = ref(body);
      body.expect(":=unbox(");
      auto x = ref(body);
      body.expect(",");
      auto tag = ref(body);
      body.expect(",minT)");
      target = flatten(dst);
      assign(dst, unbox(x, tag, format));
    }
    auto when = [&] {
      body.expect("when(");
      target = scope;
      emit("when (" + expr(body) + ") {");
      body.expect("){");
      connection(body);
      body.expect("}");
      emit("}");
    };
    when();
    connection(body);
    connection(body);
    when();
    connection(body);
    body.expect("req }");
    connect("FPInput", unit + ".io.in.bits", req);
    scope.clear();
  }
  string classify(Scala s, const string &input, int e, int sig) {
    auto saved = names;
    names["x"] = input;
    ints["sig"] = sig;
    ints["exp"] = e;
    while (s.take("val")) {
      auto key = s.id();
      s.expect("=");
      target = "classify_out_" + key;
      auto value = expr(s);
      names[key] = bind(fresh(target), value);
    }
    s.expect("Cat(");
    target = "classify_out";
    vector<string> parts;
    do {
      parts.push_back(expr(s));
    } while (s.take(","));
    s.expect(") }");
    names = std::move(saved);
    require(parts.size() == 10, "FCLASS must produce ten bits");
    return concat(target, parts, true);
  }
  // Chisel pads the final entry of a three-format Seq to four indices.
  string selectFormat(const string &tag, const string &h, const string &s,
                      const string &d) {
    if (h.empty())
      return op("mux", op("eq", truncIndex(tag), one), d, s);
    auto a = op("mux", op("eq", tag, one), s, h);
    auto b = op("mux", op("eq", tag, lit(2)), d, a);
    return op("mux", op("eq", tag, lit(3)), d, b);
  }
  void fpToInt() {
    Scala s(readSource(ctx.tree.rocket / "tile/FPU.scala"));
    s.seek("def classify(x:UInt) = {");
    auto classifyBody = s;
    s.seek("class FPToInt(implicit p:Parameters) extends FPUModule()(p) {"
           "class Output extends Bundle {val in=new FPInput val lt=Bool() val "
           "store=Bits(fLen.W) "
           "val toint=Bits(xLen.W) val exc=Bits(FPConstants.FLAGS_SZ.W)}"
           "val io=IO(new Bundle {val in=Flipped(Valid(new FPInput)) val "
           "out=Valid(new Output)})");
    record(program, "FPToInt_Ports",
           {"flip in: Valid_FPInput", "out: Valid_Output"});
    port("io", "FPToInt_Ports", true);
    s.expect("val in=RegEnable(");
    auto data = ref(s);
    s.expect(",");
    auto valid = ref(s);
    s.expect(")");
    def("in", "Reg(FPInput, clock)");
    emit("when (" + valid + ") {");
    assign("in", data);
    emit("}");
    s.expect("val valid=RegNext(");
    def("valid", "Reg(U1, clock)");
    assign("valid", ref(s));
    s.expect(")");
    s.expect(
        "val dcmp=Module(new hardfloat.CompareRecFN(maxExpWidth,maxSigWidth))");
    instantiate("dcmp", "CompareRecFN", false);
    for (int i = 0; i < 3; ++i)
      connection(s);
    s.expect("val tag=");
    auto tag = ref(s);
    auto mapIEEE = [&](string prefix) {
      target = prefix;
      s.expect("ieee(");
      auto input = ref(s);
      s.expect(")(t.ieeeWidth-1,0))): Seq[UInt])(tag)");
      string shortValue;
      if (halfPrecision()) {
        auto h = select(ieee(input), 15, 0);
        auto pair =
            prefix == "toint_ieee" ? extend(h, 16, 32) : op("cat", h, h);
        shortValue = op("cat", pair, pair);
      }
      auto half = select(ieee(input), 31, 0);
      auto fill = op("cat", half, half);
      auto full = select(ieee(input), 63, 0);
      return selectFormat(tag, shortValue, fill, full);
    };
    s.expect(
        "val toint_ieee=(floatTypes.map(t=>if(t==FType.H) "
        "Fill(maxType.ieeeWidth/minXLen,ieee(in.in1)(15,0).sextTo(minXLen)) "
        "else Fill(maxType.ieeeWidth/t.ieeeWidth,");
    bind("toint_ieee", mapIEEE("toint_ieee"));
    s.expect("val toint=WireDefault(");
    def("toint", "Wire(U)");
    assign("toint", ref(s));
    s.expect(")");
    s.expect("val intType=WireDefault(");
    target = "intType";
    auto init = expr(s);
    s.expect(")");
    def("intType", "Wire(U1)");
    assign("intType", init);
    s.expect("io.out.bits.store:=(floatTypes.map(t=>Fill(fLen/t.ieeeWidth,");
    assign("io.out.bits.store", mapIEEE("io_out_bits_store"));
    s.expect("io.out.bits.toint:=((0 until "
             "nIntTypes).map(i=>toint((minXLen<<i)-1,0).sextTo(xLen)): "
             "Seq[UInt])(intType)");
    target = "io_out_bits_toint";
    auto low = extend(select("toint", 31, 0), 32, 64);
    auto full = select("toint", 63, 0);
    assign("io.out.bits.toint", op("mux", op("eq", "intType", one), full, low));
    connection(s);
    auto when = [&] {
      s.expect("when(");
      target.clear();
      emit("when (" + expr(s) + ") {");
      s.expect("){");
    };
    auto end = [&] {
      s.expect("}");
      emit("}");
    };
    when();
    s.expect(
        "val "
        "classify_out=(floatTypes.map(t=>t.classify(maxType.unsafeConvert(");
    auto x = ref(s);
    s.expect(",t))):Seq[UInt])(tag)");
    target = "classify_out";
    string half;
    if (halfPrecision()) {
      auto h = convert(x, 11, 53, 5, 11, "classify_out");
      half = classify(classifyBody, h, 5, 11);
    }
    auto narrow = convert(x, 11, 53, 8, 24, "classify_out");
    auto c0 = classify(classifyBody, narrow, 8, 24);
    auto c1 = classify(classifyBody, x, 11, 53);
    bind(target, selectFormat(tag, half, c0, c1));
    ints["minXLen"] = 32;
    ints["maxExpWidth"] = 11;
    ints["maxSigWidth"] = 53;
    connection(s);
    connection(s);
    end();
    when();
    connection(s);
    connection(s);
    connection(s);
    when();
    s.expect("val cvtType=in.typ.extract(log2Ceil(nIntTypes),1)");
    target = "cvtType";
    bind(target, select("in.typ", 1));
    connection(s);
    auto instance = [&](string name, string size, int w) {
      s.expect("val " + name +
               "=Module(new hardfloat.RecFNToIN(maxExpWidth,maxSigWidth," +
               size + "))");
      instantiate(name, "RecFNToIN_e11_s53_i" + to_string(w));
      for (int i = 0; i < 3; ++i)
        connection(s);
    };
    instance("conv", "xLen", 64);
    connection(s);
    connection(s);
    s.expect("for(i <- 0 until nIntTypes-1) { val w=minXLen << i when(cvtType "
             "=== i.U){");
    ints["w"] = 32;
    target.clear();
    emit("when (" + op("eq", "cvtType", zero) + ") {");
    instance("narrow", "w", 32);
    while (s.take("val")) {
      target = s.id();
      s.expect("=");
      auto value = expr(s);
      names[target] = bind(target, value);
    }
    when();
    connection(s);
    end();
    connection(s);
    end();
    s.expect("}");
    end();
    end();
    connection(s);
    connection(s);
    connection(s);
    s.expect("}");
    finish();
  }
#include "rocket_fpu.inc"
  void fpu() {
    Scala s(readSource(ctx.tree.boom / "exu/execution-units/fpu.scala"));
    s.seek("class FPU(implicit p:Parameters) extends BoomModule with "
           "tile.HasFPUParameters {"
           "val io=IO(new Bundle { val req=Flipped(new ValidIO(new FpuReq)) "
           "val resp=new ValidIO(new ExeUnitResp(65)) }) "
           "val fpu_latency=dfmaLatency");
    record(program, "FPU_Ports",
           {"flip req: Valid_FpuReq", "resp: Valid_ExeUnitResp"});
    port("io", "FPU_Ports", true);
    names["S"] = zero;
    int stages = ints.at("dfmaLatency");
    ints["fpu_latency"] = stages;
    for (auto key : {"io_req", "fp_ctrl", "fp_rm"}) {
      s.expect(string("val ") + key + "=");
      names[key] = ref(s);
    }
    s.expect("def fuInput(minT:Option[tile.FType]):tile.FPInput =");
    auto body = s;
    body.expect("{");
    s.skipBlock();
    for (string unit : {"dfma", "sfma", "fpiu"}) {
      s.expect("val " + unit + "=Module(new tile.");
      string format;
      if (s.take("FPUFMAPipe(latency=fpu_latency,t=tile.FType.")) {
        format = s.id();
        s.expect("))");
        require(format == "D" || format == "S", "unsupported FMA format");
        instantiate(unit, "FPUFMAPipe_l" + to_string(stages) +
                              (format == "D" ? "_f64" : "_f32"));
      } else {
        s.expect("FPToInt)");
        instantiate(unit, "FPToInt");
      }
      connection(s);
      s.expect(unit + ".io.in.bits := fuInput(");
      if (format.empty())
        s.expect("None)");
      else
        s.expect("Some(" + unit + ".t))");
      fuInput(body, unit, format);
    }
    s.expect("val fpiu_out=Pipe(");
    target = "fpiu_out";
    auto valid = expr(s);
    s.expect(",");
    auto bits = ref(s);
    s.expect(",fpu_latency-1)");
    auto pipe = target;
    for (int i = 1; i < stages; ++i) {
      pipe += "_pipe";
      def(pipe + "_v", "RegInit(U1, clock, reset, " + zero + ")");
      assign(pipe + "_v", valid);
      def(pipe + "_b", "Reg(Output, clock)");
      emit("when (" + valid + ") {");
      assign(pipe + "_b", bits);
      emit("}");
      valid = pipe + "_v";
      bits = pipe + "_b";
    }
    def(target, "Wire(Valid_Output)");
    assign(target + ".valid", valid);
    assign(target + ".bits", bits);
    s.expect("val fpiu_result=Wire(new tile.FPResult)");
    def("fpiu_result", "Wire(FPResult)");
    connection(s);
    connection(s);
    s.expect("val fpmu=Module(new tile.FPToFP(fpu_latency))");
    instantiate("fpmu", "FPToFP");
    connection(s);
    s.expect("fpmu.io.in.bits :=");
    connect("FPInput", "fpmu.io.in.bits", ref(s));
    connection(s);
    s.expect("val fpmu_double=");
    target = "fpmu_double";
    names[target] = pipeBit(s);
    connection(s);
    while (s.take("val")) {
      target = s.id();
      s.expect("=");
      auto rhs = expr(s);
      names[target] = bind(target, rhs);
    }
    s.expect("io.resp.bits.uop:=DontCare");
    emit("invalidate(MicroOp, io.resp.bits.uop)");
    while (!s.take("}"))
      connection(s);
    finish();
  }
  void fpPipeline() {
    source = "fp-pipeline.scala";
    port("io", "Bundle_73", true);
    Scala s(ctx.fp.text);
    s.seek("class FpPipeline(implicit p:Parameters) extends BoomModule with "
           "tile.HasFPUParameters {"
           "val fpIssueParams = issueParams.find(_.iqType==IQ_FP).get val "
           "dispatchWidth=fpIssueParams.dispatchWidth "
           "val numLlPorts=lsuWidth val "
           "numWakeupPorts=fpIssueParams.issueWidth+numLlPorts "
           "val fpPregSz=log2Ceil(numFpPhysRegs)");
    unsigned wakeups = ints.at("lsuWidth") + ints.at("fpWidth");
    for (const auto &params : ctx.core.at("issueParams").items)
      if (params.at("iqType").asInt() == 3)
        ints["dispatchWidth"] = params.at("dispatchWidth").asInt();
    ints["numWakeupPorts"] = wakeups;
    require(ctx.core.at("numFrfReadPorts").asInt() >= 3,
            "too few FP read ports");
    s.seek("val exe_units: Seq[FPExeUnit] = (0 until fpWidth) map { w =>"
           " Module(new FPExeUnit(hasFDiv=usingFDivSqrt && "
           "(w==fpWidth-1),hasFpiu=(w==fpWidth-1)))"
           ".suggestName(s");
    auto exe = s.next();
    s.expect(") }");
    require(exe.starts_with("\"") && exe.ends_with("${w}\""),
            "unsupported FP suggested name");
    auto unit = exe.substr(1, exe.size() - 6) + "0";
    instantiate(unit, "FPExeUnit");
    names["exe_units"] = names["eu"] = names["fpiu_unit"] = unit;
    s.expect("require(numFrfReadPorts>=3) val numFrfLogicalReadPorts=fpWidth*3 "
             "val numFrfWritePorts=fpWidth+lsuWidth val "
             "issue_unit=IssueUnit(fpIssueParams,numWakeupPorts,false,false)"
             "issue_unit.suggestName(");
    auto issue = s.next();
    s.expect(")");
    issue = issue.substr(1, issue.size() - 2);
    names["issue_unit"] = issue;
    instantiate(issue, "IssueUnitCollapsing");
    connection(s);
    connection(s);
    s.expect(
        "val fregfileBankedWriteArray = Seq.fill(numFrfWritePorts){None}"
        "val fregfile = Module(new "
        "BankedRF(UInt((fLen+1).W),numFrfBanks,numFrfLogicalReadPorts,"
        "numFpPhysRegs,numFrfLogicalReadPorts,numFrfReadPorts,numFrfWritePorts,"
        "fregfileBankedWriteArray,\"Floating Point\"))");
    instantiate("fregfile", "BankedRF");
    s.expect("val");
    declaration(s);
    s.expect("val");
    declaration(s);
    connection(s);
    s.expect("val iss_uops=issue_unit.io.iss_uops");
    connection(s);
    connection(s);
    connection(s);
    s.expect("issue_unit.io.squash_grant:=exe_units.map(_.io_squash_iss)."
             "reduce(_||_)");
    assign(issue + ".io.squash_grant", unit + ".io_squash_iss");
    s.expect("for(w <- 0 until dispatchWidth){ issue_unit.io.dis_uops(w) <> "
             "io.dis_uops(w) }");
    for (int i = 0; i < ints.at("dispatchWidth"); ++i)
      assign(index(issue + ".io.dis_uops", i), index("io.dis_uops", i));
    s.expect("for(i <- 0 until issue_unit.issueWidth){ var "
             "fu_types=exe_units(i).io_ready_fu_types"
             " issue_unit.io.fu_types(i):=fu_types } "
             "issue_unit.io.wakeup_ports:=fp_wakeups");
    for (int i = 0; i < ints.at("FC_SZ"); ++i)
      assign(index(issue + ".io.fu_types[0]", i),
             index(unit + ".io_ready_fu_types", i));
    for (unsigned i = 0; i < wakeups; ++i)
      connect("Valid_Wakeup", index(issue + ".io.wakeup_ports", i),
              index("fp_wakeups", i));
    connection(s);
    connection(s);
    connection(s);
    s.expect("issue_unit.io.iss_uops zip exe_units map { case(i,u)=> "
             "u.io_iss_uop:=i }");
    connect("Valid_MicroOp", unit + ".io_iss_uop", issue + ".io.iss_uops[0]");
    s.expect("var rd_idx=0 for(unit <- exe_units){ for(i <- 0 until");
    unsigned n = number(s);
    s.expect("){ fregfile.io.arb_read_reqs(rd_idx) <> unit.io_arb_frf_reqs(i) "
             "rd_idx += 1 } }"
             "require(rd_idx==numFrfLogicalReadPorts)");
    require(n == 3, "inconsistent FP arbiter port count");
    for (unsigned i = 0; i < n; ++i)
      assign(index("fregfile.io.arb_read_reqs", i),
             index(unit + ".io_arb_frf_reqs", i));
    s.expect("rd_idx=0 for(unit <- exe_units){ unit.io_rrd_frf_bypasses := "
             "fp_bypasses for(i <- 0 until");
    auto m = number(s);
    s.expect("){unit.io_rrd_frf_resps(i):=fregfile.io.rrd_read_resps(rd_idx) "
             "rd_idx += 1 } }"
             "require(rd_idx==numFrfLogicalReadPorts) "
             "exe_units.map(_.io_brupdate := io.brupdate)");
    require(n == m, "inconsistent FP response port count");
    connect("Valid_ExeUnitResp", unit + ".io_rrd_frf_bypasses[0]",
            "fp_bypasses[0]");
    for (unsigned i = 0; i < n; ++i)
      assign(index(unit + ".io_rrd_frf_resps", i),
             index("fregfile.io.rrd_read_resps", i));
    connect("BrUpdateInfo", unit + ".io_brupdate", "io.brupdate");
    s.expect("val ll_wbarb=Module(new Arbiter(new ExeUnitResp(fLen+1),1+1+1))");
    instantiate("ll_wbarb", "Arbiter3_ExeUnitResp");
    connection(s);
    connection(s);
    connection(s);
    s.expect(
        "val ifpu_resp=io.from_int ll_wbarb.io.in(1)<>ifpu_resp"
        " ll_wbarb.io.in(2)<>exe_units.find(_.hasFDiv).get.io_fdiv_resp.get");
    names["ifpu_resp"] = "io.from_int";
    assign("ll_wbarb.io.in[1]", "io.from_int");
    assign("ll_wbarb.io.in[2]", unit + ".io_fdiv_resp");
    connection(s);
    connection(s);
    connection(s);
    s.expect("atLine");
    line = number(s);
    assertion(s);
    s.expect("when(");
    emit("when (" + ref(s) + ") {");
    s.expect("){atLine");
    line = number(s);
    assertion(s);
    s.expect("}");
    emit("}");
    s.expect("var w_cnt=1 for(i <- 1 until lsuWidth)");
    s.skipBlock();
    ints["w_cnt"] = 1;
    s.expect("for(eu <- exe_units){");
    connection(s);
    connection(s);
    connection(s);
    s.expect("w_cnt += 1 } for(w <- 0 until fpWidth){");
    ints["w"] = 0;
    connection(s);
    connection(s);
    s.expect("} require(w_cnt == fregfile.io.write_ports.length) val fpiu_unit "
             "= exe_units.find(_.hasFpiu).get");
    connection(s);
    connection(s);
    s.expect("var idx=0 for(w <- 0 until fpWidth){");
    ints["idx"] = 0;
    connection(s);
    connection(s);
    s.expect("idx += 1 }");
    ints["idx"] = 1;
    while (s.peek() != "idx")
      connection(s);
    s.expect("idx += 1 for(i <- 1 until lsuWidth)");
    s.skipBlock();
    s.expect(
        "require(idx==numWakeupPorts) exe_units.map(_.io_fcsr_rm:=io.fcsr_rm)"
        "exe_units.map(_.io_status:=io.status) for(w <- 0 until "
        "exe_units.length){ exe_units(w).io_kill:=io.flush_pipeline }");
    assign(unit + ".io_fcsr_rm", "io.fcsr_rm");
    connect("MStatus", unit + ".io_status", "io.status");
    assign(unit + ".io_kill", "io.flush_pipeline");
    finish();
  }
  void execute() {
    auto decl = ctx.units;
    decl.seek("class " + cls.base + "(");
    decl.seek("extends ExecutionUnit(");
    decl.next();
    decl.expect(")");
    vector<string> traits;
    while (decl.take("with"))
      traits.push_back(decl.ref());
    decl.expect("{");
    if (decl.take("def nReaders ="))
      ints["nReaders"] = number(decl);

    auto parent = ctx.units;
    parent.seek("abstract class ExecutionUnit");
    parent.seek("def get_ready_fu_types(): Vec[Bool] = {"
                "val r = WireInit(VecInit(Seq.fill(FC_SZ){false.B}))"
                "fu_types.map { case(code,ready,_) => { when(ready){ r(code) "
                ":= true.B } } } r }");
    string first = parent.before("override def toString");
    parent.seek("override def toString =");
    parent.skipBlock();
    Scala io(first + " }");
    statements(io);
    statements(parent);
    for (auto &t : traits) {
      if (t == "MemoryOpConstants" || t == "tile.HasFPUParameters")
        continue;
      auto body = ctx.units;
      body.seek("trait " + t + " { this: ExecutionUnit =>");
      body.take("def nReaders:Int");
      statements(body);
    }
    statements(decl);
    finish();
  }
};
} // namespace
void buildFloatUnits(Program &p, const Tree &tree, const Value &core) {
  if (core.type == "RocketCoreParams" || core.type == "ShuttleCoreParams" ||
      tree.boom.filename() == "v3") {
    Context ctx(tree, core, Context::FloatingPoint{});
    Engine(p, ctx, "FPToInt").fpToInt();
    if (core.type == "RocketCoreParams")
      Engine(p, ctx, "FPU").rocketFpu();
    return;
  }
  Context ctx(tree, core);
  Engine(p, ctx, "FPU").fpu();
  Engine(p, ctx, "FPToInt").fpToInt();
}
void executionClasses(std::set<string> &keys, const Boundary &) {
  keys.insert("PTW");
  keys.insert("NBDTLB");
  keys.insert("ITLB");
  keys.insert("ICache");
  keys.insert("MulDiv");
  for (unsigned i = 0; i < 3; ++i)
    keys.insert(variant("ALUExeUnit", i));
  for (unsigned i = 0; i < 2; ++i)
    keys.insert(variant("MemExeUnit", i));
  keys.insert("IntToFPUnit");
  keys.insert("FDivSqrtUnit2");
  keys.insert("FPExeUnit");
  keys.insert("FpPipeline");
  keys.insert("UniqueExeUnit");
  keys.insert("ALUUnit");
}
// The expression evaluator and the shared floating-point lowerer use the
// same Chisel names, including counters for repeated calls in a nested Mux.
string emitCoreFloat(Module &parent, const Tree &tree, const Value &core,
                     std::map<string, unsigned> &names, const string &scope,
                     const string &op, const string &data, const string &tag,
                     const string &format) {
  Context ctx(tree, core, Context::FloatingPoint{});
  Engine converter(parent, ctx);
  converter.target = scope;
  converter.serial.swap(names);
  string result;
  if (op == "box")
    result = converter.box(data, tag);
  else if (op == "recode")
    result = converter.recode(data, tag);
  else if (op == "unbox")
    result = converter.unbox(data, tag, format);
  else if (op == "sanitizeNaN") {
    converter.ints["t"] = format == "D";
    result = converter.sanitize(data);
  } else
    require(false, "unsupported FP operator " + op);
  converter.serial.swap(names);
  return result;
}
string emitCoreIeee(Module &parent, const Tree &tree, const Value &core,
                    const string &scope, const string &x) {
  Context ctx(tree, core, Context::FloatingPoint{});
  Engine converter(parent, ctx);
  converter.target = scope;
  return converter.ieee(x);
}
void buildExecution(Program &p, const Tree &tree, const Boundary &boundary,
                    const Value &tile) {
  Context ctx(tree, tile.at("core"));
  buildICache(p, tree, boundary, tile);
  buildPTW(p, tree, boundary, tile);
  buildNBDTLB(p, tree, boundary, tile);
  buildITLB(p, tree, boundary, tile);
  buildDivider(p, tree, ctx.core);
  for (auto name : {"ALUUnit", "IntToFPUnit", "FDivSqrtUnit2"})
    Engine(p, ctx, name).functional(tile);
  Scala core(readSource(tree.boom / "exu/core.scala"));
  core.seek("val mem_exe_units: Seq[MemExeUnit] = (0 until memWidth) map { w =>"
            "Module(new MemExeUnit(hasAGen = w >= "
            "(memWidth-lsuWidth),hasDGen=true))");
  for (int w = 0; w < ctx.sizes.at("memWidth"); ++w) {
    Engine unit(p, ctx, "MemExeUnit", w);
    unit.ints["hasAGen"] =
        w >= ctx.sizes.at("memWidth") - ctx.sizes.at("lsuWidth");
    unit.ints["hasDGen"] = true;
    unit.execute();
  }
  core.seek("Module(new UniqueExeUnit(");
  Engine unique(p, ctx, "UniqueExeUnit");
  do {
    auto feature = core.id();
    core.expect("=");
    if (core.take("usingRoCC"))
      unique.ints[feature] = 0;
    else if (core.take("true"))
      unique.ints[feature] = 1;
    else {
      core.expect("false");
      unique.ints[feature] = 0;
    }
  } while (core.take(","));
  core.expect("))");
  unique.execute();
  Scala fp(readSource(tree.boom / "exu/fp-pipeline.scala"));
  fp.seek("val exe_units: Seq[FPExeUnit] = (0 until fpWidth) map { w =>"
          " Module(new FPExeUnit(hasFDiv=usingFDivSqrt && "
          "(w==fpWidth-1),hasFpiu=(w==fpWidth-1)))");
  Engine floatUnit(p, ctx, "FPExeUnit");
  floatUnit.ints["hasFDiv"] = ctx.core.at("fpu").at("divSqrt").asBool();
  floatUnit.ints["hasFpiu"] = true;
  floatUnit.execute();
  Engine(p, ctx, "FpPipeline").fpPipeline();
  core.seek("val alu_exe_units: Seq[ALUExeUnit] = (0 until aluWidth) map { w "
            "=> Module(new ALUExeUnit(id=w))");
  for (int w = 0; w < ctx.sizes.at("aluWidth"); ++w)
    Engine(p, ctx, "ALUExeUnit", w).execute();
}
} // namespace native::upstream
