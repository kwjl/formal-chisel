#include "fp.h"
#include <bit>
#include <map>

// Evaluate a subset of HardFloat's parameterized modules. Constructor
// arguments and field widths are Scala Ints, while the signal expressions
// produce Chisel operations. The two scopes deliberately remain separate.
namespace native::upstream {
namespace {
using Args = std::map<string, int>;
struct Format {
  int exp, sig;
};
vector<Format> formats(const Value &core) {
  const auto &f = core.at("fpu");
  require(f.at("divSqrt").asBool() && f.at("minFLen").asInt() == 32 &&
              f.at("fLen").asInt() == 64,
          "unsupported linked FPU formats");
  return {{8, 24}, {11, 53}};
}
int atom(Scala &s, const Args &args);
int integer(Scala &s, const Args &args) {
  int64_t v = atom(s, args);
  while (s.peek() == "+" || s.peek() == "-") {
    auto op = s.next();
    int rhs = atom(s, args);
    v += op == "+" ? rhs : -int64_t(rhs);
    require(v >= -65536 && v <= 65536, "HardFloat width expression overflow");
  }
  return int(v);
}
int atom(Scala &s, const Args &args) {
  if (s.take("min(")) {
    int left = integer(s, args);
    s.expect(",");
    int right = integer(s, args);
    s.expect(")");
    return std::min(left, right);
  }
  if (s.take("log2Ceil(") || s.take("log2Up(")) {
    auto n = integer(s, args);
    s.expect(")");
    require(n > 0, "log2Ceil requires a positive width");
    return std::bit_width(unsigned(n - 1));
  }
  if (s.take("(")) {
    int v = integer(s, args);
    s.expect(")");
    return v;
  }
  auto id = s.next();
  if (s.peek() == "." && args.contains(id + ".getWidth")) {
    s.expect(".getWidth");
    id += ".getWidth";
  }
  if (args.contains(id))
    return args.at(id);
  require(!id.empty() && id.size() < 6 &&
              id.find_first_not_of("0123456789") == string::npos,
          "unknown HardFloat Int " + id);
  return std::stoi(id);
}

struct Sources {
  const Tree &tree;
  string common, decode;
  explicit Sources(const Tree &t)
      : tree(t), common(readSource(tree.hardfloat / "common.scala")),
        decode(readSource(tree.hardfloat / "rawFloatFromRecFN.scala")) {}
  Scala module(const string &type) const {
    string unit = type.starts_with("MulAdd")    ? "MulAddRecFN"
                  : type.starts_with("DivSqrt") ? "DivSqrtRecFN_small"
                  : type.starts_with("Round")   ? "RoundAnyRawFNToRecFN"
                                                : type;
    Scala s(readSource(tree.hardfloat / (unit + ".scala")));
    s.seek("class " + type + "(");
    return s;
  }
};

struct Signature {
  Scala s;
  Args args;
  bool clocked;
  string name;
  Signature(const Sources &src, const string &type, const vector<int> &values)
      : s(src.module(type)), name(type) {
    for (size_t i = 0; i < values.size(); ++i) {
      if (i)
        s.expect(",");
      require(args.emplace(s.id(), values[i]).second,
              "duplicate HardFloat parameter");
      s.expect(":Int");
    }
    s.expect(") extends");
    s.take("chisel3.");
    clocked = s.take("Module");
    if (!clocked)
      s.expect("RawModule");
    s.expect("{");
    if (s.take("override def desiredName = s")) {
      auto text = s.next();
      require(text.starts_with('"') && text.ends_with('"'),
              "invalid desiredName");
      name = text.substr(1, text.size() - 2);
      for (const auto &[k, v] : args) {
        string field = "${" + k + "}";
        if (auto at = name.find(field); at != string::npos)
          name.replace(at, field.size(), to_string(v));
      }
      program_detail::name(name);
    }
  }
};

string dataType(Scala &s, const Args &args) {
  if (s.take("Bool()"))
    return "U1";
  bool sign = s.take("SInt");
  if (!sign && !s.take("UInt"))
    s.expect("Bits");
  s.expect("(");
  int width = integer(s, args);
  s.expect(".W)");
  require(width > 0 && width < 65536, "invalid field width");
  return (sign ? "S" : "U") + to_string(width);
}
string rawType(Program &p, const Sources &src, Format f) {
  string id = "NativeRawFloat_" + to_string(f.exp) + "_" + to_string(f.sig);
  if (!p.bundles.contains(id)) {
    Scala s(src.common);
    s.seek(
        "class RawFloat(val expWidth:Int,val sigWidth:Int) extends Bundle {");
    vector<string> fields;
    while (!s.take("}")) {
      s.expect("val");
      auto field = s.id();
      s.expect(":");
      s.id();
      s.expect("=");
      fields.push_back(field + ": " +
                       dataType(s, {{"expWidth", f.exp}, {"sigWidth", f.sig}}));
    }
    record(p, id, fields);
  }
  return id;
}

string compactName(string ref) {
  std::replace(ref.begin(), ref.end(), '.', '_');
  return ref;
}
// Prefixing and naming follow Chisel's source bindings. Keep source order
// for noncommutative primitives and when expanding subroutine calls.
struct Expr {
  Module &m;
  Scala &s;
  Args args;
  std::map<string, string> names;
  string prefix;
  unsigned count = 0;
  string temp(const string &rhs) {
    auto n = numbered(prefix.empty() ? "_T" : "_" + prefix + "_T", count++);
    m.def(n, rhs);
    return n;
  }
  void bind(const string &id, const string &target) {
    prefix = target;
    count = 0;
    auto value = expression();
    if (count && value == numbered("_" + prefix + "_T", count - 1)) {
      auto &line = m.cls.body.back();
      require(line.starts_with("val " + value + " = "),
              "unexpected Chisel val name");
      line.replace(4, value.size(), target);
      value = target;
    }
    names[id] = value;
  }
  string ref(const string &id) const {
    if (names.contains(id))
      return names.at(id);
    return id;
  }
  string uintLiteral(uint64_t v) {
    return to_string(v) + ".U(" +
           to_string(std::max(1, int(std::bit_width(v)))) + ".W)";
  }
  string term() {
    if (args.contains("intWidth")) {
      if (s.take("intWidth.U"))
        return uintLiteral(args.at("intWidth"));
      if (s.take("(intWidth -")) {
        int offset = atom(s, args);
        s.expect(").U");
        require(offset <= args.at("intWidth"), "negative UInt literal");
        return uintLiteral(args.at("intWidth") - offset);
      }
      bool subtract = s.take("((BigInt(1)<<");
      if (subtract || s.take("(BigInt(1)<<")) {
        int shift = atom(s, args);
        require(shift >= 0 && shift < 64, "unsupported BigInt shift");
        if (subtract)
          s.expect(") - 1");
        s.expect(").U");
        return uintLiteral((uint64_t{1} << shift) - subtract);
      }
    }
    if (s.take("~"))
      return temp("not(" + term() + ")");
    if (s.take("-")) {
      auto sub = temp("sub(0.U(1.W), " + term() + ")");
      return temp("tail(" + sub + ", 1)");
    }
    if (s.take("Mux(")) {
      auto cond = expression();
      s.expect(",");
      auto a = expression();
      s.expect(",");
      auto b = expression();
      s.expect(")");
      return temp("mux(" + cond + ", " + a + ", " + b + ")");
    }
    if (s.take("countLeadingZeros(")) {
      auto in = expression();
      s.expect(")");
      unsigned width = args.at("extIntWidth");
      require(width > 1 && width <= 128, "unsupported integer conversion");
      vector<string> lanes;
      for (unsigned i = 0; i < width; i++)
        lanes.push_back(temp("bits(" + in + ", " + to_string(i) + ", " +
                             to_string(i) + ")"));
      auto uint = [](unsigned n) {
        return to_string(n) + ".U(" +
               to_string(std::max(1, int(std::bit_width(n)))) + ".W)";
      };
      auto result = uint(width - 1);
      for (unsigned i = 1; i < width; i++)
        result = temp("mux(" + lanes[i] + ", " + uint(width - 1 - i) + ", " +
                      result + ")");
      return result;
    }
    if (s.take("!"))
      return temp("eq(" + term() + ", 0.U(1.W))");
    if (s.take("(")) {
      auto x = expression();
      s.expect(")");
      return select(x);
    }
    if (s.take("false.B"))
      return "0.U(1.W)";
    if (s.take("true.B"))
      return "1.U(1.W)";
    if (!s.peek().empty() &&
        std::isdigit(static_cast<unsigned char>(s.peek().front()))) {
      unsigned val = atom(s, args);
      s.expect(".U");
      int w = std::max(1, int(std::bit_width(val)));
      if (s.take("(")) {
        w = integer(s, args);
        s.expect(".W)");
      }
      return to_string(val) + ".U(" + to_string(w) + ".W)";
    }
    if (s.take("isSigNaNRawFloat(")) {
      auto group = ref(s.ref());
      s.expect(")");
      auto sig = args.at("sigWidth");
      auto bit = temp("bits(" + group + ".sig, " + to_string(sig - 2) + ", " +
                      to_string(sig - 2) + ")");
      auto inv = temp("eq(" + bit + ", 0.U(1.W))");
      return temp("and(" + group + ".isNaN, " + inv + ")");
    }
    auto id = ref(s.id());
    return select(id);
  }
  string select(string id) {
    while (s.take(".")) {
      auto field = s.id();
      if (field == "asUInt")
        continue;
      if (field == "andR" || field == "orR")
        return temp(string(field == "andR" ? "andr(" : "orr(") + id + ")");
      if (field == "zext")
        return temp("cvt(" + id + ")");
      id += "." + field;
    }
    if (s.take("(")) {
      int hi = integer(s, args), lo = hi;
      if (s.take(","))
        lo = integer(s, args);
      s.expect(")");
      require(hi >= lo && lo >= 0, "invalid slice");
      auto slice = temp("bits(" + id + ", " + to_string(hi) + ", " +
                        to_string(lo) + ")");
      if (s.take(".andR"))
        return temp("andr(" + slice + ")");
      if (s.take(".orR"))
        return temp("orr(" + slice + ")");
      return slice;
    }
    return id;
  }
  string expression(int min = 1) {
    static const std::map<string_view, std::pair<int, string>> ops = {
        {"||", {1, "or"}},  {"|", {1, "or"}},   {"^", {2, "xor"}},
        {"&&", {3, "and"}}, {"&", {3, "and"}},  {"===", {4, "eq"}},
        {"<", {5, "lt"}},   {">=", {5, "geq"}}, {"<<", {5, "dshl"}},
        {">>", {5, "shr"}}, {"+", {6, "add"}},  {"*", {7, "mul"}},
        {"##", {8, "cat"}}};
    auto val = term();
    while (ops.contains(s.peek())) {
      auto [prec, op] = ops.at(s.peek());
      if (prec < min)
        break;
      s.next();
      if (op == "shr") {
        int shift = atom(s, args);
        require(shift >= 0, "negative right shift");
        val = temp("shr(" + val + ", " + to_string(shift) + ")");
        continue;
      }
      if (op == "dshl" && s.take("(t.")) {
        s.expect("sig + t.exp");
        auto shift = args.at("sigWidth") + args.at("expWidth");
        if (s.take("- 1"))
          --shift;
        s.expect(")");
        val = temp("shl(" + val + ", " + to_string(shift) + ")");
        continue;
      }
      bool truncate = op == "add" && !s.take("&");
      auto rhs = expression(prec + 1);
      val = temp(op + "(" + val + ", " + rhs + ")");
      if (truncate)
        val = temp("tail(" + val + ", 1)");
    }
    return val;
  }
};

string raw(Module &m, const Sources &src, Format f, const string &input,
           const string &prefix, bool bind, const string &signedIn = {}) {
  Scala s(signedIn.empty()
              ? src.decode
              : readSource(src.tree.hardfloat / "rawFloatFromIN.scala"));
  if (signedIn.empty())
    s.seek("def apply(expWidth:Int,sigWidth:Int,in:Bits):RawFloat = {");
  else {
    s.seek("def apply(signedIn:Bool,in:Bits):RawFloat = { val expWidth = "
           "log2Up(in.getWidth)+1 val extIntWidth = 1<<(expWidth-1)");
    Scala util(readSource(src.tree.hardfloat / "primitives.scala"));
    util.seek("object countLeadingZeros { def apply(in:UInt): UInt = "
              "PriorityEncoder(in.asBools.reverse) }");
  }
  Expr e{m, s, {{"expWidth", f.exp}, {"sigWidth", f.sig}}, {{"in", input}}, ""};
  if (!signedIn.empty()) {
    e.args["extIntWidth"] = 1 << (f.exp - 1);
    e.args["in.getWidth"] = f.sig;
    e.names["signedIn"] = signedIn;
  }
  string result;
  while (s.take("val")) {
    auto id = s.id();
    s.expect("=");
    if (s.take("Wire(new RawFloat(expWidth,")) {
      s.expect(signedIn.empty() ? "sigWidth))" : "in.getWidth))");
      result = bind ? prefix : prefix + "_" + id;
      m.def(result, "Wire(" + rawType(m.program, src, f) + ")");
      e.names[id] = result;
    } else
      e.bind(id, prefix + "_" + id);
  }
  require(!result.empty(), "missing rawFloatFromRecFN return wire");
  for (;;) {
    auto name = s.id();
    require(e.ref(name) == result, "unknown RawFloat destination");
    if (s.take("}"))
      break;
    s.expect(".");
    auto field = s.id();
    s.expect(":=");
    e.prefix = prefix + "_" + name + "_" + field;
    e.count = 0;
    auto rhs = e.expression();
    m.assign(result + "." + field, rhs);
  }
  return result;
}

void compile(Program &p, const Sources &src, const string &type,
             const vector<int> &params) {
  Signature sig(src, type, params);
  auto &s = sig.s;
  auto args = sig.args;
  if (type == "RecFNToRecFN")
    args["sigWidth"] = args.at("inSigWidth");
  vector<string> fields;
  s.expect("val io = IO(new Bundle {");
  while (s.take("val")) {
    auto key = s.id();
    s.expect("=");
    string flip;
    if (s.take("Input"))
      flip = "flip ";
    else
      s.expect("Output");
    s.expect("(");
    string t;
    if (s.take("new RawFloat(")) {
      auto exp = integer(s, args);
      s.expect(",");
      auto bits = integer(s, args);
      s.expect(")");
      t = rawType(p, src, {exp, bits});
    } else
      t = dataType(s, args);
    s.expect(")");
    fields.push_back(flip + key + ": " + t);
  }
  s.expect("})");
  auto io = sig.name + "_Ports";
  record(p, io, fields);
  Module m(p, sig.name, sig.name, "io", io, sig.clocked, false, true);
  Expr e{m, s, args, {}, ""};
  if (type == "RecFNToIN") {
    Scala constants(src.common);
    for (string mode :
         {"near_even", "minMag", "min", "max", "near_maxMag", "odd"}) {
      string key = "round_" + mode;
      constants.seek("def " + key + " =");
      auto lit = constants.next();
      require(lit.size() == 6 && lit.starts_with("\"b") && lit.ends_with('"') &&
                  lit.substr(2, 3).find_first_not_of("01") == string::npos,
              "expected three-bit rounding mode");
      constants.expect(".U(3.W)");
      e.names[key] =
          to_string(std::stoi(lit.substr(2, 3), nullptr, 2)) + ".U(3.W)";
    }
  }
  bool branch = false;
  while (!s.take("}")) {
    if (s.take("if")) {
      s.expect("((inExpWidth == outExpWidth) && (inSigWidth <= outSigWidth))");
      require(args.at("inExpWidth") != args.at("outExpWidth") ||
                  args.at("inSigWidth") > args.at("outSigWidth"),
              "unsupported widening conversion");
      s.skipBlock();
      s.expect("else {");
      branch = true;
      continue;
    }
    bool decl = s.take("val");
    auto dst = s.ref();
    s.expect(decl ? "=" : ":=");
    if (decl && s.take("Module(new")) {
      auto cls = s.id();
      s.expect("(");
      vector<int> params;
      do {
        if (s.take("flRoundOpt_sigMSBitAlwaysZero")) {
          if (type == "INToRecFN")
            s.expect("| flRoundOpt_neverUnderflows");
          params.push_back(type == "INToRecFN" ? 5 : 1);
        } else if (s.take("intAsRawFloat.expWidth"))
          params.push_back(args.at("intExpWidth"));
        else
          params.push_back(integer(s, args));
      } while (s.take(","));
      s.expect("))");
      Signature child(src, cls, params);
      // desiredName omits options. The linked arithmetic is specialized
      // for exactly one choice per caller, even at identical widths.
      int expected = type == "INToRecFN" ? 5 : type == "RecFNToRecFN" ? 1 : 0;
      require(child.args.at("options") == expected,
              "unsupported HardFloat child options in " + type);
      m.instantiate(dst, child.name, child.clocked);
    } else if (decl && s.take("rawFloatFromIN(")) {
      auto sign = s.ref();
      s.expect(",");
      auto input = s.ref();
      s.expect(")");
      int width = args.at("intWidth");
      int exp = std::bit_width(unsigned(width - 1)) + 1;
      args["intExpWidth"] = exp;
      e.names[dst] = raw(m, src, {exp, width}, input, dst, true, sign);
    } else if (s.take("rawFloatFromRecFN(")) {
      auto exp = integer(s, args);
      s.expect(",");
      auto bits = integer(s, args);
      s.expect(",");
      auto input = s.ref();
      s.expect(")");
      auto result = raw(m, src, {exp, bits}, input, compactName(dst), decl);
      if (decl)
        e.names[dst] = result;
      else
        m.connect(rawType(p, src, {exp, bits}), dst, result);
    } else if (decl)
      e.bind(dst, dst);
    else {
      e.prefix = compactName(dst);
      e.count = 0;
      auto rhs = e.expression();
      if (dst.ends_with(".io.in"))
        m.connect("RawFloat", dst, rhs);
      else
        m.assign(dst, rhs);
    }
    s.take(";");
  }
  if (branch)
    s.expect("}");
}

// A chisel3.util.Pipe stage registers the data only on valid cycles and
// always shifts valid. Keep the inferred aggregate shape of each invocation.
string pipeStage(Module &m, const string &dst, const string &valid,
                 const string &input, const string &payload) {
  string pipe = compactName(dst) + "_pipe_";
  auto out = pipe + "out";
  string wrapper = "NativeValid_" + payload;
  if (!m.program.bundles.contains(wrapper))
    record(m.program, wrapper, {"valid: U1", "bits: " + payload});
  m.def(pipe + "v", "RegInit(U1, clock, reset, 0.U(1.W))");
  m.assign(pipe + "v", valid);
  m.def(pipe + "b", "Reg(" + payload + ", clock)");
  m.emit("when (" + valid + ") {");
  m.assign(pipe + "b", input);
  m.emit("}");
  m.def(out, "Wire(" + wrapper + ")");
  m.assign(out + ".valid", pipe + "v");
  m.assign(out + ".bits", pipe + "b");
  return out;
}

string mulName(Format f, int latency) {
  return "MulAddRecFNPipe_l" + to_string(latency) + "_e" + to_string(f.exp) +
         "_s" + to_string(f.sig);
}

void mulPipe(Program &p, const Sources &src, Scala s, Format f, int latency) {
  s.seek("class MulAddRecFNPipe(latency:Int, expWidth:Int, sigWidth:Int) "
         "extends Module { override def desiredName = s"
         "\"MulAddRecFNPipe_l${latency}_e${expWidth}_s${sigWidth}\" "
         "require(latency<=2) val io = IO(new Bundle {");
  require(latency == 2, "unsupported linked FMA pipeline latency");
  auto name = mulName(f, latency);
  Args args{{"expWidth", f.exp}, {"sigWidth", f.sig}};
  vector<string> fields;
  std::map<string, string> types;
  while (s.take("val")) {
    auto key = s.id();
    s.expect("=");
    bool input = s.take("Input");
    if (!input)
      s.expect("Output");
    s.expect("(");
    auto type = dataType(s, args);
    s.expect(")");
    types["io." + key] = type;
    fields.push_back((input ? "flip " : "") + key + ": " + type);
  }
  s.expect("})");
  record(p, name + "_Ports", fields);
  Module m(p, name, name, "io", name + "_Ports");
  Expr e{m, s, args, {}, ""};
  auto inter = src.module("MulAddRecFN_interIo");
  inter.expect("expWidth:Int,sigWidth:Int) extends Bundle {");
  vector<string> recordFields;
  while (inter.take("val")) {
    auto key = inter.id();
    inter.expect("=");
    recordFields.push_back(key + ": " + dataType(inter, args));
  }
  inter.expect("}");
  auto intermediate = name + "_interIo";
  record(p, intermediate, recordFields);
  types["false.B"] = "U1";
  while (!s.take("}")) {
    bool decl = s.take("val");
    auto dst = s.ref();
    s.expect(decl ? "=" : ":=");
    if (decl && s.take("Module(new hardfloat.")) {
      auto cls = s.id();
      s.expect("(expWidth,sigWidth");
      vector<int> params{f.exp, f.sig};
      if (cls == "RoundRawFNToRecFN") {
        s.expect(",0");
        params.push_back(0);
      } else if (cls == "MulAddRecFNToRaw_preMul") {
        types[dst + ".io.toPostMul"] = intermediate;
      } else {
        require(cls == "MulAddRecFNToRaw_postMul", "unknown FMA stage");
        types[dst + ".io.rawOut"] = rawType(p, src, {f.exp, f.sig + 2});
        types[dst + ".io.invalidExc"] = "U1";
      }
      s.expect("))");
      Signature child(src, cls, params);
      m.instantiate(dst, child.name, child.clocked);
    } else if (decl && s.take("Wire(")) {
      types[dst] = dataType(s, args);
      s.expect(")");
      m.def(dst, "Wire(" + types.at(dst) + ")");
    } else if (decl && s.take("if(")) {
      if (s.take("latency > 0"))
        args[dst] = latency > 0;
      else {
        s.expect("latency == 2");
        args[dst] = latency == 2;
      }
      s.expect(") 1 else 0");
    } else if (decl) {
      e.bind(dst, dst);
      types[dst] = bits(2 * f.sig + 1);
    } else if (s.take("Pipe(")) {
      auto valid = s.ref();
      s.expect(",");
      auto input = s.ref();
      s.expect(",");
      require(integer(s, args) == 1, "unsupported synthesised Pipe depth");
      s.expect(").");
      auto field = s.id();
      require(field == "valid" || field == "bits", "unknown Pipe output");
      auto type = types.at(input);
      auto out = pipeStage(m, dst, valid,
                           input == "false.B" ? "0.U(1.W)" : input, type);
      if (field == "bits" && p.bundles.contains(type))
        m.connect(type, dst, out + ".bits");
      else
        m.assign(dst, out + "." + field);
    } else {
      m.assign(dst, e.expression());
    }
  }
}

string fmaName(Format f, int latency) {
  return "FPUFMAPipe_l" + to_string(latency) + "_f" + to_string(f.exp + f.sig);
}

int fmaLatency(const Value &core, Format f) {
  int n = core.at("fpu").at(f.exp == 8 ? "sfmaLatency" : "dfmaLatency").asInt();
  require(n == 4, "unsupported FPU pipeline latency");
  return n;
}

void fmaPipe(Program &p, const Sources &src, Scala s, Format f, int latency,
             int minWidth) {
  auto name = fmaName(f, latency);
  int width = f.exp + f.sig;
  s.seek("def sanitizeNaN(x: UInt,t:FType): UInt = { if(typeTag(t) == 0) "
         "{ x } else { val maskedNaN = x & ~((BigInt(1) << (t.sig-1)) | "
         "(BigInt(1) << (t.sig+t.exp-4))).U(t.recodedWidth.W) "
         "Mux(t.isNaN(x),maskedNaN,x) } }");
  s.seek("class FPUFMAPipe(val latency:Int,val t:FType)(implicit p:Parameters)"
         "extends FPUModule()(p) { override def desiredName = s"
         "\"FPUFMAPipe_l${latency}_f${t.ieeeWidth}\" require(latency>0)"
         "val io = IO(new Bundle { val in = Flipped(Valid(new FPInput)) "
         "val out = Valid(new FPResult) })");
  record(p, name + "_Ports", {"flip in: Valid_FPInput", "out: Valid_FPResult"});
  Module m(p, name, name, "io", name + "_Ports");
  Expr e{m, s, {{"expWidth", f.exp}, {"sigWidth", f.sig}}, {}, ""};
  s.expect("val valid = RegNext(");
  m.def("valid", "Reg(U1, clock)");
  m.assign("valid", s.ref());
  s.expect(") val in = Reg(new FPInput) when(");
  m.def("in", "Reg(FPInput, clock)");
  m.emit("when (" + s.ref() + ") {");
  s.expect(") {");
  while (s.take("val")) {
    auto id = s.id();
    s.expect("=");
    e.bind(id, id);
  }
  auto connect = [&] {
    auto dst = s.ref();
    s.expect(":=");
    auto input = s.ref();
    if (input == "hardfloat.consts.tininess_afterRounding") {
      Scala constants(src.common);
      constants.seek("def tininess_afterRounding = 1.U");
      input = "1.U(1.W)";
    }
    m.assign(dst, e.ref(input));
  };
  connect();
  while (s.take("when(")) {
    e.prefix.clear();
    e.count = 0;
    auto cond = e.expression();
    s.expect(") {");
    m.emit("when (" + cond + ") {");
    connect();
    s.expect("}");
    m.emit("}");
  }
  s.expect("}");
  m.emit("}");
  s.expect(
      "val fma = Module(new MulAddRecFNPipe((latency-1) min 2,t.exp,t.sig))");
  m.instantiate("fma", mulName(f, std::min(latency - 1, 2)));
  while (s.peek() == "fma")
    connect();
  s.expect("val res = Wire(new FPResult) res.data := sanitizeNaN(");
  m.def("res", "Wire(FPResult)");
  auto value = s.ref();
  s.expect(",t)");
  if (width != minWidth) {
    uint64_t mask = (uint64_t{1} << (f.sig - 1)) | (uint64_t{1} << (width - 4));
    m.def("_res_data_maskedNaN_T",
          "not(" + to_string(mask) + ".U(" + to_string(width + 1) + ".W))");
    m.def("res_data_maskedNaN", "and(" + value + ", _res_data_maskedNaN_T)");
    e.prefix = "res_data";
    e.count = 0;
    auto tag = e.temp("bits(" + value + ", " + to_string(width - 1) + ", " +
                      to_string(width - 3) + ")");
    auto nan = e.temp("andr(" + tag + ")");
    value = e.temp("mux(" + nan + ", res_data_maskedNaN, " + value + ")");
  }
  m.assign("res.data", value);
  connect();
  s.expect("io.out := Pipe(");
  auto valid = s.ref();
  s.expect(",");
  auto payload = s.ref();
  s.expect(",(latency-3) max 0) }");
  m.assign("io.out", pipeStage(m, "io.out", valid, payload, "FPResult"));
}
} // namespace

void fpClasses(std::set<string> &keys, const Value &core) {
  for (auto f : formats(core)) {
    auto suffix = "_e" + to_string(f.exp) + "_s" + to_string(f.sig);
    auto latency = fmaLatency(core, f);
    keys.insert(fmaName(f, latency));
    keys.insert(mulName(f, std::min(latency - 1, 2)));
    keys.insert("INToRecFN_i64" + suffix);
    for (auto id :
         {"DivSqrtRecFM_small", "DivSqrtRecFMToRaw_small", "RoundRawFNToRecFN"})
      keys.insert(id + suffix);
  }
  for (int width : {32, 64})
    keys.insert("RecFNToIN_e11_s53_i" + to_string(width));
  keys.insert("RecFNToRecFN");
  keys.insert("CompareRecFN");
}
void buildFP(Program &p, const Tree &tree, const Value &core) {
  Sources src(tree);
  Scala common(src.common);
  common.seek("def flRoundOpt_sigMSBitAlwaysZero = 1");
  common.seek("def flRoundOpt_neverUnderflows = 4");
  common.seek("object isSigNaNRawFloat { def apply(in:RawFloat):Bool = "
              "in.isNaN && !in.sig(in.sigWidth - 2) }");
  Scala fpu(readSource(tree.rocket / "tile/FPU.scala"));
  fpu.seek("def isNaN(x: UInt) = x(sig + exp - 1, sig + exp - 3).andR");
  fpu.seek("object FType { val H = new FType(5,11) val S = new FType(8,24) "
           "val D = new FType(11,53) val all = List(H,S,D) }");
  auto pipes = fpu;
  fpu.seek("new hardfloat.CompareRecFN(maxExpWidth, maxSigWidth)");
  fpu.seek("new hardfloat.RecFNToIN(maxExpWidth,maxSigWidth,xLen)");
  fpu.seek("val w = minXLen << i");
  fpu.seek("new hardfloat.RecFNToIN(maxExpWidth,maxSigWidth,w)");
  fpu.seek("new hardfloat.INToRecFN(xLen, t.exp, t.sig)");
  fpu.seek("new hardfloat.RecFNToRecFN(maxType.exp, maxType.sig, outType.exp, "
           "outType.sig)");
  Scala fdiv(readSource(tree.boom / "exu/execution-units/fdiv.scala"));
  fdiv.seek("new hardfloat.DivSqrtRecFN_small(t.exp, t.sig, 0)");
  fpu.seek("new FPUFMAPipe(cfg.sfmaLatency, FType.S)");
  fpu.seek("new FPUFMAPipe(cfg.dfmaLatency, FType.D)");
  auto fs = formats(core);
  for (auto f : fs) {
    int latency = fmaLatency(core, f);
    mulPipe(p, src, pipes, f, std::min(latency - 1, 2));
    fmaPipe(p, src, pipes, f, latency, core.at("fpu").at("minFLen").asInt());
  }
  for (auto f : fs)
    for (auto cls :
         {"DivSqrtRecFN_small", "DivSqrtRecFNToRaw_small", "RoundRawFNToRecFN"})
      compile(p, src, cls, {f.exp, f.sig, 0});
  for (auto f : fs)
    compile(p, src, "INToRecFN", {64, f.exp, f.sig});
  for (int width : {32, 64})
    compile(p, src, "RecFNToIN", {fs.back().exp, fs.back().sig, width});
  compile(p, src, "RecFNToRecFN",
          {fs.back().exp, fs.back().sig, fs.front().exp, fs.front().sig});
  compile(p, src, "CompareRecFN", {fs.back().exp, fs.back().sig});
}
} // namespace native::upstream
