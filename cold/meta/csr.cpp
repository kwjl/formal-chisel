// Native Rocket CSRFile constructor for the Large BOOM tile.
#include "csr.h"
#include "rename.h"
#include <bit>
#include <numeric>

namespace native::upstream {
namespace {
using Index = std::map<string, unsigned>;
const string csrName = "CSRFile";
string u(uint64_t v, unsigned width = 0) {
  if (!width)
    width = std::max(1u, unsigned(std::bit_width(v)));
  return to_string(v) + ".U(" + to_string(width) + ".W)";
}
const string zero = u(0), one = u(1);
string tmp(const string &name) {
  return name.empty() ? "_T" : "_" + name + "_T";
}
string flat(string x) {
  std::replace(x.begin(), x.end(), '.', '_');
  std::replace(x.begin(), x.end(), '[', '_');
  std::erase(x, ']');
  return x;
}
unsigned readWord(string_view &x) {
  require(x.size() >= 4, "invalid CSR bundle field");
  unsigned n = 0;
  for (unsigned i = 0; i < 4; ++i)
    n = (n << 8) + uint8_t(x[i]);
  x.remove_prefix(4);
  return n;
}
using Fields = vector<std::pair<string, unsigned>>;
// Elaborate CSRFileIO from its own declarations and check the linked core.
string csrPort(Program &p, const Tree &tree, const Value &core,
               const Boundary &b) {
  bool rocket = core.type == "RocketCoreParams";
  bool shuttle = core.type == "ShuttleCoreParams";
  if (rocket)
    record(p, "RocketPerfCounterIO", {"eventSel: U64", "flip inc: U1"});
  Scala src(readSource(tree.rocket / "rocket/CSR.scala"));
  src.seek("class CSRFileIO(");
  src.seek("with HasCoreParameters {");
  Index widths{{"xLen", 64},
               {"iLen", 32},
               {"hartIdLen", b.hartIdBits},
               {"CSR.ADDRSZ", 12},
               {"CSR.SZ", 3},
               {"vaddrBitsExtended", 40},
               {"FPConstants.RM_SZ", 3},
               {"FPConstants.FLAGS_SZ", 5},
               {"CSR.nCtr", 32},
               {"coreParams.mcontextWidth", 0},
               {"coreParams.scontextWidth", 0}};
  auto ty = [&](auto &&self) -> string {
    if (src.take("Input(")) {
      auto name = self(self);
      src.expect(")");
      return "flip " + name;
    }
    if (src.take("Output(")) {
      auto name = self(self);
      src.expect(")");
      return name;
    }
    if (src.take("Flipped(Valid(")) {
      auto name = self(self);
      src.expect("))");
      return "flip Valid_" + name;
    }
    if (src.take("Vec(")) {
      auto n = core.at(src.id()).asInt();
      src.expect(",");
      auto what = self(self);
      src.expect(")");
      return "Vec(" + to_string(n) + ", " + what + ")";
    }
    if (src.take("coreParams.haveFSDirty.option(")) {
      auto what = self(self);
      src.expect(")");
      return what;
    }
    if (src.take("Clock()"))
      return "Clock";
    if (src.take("Bool()"))
      return "U1";
    if (src.take("new")) {
      auto name = src.id();
      if (name == "CoreInterrupts")
        src.expect("(hasBeu)");
      else
        src.take("()");
      return rocket && name == "PerfCounterIO" ? "RocketPerfCounterIO" : name;
    }
    if (!src.take("UInt("))
      src.expect("Bits(");
    unsigned n = 0;
    if (src.take("log2Up(1+retireWidth)"))
      n = std::bit_width(unsigned(core.at("retireWidth").asInt()));
    else if (src.take("((maxSVAddrBits+1) min xLen)"))
      n = 40;
    else {
      auto name = src.id();
      while (src.take(".")) {
        auto part = src.id();
        if (part == "W")
          break;
        name += "." + part;
      }
      src.expect(")");
      return bits(widths.at(name));
    }
    src.expect(".W)");
    return bits(n);
  };
  auto decl = [&](string id) {
    auto type = ty(ty);
    return type.starts_with("flip ") ? "flip " + id + ": " + type.substr(5)
                                     : id + ": " + type;
  };
  vector<string> fields;
  while (src.take("val")) {
    auto id = src.id();
    src.expect("=");
    if (rocket && id == "set_fs_dirty") {
      ty(ty);
      continue;
    }
    if (id == "vector") {
      src.expect("usingVector.option(new Bundle");
      src.skipBlock();
      src.expect(")");
      break;
    }
    if (id == "rw") {
      src.expect("new Bundle {");
      vector<string> rw;
      while (src.take("val")) {
        auto name = src.id();
        src.expect("=");
        rw.push_back(decl(name));
      }
      src.expect("}");
      record(p, "CSRReadWrite", rw);
      fields.push_back("rw: CSRReadWrite");
    } else
      fields.push_back(decl(id));
  }
  src.seek("val io=IO(new CSRFileIO(hasBeu){");
  for (string name : {"customCSRs", "roccCSRs"}) {
    src.expect("val " + name + "=Vec(CSRFile.this." + name +
               ".size,new CustomCSRIO)");
    fields.push_back(name + ": Vec(" +
                     to_string(name == "customCSRs"
                                   ? (shuttle                        ? 1
                                      : tree.boom.filename() == "v3" ? 2
                                                                     : 4)
                                   : 0) +
                     ", CustomCSRIO)");
  }
  record(p, "CSRFileIO", fields);
  if (!rocket && !shuttle)
    require(
        p.bundles.at("CSRFileIO").encoded ==
            p.bundles
                .at(tree.boom.filename() == "v3" ? "Bundle_102" : "Bundle_103")
                .encoded,
        "incompatible linked CSRFileIO");
  return "CSRFileIO";
}

struct Csr {
  vector<CsrProof> *proofs = nullptr;
  Module &m;
  const Tree &tree;
  const Value &core;
  string source;
  Scala s;
  bool rocket, shuttle;
  int perf;
  uint64_t isaMask = 0;
  Index ids, ints;
  std::map<string, string> vars, typ;
  std::map<string, Fields> structs;
  Csr(Module &mod, const Tree &t, const Value &params)
      : m(mod), tree(t), core(params),
        source(readSource(t.rocket / "rocket/CSR.scala")), s(source),
        rocket(params.type == "RocketCoreParams"),
        shuttle(params.type == "ShuttleCoreParams"),
        perf(params.at("nPerfCounters").asInt()) {
    require(
        core.at("xLen").asInt() == 64 &&
            (shuttle ? (core.at("retireWidth").asInt() == 2 ||
                        core.at("retireWidth").asInt() == 3)
                     : core.at("retireWidth").asInt() == (rocket ? 1 : 3)) &&
            core.at("nPMPs").asInt() == (shuttle ? 0 : 8) &&
            perf == ((shuttle || rocket || t.boom.filename() == "v3") ? 0 : 2),
        "incompatible CSR port");
    require(core.at("nBreakpoints").asInt() == int(rocket) &&
                core.at("decodeWidth").asInt() == (shuttle  ? 4
                                                   : rocket ? 1
                                                            : 3) &&
                core.at("pgLevels").asInt() == 3 &&
                core.at("nLocalInterrupts").asInt() == 0 &&
                core.at("mcontextWidth").asInt() == 0 &&
                core.at("scontextWidth").asInt() == 0 &&
                core.at("useVM").asBool() &&
                (core.at("useUser").asBool() || core.at("useVM").asBool()) &&
                core.at("useDebug").asBool() && !core.at("useNMI").asBool() &&
                core.at("haveBasicCounters").asBool() &&
                (shuttle || !core.at("clockGate").asBool()),
            "unsupported linked CSR features");
    Scala inst(readSource(t.rocket / "rocket/Instructions.scala"));
    for (string obj : {"Causes", "CSRs"}) {
      inst.seek("object " + obj + " {");
      while (inst.take("val")) {
        auto key = inst.id();
        if (key == "all")
          break;
        inst.expect("=");
        auto val = inst.next();
        if (!val.starts_with("0x"))
          break;
        ints[obj + "." + key] = std::stoul(val, nullptr, 16);
      }
    }
    ints.insert({{"xLen", 64},
                 {"CSR.modeLSB", 8},
                 {"usingVector", 0},
                 {"vaddrBits", 39},
                 {"vaddrBitsExtended", 40},
                 {"PRV.M", 3},
                 {"PRV.S", 1},
                 {"PRV.U", 0},
                 {"PRV.H", 2},
                 {"usingSupervisor", 1},
                 {"usingVM", 1},
                 {"usingUser", 1},
                 {"usingHypervisor", 0},
                 {"usingNMI", 0},
                 {"usingDebug", 1},
                 {"usingRoCC", 0},
                 {"CSR.busErrorIntCause", 128},
                 {"CSR.debugIntCause", 14},
                 {"CSR.debugTriggerCause", 14},
                 {"CSR.rnmiIntCause", 13},
                 {"CSR.rnmiBEUCause", 12}});
    vars = {{"true", one},         {"false", zero},
            {"nmie", "reg_rnmie"}, {"nmi_interrupts", zero},
            {"nmiFlag", zero},     {"high_interrupts", zero}};
  }
  const Fields &fields(const string &type) {
    if (structs.contains(type))
      return structs.at(type);
    auto &result = structs[type];
    string_view code = aggregate(m.program, type).encoded;
    require(!code.empty() && code[0] == 6, "expected record type");
    code.remove_prefix(1);
    auto n = readWord(code);
    while (n--) {
      auto len = readWord(code);
      string name(code.substr(0, len));
      code.remove_prefix(len + 1);
      if (code[0] == 7) {
        code.remove_prefix(1);
        require(!readWord(code), "unexpected vector");
        code.remove_prefix(5);
        continue;
      }
      require(code[0] == 1, "expected UInt field");
      code.remove_prefix(1);
      result.emplace_back("." + name, readWord(code));
    }
    std::reverse(result.begin(), result.end());
    return result;
  }
  string def(string name, string rhs) {
    auto id = numbered(name, ids[name]++);
    m.def(id, rhs);
    return id;
  }
  string op(const string &name, string f, string x, string y = "",
            string z = "") {
    return def(name, f + "(" + x + (y.empty() ? "" : "," + y) +
                         (z.empty() ? "" : "," + z) + ")");
  }
  string slice(string t, string src, unsigned high, unsigned low) {
    return op(t, "bits", src, to_string(high), to_string(low));
  }
  string bit(string t, string src, unsigned n) { return slice(t, src, n, n); }
  string neg(string t, string x) { return op(t, "eq", x, zero); }
  string init(string id, string type, string reset, string clock = "clock") {
    typ[id] = type;
    return def(id, "RegInit(" + type + "," + clock + ",reset," + reset + ")");
  }
  string reg(string id, string type) {
    typ[id] = type;
    return def(id, "Reg(" + type + ",clock)");
  }
  string wire(string id, string type, string init = "") {
    auto v = def(id, "Wire(" + type + ")");
    typ[v] = type;
    if (!init.empty())
      m.assign(v, init);
    return v;
  }
  string zeros(string name, string type) {
    auto v = wire(name, type);
    for (auto &[field, width] : fields(type))
      m.assign(v + field, u(0, width));
    return v;
  }
  string pack(string name, vector<string> v, string bind = "") {
    require(!v.empty(), "empty packed CSR");
    auto fold = [&](auto &&self, unsigned i, unsigned j,
                    string path) -> string {
      if (i + 1 == j)
        return v[i];
      auto mid = (i + j) / 2;
      auto lo = self(self, i, mid, path.empty() ? "lo" : path + "_lo");
      auto hi = self(self, mid, j, path.empty() ? "hi" : path + "_hi");
      return op(i == 0 && j == v.size() ? (bind.empty() ? tmp(name) : bind)
                                        : path,
                "cat", hi, lo);
    };
    return fold(fold, 0, v.size(), name);
  }
  string asUInt(string name, string id, string bind = "", string type = "") {
    if (type.empty())
      type = typ.at(id);
    vector<string> xs;
    for (auto &[field, _] : fields(type))
      xs.push_back(id + field);
    if (type == "MIP")
      xs.push_back("0.U(0.W)");
    return pack(name, xs, bind);
  }
  void when(string x) { m.emit("when (" + x + ") {"); }
  void otherwise() { m.emit("} else {"); }
  void end() { m.emit("}"); }
  string assign(string lhs, string rhs) {
    m.assign(lhs, rhs);
    return rhs;
  }
  string boolValue() {
    auto flag = s.id();
    s.expect(".B");
    return vars.contains(flag) ? vars.at(flag) : u(ints.at(flag));
  }
  void status() {
    s.seek("class CSRFile(");
    s.seek("val io=IO(new CSRFileIO(hasBeu)");
    s.seek("io.rw_stall:=");
    m.assign("io.rw_stall", boolValue());
    auto reset = [&](string name, string type) {
      string out = "reset_" + name;
      s.expect("val " + out + "=WireDefault(0.U.asTypeOf(new " + type + "()))");
      auto zeroed = zeros("_" + out + "_WIRE", type);
      wire(out, type, zeroed);
      while (s.peek() == out) {
        auto v = s.ref();
        s.expect(":=");
        string value;
        if (s.take("PRV.M.U"))
          value = u(ints.at("PRV.M"));
        else if (s.take("(if(usingRoCC)3.U else 0.U)"))
          value = zero;
        else {
          auto i = s.next();
          s.expect(".U");
          value = u(std::stoul(i));
        }
        m.assign(v, value);
      }
    };
    auto regReset = [&](string name, string type) {
      s.expect("val reg_" + name + "=RegInit(reset_" + name + ")");
      init("reg_" + name, type, "reset_" + name);
    };
    reset("mstatus", "MStatus");
    regReset("mstatus", "MStatus");
    s.expect("val new_prv=WireDefault(reg_mstatus.prv) "
             "reg_mstatus.prv:=legalizePrivilege(new_prv)");
    wire("new_prv", "U", "reg_mstatus.prv");
    string t = "_reg_mstatus_prv_T";
    m.assign("reg_mstatus.prv",
             op(t, "mux", op(t, "eq", "new_prv", u(2)), zero, "new_prv"));
    reset("dcsr", "DCSR");
    regReset("dcsr", "DCSR");
    s.expect("val (supported_interrupts,delegable_interrupts)={val "
             "sup=Wire(new MIP)");
    wire("sup", "MIP");
    auto bools = [&](string key) {
      while (s.peek() == key) {
        auto lhs = s.ref();
        if (lhs == key + ".lip" || lhs == key + ".lip.foreach") {
          s.take("foreach");
          s.skipBlock();
          continue;
        }
        s.expect(":=");
        m.assign(lhs, boolValue());
      }
    };
    bools("sup");
    s.seek("val del=WireDefault(sup)");
    wire("del", "MIP", "sup");
    bools("del");
    s.expect("(sup.asUInt|supported_high_interrupts,del.asUInt)}");
    op("supported_interrupts", "or", asUInt("", "sup"), zero);
    asUInt("", "del", "delegable_interrupts");
    auto exceptions = [&](string list) {
      s.seek("val " + list + "=Seq(");
      unsigned bits = 0;
      while (s.peek() != ")") {
        auto key = s.ref();
        bits |= 1u << ints.at(key);
        if (!s.take(","))
          break;
      }
      s.expect(")");
      return u(bits);
    };
    vars["delegable_exceptions"] = exceptions("delegable_base_exceptions");
    vars["hs_delegable_exceptions"] = exceptions("hs_delegable_exceptions");
    s.seek("val (hs_delegable_interrupts,mideleg_always_hs)={val "
           "always=WireDefault(0.U.asTypeOf(new MIP()))");
    wire("always", "MIP", zeros("_always_WIRE", "MIP"));
    bools("always");
    s.expect("val deleg=WireDefault(always)");
    wire("deleg", "MIP", "always");
    bools("deleg");
    s.expect("(deleg.asUInt,always.asUInt)}");
    asUInt("", "deleg", "hs_delegable_interrupts");
    asUInt("", "always", "mideleg_always_hs");
  }
  string finish(string name, string v, string bind) {
    if (bind.empty())
      return v;
    auto key = tmp(name);
    if (ids[key] && v == numbered(key, ids[key] - 1) &&
        m.cls.body.back().starts_with("val " + v + " = ")) {
      --ids[key];
      auto actual = numbered(bind, ids[bind]++);
      m.cls.body.back().replace(4, v.size(), actual);
      return actual;
    }
    return v;
  }
  string get(string id) {
    if (vars.contains(id))
      return vars.at(id);
    if (ints.contains(id))
      return u(ints.at(id));
    auto i = id.find('.');
    if (i != string::npos && vars.contains(id.substr(0, i)))
      return vars.at(id.substr(0, i)) + id.substr(i);
    return id;
  }
  unsigned constant() {
    if (s.take("(xLen-2)"))
      return 62;
    if (s.take("(mtvecInterruptAlign+mtvecBaseAlign)"))
      return ints.at("mtvecInterruptAlign") + ints.at("mtvecBaseAlign");
    if (s.take("(xLen-1)"))
      return 63;
    auto name = s.next();
    if (name[0] == '\'') {
      s.expect("-'a'");
      return name.at(1) - 'a';
    }
    if (std::isdigit(name[0]))
      return std::stoul(name, nullptr, 0);
    if (s.take("."))
      name += "." + s.id();
    if (!ints.contains(name))
      s.fail("unresolved integer " + name);
    auto value = ints.at(name);
    if (s.take("-"))
      value -= constant();
    return value;
  }
  string atom(const string &name) {
    string t = tmp(name);
    if (s.take("!"))
      return neg(t, atom(name));
    if (s.take("~"))
      return op(t, "not", atom(name));
    if (s.take("(BigInt(1) << (xLen-1)).U"))
      return u(uint64_t(1) << 63);
    if (s.take("(BigInt(1) << i).U"))
      return u(uint64_t(1) << ints.at("i"));
    if (s.take("(xLen==32).B"))
      return u(ints.at("xLen") == 32);
    if (s.take("(if(")) {
      auto flag = ints.at(s.id());
      s.expect(") log2Ceil(xLen)-4 else 0).U");
      return u(flag ? std::bit_width(ints.at("xLen") - 1) - 4 : 0);
    }
    if (s.take("Mux(") || s.take("Mux[UInt](")) {
      auto a = expr(name);
      s.expect(",");
      auto b = expr(name);
      s.expect(",");
      auto c = expr(name);
      s.expect(")");
      return op(t, "mux", a, b, c);
    }
    if (s.take("Cat(")) {
      vector<string> xs;
      do {
        xs.push_back(expr(name));
      } while (s.take(","));
      s.expect(")");
      std::reverse(xs.begin(), xs.end());
      auto cat = pack(name, xs);
      if (s.take("(")) {
        auto idx = expr(name);
        s.expect(")");
        return bit(t, op(t, "dshr", cat, idx), 0);
      }
      return cat;
    }
    if (s.take("decodeFast("))
      return fast(name);
    if (s.take("CSR.mode(")) {
      auto x = expr(name);
      s.expect(")");
      return slice(t, x, 9, 8);
    }
    if (s.take("(!usingSupervisor).B") || s.take("(!usingVM).B"))
      return zero;
    if (s.take("(!usingHypervisor).B"))
      return one;
    string x;
    if (s.take("(")) {
      x = expr(name);
      s.expect(")");
    } else if (std::isdigit(s.peek().front())) {
      auto n = std::stoull(s.next(), nullptr, 0);
      s.expect(".U");
      unsigned width = 0;
      if (s.take("(")) {
        width = std::stoul(s.next());
        s.expect(".W)");
      }
      x = u(n, width);
    } else {
      auto id = s.id();
      if ((id == "PRV" || id == "Causes" || id == "CSRs" || id == "CSR" ||
           id == "coreParams") &&
          s.take("."))
        id += "." + s.id();
      x = get(id);
    }
    while (true) {
      if (s.take(".")) {
        auto field = s.id();
        if (field == "B" || field == "U" || field == "get")
          continue;
        if (field == "orR" || field == "andR")
          x = op(t, field == "orR" ? "orr" : "andr", x);
        else if (field == "asUInt")
          x = asUInt(name, x);
        else if (field == "asBool")
          x = bit(t, x, 0);
        else
          x += "." + field;
      } else if (s.take("(")) {
        if (s.peek() == "counter_addr" || s.peek() == "cause_deleg_lsbs" ||
            s.peek() == "reg_mstatus") {
          auto idx = expr(name);
          s.expect(")");
          x = bit(t, op(t, "dshr", x, idx), 0);
        } else {
          auto high = constant(), low = high;
          if (s.take(","))
            low = constant();
          s.expect(")");
          x = slice(t, x, high, low);
        }
      } else
        return x;
    }
  }
  string expr(const string &name, unsigned min = 0) {
    auto t = tmp(name), left = atom(name);
    static const std::map<string, std::pair<unsigned, string>> ops = {
        {"||", {1, "or"}},   {"|", {1, "or"}},   {"^", {2, "xor"}},
        {"&&", {3, "and"}},  {"&", {3, "and"}},  {"===", {4, "eq"}},
        {"=/=", {4, "neq"}}, {"<", {5, "lt"}},   {"<=", {5, "leq"}},
        {">", {5, "gt"}},    {">=", {5, "geq"}}, {"<<", {5, "shl"}},
        {">>", {5, "shr"}},  {"+", {6, "add"}},  {"-", {6, "sub"}}};
    for (;;) {
      auto k = ops.find(string(s.peek()));
      if (k == ops.end() || k->second.first <= min)
        return left;
      auto [prec, code] = k->second;
      s.next();
      string rhs = code == "shl" || code == "shr" ? to_string(constant())
                                                  : expr(name, prec);
      left = op(t, code, left, rhs);
      if (code == "add" || code == "sub")
        left = op(t, "tail", left, "1");
    }
  }
  string value() {
    s.expect("val");
    auto id = s.id();
    s.expect("=");
    auto result = finish(id, expr(id), id);
    vars[id] = result;
    return result;
  }
  void assignment() {
    auto id = get(s.ref());
    s.expect(":=");
    m.assign(id, expr(flat(id)));
  }
  string extend(string name, string x, unsigned from, string bind = "",
                bool sign = true) {
    auto t = tmp(name);
    string upper = u(0, 64 - from);
    if (sign)
      upper = op(t, "mux", bit(t, x, from - 1),
                 u((uint64_t{1} << (64 - from)) - 1, 64 - from), upper);
    return op(bind.empty() ? t : bind, "cat", upper, x);
  }
  string formVec(string name, string x) {
    auto t = tmp(name);
    auto mask = op(t, "mux", bit(t, x, 0), u(254), u(2));
    mask = op(t, "or", mask, op(t, "and", x, zero));
    return op(t, "and", x, op(t, "not", mask));
  }
  string zeroWire(string name, string type) {
    return wire(name, type, zeros("_" + name + "_WIRE", type));
  }
  void registers() {
    auto simple = [&]() {
      s.expect("val");
      auto name = s.id();
      s.expect("=");
      if (s.take("RegInit(")) {
        if (s.take("0.U.asTypeOf(new")) {
          auto type = s.id();
          s.expect("))");
          init(name, type, zeros("_" + name + "_WIRE", type));
        } else if (s.take("0.U(xLen.W))"))
          init(name, "U64", u(0, 64));
        else if (s.take("reset_mnstatus)"))
          init(name, "MNStatus", "reset_mnstatus");
        else {
          auto b = boolValue();
          s.expect(")");
          init(name, "U1", b);
        }
      } else {
        s.expect("Reg(");
        string ty;
        if (s.take("new"))
          ty = s.id();
        else if (s.take("Bool()"))
          ty = "U1";
        else if (s.take("Vec(1<<log2Up(nBreakpoints),new BP)"))
          ty = "Vec(2, BP)";
        else if (s.take("Vec(nPMPs,new PMPReg)"))
          ty = "Vec(" + to_string(core.at("nPMPs").asInt()) + ", PMPReg)";
        else if (s.take("reg_mtval2.cloneType"))
          ty = typ.at("reg_mtval2");
        else {
          if (!s.take("UInt("))
            s.expect("Bits(");
          if (s.take("log2Up(nBreakpoints)"))
            ty = "U1";
          else if (s.take("((maxSVAddrBits+1)min xLen)"))
            ty = "U40";
          else if (s.take(
                       "(if(usingHypervisor)vaddrBitsExtended else vaddrBits)"))
            ty = "U39";
          else {
            auto n = s.next();
            ty = bits(ints.contains(n) ? ints.at(n) : std::stoul(n));
          }
          s.expect(".W)");
        }
        s.expect(")");
        reg(name, ty);
      }
    };
    auto regs = [&](int n) {
      while (n-- > 0)
        simple();
    };
    regs(3);
    s.seek("val reg_singleStepped=Reg(Bool())");
    reg("reg_singleStepped", "U1");
    s.seek("val reg_tselect=Reg(UInt(log2Up(nBreakpoints).W))");
    reg("reg_tselect", "U1");
    regs(3);
    auto pair = [&]() {
      s.expect("val(");
      auto r = s.id();
      s.expect(",");
      auto read = s.id();
      s.expect(")={val reg=Reg(UInt(");
      auto n = s.next();
      s.expect(".W)) (reg,");
      vars["reg"] = reg(r, n == "xLen"                ? "U64"
                           : n == "vaddrBitsExtended" ? "U40"
                                                      : "U32");
      if (s.take("formTVec(reg).sextTo(xLen)"))
        extend("", formVec("", r), 40, read);
      else
        finish("", expr(""), read);
      s.expect(")}");
    };
    pair();
    pair();
    regs(6);
    s.expect("val mtvecWidth=paddrBits min xLen val reg_mtvec=mtvecInit match");
    s.skipBlock();
    init("reg_mtvec", "U32", u(core.at("mtvecInit").asInt(), 32));
    s.expect("val reset_mnstatus=WireDefault(0.U.asTypeOf(new MNStatus()))");
    zeroWire("reset_mnstatus", "MNStatus");
    assignment();
    regs(5);
    s.expect("val nmie=reg_rnmie");
    regs(3);
    s.expect(
        "val "
        "delegable_counters=((BigInt(1)<<(nPerfCounters+CSR.firstHPM))-1).U");
    vars["delegable_counters"] = u((1u << (3 + perf)) - 1);
    vars["hs_delegable_counters"] = u((1u << (3 + perf)) - 1);
    pair();
    pair();
    pair();
    pair();
    s.expect("val hs_delegable_counters=delegable_counters");
    pair();
    regs(3);
    value();
    value();
    pair();
    regs(12);
    s.expect("val reg_wfi=withClock(io.ungated_clock){RegInit(false.B)}");
    init("reg_wfi", "U1", zero, "io.ungated_clock");
    regs(2);
    s.seek("val reg_mtinst_read_pseudo=Reg(Bool())");
    reg("reg_mtinst_read_pseudo", "U1");
    simple();
    s.expect("val "
             "Seq(read_mtinst,read_htinst)=Seq(reg_mtinst_read_pseudo,reg_"
             "htinst_read_pseudo).map(r=> "
             "Cat(r,(xLen==32).option(0.U).getOrElse(r),0.U(12.W)))");
    for (string suffix : {"mtinst", "htinst"}) {
      auto r = "reg_" + suffix + "_read_pseudo";
      pack("", {u(0, 12), r, r}, "read_" + suffix);
    }
  }
  void counters() {
    Scala counter(readSource(tree.rocket / "util/Counters.scala"));
    counter.seek("private val smallWidth=if(isWide)inc.getWidth max "
                 "log2Up(width) else width");
    counter.seek(
        "private val nextSmall=small +& inc when(!inhibit){small:=nextSmall}");
    counter.seek("when(nextSmall(smallWidth) && !inhibit){r:=r+1.U}");
    auto wide = [&](unsigned width, string inc, string inhibit, bool reset,
                    string clock = "clock") {
      unsigned low = std::bit_width(width - 1);
      auto make = [&](string name, unsigned n) {
        return reset ? init(name, bits(n), u(0, n), clock) : reg(name, bits(n));
      };
      auto small = make("small", low);
      auto next = op("nextSmall", "add", small, inc);
      when(neg("_T", inhibit));
      m.assign(small, next);
      end();
      auto large = make("large", width - low);
      auto carry = bit("_large_T", next, low);
      when(op("_large_T", "and", carry, neg("_large_T", inhibit)));
      m.assign(large, op("_large_r_T", "tail",
                         op("_large_r_T", "add", large, one), "1"));
      end();
      return op("value", "cat", large, small);
    };
    s.expect(
        "val reg_mcountinhibit=RegInit(0.U((CSR.firstHPM+nPerfCounters).W))");
    init("reg_mcountinhibit", bits(3 + perf), u(0, 3 + perf));
    assignment();
    s.expect(
        "val "
        "reg_instret=WideCounter(64,io.retire,inhibit=reg_mcountinhibit(2))");
    vars["reg_instret"] =
        wide(64, "io.retire", bit("x3", "reg_mcountinhibit", 2), true);
    s.seek("else "
           "withClock(io.ungated_clock){WideCounter(64,!io.csr_stall,inhibit="
           "reg_mcountinhibit(0))}");
    auto inc = neg("x10", "io.csr_stall");
    vars["reg_cycle"] = wide(64, inc, bit("x11", "reg_mcountinhibit", 0), true,
                             "io.ungated_clock");
    s.expect("val reg_hpmevent=io.counters.map(c=>RegInit(0.U(xLen.W)))");
    for (int i = 0; i < perf; ++i)
      init("reg_hpmevent_" + to_string(i), "U64", u(0, 64));
    for (int i = 0; i < perf; ++i)
      m.assign(index("io.counters", i) + ".eventSel",
               "reg_hpmevent_" + to_string(i));
    s.seek("WideCounter(CSR.hpmWidth,c.inc,reset=false,inhibit=reg_"
           "mcountinhibit(CSR.firstHPM+i))}");
    for (int i = 0; i < perf; ++i)
      wide(40, index("io.counters", i) + ".inc",
           bit("_T", "reg_mcountinhibit", 3 + i), false);
  }
  string reduce(string key, string opcode, vector<string> xs,
                string bind = "") {
    auto acc = xs.at(0);
    for (unsigned i = 1; i < xs.size(); ++i)
      acc = op(i + 1 == xs.size() && !bind.empty() ? bind : tmp(key), opcode,
               acc, xs[i]);
    return acc;
  }
  vector<unsigned> order, custom, customMask;
  std::map<unsigned, string> reads, decoded;
  unsigned csr(string name) { return ints.at("CSRs." + name); }
  void add(unsigned address, string out) {
    require(!reads.contains(address),
            "duplicate CSR address " + to_string(address));
    order.push_back(address);
    reads.emplace(address, out);
  }
  string epc(string name, string x) {
    auto t = tmp(name);
    auto inv = op(t, "not", x);
    auto mask = op(t, "mux", bit(t, "reg_misa", 2), one, u(3));
    return op(t, "not", op(t, "or", inv, mask));
  }
  void interrupts() {
    s.expect(
        "val mip=WireDefault(reg_mip) mip.lip:=(io.interrupts.lip:Seq[Bool])");
    wire("mip", "MIP", "reg_mip");
    for (int i = 0; i < 3; ++i)
      assignment();
    s.expect("io.interrupts.seip.foreach { mip.seip:=reg_mip.seip || _ }");
    m.assign("mip.seip",
             op("_mip_seip_T", "or", "reg_mip.seip", "io.interrupts.seip"));
    assignment();
    value();
    value();
    s.seek("val pending_interrupts=high_interrupts | (read_mip & reg_mie)");
    op("pending_interrupts", "or", zero,
       op("_pending_interrupts_T", "and", "read_mip", "reg_mie"));
    value();
    s.seek("getOrElse(0.U,false.B)");
    value();
    value();
    value();
    s.expect("val(anyInterrupt,whichInterrupt)=chooseInterrupt(Seq(");
    vector<string> masks;
    do {
      masks.push_back(get(s.id()));
    } while (s.take(","));
    s.expect("))");
    std::reverse(masks.begin(), masks.end());
    Scala choose(source);
    choose.seek("def chooseInterrupt(");
    choose.seek("val nonstandard=supported_interrupts.getWidth-1 to 12 by -1 "
                "val standard=Seq(");
    vector<unsigned> priority{15, 14, 13, 12};
    do {
      priority.push_back(std::stoul(choose.next()));
    } while (choose.take(","));
    choose.expect(
        ") val priority=nonstandard ++ standard val masks=masksIn.reverse");
    vector<string> any, which, levels;
    for (string kind : {"any", "which"}) {
      for (auto &mask : masks)
        for (auto i : priority) {
          unsigned width = mask == "d_interrupts" ? 15 : mask == zero ? 1 : 64;
          if (i >= width)
            continue;
          auto val = mask == zero ? zero : bit(tmp(kind), mask, i);
          if (kind == "any")
            any.push_back(val);
          else {
            which.push_back(val);
            levels.push_back(u(i));
          }
        }
      if (kind == "any")
        reduce("any", "or", any, "anyInterrupt");
    }
    auto next = levels.back();
    for (unsigned i = levels.size() - 1; i-- > 0;)
      next = op(i ? "_which_T" : "whichInterrupt", "mux", which[i], levels[i],
                next);
    s.expect(
        "val interruptMSB=BigInt(1)<<(xLen-1) val "
        "interruptCause=interruptMSB.U+(nmiFlag<<(xLen-2))+whichInterrupt");
    string t = "_interruptCause_T";
    auto msb = op(t, "add", u(uint64_t{1} << 63), op(t, "shl", zero, "62"));
    auto sum = op(t, "add", op(t, "tail", msb, "1"), next);
    op("interruptCause", "tail", sum, "1");
    assignment();
    assignment();
    s.expect("io.bp:=reg_bp take nBreakpoints");
    for (int i = 0; i < core.at("nBreakpoints").asInt(); ++i)
      m.assign(index("io.bp", i), index("reg_bp", i));
    s.seek("io.scontext:=reg_scontext.getOrElse(0.U)");
    m.assign("io.mcontext", zero);
    m.assign("io.scontext", zero);
    assignment();
  }

  void protect() {
    s.expect("io.pmp:=reg_pmp.map(PMP(_))");
    Scala pmp(readSource(tree.rocket / "rocket/PMP.scala"));
    pmp.seek("val base=Cat(addr,cfg.a(0)) | ((pmpGranularity-1).U >> lgAlign) "
             "Cat(base & ~(base+1.U),((1 << lgAlign)-1).U)");
    vector<string> out;
    for (unsigned i = 0; i < unsigned(core.at("nPMPs").asInt()); ++i) {
      auto w = wire("pmp", "PMP");
      out.push_back(w);
      for (string field : {".cfg", ".addr"})
        m.assign(w + field, index("reg_pmp", i) + field);
      string t = "_pmp_mask_base_T";
      auto bits = op(t, "cat", w + ".addr", bit(t, w + ".cfg.a", 0));
      auto base = op("pmp_mask_base", "or", bits, op(t, "shr", u(3), "2"));
      t = "_pmp_mask_T";
      auto hi = op(t, "not", op(t, "tail", op(t, "add", base, one), "1"));
      m.assign(w + ".mask", op(t, "cat", op(t, "and", base, hi), u(3)));
    }
    for (unsigned i = 0; i < out.size(); ++i)
      m.assign(index("io.pmp", i), out[i]);
    s.seek("val isaMax=(BigInt(log2Ceil(xLen)-4)<<(xLen-2)) | "
           "isaStringToMask(isaString) val reg_misa=RegInit(isaMax.U)");
    string isa = core.at("useRVE").asBool() ? "E" : "I";
    isa += "M";
    if (core.at("useAtomics").asBool())
      isa += "A";
    if (((rocket || shuttle) ? core.at("fpu").type != "None"
                             : core.at("usingFPU").asBool()))
      isa += "FD";
    if (core.at("useCompressed").asBool())
      isa += "C";
    for (auto ch : isa.substr(1))
      isaMask |= 1u << (ch - 'A');
    if (rocket && core.at("haveCease").asBool())
      isa += "X";
    if (core.at("useVM").asBool())
      isa += "S";
    if ((core.at("useUser").asBool() || core.at("useVM").asBool()))
      isa += "U";
    uint64_t misa = uint64_t{2} << 62;
    for (auto ch : isa)
      misa |= 1u << (ch - 'A');
    init("reg_misa", "U", u(misa));
    s.expect("val read_mstatus=io.status.asUInt.extract(xLen-1,0) val "
             "read_mtvec=formTVec(reg_mtvec).padTo(xLen)"
             " val read_stvec=formTVec(reg_stvec).sextTo(xLen)");
    slice("read_mstatus", asUInt("read_mstatus", "io.status", "", "MStatus"),
          63, 0);
    extend("read_mtvec", formVec("read_mtvec", "reg_mtvec"), 32, "read_mtvec",
           false);
    extend("read_stvec", formVec("read_stvec", "reg_stvec"), 39, "read_stvec");
  }

  void mapping() {
    auto entry = [&](string scope, string bind) {
      s.expect("CSRs.");
      auto id = csr(s.id());
      s.expect("->");
      string x;
      if (s.take("reg_bp(reg_tselect).")) {
        string field = s.id(), v = "reg_bp[reg_tselect]." + field;
        if (field == "address") {
          s.expect(".sextTo(xLen)");
          x = extend(scope, v, 39, bind);
        } else {
          s.expect(".asUInt");
          x = asUInt(scope, v, bind,
                     field == "control" ? "BPControl" : "TExtra");
        }
      } else if (s.take("readEPC(")) {
        auto r = s.id();
        s.expect(").sextTo(xLen)");
        x = extend(scope, epc(scope, r), 40, bind);
      } else if (s.take("(read_sstatus.asUInt)(xLen-1,0)"))
        x = slice("_T", asUInt("", "read_sstatus"), 63, 0);
      else {
        x = get(s.id());
        if (x == "io") {
          s.expect(".hartid");
          x = "io.hartid";
        }
        if (s.take(".sextTo(xLen)"))
          x = extend(scope, x, 40, bind);
        else if (s.take(".asUInt") && typ.contains(x) &&
                 m.program.bundles.contains(typ.at(x)))
          x = asUInt(scope, x, bind);
      }
      add(id, x);
    };
    for (string scope : {"read_mapping", "debug_csrs"}) {
      s.seek("LinkedHashMap[Int,Bits](");
      unsigned i = 0;
      do {
        entry(scope, scope + "_" + to_string(i++) + "_2");
      } while (s.take(","));
      s.expect(")");
    }
    s.seek("val read_mnstatus=WireInit(0.U.asTypeOf(new MNStatus()))");
    zeroWire("read_mnstatus", "MNStatus");
    while (s.peek() == "read_mnstatus")
      assignment();
    s.seek("val read_fcsr=Cat(reg_frm,reg_fflags)");
    op("read_fcsr", "cat", "reg_frm", "reg_fflags");
    for (int i = 0; i < 3; ++i) {
      s.seek("option(");
      entry("", "");
      s.expect(")");
    }
    s.expect(
        "val read_vcsr=Cat(reg_vxrm.getOrElse(0.U),reg_vxsat.getOrElse(0.U))");
    op("read_vcsr", "cat", zero, zero);
    s.seek("if(coreParams.haveBasicCounters){");
    auto append = [&]() {
      s.expect("read_mapping+=");
      entry("", "");
    };
    append();
    append();
    append();
    s.seek(
        "read_mapping+=(i+CSR.firstHPE)->e read_mapping+=(i+CSR.firstMHPC)->c "
        "read_mapping+=(i+CSR.firstHPC)->c");
    for (unsigned i = 0; i < 29; ++i) {
      auto count = i < unsigned(perf) ? "value_" + to_string(i + 2) : zero;
      add(csr("mhpmevent3") + i,
          i < unsigned(perf) ? "reg_hpmevent_" + to_string(i) : zero);
      add(csr("mhpmcounter3") + i, count);
      add(csr("hpmcounter3") + i, count);
    }
    s.seek("if(usingUser){");
    append();
    s.expect("}");
    append();
    append();
    s.seek("if(usingUser){");
    append();
    s.seek("val sie_mask={val sgeip_mask=WireInit(0.U.asTypeOf(new MIP)) "
           "sgeip_mask.sgeip:=true.B read_mideleg & "
           "~(hs_delegable_interrupts|sgeip_mask.asUInt)}");
    auto mask = zeroWire("sie_mask_sgeip_mask", "MIP");
    m.assign(mask + ".sgeip", one);
    string t = "_sie_mask_T";
    auto f = op(t, "or", "hs_delegable_interrupts", asUInt("sie_mask", mask));
    op("sie_mask", "and", "read_mideleg", op(t, "not", f));
    s.expect("if(usingSupervisor){");
    value();
    value();
    s.expect("val read_sstatus=WireDefault(0.U.asTypeOf(new MStatus))");
    zeroWire("read_sstatus", "MStatus");
    while (s.peek() == "read_sstatus")
      assignment();
    while (s.peek() == "read_mapping")
      append();
    s.expect("}");
    s.seek("if(reg_pmp.nonEmpty)");
    if (!core.at("nPMPs").asInt())
      s.skipBlock();
    else {
      s.seek("val read_pmp=reg_pmp.padTo(CSR.maxPMPs,0.U.asTypeOf(new PMP))");
      auto pad = wire("read_pmp_15", "PMP");
      m.assign(pad + ".mask", u(0, 32));
      m.assign(pad + ".addr", u(0, 30));
      for (auto &[field, n] : fields("PMPConfig"))
        m.assign(pad + ".cfg" + field, u(0, n));
      auto pmp = [&](unsigned i) {
        return i < unsigned(core.at("nPMPs").asInt()) ? index("reg_pmp", i)
                                                      : pad;
      };
      for (unsigned i = 0; i < 16; i += 8) {
        vector<string> v;
        for (unsigned j = i; j < i + 8; ++j)
          v.push_back(asUInt("", pmp(j) + ".cfg", "", "PMPConfig"));
        add(csr("pmpcfg0") + i / 4, pack("", v));
      }
      for (unsigned i = 0; i < 16; ++i)
        add(csr("pmpaddr0") + i, pmp(i) + ".addr");
    }
    vector<unsigned> initial;
    Scala customBase(readSource(tree.rocket / "tile/CustomCSRs.scala"));
    customBase.seek("def chickenCSRId=");
    if (shuttle) {
      Scala source(readSource(tree.shuttle() / "exu/Core.scala"));
      source.seek("class ShuttleCustomCSRs");
      source.seek("def marchid = CustomCSR.constant(CSRs.marchid,BigInt(");
      custom.push_back(csr("marchid"));
      customMask.push_back(0);
      initial.push_back(program_detail::integer(source.next()));
      source.expect(
          ")) override def decls: Seq[CustomCSR] = super.decls :+ marchid");
    } else if (rocket) {
      Scala params(readSource(tree.rocket / "rocket/RocketCore.scala"));
      params.seek("class RocketCustomCSRs");
      params.seek("val mask=BigInt(tileParams.dcache.get.clockGate.toInt<<0 | "
                  "rocketParams.clockGate.toInt<<1 | "
                  "rocketParams.clockGate.toInt<<2 |");
      auto mask = std::stoul(params.next());
      params.expect("<<");
      mask <<= std::stoul(params.next());
      params.expect("| haveDCache.toInt <<");
      mask |= 1u << std::stoul(params.next());
      params.expect("| tileParams.icache.get.prefetch.toInt << 17) "
                    "Some(CustomCSR(chickenCSRId,mask,Some(mask)))");
      custom.push_back(std::stoul(customBase.next(), nullptr, 0));
      initial.push_back(mask);
      customMask.push_back(mask);
      params.seek("override def decls=super.decls");
      while (params.take(":+")) {
        auto name = params.id();
        custom.push_back(csr(name));
        initial.push_back(name == "marchid" ? 1 : core.at(name).asInt());
        customMask.push_back(0);
      }
    } else if (tree.boom.filename() == "v3") {
      Scala params(readSource(tree.boom / "common/parameters.scala"));
      params.seek("class BoomCustomCSRs");
      params.seek("override def chickenCSR = {");
      // The accepted configurations have both clock gates disabled.
      auto field = [&](const string &id) {
        params.seek("val " + id + " = BigInt(");
        params.expect(
            "tileParams.dcache.get.clockGate.toInt << 0 | "
            "params.clockGate.toInt << 1 | params.clockGate.toInt << 2 |");
        auto value = program_detail::integer(params.next());
        params.expect("<< 3)");
        require(value == 0 || value == 1, "invalid out-of-order CSR bit");
        return unsigned(value << 3);
      };
      unsigned mask = field("mask"), init = field("init");
      params.expect("Some(CustomCSR(chickenCSRId, mask, Some(init))) }");
      params.seek("def marchid = CustomCSR.constant(CSRs.marchid, BigInt(");
      unsigned arch = program_detail::integer(params.next());
      params.expect(
          ")) override def decls: Seq[CustomCSR] = super.decls :+ marchid");
      custom.push_back(std::stoul(customBase.next(), nullptr, 0));
      custom.push_back(csr("marchid"));
      customMask = {mask, 0};
      initial = {init, arch};
    } else {
      Scala coreParams(readSource(tree.boom / "common/parameters.scala"));
      coreParams.seek("class BoomCustomCSRs");
      for (string field : {"enableOOOCSR", "enableBPDCSR"}) {
        coreParams.seek("val " + field + "Id=");
        custom.push_back(std::stoul(coreParams.next(), nullptr, 0));
      }
      custom.push_back(std::stoul(customBase.next(), nullptr, 0));
      custom.push_back(csr("marchid"));
      coreParams.seek(
          "override def decls=enableOOOCSR.toSeq ++ enableBPDCSR.toSeq ++ "
          "bpmCSR.toSeq ++ chickenCSR ++ Seq(marchid)");
      customMask = {1, 1, 8, 0};
      initial = {1, 1, 0, 2};
    }
    s.seek("val read=io.rw.cmd =/= CSR.N && io.rw.addr === csr.id.U "
           "csr_io.ren:=read when(read && csr_io.stall){io.rw_stall:=true.B}");
    for (unsigned i = 0; i < custom.size(); ++i) {
      auto addr = custom[i];
      auto port = index("io.customCSRs", i);
      add(addr, init("reg_custom_" + to_string(i), "U64", u(initial[i], 64)));
      t = "_reg_custom_read_T";
      auto valid = op(t, "neq", "io.rw.cmd", u(0, 3));
      auto read = op("reg_custom_read", "and", valid,
                     op(t, "eq", "io.rw.addr", u(addr)));
      m.assign(port + ".ren", read);
      when(op("_reg_custom_T", "and", read, port + ".stall"));
      m.assign("io.rw_stall", one);
      end();
    }
    s.seek("Seq(CSRs.mimpid,CSRs.marchid,CSRs.mvendorid,CSRs.mconfigptr)."
           "foreach(id=>read_mapping.getOrElseUpdate(id,0.U))");
    for (auto id : {"mimpid", "marchid", "mvendorid", "mconfigptr"})
      if (!reads.contains(csr(id)))
        add(csr(id), zero);
  }

  string range(string t, string x, unsigned base) {
    auto lo = op(t, "geq", x, u(base));
    return op(t, "and", lo, op(t, "lt", x, u(base + 32)));
  }
  string fast(const string &scope) {
    auto key = s.id();
    s.expect(".keys.toList)");
    vector<unsigned> xs;
    if (key == "fp_csrs")
      xs = {csr("fflags"), csr("frm"), csr("fcsr")};
    else if (key == "debug_csrs")
      xs = {csr("dcsr"), csr("dpc"), csr("dscratch0")};
    else
      require(key == "vector_csrs", "invalid decodeFast group");
    return csrFast(m, ids, tree, scope, vars.at("addr"), xs, order);
  }
  void decode() {
    csrDecode(m, ids, tree, order, decoded, proofs);
    s.seek("val wdata=readModifyWriteCSR(io.rw.cmd,io.rw.rdata,io.rw.wdata)");
    auto t = "_wdata_T";
    auto cmd = "io.rw.cmd";
    auto set = op(t, "mux", bit(t, cmd, 1), "io.rw.rdata", zero);
    auto data = op(t, "or", set, "io.rw.wdata");
    auto clear = op(t, "andr", slice(t, cmd, 1, 0));
    op("wdata", "and", data,
       op(t, "not", op(t, "mux", clear, "io.rw.wdata", zero)));
    s.expect("val system_insn=io.rw.cmd === CSR.I");
    op("system_insn", "eq", cmd, u(4, 3));
    s.seek("val insn=ECALL.value.U | (io.rw.addr<<20)");
    op("insn", "or", u(115), op("_insn_T", "shl", "io.rw.addr", "20"));
    csrInstructions(m, ids, tree, "insn", true, proofs);
    s.seek("for(io_dec<-io.decode){");
    auto body = s;
    for (int lane = 0; lane < core.at("decodeWidth").asInt(); ++lane) {
      if (lane)
        s = body;
      auto port = index("io.decode", lane);
      vars["io_dec"] = port;
      auto addr = value();
      auto insn = csrInstructions(m, ids, tree, port + ".inst", false);
      vector<string> tags = {
          "",          "is_break",       "is_ret",         "",       "is_wfi",
          "is_sfence", "is_hfence_vvma", "is_hfence_gvma", "is_hlsv"};
      for (unsigned i = 0; i < tags.size(); ++i)
        if (!tags[i].empty())
          vars[tags[i]] = insn.at(i);
      s.seek("val "
             "is_counter=(addr.inRange(CSR.firstCtr.U,(CSR.firstCtr+CSR.nCtr)."
             "U) || addr.inRange(CSR.firstCtrH.U,(CSR.firstCtrH+CSR.nCtr).U))");
      auto counter = range("_is_counter_T", addr, csr("cycle"));
      vars["is_counter"] = op("is_counter", "or", counter,
                              range("_is_counter_T", addr, csr("cycleh")));
      for (int i = 0; i < 5; ++i)
        value();
      s.expect("val counter_addr=addr(log2Ceil(read_mcounteren.getWidth)-1,0)");
      vars["counter_addr"] = slice("counter_addr", addr, 4, 0);
      value();
      while (s.peek() == "io_dec")
        assignment();
      value();
      s.expect("val csr_exists=decodeAny(read_mapping)");
      vector<string> checks;
      for (auto code : order)
        checks.push_back(op("_csr_exists_T", "eq", addr, u(code)));
      vars["csr_exists"] = reduce("csr_exists", "or", checks, "csr_exists");
      assignment();
      assignment();
      s.expect("io_dec.write_flush:={val addr_m=");
      auto scope = flat(port + ".write_flush"), name = scope + "_addr_m";
      vars["addr_m"] = finish(name, expr(name), name);
      m.assign(port + ".write_flush", expr(scope));
      s.expect("}");
      while (s.peek() == "io_dec")
        assignment();
      s.expect("}");
    }
  }

  void writeEnable() {
    s.seek("val csr_wen=io.rw.cmd.isOneOf(");
    vector<string> tests;
    string t = "_csr_wen_T";
    do {
      s.expect("CSR.");
      auto id = s.id();
      unsigned n = id == "S" ? 6 : id == "C" ? 7 : id == "W" ? 5 : 0;
      require(n, "unsupported CSR operation");
      tests.push_back(op(t, "eq", "io.rw.cmd", u(n, 3)));
    } while (s.take(","));
    s.expect(") && !io.rw_stall");
    auto valid = reduce("csr_wen", "or", tests);
    op("csr_wen", "and", valid, neg(t, "io.rw_stall"));
    s.expect("io.csrw_counter:=Mux(coreParams.haveBasicCounters.B && csr_wen "
             "&& (io.rw.addr.inRange(CSRs.mcycle.U,(CSRs.mcycle+CSR.nCtr).U)"
             " || "
             "io.rw.addr.inRange(CSRs.mcycleh.U,(CSRs.mcycleh+CSR.nCtr).U)),"
             "UIntToOH(io.rw.addr(log2Ceil(CSR.nCtr+nPerfCounters)-1,0)),0.U)");
    t = "_io_csrw_counter_T";
    auto enabled =
        op(t, "and", u(core.at("haveBasicCounters").asBool()), "csr_wen");
    auto low = range(t, "io.rw.addr", csr("mcycle"));
    auto counters = op(t, "or", low, range(t, "io.rw.addr", csr("mcycleh")));
    auto wen = op(t, "and", enabled, counters);
    auto idx =
        slice(t, "io.rw.addr", std::bit_width(unsigned(31 + perf)) - 1, 0);
    m.assign("io.csrw_counter",
             op(t, "mux", wen, op(t, "dshl", one, idx), zero));
  }
  // Chisel assertions include the exact source text and line number.
  size_t assertOffset = 0;
  void trapAssertion() {
    auto start = s;
    s.expect("assert(");
    string test;
    if (s.take("PopCount(")) {
      vector<string> inputs;
      while (!s.take("Nil")) {
        inputs.push_back(expr(""));
        s.expect("::");
      }
      s.expect(")<=");
      require(std::has_single_bit(inputs.size()), "unsupported PopCount tree");
      for (unsigned w = 1; inputs.size() > 1; ++w) {
        vector<string> next;
        for (unsigned i = 0; i < inputs.size(); i += 2)
          next.push_back(
              slice("_T", op("_T", "add", inputs[i], inputs[i + 1]), w, 0));
        inputs = std::move(next);
      }
      test = op("_T", "leq", inputs.front(), expr(""));
    } else
      test = expr("");
    string msg;
    if (s.take(",")) {
      auto literal = s.next();
      require(literal.starts_with('"') && literal.ends_with('"'),
              "expected literal assertion text");
      msg = ": " + literal.substr(1, literal.size() - 2);
    }
    s.expect(")");
    string text;
    for (;;) {
      assertOffset = source.find("assert(", assertOffset);
      require(assertOffset != string::npos, "CSR assertion location missing");
      auto line = source.substr(assertOffset,
                                source.find('\n', assertOffset) - assertOffset);
      ++assertOffset;
      if (!start.take(line))
        continue;
      for (auto c : line) {
        if (c == '"' || c == '\\')
          text += '\\';
        text += c;
      }
      break;
    }
    auto line =
        1 + std::count(source.begin(), source.begin() + assertOffset, '\n');
    when(neg("_T", op("_T", "asUInt", "reset")));
    when(neg("_T", test));
    def("printf", "printf(clock, \"Assertion failed" + msg +
                      "\\n    at CSR.scala:" + to_string(line) + " " + text +
                      "\\n\")");
    end();
    def("assert", "assert(clock, " + test + ", \"\")");
    end();
  }
  void trapAssignment() {
    auto lhs = get(s.ref()), name = flat(lhs), t = tmp(name);
    s.expect(":=");
    string x;
    if (s.take("trimPrivilege(")) {
      x = expr(name);
      s.expect(")");
    } else if (s.take("legalizePrivilege(")) {
      auto p = expr(name);
      s.expect(")");
      x = op(t, "mux", op(t, "eq", p, u(ints.at("PRV.H"))), u(ints.at("PRV.U")),
             p);
    } else if (s.take("readEPC(")) {
      x = epc(name, expr(name));
      s.expect(")");
    } else if (s.take("RegEnable(")) {
      auto set = expr(name);
      s.expect(",");
      auto reset = expr(name);
      s.expect(",");
      auto enabled = expr(name);
      s.expect(")");
      x = init(name + "_r", "U1", reset);
      when(enabled);
      m.assign(x, set);
      end();
    } else
      x = expr(name);
    m.assign(lhs, x);
  }
  void trapBody() {
    s.expect("{");
    while (!s.take("}")) {
      if (s.peek() == "when")
        trapWhen();
      else if (s.peek() == "assert")
        trapAssertion();
      else if (s.take("val ret_prv=WireInit(UInt(),DontCare)"))
        wire("ret_prv", "U", "DontCare");
      else
        trapAssignment();
    }
  }
  void trapWhen() {
    s.expect("when");
    for (unsigned level = 0;; ++level) {
      s.expect("(");
      when(expr(""));
      s.expect(")");
      trapBody();
      if (s.take(".elsewhen")) {
        otherwise();
        continue;
      }
      if (s.take(".otherwise")) {
        otherwise();
        trapBody();
      }
      for (unsigned i = 0; i <= level; ++i)
        end();
      break;
    }
  }
  void trapCoverage() {
    s.expect("for(i<-0 until supported_interrupts.getWidth){");
    auto loop = [&](unsigned n, uint64_t mask) {
      auto body = s;
      for (unsigned i = 0; i < n; ++i)
        if (mask & (uint64_t(1) << i)) {
          s = body;
          ints["i"] = i;
          value();
          value();
          while (s.take("property.cover(")) {
            expr("");
            s.expect(",s");
            s.next();
            s.expect(")");
          }
          s.expect("}");
        }
      ints.erase("i");
      vars.erase("en");
      vars.erase("delegable");
    };
    loop(fields("MIP").size(), ~uint64_t(0));
    s.expect("for(i<-0 until xLen){val supported_exceptions:BigInt=");
    uint64_t mask = std::stoull(s.next(), nullptr, 0);
    while (s.take("|(if(")) {
      auto cond = ints.at(s.id());
      if (s.take("&& !coreParams.misaWritable"))
        cond = cond && !(rocket && core.at("misaWritable").asBool());
      s.expect(")");
      auto positive = std::stoull(s.next(), nullptr, 0);
      s.expect("else");
      auto negative = std::stoull(s.next(), nullptr, 0);
      s.expect(")");
      mask |= cond ? positive : negative;
    }
    s.expect("if(((supported_exceptions>>i)&1)!=0){");
    loop(ints.at("xLen"), mask);
    s.expect("}");
  }
  void csrCover() {
    s.expect("val "
             "coverable_counters=read_mapping.filterNot{case(k,_)=>k>=CSR."
             "firstHPC+nPerfCounters && k<CSR.firstHPC+CSR.nHPM}");
    s.expect("coverable_counters.foreach({case(k,v)=>{when(!k.U(11,10).andR){"
             "property.cover(io.rw.cmd.isOneOf(");
    Scala cmds(source);
    cmds.seek("object CSR {val SZ=");
    auto width = std::stoul(cmds.next());
    std::map<string, string> codes;
    for (string key : {"R", "W", "S", "C"}) {
      cmds.seek("def " + key + "=");
      auto x = std::stoul(cmds.next());
      cmds.expect(".U(SZ.W)");
      codes[key] = u(x, width);
    }
    vector<string> writeOps;
    do {
      s.expect("CSR.");
      writeOps.push_back(codes.at(s.id()));
    } while (s.take(","));
    s.expect(") && io.rw.addr===k.U,");
    s.next();
    s.expect("+k.toString,");
    s.next();
    s.expect(")}.otherwise{property.cover(io.rw.cmd===CSR.");
    auto readOp = codes.at(s.id());
    s.expect("&& io.rw.addr===k.U,");
    s.next();
    s.expect("+k.toString,");
    s.next();
    s.expect(")}}})");
    unsigned first = csr("hpmcounter3"),
             count = core.at("nPerfCounters").asInt();
    for (auto address : order) {
      if (address >= first + count && address < first + 29)
        continue;
      when(neg("_T", op("_T", "andr", u(address >> 10, 2))));
      vector<string> matches;
      for (auto &code : writeOps)
        matches.push_back(op("_T", "eq", "io.rw.cmd", code));
      auto wr = reduce("", "or", matches);
      op("_T", "and", wr, op("_T", "eq", "io.rw.addr", u(address)));
      otherwise();
      auto rd = op("_T", "eq", "io.rw.cmd", readOp);
      op("_T", "and", rd, op("_T", "eq", "io.rw.addr", u(address)));
      end();
    }
  }
  void traps() {
    ints["usingCompressed"] = 1;
    ints["cause.getWidth"] = ints.at("xLen");
    value();
    s.expect("val cause_lsbs=cause(log2Ceil(1+CSR.busErrorIntCause)-1,0)");
    slice("cause_lsbs", "cause",
          std::bit_width(ints.at("CSR.busErrorIntCause")) - 1, 0);
    s.expect("val cause_deleg_lsbs=cause(log2Ceil(xLen)-1,0)");
    slice("cause_deleg_lsbs", "cause", std::bit_width(ints.at("xLen") - 1) - 1,
          0);
    for (int i = 0; i < 4; ++i)
      value();
    for (string name : {"debugEntry", "debugException"}) {
      s.expect("val " + name + "=p(DebugModuleKey).map(_." + name +
               ").getOrElse(BigInt(");
      vars[name] = u(std::stoull(s.next(), nullptr, 0));
      s.expect("))");
    }
    value();
    value();
    value();
    s.expect("def mtvecBaseAlign=");
    ints["mtvecBaseAlign"] = std::stoul(s.next());
    s.expect("def mtvecInterruptAlign={require(reg_mip.getWidth<=xLen) "
             "log2Ceil(xLen)}");
    ints["mtvecInterruptAlign"] = std::bit_width(ints.at("xLen") - 1);
    s.expect("val notDebugTVec={");
    while (s.take("val")) {
      auto key = s.id();
      s.expect("=");
      auto name = "notDebugTVec_" + key;
      vars[key] = finish(name, expr(name), name);
    }
    finish("notDebugTVec", expr("notDebugTVec"), "notDebugTVec");
    s.expect("}");
    value();
    value();
    value();
    for (string key : {"Int", "Xcpt"}) {
      auto suffix = key == "Int" ? "interrupt" : "exception";
      s.expect("val nmiTVec" + key + "=io.interrupts.nmi.map(nmi=>nmi.rnmi_" +
               suffix + "_vector).getOrElse(");
      vars["nmiTVec" + key] = expr("nmiTVec" + key);
      s.expect(")");
    }
    while (s.peek() == "val")
      value();
    while (s.peek() == "io")
      trapAssignment();
    value();
    trapAssertion();
    trapWhen();
    trapWhen();
    s.expect("io.interrupts.nmi.map(nmi=>when(nmi.rnmi)");
    s.skipBlock();
    s.expect(")");
    trapWhen();
    trapWhen();
    trapAssertion();
    trapAssertion();
    s.expect("val epc=formEPC(");
    auto pc = expr("epc");
    s.expect(")");
    op("epc", "not", op("_epc_T", "or", op("_epc_T", "not", pc), one));
    value();
    trapWhen();
    trapCoverage();
    trapWhen();
    while (s.peek() == "io")
      trapAssignment();
    for (string key : {"custom", "rocc"}) {
      s.expect("for((io,reg)<-io." + key + "CSRs zip reg_" + key + ")");
      auto body = s;
      if (key == "rocc") {
        s.skipBlock();
        continue;
      }
      for (unsigned i = 0; i < custom.size(); ++i) {
        s = body;
        vars["io"] = index("io.customCSRs", i);
        vars["reg"] = "reg_custom_" + to_string(i);
        trapBody();
      }
      vars.erase("io");
      vars.erase("reg");
    }
    s.expect(
        "io.rw.rdata:=Mux1H(for((k,v)<-read_mapping)yield decoded_addr(k)->v)");
    vector<string> words;
    for (auto address : order)
      words.push_back(op("_io_rw_rdata_T", "mux", decoded.at(address),
                         reads.at(address), zero));
    m.assign("io.rw.rdata", wire("_io_rw_rdata_WIRE", "U",
                                 reduce("io_rw_rdata", "or", words)));
    csrCover();
    s.expect(
        "val "
        "set_vs_dirty=WireDefault(io.vector.map(_.set_vs_dirty).getOrElse(");
    wire("set_vs_dirty", "U1", expr("set_vs_dirty"));
    s.expect(")) io.vector.foreach");
    s.skipBlock();
    s.expect(
        "val set_fs_dirty=WireDefault(io.set_fs_dirty.getOrElse(false.B))");
    wire("set_fs_dirty", "U1", rocket ? zero : "io.set_fs_dirty");
    s.expect("if(coreParams.haveFSDirty)");
    if (rocket)
      s.skipBlock();
    else
      trapBody();
    trapAssignment();
    trapWhen();
    s.expect("io.vector.foreach");
    s.skipBlock();
  }

  // CSRFile write logic, evaluated with the same expression scope as CSR reads.
  // Scala's optional features prune entire blocks at elaboration time.
  string writeCast(string id, string type, string input,
                   bool temporary = false) {
    const auto &fs = fields(type);
    unsigned width = 0;
    for (const auto &field : fs)
      width += field.second;
    auto w = "_" + id + "_WIRE";
    auto out = wire(temporary ? w : id, type);
    auto data = wire(w, bits(width), input);
    unsigned lo = 0;
    for (const auto &[field, n] : fs) {
      m.assign(out + field, slice(tmp(id), data, lo + n - 1, lo));
      lo += n;
    }
    vars[id] = out;
    return out;
  }
  string eventMask() {
    Scala events(readSource(tree.rocket / "rocket/Events.scala"));
    events.seek("val setMask=(BigInt(1)<<eventSetIdBits)-1 val "
                "maskMask=((BigInt(1)<<eventSets.map(_.size).max)-1)<<"
                "maxEventSetIdBits eventSel & (setMask|maskMask).U");
    events.seek("private def eventSetIdBits=log2Ceil(eventSets.size) private "
                "def maxEventSetIdBits=");
    auto shift = std::stoul(events.next());
    Scala boot(readSource(tree.boom / "exu/core.scala"));
    boot.seek("val perfEvents=new freechips.rocketchip.rocket.EventSets(Seq(");
    unsigned sets = 0, maxEvents = 0;
    do {
      boot.expect("new "
                  "freechips.rocketchip.rocket.EventSet((mask,hits)=>(mask&"
                  "hits).orR,Seq(");
      unsigned depth = 1, n = 0;
      while (depth) {
        auto token = boot.next();
        if (token == "(") {
          if (depth == 1)
            ++n;
          ++depth;
        }
        if (token == ")")
          --depth;
      }
      boot.expect(")");
      ++sets;
      maxEvents = std::max(maxEvents, n);
    } while (boot.take(","));
    boot.expect("))");
    require(sets > 1 && maxEvents && shift && shift < 64 &&
                maxEvents <= 64 - shift &&
                unsigned(std::bit_width(sets - 1)) <= shift,
            "invalid BOOM perf event sets");
    return u((std::bit_ceil(sets) - 1) |
             (((uint64_t(1) << maxEvents) - 1) << shift));
  }
  void counterWrite(unsigned addr, unsigned i, unsigned width) {
    when(decoded.at(addr));
    auto data = slice("_T", "wdata", width - 1, 0);
    m.assign(numbered("small", i), data);
    m.assign(numbered("large", i),
             op("_large_T", "shr", data, to_string(std::bit_width(width - 1))));
    end();
  }
  void writeValue() {
    auto id = s.id();
    s.expect("=");
    if (s.take("isaStringToMask(isaMaskString).U(xLen.W)")) {
      vars[id] = u(isaMask, 64);
      return;
    }
    if (id == "f") {
      vars[id] = finish(id, expr(id), id);
      return;
    }
    string x;
    if (s.take("readModifyWriteCSR(")) {
      auto cmd = expr(id);
      s.expect(",");
      string read;
      if (s.take("bp.control.asUInt"))
        read = asUInt(id, get("bp.control"), "", "BPControl");
      else
        read = expr(id);
      s.expect(",");
      auto wd = expr(id);
      s.expect(")");
      auto saved = s;
      s = Scala(source);
      s.seek("def readModifyWriteCSR(cmd:UInt,rdata:UInt,wdata:UInt)={");
      auto outer = vars;
      vars["cmd"] = cmd;
      vars["rdata"] = read;
      vars["wdata"] = wd;
      x = expr(id);
      s.expect("}");
      s = saved;
      vars = outer;
    } else if (s.take(
                   "((read_mip & ~read_mideleg) | (wdata & read_mideleg))")) {
      auto t = tmp(id);
      auto keep =
          op(t, "and", get("read_mip"), op(t, "not", get("read_mideleg")));
      x = op(t, "or", keep, op(t, "and", "wdata", get("read_mideleg")));
    } else {
      s.expect("wdata");
      x = get("wdata");
    }
    if (s.take(".asTypeOf(bp.control)")) {
      writeCast(id, "BPControl", x);
      return;
    }
    s.expect(".asTypeOf(new");
    auto type = s.id();
    s.take("()");
    s.expect(")");
    writeCast(id, type, x);
  }
  void writeAssignment() {
    auto ref = s.ref();
    if (ref.ends_with(".write")) {
      s.expect("(wdata)");
      auto body = Scala(source);
      body.seek("class Envcfg extends Bundle");
      body.seek(
          "def write(wdata:UInt){val new_envcfg=wdata.asTypeOf(new Envcfg)");
      auto reg = ref.substr(0, ref.size() - 6);
      auto x = writeCast("new_envcfg", "Envcfg", "wdata");
      while (!body.take("}")) {
        auto field = body.id();
        body.expect(":=new_envcfg.");
        m.assign(reg + "." + field, x + "." + body.id());
      }
      return;
    }
    auto dest = get(ref), name = flat(dest), t = tmp(name);
    s.expect(":=");
    string x;
    if (s.take("~(~wdata | (!f << ('d' - 'a'))) & mask | reg_misa & ~mask")) {
      auto inv = op(t, "not", "wdata");
      auto force = op(t, "shl", neg(t, get("f")), to_string('d' - 'a'));
      auto masked =
          op(t, "and", op(t, "not", op(t, "or", inv, force)), get("mask"));
      x = op(t, "or", masked,
             op(t, "and", "reg_misa", op(t, "not", get("mask"))));
    } else if (s.take("wdata.asTypeOf(bp.control)")) {
      x = writeCast(name, "BPControl", "wdata", true);
    } else if (s.take("legalizePrivilege(")) {
      auto p = expr(name);
      s.expect(")");
      x = op(t, "mux", op(t, "eq", p, u(ints.at("PRV.H"))), u(ints.at("PRV.U")),
             p);
    } else if (s.take("formEPC(")) {
      x = expr(name);
      s.expect(")");
      x = op(t, "not", op(t, "or", op(t, "not", x), one));
    } else if (s.take("formFS(")) {
      x = expr(name);
      if (rocket)
        x = op(t, "mux", op(t, "orr", x), u(3, 2), u(0, 2));
      s.expect(")");
    } else if (s.take("formVS(")) {
      expr(name);
      s.expect(")");
      x = zero;
    } else if (s.take("wdata & "
                      "((BigInt(1)<<(xLen-1))+(BigInt(1)<<whichInterrupt."
                      "getWidth)-1).U")) {
      // RV64 MIP has sixteen bits, hence a four-bit interrupt index.
      x = op(t, "and", "wdata",
             u((uint64_t(1) << 63) |
               (std::bit_ceil(unsigned(fields("MIP").size())) - 1)));
    } else if (s.take("wdata & ~2.U(xLen.W)")) {
      x = op(t, "and", "wdata", op(t, "not", u(2, 64)));
    } else if (s.take("wdata >> reg_fflags.getWidth")) {
      x = op(t, "shr", "wdata", "5");
    } else if (s.take("new_satp.mode & satp_valid_modes.reduce(_|_).U")) {
      x = op(t, "and", "new_satp.mode", u(8));
    } else if (s.take("new_satp.ppn(ppnBits-1,0)")) {
      x = slice(t, "new_satp.ppn", 19, 0);
    } else
      x = expr(name);
    m.assign(dest, x);
  }
  void breakpointWrites() {
    s.expect("{");
    writeStatement();
    s.expect("for((bp,i)<-reg_bp.zipWithIndex){");
    auto loop = s;
    auto count = core.at("nBreakpoints").asInt();
    const int slots =
        1 << std::max(1, int(std::bit_width(unsigned(count - 1))));
    for (int i = 0; i < slots; ++i) {
      s = loop;
      auto prev = index("reg_bp", i - 1) + ".control.",
           next = index("reg_bp", i + 1) + ".control.";
      ints["i"] = i;
      vars["bp"] = index("reg_bp", i);
      s.expect("when(");
      when(expr(""));
      s.expect("){");
      writeStatement();
      s.expect("when(decoded_addr(CSRs.tdata3))");
      when(decoded.at(csr("tdata3")));
      s.skipBlock();
      end();
      s.expect("when(decoded_addr(CSRs.tdata1)){");
      when(decoded.at(csr("tdata1")));
      writeAssignment();
      for (string field : {"Chain", "DMode"}) {
        auto key = field == "Chain" ? string("chain") : string("dmode");
        s.expect("val prev" + field +
                 "=if(i==0)false.B else reg_bp(i-1).control." + key);
        vars["prev" + field] = i ? prev + key : zero;
      }
      for (string field : {"Chain", "DMode"}) {
        auto key = field == "Chain" ? string("chain") : string("dmode");
        s.expect("val next" + field +
                 "=if(i>=nBreakpoints-1)true.B else reg_bp(i+1).control." +
                 key);
        vars["next" + field] = i >= count - 1 ? one : next + key;
      }
      s.expect("val");
      writeValue();
      s.expect("val dMode=");
      vars["dMode"] = finish("dMode", expr("dMode"), "dMode");
      writeAssignment();
      s.expect("when(");
      when(expr(""));
      s.expect("){");
      writeAssignment();
      s.expect("}.otherwise{");
      otherwise();
      writeAssignment();
      s.expect("}");
      end();
      writeAssignment();
      s.expect("}}");
      end();
      end();
    }
    ints.erase("i");
    vars.erase("bp");
    s.expect("}}");
  }
  void writeStatement() {
    if (s.take(";"))
      return;
    if (rocket && s.take("if(nBreakpoints>0)")) {
      breakpointWrites();
      return;
    }
    if (s.take("if(")) {
      bool enabled;
      if (s.take("usingSupervisor || usingFPU"))
        enabled = true;
      else if (s.take("asIdBits>0") || s.take("nBreakpoints>0"))
        enabled = false;
      else if (s.take("coreParams.misaWritable"))
        enabled = rocket && core.at("misaWritable").asBool();
      else if (s.take("coreParams.haveBasicCounters") || s.take("usingFPU") ||
               s.take("mtvecWritable"))
        enabled = true;
      else
        enabled = ints.at(s.id());
      s.expect(")");
      if (enabled)
        writeStatement();
      else if (s.peek() == "{")
        s.skipBlock();
      else if (s.take("reg_satp.asid:=new_satp.asid(asIdBits-1,0)")) {
      } else if (s.take("reg_dcsr.v:=new_dcsr.v")) {
      } else
        s.expect("reg_misa := ~(~wdata | (!f << ('d' - 'a'))) & mask | "
                 "reg_misa & ~mask");
    } else if (s.take("{")) {
      while (!s.take("}"))
        writeStatement();
    } else if (s.take("when(")) {
      string cond;
      if (s.take("decoded_addr(CSRs.")) {
        cond = decoded.at(csr(s.id()));
        s.expect(")");
      } else if (s.take("new_satp.mode.isOneOf(satp_valid_modes.map(_.U))")) {
        auto bare = op("_T", "eq", "new_satp.mode", zero);
        cond = op("_T", "or", bare, op("_T", "eq", "new_satp.mode", u(8)));
      } else
        cond = expr("");
      s.expect(")");
      when(cond);
      writeStatement();
      end();
    } else if (s.take("val"))
      writeValue();
    else if (s.take("for(((e,c),i)<-(reg_hpmevent zip "
                    "reg_hpmcounter).zipWithIndex){")) {
      s.expect("writeCounter(i+CSR.firstMHPC,c,wdata) "
               "when(decoded_addr(i+CSR.firstHPE)){e:=perfEventSets."
               "maskEventSelector(wdata)}}");
      auto mask = perf ? eventMask() : zero;
      for (unsigned i = 0; i < unsigned(core.at("nPerfCounters").asInt());
           ++i) {
        counterWrite(csr("mhpmcounter3") + i, 2 + i, 40);
        when(decoded.at(csr("mhpmevent3") + i));
        auto dest = "reg_hpmevent_" + to_string(i);
        m.assign(dest, op(tmp(dest), "and", "wdata", mask));
        end();
      }
    } else if (s.take("writeCounter(CSRs.")) {
      auto address = csr(s.id());
      s.expect(",");
      auto id = s.id();
      s.expect(",wdata)");
      require(id == "reg_cycle" || id == "reg_instret",
              "unknown basic counter");
      counterWrite(address, id == "reg_cycle", 64);
    } else if (s.take("reg_dscratch1.foreach") ||
               s.take("reg_mcontext.foreach") || s.take("reg_scontext.foreach"))
      s.skipBlock();
    else
      writeAssignment();
  }
  void pmpWrites() {
    s.expect("if(reg_pmp.nonEmpty)for(((pmp,next),i)<-(reg_pmp zip "
             "(reg_pmp.tail :+ reg_pmp.last)).zipWithIndex)");
    Scala p(readSource(tree.rocket / "rocket/PMP.scala"));
    p.seek("def torNotNAPOT=cfg.a(0) def tor= !napot && torNotNAPOT def "
           "cfgLocked=cfg.l def addrLocked(next:PMPReg)=cfgLocked || "
           "next.cfgLocked && next.tor");
    unsigned n = core.at("nPMPs").asInt();
    if (!n)
      s.skipBlock();
    auto body = s;
    for (unsigned i = 0; i < n; ++i) {
      s = body;
      s.expect(
          "{require(xLen % pmp.cfg.getWidth == 0) "
          "when(decoded_addr(CSRs.pmpcfg0+pmpCfgIndex(i)) && !pmp.cfgLocked){");
      auto reg = index("reg_pmp", i),
           next = index("reg_pmp", std::min(i + 1, n - 1));
      vars["pmp"] = reg;
      auto a = decoded.at(csr("pmpcfg0") + 2 * (i / 8));
      when(op("_T", "and", a, neg("_T", reg + ".cfg.l")));
      s.expect("val newCfg=(wdata >> ((i*pmp.cfg.getWidth)%xLen)).asTypeOf(new "
               "PMPConfig())");
      writeCast("newCfg", "PMPConfig",
                op("_newCfg_T", "shr", "wdata", to_string((i * 8) % 64)));
      writeAssignment();
      writeAssignment();
      s.expect("if(pmpGranularity.log2>PMP.lgAlign) "
               "pmp.cfg.a:=Cat(newCfg.a(1),newCfg.a.orR) }");
      end();
      s.expect("when(decoded_addr(CSRs.pmpaddr0+i) && !pmp.addrLocked(next)){");
      auto noNapot = neg("_T", bit("_T", next + ".cfg.a", 1));
      auto tor = op("_T", "and", noNapot, bit("_T", next + ".cfg.a", 0));
      auto locked =
          op("_T", "or", reg + ".cfg.l", op("_T", "and", next + ".cfg.l", tor));
      when(op("_T", "and", decoded.at(csr("pmpaddr0") + i), neg("_T", locked)));
      writeAssignment();
      s.expect("}}");
      end();
    }
    vars.erase("pmp");
  }
  void writes() {
    s.expect("when(csr_wen){val scause_mask=((BigInt(1)<<(xLen-1))+");
    auto mask = std::stoull(s.next());
    s.expect(").U val satp_valid_modes=0 +: (minPgLevels to pgLevels).map(new "
             "PTBR().pgLevelsToMode(_))");
    vars["scause_mask"] = u((uint64_t(1) << 63) + mask);
    ints["usingCompressed"] = 1;
    when("csr_wen");
    Scala helper(source);
    helper.seek("def writeCounter(lo:Int,ctr:WideCounter,wdata:UInt)");
    helper.seek("else {when(decoded_addr(lo)){ctr:=wdata(ctr.getWidth-1,0)}}");
    while (true) {
      auto check = s;
      if (check.take("if(reg_pmp.nonEmpty)"))
        break;
      writeStatement();
    }
    pmpWrites();
    s.expect("def writeCustomCSR(io:CustomCSRIO,csr:CustomCSR,reg:UInt)={val "
             "mask=csr.mask.U(xLen.W) when(decoded_addr(csr.id)){");
    auto body = s;
    for (unsigned i = 0; i < custom.size(); ++i) {
      s = body;
      vars["mask"] = u(customMask.at(i), 64);
      vars["reg"] = "reg_custom_" + to_string(i);
      vars["io"] = index("io.customCSRs", i);
      when(decoded.at(custom[i]));
      while (!s.take("}"))
        writeStatement();
      end();
    }
    vars.erase("io");
    vars.erase("reg");
    vars.erase("mask");
    s.expect("} "
             "for((io,csr,reg)<-(io.customCSRs,customCSRs,reg_custom).zipped){"
             "writeCustomCSR(io,csr,reg)}");
    s.expect("for((io,csr,reg)<-(io.roccCSRs,roccCSRs,reg_rocc).zipped){"
             "writeCustomCSR(io,csr,reg)} if(usingVector)");
    s.skipBlock();
    s.expect("}");
    end();
  }

  void resetAndTrace() {
    s.expect("def setCustomCSR(io:CustomCSRIO,csr:CustomCSR,reg:UInt)={val "
             "mask=csr.mask.U(xLen.W) when(io.set){"
             " reg:=(io.sdata & mask) | (reg & ~mask) } }");
    for (unsigned i = 0; i < custom.size(); ++i) {
      string port = index("io.customCSRs", i),
             id = "reg_custom_" + to_string(i), mask = u(customMask.at(i), 64),
             t = tmp(id);
      when(port + ".set");
      auto write = op(t, "and", port + ".sdata", mask);
      auto keep = op(t, "and", id, op(t, "not", mask));
      m.assign(id, op(t, "or", write, keep));
      end();
    }
    s.seek("io.vector.map");
    s.skipBlock();
    s.expect("when(reset.asBool){");
    when(op("_T", "asUInt", "reset"));
    while (!s.take("}"))
      assignment();
    end();
    s.expect("if(!usingVM)");
    s.skipBlock();
    for (string guard :
         {"!usingHypervisor", "!(asIdBits>0)", "!(vmIdBits>0)"}) {
      s.expect("if(" + guard + "){");
      while (!s.take("}"))
        assignment();
    }
    s.expect("reg_vsstatus.xs:=(if(usingRoCC)3.U else 0.U) if(nBreakpoints<=1) "
             "reg_tselect:=0.U");
    m.assign("reg_vsstatus.xs", zero);
    m.assign("reg_tselect", zero);
    Scala bp(readSource(tree.rocket / "rocket/Breakpoint.scala"));
    bp.seek("def tType=");
    auto kind = u(std::stoul(bp.next()));
    bp.expect("def maskMax=");
    auto maximum = u(std::stoul(bp.next()));
    s.expect("for(bpc<-reg_bp map {_.control}) {");
    auto loop = s;
    for (unsigned i = 0; i < 2; ++i) {
      if (i)
        s = loop;
      auto id = index("reg_bp", i) + ".control";
      vars["bpc"] = id;
      s.expect("bpc.ttype:=bpc.tType.U bpc.maskmax:=bpc.maskMax.U");
      m.assign(id + ".ttype", kind);
      m.assign(id + ".maskmax", maximum);
      while (s.peek() == "bpc")
        assignment();
      s.seek("when(reset.asBool){");
      when(op("_T", "asUInt", "reset"));
      while (!s.take("}"))
        assignment();
      end();
      s.expect("}");
    }
    s.expect("for(bpx<-reg_bp map {_.textra}) { "
             "if(coreParams.mcontextWidth==0)bpx.mselect:=false.B"
             " if(coreParams.scontextWidth==0)bpx.sselect:=false.B }");
    for (unsigned i = 0; i < 2; ++i)
      for (string field : {"mselect", "sselect"})
        m.assign(index("reg_bp", i) + ".textra." + field, zero);
    s.expect("for(bp<-reg_bp drop nBreakpoints)bp:=0.U.asTypeOf(new BP())");
    for (unsigned i = core.at("nBreakpoints").asInt(); i < 2; ++i) {
      auto id = index("reg_bp", i), w = wire("_" + flat(id) + "_WIRE", "BP");
      for (auto &[field, width] : fields("TExtra"))
        m.assign(w + ".textra" + field, width ? u(0, width) : "DontCare");
      m.assign(w + ".address", u(0, 39));
      for (auto &[field, width] : fields("BPControl"))
        m.assign(w + ".control" + field, u(0, width));
      m.assign(id, w);
    }
    s.expect(
        "for(pmp<-reg_pmp){pmp.cfg.res:=0.U when(reset.asBool){pmp.reset()}}");
    Scala pmp(readSource(tree.rocket / "rocket/PMP.scala"));
    pmp.seek("def reset():Unit={cfg.a:=0.U cfg.l:=0.U }");
    for (int i = 0; i < core.at("nPMPs").asInt(); ++i) {
      auto q = index("reg_pmp", i) + ".cfg";
      m.assign(q + ".res", zero);
      when(op("_T", "asUInt", "reset"));
      m.assign(q + ".a", zero);
      m.assign(q + ".l", zero);
      end();
    }
    s.expect("for(((t,insn),i)<-(io.trace zip io.inst).zipWithIndex){");
    auto trace = s;
    for (int i = 0; i < core.at("retireWidth").asInt(); ++i) {
      if (i)
        s = trace;
      vars["t"] = index("io.trace", i);
      vars["insn"] = index("io.inst", i);
      vars["i"] = u(i);
      for (unsigned j = 0; j < 8; ++j)
        assignment();
      s.expect("t.wdata.foreach(_:=DontCare) }");
    }
  }

  void run() {
    status();
    registers();
    counters();
    interrupts();
    protect();
    mapping();
    decode();
    traps();
    writeEnable();
    writes();
    resetAndTrace();
    native::expandPLA(m.cls.body);
  }
};
} // namespace
void csrClasses(std::set<string> &keys, const Boundary &) {
  keys.insert(csrName);
}
void buildCsr(Program &p, const Tree &tree, const Boundary &b,
              const Value &tile, vector<CsrProof> *proofs) {
  if (tile.at("core").type == "ShuttleCoreParams") {
    b.requireManagers();
    Scala boot(readSource(tree.shuttle() / "exu/Core.scala"));
    boot.seek("val csr=Module(new CSRFile(events,(new "
              "ShuttleCustomCSRs).decls,tile.roccCSRs.flatten))");
  } else if (tile.at("core").type == "RocketCoreParams") {
    b.requireManagers();
    require(!tile.at("icache").at("prefetch").asBool() &&
                !tile.at("dcache").at("clockGate").asBool() &&
                tile.at("dcache").at("scratch").type == "None" &&
                !tile.at("core").at("branchPredictionModeCSR").asBool(),
            "unsupported Rocket custom CSRs");
    Scala boot(readSource(tree.rocket / "rocket/RocketCore.scala"));
    boot.seek("val csr=Module(new "
              "CSRFile(perfEvents,coreParams.customCSRs.decls,tile.roccCSRs."
              "flatten,tile.rocketParams.beuAddr.isDefined))");
  } else {
    bool v3 = tree.boom.filename() == "v3";
    b.requireLargeBoom(!v3);
    Scala boot(readSource(tree.boom / "exu/core.scala"));
    boot.seek("val csr=Module(new "
              "freechips.rocketchip.rocket.CSRFile(perfEvents,boomParams."
              "customCSRs.decls");
    if (!v3)
      boot.expect(",roccCSRs.flatten");
    boot.expect("))");
  }
  Module m(p, csrName, csrName, "io", csrPort(p, tree, tile.at("core"), b));
  Csr x(m, tree, tile.at("core"));
  x.proofs = proofs;
  x.run();
}
} // namespace native::upstream
