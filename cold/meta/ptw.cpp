#include "execution.h"
#include "plru.h"
#include <bit>
#include <sstream>

// The Sv39 walker supports BOOM's single-way L2 TLB and both
// non-leaf PTE caches generated for Rocket. Hardware expressions (including PTE
// methods and branch conditions) are parsed directly from PTW.scala.
namespace native::upstream {
namespace {
const string zero = "0.U(1.W)", one = "1.U(1.W)";
string lit(uint64_t n, unsigned w = 0) {
  if (!w)
    w = std::max<unsigned>(1, std::bit_width(n));
  return to_string(n) + ".U(" + to_string(w) + ".W)";
}
bool number(string_view v) {
  return !v.empty() && v.size() <= 8 &&
         v.find_first_not_of("0123456789") == string_view::npos;
}
unsigned num(const string &v) {
  require(number(v), "expected static integer in PTW, got " + v);
  return std::stoul(v);
}
string flatten(string x) {
  for (auto &c : x)
    if (c == '.' || c == '[')
      c = '_';
  std::erase(x, ']');
  return x;
}
string vectorType(unsigned n, unsigned w) {
  return "Vec(" + to_string(n) + ", " + bits(w) + ")";
}
struct PTW : Module {
  const Tree &tree;
  const Boundary &boundary;
  std::map<string, string> env, methods;
  std::map<string, unsigned> serial;
  std::map<string, vector<std::pair<string, unsigned>>> fields;
  string target;
  vector<string> lines;
  unsigned levels, xlen, paddr, ppn, vpn, ways, sets, entries, indexBits,
      portCount, pmpCount;
  unsigned page = 12, levelBits = 9;
  bool hasChickenCSR = true;
  unsigned clockGateBit = 0, chickenIndex = 2, pteEntries = 0;
  static unsigned shuttlePorts(const Tree &t) {
    Scala ports(readSource(t.shuttle() / "common/Tile.scala"));
    ports.seek("val nPTWPorts=");
    auto n = num(ports.next());
    ports.expect("+ roccs.map(_.nPTWPorts).sum");
    ports.seek("new PTW(outer.nPTWPorts)");
    require(n == 2, "unsupported Shuttle PTW clients");
    return n;
  }
  static string interface(Program &p, const Tree &t, const Value &tile) {
    if (tile.type == "ShuttleTileParams") {
      record(
          p, "ShuttlePTWIO",
          {"flip requestor: Vec(" + to_string(shuttlePorts(t)) + ", TLBPTWIO)",
           "mem: HellaCacheIO", "dpath: DatapathPTWIO"});
      return "ShuttlePTWIO";
    }
    if (tile.type != "RocketTileParams" && t.boom.filename() == "v3") {
      record(p, "BoomPTWIO", {"flip requestor: Vec(3, TLBPTWIO)",
                             "mem: HellaCacheIO", "dpath: DatapathPTWIO"});
      return "BoomPTWIO";
    }
    if (tile.type != "RocketTileParams")
      return "Bundle_113";
    Scala ports(readSource(t.rocket / "rocket/PTW.scala"));
    ports.seek("var nPTWPorts=");
    auto n = num(ports.next());
    ports.seek("new PTW(outer.nPTWPorts)");
    Scala front(readSource(t.rocket / "rocket/Frontend.scala"));
    front.seek("nPTWPorts+=");
    n += num(front.next());
    require(n == 2, "unsupported Rocket PTW clients");
    record(p, "RocketPTWIO",
           {"flip requestor: Vec(" + to_string(n) + ", TLBPTWIO)",
            "mem: HellaCacheIO", "dpath: DatapathPTWIO"});
    return "RocketPTWIO";
  }
  PTW(Program &p, const Tree &t, const Boundary &b, const Value &tile)
      : Module(p, "PTW", "PTW", "io", interface(p, t, tile)), tree(t),
        boundary(b) {
    auto &core = tile.at("core");
    auto rocket = tile.type == "RocketTileParams";
    auto shuttle = tile.type == "ShuttleTileParams";
    levels = core.at("pgLevels").asInt();
    xlen = core.at("xLen").asInt();
    paddr = b.addressBits;
    ppn = paddr - page;
    vpn = levels * levelBits;
    ways = core.at("nL2TLBWays").asInt();
    entries = core.at("nL2TLBEntries").asInt();
    pmpCount = core.at("nPMPs").asInt();
    require(levels == 3 && xlen == 64 && paddr == 32 && ways == 1 &&
                entries == (rocket ? 0u : 512u) &&
                pmpCount == (shuttle ? 0u : 8u) && core.at("useVM").asBool() &&
                !tile.at("dcache").at("clockGate").asBool(),
            "unsupported linked PTW geometry");
    sets = entries / ways;
    indexBits = sets ? std::bit_width(sets - 1) : 0;
    if (rocket) {
      checkPLRU(t);
      portCount = 2;
      pteEntries = core.at("nPTECacheEntries").asInt();
      require(pteEntries >= 2 && pteEntries <= 64 &&
                  std::has_single_bit(pteEntries) &&
                  !core.at("useHypervisor").asBool() &&
                  !core.at("branchPredictionModeCSR").asBool(),
              "unsupported Rocket PTE cache");
      Scala params(readSource(t.rocket / "rocket/RocketCore.scala"));
      params.seek("val pmpGranularity:Int=if(useHypervisor)4096 else 4");
      params.seek("class RocketCustomCSRs");
      params.seek(
          "override def decls=super.decls :+ marchid :+ mvendorid :+ mimpid");
      chickenIndex = 0;
    } else if (shuttle) {
      portCount = shuttlePorts(t);
      Scala params(readSource(t.shuttle() / "common/Parameters.scala"));
      params.seek("val pmpGranularity:Int=4");
      require(!core.at("useHypervisor").asBool() &&
                  core.at("nPTECacheEntries").asInt() == 0,
              "unsupported Shuttle PTE cache");
      hasChickenCSR = false;
    } else {
      Scala ports(readSource(t.boom / "common/tile.scala"));
      ports.seek("val ptwPorts=ListBuffer(");
      portCount = 0;
      do {
        ports.ref();
        ++portCount;
      } while (ports.take(","));
      ports.expect(")");
      ports.seek("new PTW(ptwPorts.length)");
      require(portCount == 3, "unsupported number of PTW clients");
      Scala params(readSource(t.boom / "common/parameters.scala"));
      params.seek("val pmpGranularity:Int=4");
      if (t.boom.filename() == "v3") {
        checkPLRU(t);
        pteEntries = core.at("nPTECacheEntries").asInt();
        require(pteEntries >= 2 && pteEntries <= 64 &&
                    std::has_single_bit(pteEntries) &&
                    !core.at("useHypervisor").asBool(),
                "unsupported BOOM v3 PTE cache");
        params.seek("override def decls:Seq[CustomCSR]=super.decls :+ marchid");
        chickenIndex = 0;
      } else {
        params.seek("val nPTECacheEntries=0 val useHypervisor=false");
        params.seek("override def decls=enableOOOCSR.toSeq ++ enableBPDCSR.toSeq "
                    "++ bpmCSR.toSeq ++ chickenCSR ++ Seq(marchid)");
      }
    }
    Scala custom(readSource(t.rocket / "tile/CustomCSRs.scala"));
    custom.seek("protected def bpmCSR:Option[CustomCSR]=None");
    custom.seek("def decls:Seq[CustomCSR]=bpmCSR.toSeq++chickenCSR");
    custom.seek("def disableDCacheClockGate=getOrElse(chickenCSR,_.value(");
    clockGateBit = num(custom.next());
    custom.expect("),false.B)");
    Scala constants(readSource(t.rocket / "rocket/Consts.scala"));
    constants.seek("def M_XRD=\"b00000\".U");
    Scala csr(readSource(t.rocket / "rocket/CSR.scala"));
    csr.seek("object PRV { val SZ=2 val U=0 val S=1");
    env = {{"pgLevels", to_string(levels)},
           {"minPgLevels", "3"},
           {"pgIdxBits", to_string(page)},
           {"pgLevelBits", to_string(levelBits)},
           {"vpnBits", to_string(vpn)},
           {"ppnBits", to_string(ppn)},
           {"idxBits", to_string(indexBits)},
           {"usingVM", "1"},
           {"usingHypervisor", "0"},
           {"xLen", to_string(xlen)},
           {"pageGranularityPMPs", "0"},
           {"PRV.S", "1"},
           {"M_XRD", zero},
           {"DontCare", "DontCare"},
           {"maxSVAddrBits", to_string(page + vpn)},
           {"true", "1"},
           {"false", "0"}};
  }
  string fresh(const string &id) { return numbered(id, serial[id]++); }
  string pref(const string &id) const {
    return target.empty() ? id : target + "_" + id;
  }
  string prefix(const string &id) const { return pref(id); }
  string stem() const { return target.empty() ? "_T" : "_" + target + "_T"; }
  string node(const string &id, const string &rhs) {
    auto key = fresh(id);
    def(key, rhs);
    return key;
  }
  string op(const string &fn, const string &x, const string &y = "",
            const string &z = "") {
    return node(stem(), fn + "(" + x + (y.empty() ? "" : ", " + y) +
                            (z.empty() ? "" : ", " + z) + ")");
  }
  string named(const string &id, const string &x) {
    auto &n = serial[stem()];
    if (n && x == numbered(stem(), n - 1) &&
        cls.body.back().starts_with("val " + x + " = ")) {
      --n;
      auto y = fresh(id);
      cls.body.back().replace(4, x.size(), y);
      return y;
    }
    return x;
  }
  string slice(const string &x, unsigned hi, int lo = -1) {
    return op("bits", x, to_string(hi), to_string(lo < 0 ? hi : unsigned(lo)));
  }
  string fixed(const string &fn, const string &a, const string &b) {
    return op("tail", op(fn, a, b), "1");
  }
  string negate(const string &x) { return op("eq", x, zero); }
  string reg(const string &id, const string &t, const string &init = "") {
    return node(id, init.empty()
                        ? "Reg(" + t + ", clock)"
                        : "RegInit(" + t + ", clock, reset, " + init + ")");
  }
  void when(const string &cond) { emit("when (" + cond + ") {"); }
  string regEnable(const string &id, const string &t, const string &x,
                   const string &enable) {
    auto v = reg(id, t);
    when(enable);
    assign(v, x);
    emit("}");
    return v;
  }
  string wire(const string &id, const string &t, const string &x = "") {
    auto v = node(id, "Wire(" + t + ")");
    if (!x.empty())
      assign(v, x);
    return v;
  }
  string lookup(const string &id) const {
    auto it = env.find(id);
    return it == env.end() ? id : it->second;
  }
  string select(const vector<string> &xs, const string &idx) {
    auto v = xs.at(0);
    auto n = std::bit_ceil(xs.size());
    for (size_t i = 1; i < n; ++i)
      v = op("mux", op("eq", idx, lit(i)), xs[std::min(i, xs.size() - 1)], v);
    return v;
  }
  string pack(const vector<string> &v, const string &path = "",
              unsigned begin = 0, unsigned n = 0) {
    if (!n)
      n = v.size();
    if (n == 1)
      return v.at(begin);
    auto prefix = path.empty() ? "" : path + "_";
    auto lo = pack(v, prefix + "lo", begin, n / 2);
    auto hi = pack(v, prefix + "hi", begin + n / 2, n / 2);
    auto cat = op("cat", hi, lo);
    return path.empty() ? cat : named(path, cat);
  }
  void unpack(const string &id, const string &type, const string &src) {
    auto &layout = fields.at(type);
    unsigned total = 0;
    for (const auto &[_, w] : layout)
      total += w;
    require(program.bundles.at(type).width == total,
            "PTW field widths incompatible with " + type);
    wire(id, type);
    auto data = wire("_" + target + "_WIRE", bits(total), src);
    unsigned start = 0;
    for (auto &[field, width] : layout) {
      assign(id + "." + field, slice(data, start + width - 1, start));
      start += width;
    }
  }
  void parseTypes(Scala &s) {
    auto parseFields = [&](const string &type) {
      auto &layout = fields[type];
      while (s.take("val")) {
        auto id = s.id();
        s.expect("=");
        unsigned w = 1;
        if (!s.take("Bool()")) {
          if (!s.take("UInt("))
            s.expect("Bits(");
          auto n = s.next();
          w = n == "tagBits" ? vpn - indexBits : num(lookup(n));
          s.expect(".W)");
        }
        layout.insert(layout.begin(), {id, w});
      }
    };
    s.seek("class PTE(implicit p:Parameters) extends CoreBundle()(p){");
    parseFields("PTE");
    while (s.take("def")) {
      auto id = s.id();
      s.expect("(dummy:Int=0)=");
      methods[id] = s.before(id == "isFullPerm" ? "}" : "def");
    }
    s.seek("class L2TLBEntry(nSets:Int)");
    s.seek("val tagBits=maxSVAddrBits-pgIdxBits-idxBits+(if(usingHypervisor)1 "
           "else 0)");
    parseFields("L2TLBEntry");
  }
  // A PTE method is inlined at its call site. Bind fields relative to
  // that receiver for recursive calls such as uw -> sw -> leaf.
  string method(const string &receiver, const string &id) {
    Scala source(methods.at(id));
    auto save = env;
    for (auto &[key, _] : fields.at("PTE"))
      env[key] = receiver + "." + key;
    env["this"] = receiver;
    auto value = expr(source);
    require(source.peek().empty(), "unsupported PTE method " + id);
    env = std::move(save);
    return value;
  }
  string checkGPA(const string &address, bool invalid) {
    auto outer = target;
    target = pref("count");
    auto count =
        named(target, fixed("sub", fixed("sub", lit(levels), lit(3)), zero));
    target = outer;
    unsigned shift = vpn + (invalid ? 2 : 0);
    auto part = named(pref("idxs_0"), op("shr", address, to_string(shift)));
    if (!invalid)
      return wire(pref("lsbs"), "U2", part);
    auto w = wire(target.empty() ? "_WIRE" : "_" + target + "_WIRE",
                  vectorType(1, 44 - shift));
    assign(index(w, 0), part);
    op("or", count, "0.U(0.W)");
    return op("neq", index(w, 0), zero);
  }
  string makePTE(const string &ppnValue, const string &base,
                 bool direct = false, const string &hgatp = "") {
    auto ppn = ppnValue;
    if (!hgatp.empty())
      ppn = checkGPA(ppn, false);
    auto result = wire(direct ? target : pref("pte"), "PTE", base);
    if (!hgatp.empty()) {
      auto outer = target;
      target = pref("pte_ppn");
      ppn = op("cat", op("shr", hgatp + ".ppn", "2"), ppn);
      target = outer;
    }
    assign(result + ".ppn", ppn);
    return result;
  }
  string fragmented(const string &addr, const string &level) {
    vector<string> parts;
    for (unsigned i = levels - 1; i > 0; --i) {
      auto hi = op("shr", addr, to_string(i * levelBits));
      auto lo = slice("r_req.addr", i * levelBits - 1, 0);
      parts.push_back(op("cat", hi, lo));
    }
    auto outer = target;
    target = pref("truncIdx");
    auto idx = named(target, slice(op("or", level, zero), 0));
    target = outer;
    return select(parts, idx);
  }
  string merged(Scala &s, bool main) {
    auto outer = target;
    if (main) {
      s.expect("val superpage_masks=(0 until "
               "pgLevels).map(i=>((BigInt(1)<<pte.ppn.getWidth)-(BigInt(1)<<("
               "pgLevels-1-i)*pgLevelBits)).U)"
               "val superpage_mask=superpage_masks(");
      vector<string> masks;
      for (unsigned i = 0; i < levels; ++i)
        masks.push_back(
            lit((1ull << 44) - (1ull << ((levels - i - 1) * levelBits))));
      target = pref("superpage_mask");
      auto level = expr(s);
      s.expect(")");
      env["superpage_mask"] = named(target, select(masks, level));
      target = outer;
    }
    s.expect("val");
    auto name = s.id();
    s.expect("=(0 until "
             "pgLevels-1).map(i=>Cat(pte.ppn(pte.ppn.getWidth-1,(pgLevels-i-1)*"
             "pgLevelBits),");
    auto src = s.ref();
    if (main)
      s.expect("((pgLevels-i-1)*pgLevelBits-1,0)");
    else
      s.expect("(((pgLevels-i-1)*pgLevelBits min "
               "vpnBits)-1,0).padTo((pgLevels-i-1)*pgLevelBits)");
    s.expect(")) :+ pte.ppn");
    target = pref(name);
    vector<string> parts;
    for (unsigned i = 0; i + 1 < levels; ++i) {
      auto shift = (levels - i - 1) * levelBits;
      auto hi = slice("pte.ppn", 43, shift);
      auto lo = slice(src, shift - 1, 0);
      parts.push_back(named(target + "_" + to_string(i), op("cat", hi, lo)));
    }
    parts.push_back("pte.ppn");
    target = outer;
    if (main) {
      s.expect("val stage1_ppn=" + name + "(count)");
      target = pref("stage1_ppn");
      env["stage1_ppn"] = named(target, select(parts, "count"));
      target = outer;
      s.expect("makePTE(");
      auto ppn = expr(s);
      s.expect(",");
      auto base = expr(s);
      s.expect(")}");
      return makePTE(ppn, base, true);
    }
    s.expect("makePTE(" + name + "(count),pte)}");
    return makePTE(select(parts, "count"), "pte");
  }
  string reference(Scala &s) {
    auto key = s.id();
    if (env.contains("this") && methods.contains(key)) {
      s.expect("()");
      return method(env.at("this"), key);
    }
    auto x = lookup(key);
    if (x == "PRV") {
      s.expect(".S");
      x = env.at("PRV.S");
    }
    if (key == "resp_valid" || key == "valid" || key == "g" ||
        key == "s2_hit_vec") {
      if (s.take("(")) {
        auto idx = expr(s);
        s.expect(")");
        if (key == "s2_hit_vec")
          x += "_" + idx;
        else if (number(idx))
          x = index(x, num(idx));
        else
          x += "[" +
               slice(op("or", idx, lit(0, std::bit_width(portCount - 1))),
                     std::bit_width(portCount - 1) - 1, 0) +
               "]";
      }
    }
    while (s.take(".")) {
      auto id = s.id();
      if (id == "B" || id == "U")
        return lit(num(x));
      if (id == "orR" && key == "hits")
        return op("orr", x);
      if (id == "fire")
        return op("and", x + ".ready", x + ".valid");
      if (id == "requestor") {
        s.expect("(");
        x = index(x + ".requestor", num(expr(s)));
        s.expect(")");
      } else if (id == "disableDCacheClockGate")
        return !hasChickenCSR
                   ? zero
                   : slice(index(x + ".csrs", chickenIndex) + ".value",
                           clockGateBit);
      else if (id == "additionalPgLevels")
        return zero;
      else if (id == "orR" && key == "s2_hit_vec")
        return x + "_0";
      else if (id == "min") {
        s.expect("(tmp.ppn.getWidth)");
        return to_string(std::min(num(x), 44u));
      } else if (id == "ppn" || id == "addr" || id == "data")
        x += "." + id;
      else if (methods.contains(id)) {
        s.expect("()");
        return method(x, id);
      } else
        x += "." + id;
    }
    if ((key == "mem_resp_data" || key == "s2_valid_vec" ||
         x.ends_with(".ppn") || x.ends_with(".addr")) &&
        s.take("(")) {
      auto hi = num(expr(s));
      auto lo = s.take(",") ? num(expr(s)) : hi;
      s.expect(")");
      return slice(x, hi, lo);
    }
    return x;
  }
  string atom(Scala &s) {
    if (s.take("!"))
      return negate(atom(s));
    if (s.take("~"))
      return op("not", atom(s));
    if (s.take("(")) {
      auto x = expr(s);
      s.expect(")");
      if (s.take(".U"))
        return lit(num(x));
      if (s.take(".log2"))
        return to_string(std::bit_width(num(x) - 1));
      return x;
    }
    if (number(s.peek())) {
      auto x = s.next();
      return s.take(".U") ? lit(num(x)) : x;
    }
    if (s.take("log2Ceil(")) {
      unsigned n = num(expr(s));
      s.expect(")");
      require(n, "log2Ceil(0)");
      return s.take(".U") ? lit(std::bit_width(n - 1))
                          : to_string(std::bit_width(n - 1));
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
    if (s.take("Cat(")) {
      auto a = expr(s);
      s.expect(",");
      auto b = expr(s);
      s.expect(")");
      return op("cat", a, b);
    }
    if (s.take("UIntToOH(")) {
      auto arg = expr(s);
      s.expect(")");
      return op("dshl", one, arg);
    }
    if (s.take("RegNext(")) {
      auto value = expr(s);
      s.expect(")");
      auto x = reg(target, target == "mem_resp_data" ? "U" : "U1");
      assign(x, value);
      return x;
    }
    if (s.take("WireDefault(")) {
      auto value = expr(s);
      s.expect(")");
      return wire(target, value == "state" ? "U" : "U1", value);
    }
    if (s.take("OptimizationBarrier(")) {
      auto x = expr(s);
      s.expect(")");
      auto id = target + "_barrier";
      bool pte = target == "r_pte";
      instantiate(id,
                  pte ? "OptimizationBarrier_PTE" : "OptimizationBarrier_UInt");
      if (pte)
        connect("PTE", id + ".io.x", x);
      else
        assign(id + ".io.x", x);
      return id + ".io.y";
    }
    if (s.take("makePTE(")) {
      auto ppn = expr(s);
      s.expect(",");
      auto base = expr(s);
      s.expect(")");
      return makePTE(ppn, base);
    }
    if (s.take("makeHypervisorRootPTE(")) {
      auto hg = expr(s);
      s.expect(",");
      auto x = expr(s);
      s.expect(",");
      auto base = expr(s);
      s.expect(")");
      return makePTE(x, base, false, hg);
    }
    if (s.take("checkInvalidHypervisorGPA(")) {
      s.ref();
      s.expect(",");
      auto value = expr(s);
      s.expect(")");
      return checkGPA(value, true);
    }
    if (s.take("makeFragmentedSuperpagePPN(")) {
      auto src = expr(s);
      s.expect(")(");
      auto level = expr(s);
      s.expect(")");
      return fragmented(src, level);
    }
    if (s.take("{"))
      return merged(s, target == "merged_pte");
    if (s.take("PopCount(s2_hit_vec)"))
      return "s2_hit_vec_0";
    return reference(s);
  }
  string expr(Scala &s, int minPrec = 0) {
    static const std::map<string_view, std::pair<int, string>> ops{
        {"max", {0, "max"}}, {"||", {1, "or"}},  {"|", {1, "or"}},
        {"&&", {2, "and"}},  {"&", {2, "and"}},  {"===", {3, "eq"}},
        {"=/=", {3, "neq"}}, {"<", {4, "lt"}},   {"<=", {4, "leq"}},
        {">>", {4, "shr"}},  {"<<", {4, "shl"}}, {"+", {5, "add"}},
        {"-", {5, "sub"}},   {"*", {6, "mul"}},  {"/", {6, "div"}}};
    auto a = atom(s);
    for (;;) {
      auto it = ops.find(s.peek());
      if (it == ops.end() || it->second.first < minPrec)
        return a;
      auto [prec, fn] = it->second;
      s.next();
      auto b = expr(s, prec + 1);
      if (number(a) && number(b)) {
        unsigned x = num(a), y = num(b);
        if (fn == "add")
          x += y;
        else if (fn == "sub" && x >= y)
          x -= y;
        else if (fn == "mul")
          x *= y;
        else if (fn == "div" && y)
          x /= y;
        else
          s.fail("invalid PTW integer expression");
        a = to_string(x);
      } else if (fn == "max")
        a = op("mux", op("lt", a, b), b, a);
      else if (fn == "add" || fn == "sub")
        a = fixed(fn, a, b);
      else
        a = op(fn, a, b);
    }
  }
  void assertion(Scala &s) {
    auto line = num(s.next());
    s.expect("assert(");
    target.clear();
    auto cond = expr(s);
    string message;
    if (s.take(",")) {
      auto msg = s.next();
      message = ": " + msg.substr(1, msg.size() - 2);
    }
    s.expect(")");
    string code;
    for (auto c : lines.at(line - 1)) {
      if (c == '"' || c == '\\')
        code += '\\';
      code += c;
    }
    when(negate(op("asUInt", "reset")));
    when(negate(cond));
    node("printf", "printf(clock, \"Assertion failed" + message +
                       "\\n    at PTW.scala:" + to_string(line) + " " + code +
                       "\\n\")");
    emit("}");
    node("assert", "assert(clock, " + cond + ", \"\")");
    emit("}");
  }
  void cover(Scala &s, bool enabled = true) {
    s.expect("ccover(");
    target.clear();
    if (enabled) {
      expr(s);
      s.expect(",");
    } else
      s.before(",");
    if (!enabled)
      s.expect(",");
    for (int i = 0; i < 2; ++i) {
      s.take("s");
      auto msg = s.next();
      require(msg.starts_with("\""), "expected PTW coverage message");
      if (i == 0)
        s.expect(",");
    }
    s.expect(")");
  }
  void whenStmt(Scala &s) {
    target.clear();
    s.expect("(");
    auto cond = expr(s);
    s.expect("){");
    when(cond);
    statements(s, true);
    if (s.take(".elsewhen")) {
      emit("} else {");
      whenStmt(s);
    } else if (s.take(".otherwise{")) {
      emit("} else {");
      statements(s, true);
    }
    emit("}");
  }
  void switchStmt(Scala &s) {
    s.expect("(");
    auto arg = reference(s);
    s.expect("){");
    unsigned count = 0;
    while (s.take("is(")) {
      target.clear();
      auto state = expr(s);
      s.expect("){");
      if (count++)
        emit("} else {");
      when(op("eq", state, arg));
      statements(s, true);
    }
    s.expect("}");
    while (count-- > 0)
      emit("}");
  }
  void loop(Scala &s) {
    s.expect("(");
    auto id = s.id();
    s.expect("<- 0 until");
    unsigned n;
    if (s.take("io.requestor.size"))
      n = portCount;
    else if (s.take("coreParams.nL2TLBWays"))
      n = ways;
    else
      n = num(expr(s));
    require(n && n <= 64, "invalid PTW loop size");
    s.expect("){");
    string body;
    int depth = 1;
    while (depth) {
      auto x = s.next();
      if (x == "{")
        ++depth;
      if (x == "}")
        --depth;
      if (depth)
        body += x + " ";
    }
    for (unsigned i = 0; i < n; ++i) {
      Scala copy(body);
      env[id] = to_string(i);
      statements(copy);
    }
    env.erase(id);
  }
  void statements(Scala &s, bool block = false) {
    while (!s.peek().empty()) {
      if (block && s.take("}"))
        return;
      if (s.take("val")) {
        auto id = s.id();
        s.expect("=");
        target = id;
        if (s.take("Reg(")) {
          string t;
          if (s.take("Bool()"))
            t = "U1";
          else if (s.take("UInt(log2Ceil(pgLevels).W)"))
            t = bits(std::bit_width(levels - 1));
          else if (s.take("UInt(pgIdxBits.W)"))
            t = bits(page);
          else if (s.take("Bits()"))
            t = "U";
          else {
            s.expect("new");
            t = s.id();
            require(program.bundles.contains(t), "unknown register type " + t);
          }
          s.expect(")");
          reg(id, t);
        } else {
          auto value = expr(s);
          env[id] = named(id, value);
        }
      } else if (s.take("when"))
        whenStmt(s);
      else if (s.take("switch"))
        switchStmt(s);
      else if (s.take("for"))
        loop(s);
      else if (s.take("atLine"))
        assertion(s);
      else if (s.take("if(i!=pgLevels-1)"))
        cover(s, num(env.at("i")) != levels - 1);
      else if (s.peek() == "ccover")
        cover(s);
      else if (s.take("io.mem.req.bits.idx.foreach(_:=pte_addr)")) {
      } else {
        target.clear();
        auto dst = reference(s);
        if (!s.take("<>"))
          s.expect(":=");
        target = flatten(dst);
        // Chisel names RHS temporaries from the lexical target before
        // deduplicating the two non-leaf caches and L2's valid register.
        if (auto v = env.find("valid");
            v != env.end() && dst.starts_with(v->second + "["))
          target = flatten("valid" + dst.substr(v->second.size()));
        if (target == "pte_ppn")
          target = "res_ppn";
        if (target.starts_with("l2_pte_"))
          target = "s2" + target.substr(2);
        auto value = expr(s);
        if (dst == "io.mem.s1_data" && value == "DontCare") {
          for (auto &[field, _] :
               program.bundles.at("HellaCacheWriteData").leaves)
            assign(dst + field, value);
        } else
          assign(dst, value);
      }
    }
    require(!block, "unterminated block in PTW");
  }
  void until(Scala &s, const string &end) {
    Scala part(s.before(end));
    statements(part);
  }
  void start(Scala &s) {
    parseTypes(s);
    s.seek("class PTW(n:Int)(implicit edge:TLEdgeOut,p:Parameters) extends "
           "CoreModule()(p){"
           "val io=IO(new Bundle {val requestor=Flipped(Vec(n,new TLBPTWIO))"
           "val mem=new HellaCacheIO val dpath=new DatapathPTWIO}) val");
    unsigned count = 0;
    while (!s.take("Nil")) {
      env[s.id()] = lit(count++, 3);
      s.expect("::");
    }
    require(count == 8, "invalid PTW state enum");
    s.expect("=Enum(8) val state=RegInit(");
    auto init = expr(s);
    s.expect(")");
    reg("state", "U3", init);
    s.expect("val l2_refill_wire=Wire(Bool()) val arb=Module(new "
             "Arbiter(Valid(new PTWReq),n)) "
             "arb.io.in <> io.requestor.map(_.req)");
    wire("l2_refill_wire", "U1");
    instantiate("arb", "Arbiter" + to_string(portCount) + "_Valid_PTWReq");
    for (unsigned i = 0; i < portCount; ++i)
      assign(index("arb.io.in", i), index("io.requestor", i) + ".req");
    until(s, "val resp_valid");
    s.expect("val resp_valid=RegNext(VecInit(Seq.fill(io.requestor.size)(");
    auto value = expr(s);
    s.expect(")))");
    auto initVec = wire("_resp_valid_WIRE", vec(portCount));
    for (unsigned i = 0; i < portCount; ++i)
      assign(index(initVec, i), value);
    reg("resp_valid", vec(portCount));
    assign("resp_valid", initVec);
    until(s, "val gated_clock");
    s.expect("val gated_clock=if(!usingVM || !tileParams.dcache.get.clockGate) "
             "clock else ClockGate(clock,clock_en,\"ptw_clock_gate\")"
             "withClock(gated_clock){");
    until(s, "io.mem.uncached_resp.map");
    s.expect("io.mem.uncached_resp.map");
    s.skipBlock();
    s.expect("val (pte,invalid_paddr,invalid_gpa)={val "
             "tmp=mem_resp_data.asTypeOf(new PTE()) "
             "val res=WireDefault(tmp)");
    target = "tmp";
    unpack(target, "PTE", "mem_resp_data");
    wire("pte", "PTE", "tmp");
    env["res"] = "pte";
    until(s, "when(tmp.r");
    target.clear();
    s.expect("when(");
    auto pred = expr(s);
    s.expect("){for(i <- 0 until pgLevels-1)");
    when(pred);
    auto inner = s.before("} (res,");
    for (unsigned i = 0; i < levels - 1; ++i) {
      env["i"] = to_string(i);
      Scala copy(inner);
      statements(copy);
    }
    env.erase("i");
    emit("}");
    s.expect("} (res,");
    target.clear();
    named("invalid_paddr", expr(s));
    s.expect(",");
    named("invalid_gpa", expr(s));
    s.expect(")}");
    until(s, "val pte_addr");
  }
  void address(Scala &s) {
    s.expect("val pte_addr=if(!usingVM) 0.U else {val vpn_idxs=(0 until "
             "pgLevels).map{i=>"
             "val "
             "width=pgLevelBits+(if(i<=pgLevels-minPgLevels)"
             "hypervisorExtraAddrBits else 0)"
             "(vpn>>(pgLevels-i-1)*pgLevelBits)(width-1,0)}");
    target = "pte_addr_vpn_idxs";
    vector<string> indices;
    for (unsigned i = 0; i < levels; ++i) {
      auto shifted = op("shr", "vpn", to_string((levels - i - 1) * levelBits));
      indices.push_back(
          named(target + "_" + to_string(i), slice(shifted, levelBits - 1, 0)));
    }
    s.expect("val mask=Mux(");
    target = "pte_addr_mask";
    auto pred = expr(s);
    s.expect(
        ",((1 << "
        "(hypervisorExtraAddrBits+pgLevelBits))-1).U,((1<<pgLevelBits)-1).U)");
    auto m = lit((1u << levelBits) - 1);
    env["mask"] = named(target, op("mux", pred, m, m));
    s.expect("val vpn_idx=vpn_idxs(");
    target = "pte_addr_vpn_idx";
    auto level = expr(s);
    s.expect(")&");
    auto data = select(indices, level);
    env["vpn_idx"] = named(target, op("and", data, expr(s)));
    s.expect("val raw_pte_addr=");
    target = "pte_addr_raw_pte_addr";
    auto raw = named(target, expr(s));
    s.expect("val size=if(usingHypervisor)vaddrBits else paddrBits "
             "raw_pte_addr.apply(size.min(raw_pte_addr.getWidth)-1,0)}");
    named("pte_addr", slice(raw, paddr - 1, 0));
    s.expect("val stage2_pte_cache_addr=if(!usingHypervisor)0.U else");
    s.skipBlock();
    env["stage2_pte_cache_addr"] = zero;
    s.expect("def makeFragmentedSuperpagePPN(ppn:UInt):Seq[UInt]={"
             "(pgLevels-1 until 0 by "
             "-1).map(i=>Cat(ppn>>(pgLevelBits*i),r_req.addr(((pgLevelBits*i) "
             "min vpnBits)-1,0).padTo(pgLevelBits*i)))}"
             "def "
             "makePTECache(s2:Boolean):(Bool,UInt)=if(coreParams."
             "nPTECacheEntries==0){(");
    auto hit = expr(s);
    s.expect(",");
    auto entry = expr(s);
    s.expect(")}else");
    auto pteBody = s;
    s.skipBlock();
    for (unsigned i = 0; i < 2; ++i) {
      s.expect("val (");
      auto hitName = s.id();
      s.expect(",");
      auto dataName = s.id();
      s.expect(")=makePTECache(");
      s.expect(i ? "true)" : "false)");
      if (pteEntries)
        pteCache(pteBody, i, hitName, dataName);
      else {
        env[hitName] = hit;
        env[dataName] = entry;
      }
    }
    until(s, "val (l2_hit");
  }
  // Inline makePTECache for each Scala Boolean, with separate lexical
  // bindings for the two copies of the same state machine.
  void pteCache(Scala s, bool stage2, const string &hitName,
                const string &dataName) {
    auto scope = env;
    auto n = pteEntries;
    auto plru = PseudoLRU{*this};
    s.expect("{val plru=new PseudoLRU(coreParams.nPTECacheEntries)"
             "val valid=RegInit(0.U(coreParams.nPTECacheEntries.W))"
             "val "
             "tags=Reg(Vec(coreParams.nPTECacheEntries,UInt((if("
             "usingHypervisor)1+vaddrBits else paddrBits).W)))"
             "val "
             "data=Reg(Vec(coreParams.nPTECacheEntries,UInt((if("
             "usingHypervisor&&s2)vpnBits else ppnBits).W)))");
    auto state = reg("state_reg", bits(n - 1), lit(0, n - 1));
    auto valid = env["valid"] = reg("valid", bits(n), lit(0, n));
    auto tags = env["tags"] = reg("tags", vectorType(n, paddr));
    auto data = env["data"] = reg("data", vectorType(n, ppn));
    for (string key : {"can_hit", "can_refill"}) {
      s.expect("val " + key + "=if(s2)");
      target = key;
      auto yes = s.before("else");
      s.expect("else");
      auto no = s.before("val");
      Scala active(stage2 ? yes : no);
      env[key] = named(key, expr(active));
      require(active.peek().empty(), "unsupported PTW condition " + key);
    }
    s.expect(
        "val tag=if(s2)Cat(true.B,stage2_pte_cache_addr.padTo(vaddrBits))"
        "else Cat(r_req.vstage1,pte_addr.padTo(if(usingHypervisor)vaddrBits "
        "else paddrBits))");
    target = "tag";
    auto addr = stage2 ? op("cat", lit(0, vpn + page - 1),
                            lookup("stage2_pte_cache_addr"))
                       : lookup("pte_addr");
    auto tag = named(target, op("cat", stage2 ? one : "r_req.vstage1", addr));
    s.expect("val hits=tags.map(_===tag).asUInt & valid");
    target = "hits";
    vector<string> match;
    for (unsigned i = 0; i < n; i++)
      match.push_back(op("eq", index(tags, i), tag));
    auto low = pack(match, "hits_lo", 0, n / 2),
         high = pack(match, "hits_hi", n / 2, n / 2);
    auto hits = env["hits"] =
        named(target, op("and", op("cat", high, low), valid));
    target = "hit";
    s.expect("val hit=");
    env["hit"] = named(hitName, expr(s));
    auto open = [&]() {
      target.clear();
      s.expect("when(");
      when(expr(s));
      s.expect("){");
    };
    auto touch = [&](const string &index) {
      target = "state_reg";
      auto way = named(pref("touch_way_sized"),
                       slice(index, std::bit_width(n - 1) - 1, 0));
      assign(state, plru.nextState(state, way, n));
      target.clear();
    };
    open();
    s.expect("val r=Mux(valid.andR,plru.way,PriorityEncoder(~valid))");
    target = "r";
    auto full = op("andr", valid);
    auto older = plru.olderWay(state, n);
    auto invalid = op("not", valid);
    auto unpack = [&](const string &x) {
      vector<string> v;
      for (unsigned i = 0; i < n; i++)
        v.push_back(slice(x, i));
      return v;
    };
    auto available = unpack(invalid);
    auto chosen = lit(n - 1);
    for (unsigned i = n - 1; i-- > 0;)
      chosen = op("mux", available.at(i), lit(i), chosen);
    auto r = env["r"] = named(target, op("mux", full, older, chosen));
    s.expect("valid:=");
    target = "valid";
    assign(valid, expr(s));
    s.expect("tags(r):=tag data(r):=");
    target = "data";
    assign(tags + "[" + r + "]", tag);
    assign(data + "[" + r + "]", expr(s));
    s.expect("plru.access(r)}");
    touch(r);
    emit("}");
    open();
    s.expect("plru.access(OHToUInt(");
    auto idx = expr(s);
    s.expect("))}");
    touch(plru.oneHot(idx, n));
    emit("}");
    open();
    s.expect("valid:=");
    assign(valid, expr(s));
    s.expect("}");
    emit("}");
    s.expect("val lcount=if(s2)aux_count else count for");
    env["lcount"] = stage2 ? "aux_count" : "count";
    loop(s);
    s.expect("(hit,Mux1H(hits,data))}");
    target.clear();
    auto conditions = unpack(hits);
    vector<string> terms;
    for (unsigned i = 0; i < n; i++)
      terms.push_back(op("mux", conditions[i], index(data, i), zero));
    auto value = terms.front();
    for (unsigned i = 1; i < n; i++)
      value = op("or", value, terms[i]);
    wire(dataName, bits(ppn), value);
    env = std::move(scope);
  }
  void tlb(Scala &s) {
    if (!entries) {
      s.expect("val(l2_hit,l2_error,l2_pte,l2_tlb_ram)=if(coreParams."
               "nL2TLBEntries==0)(");
      env["l2_hit"] = expr(s);
      s.expect(",");
      env["l2_error"] = expr(s);
      s.expect(",WireDefault(0.U.asTypeOf(new PTE)),None)else");
      auto init = wire("_WIRE_1", "PTE");
      for (auto &[field, width] : fields.at("PTE"))
        assign(init + "." + field, lit(0, width));
      wire("l2_pte", "PTE", init);
      s.skipBlock();
      until(s, "val pageGranularityPMPs");
      return;
    }
    s.expect(
        "val(l2_hit,l2_error,l2_pte,l2_tlb_ram)=if(coreParams.nL2TLBEntries==0)"
        "(false.B,false.B,WireDefault(0.U.asTypeOf(new PTE)),None)else{"
        "val code=new ParityCode require(isPow2(coreParams.nL2TLBEntries))"
        "require(isPow2(coreParams.nL2TLBWays))require(coreParams."
        "nL2TLBEntries>=coreParams.nL2TLBWays)"
        "val nL2TLBSets=coreParams.nL2TLBEntries/coreParams.nL2TLBWays "
        "require(isPow2(nL2TLBSets))"
        "val idxBits=log2Ceil(nL2TLBSets) val l2_plru=new "
        "SetAssocLRU(nL2TLBSets,coreParams.nL2TLBWays,\"plru\")"
        "val ram=DescribedSRAM(name=");
    auto str = s.next();
    require(str.size() > 2 && str.front() == '"', "missing L2 TLB memory name");
    auto ram = str.substr(1, str.size() - 2);
    s.expect(",desc=\"L2 "
             "TLB\",size=nL2TLBSets,data=Vec(coreParams.nL2TLBWays,UInt(code."
             "width(new L2TLBEntry(nL2TLBSets).getWidth).W)))"
             "val g=Reg(Vec(coreParams.nL2TLBWays,UInt(nL2TLBSets.W)))"
             "val "
             "valid=RegInit(VecInit(Seq.fill(coreParams.nL2TLBWays)(0.U("
             "nL2TLBSets.W))))");
    unsigned width = program.bundles.at("L2TLBEntry").width + 1;
    reg("state_reg", bits(ways - 1));
    reg("state_vec", vectorType(sets, ways - 1));
    def(ram, "SyncReadMem(" + to_string(sets) + ", " + vectorType(ways, width) +
                 ")");
    reg("g", vectorType(ways, sets));
    auto init = wire("_valid_WIRE", vectorType(ways, sets));
    assign(index(init, 0), lit(0, sets));
    env["valid"] = reg("valid", vectorType(ways, sets), init);
    target.clear();
    s.expect("val(r_tag,r_idx)=Split(");
    auto data = expr(s);
    s.expect(",idxBits)");
    named("r_tag", slice(data, vpn, indexBits));
    named("r_idx", slice(data, indexBits - 1, 0));
    s.expect(
        "val r_valid_vec=valid.map(_(r_idx)).asUInt "
        "val r_valid_vec_q=Reg(UInt(coreParams.nL2TLBWays.W)) "
        "val r_l2_plru_way=Reg(UInt(log2Ceil(coreParams.nL2TLBWays max 1).W))"
        "r_valid_vec_q:=r_valid_vec "
        "r_l2_plru_way:=(if(coreParams.nL2TLBWays>1)l2_plru.way(r_idx)else "
        "0.U)");
    target = "r_valid_vec";
    named(target, slice(op("dshr", index(env.at("valid"), 0), "r_idx"), 0));
    reg("r_valid_vec_q", bits(ways));
    reg("r_l2_plru_way", bits(ways - 1));
    assign("r_valid_vec_q", target);
    assign("r_l2_plru_way", zero);
    target.clear();
    s.expect("when(");
    auto enable = expr(s);
    s.expect("){val entry=Wire(new L2TLBEntry(nL2TLBSets))");
    when(enable);
    wire("entry", "L2TLBEntry");
    until(s, "val wmask");
    s.expect("val "
             "wmask=if(coreParams.nL2TLBWays>1)Mux(r_valid_vec_q.andR,UIntToOH("
             "r_l2_plru_way,coreParams.nL2TLBWays),PriorityEncoderOH(~r_valid_"
             "vec_q))else 1.U(1.W)"
             "ram.write(r_idx,VecInit(Seq.fill(coreParams.nL2TLBWays)(code."
             "encode(entry.asUInt))),wmask.asBools)");
    vector<string> members;
    for (auto &[field, _] : fields.at("L2TLBEntry"))
      members.push_back("entry." + field);
    target.clear();
    auto raw = pack(members);
    auto parity = op("xor", op("xorr", raw), zero);
    auto encoded = op("cat", parity, raw);
    auto w = wire("_WIRE", vectorType(ways, width));
    assign(index(w, 0), encoded);
    auto port = node("MPORT", "memPort(" + ram + ", write, r_idx, clock)");
    when(one);
    assign(index(port, 0), index(w, 0));
    emit("}");
    s.expect("val mask=");
    target = "mask";
    env["mask"] = named(target, expr(s));
    s.expect("for(way <- 0 until coreParams.nL2TLBWays){when(wmask(way)){");
    env["way"] = "0";
    when(one);
    statements(s, true);
    emit("}");
    s.expect("}}");
    emit("}");
    until(s, "val s1_rdata");
    s.expect("val s1_rdata=ram.read(");
    target = "s1_rdata";
    auto addr = expr(s);
    s.expect(",");
    auto ren = expr(s);
    s.expect(")");
    auto idx = wire("_s1_rdata_WIRE", bits(indexBits), "DontCare");
    when(ren);
    assign(idx, addr);
    node(target, "memPort(" + ram + ", read, " + idx + ", clock)");
    emit("}");
    s.expect(
        "val s2_rdata=s1_rdata.map(s1_rdway=>code.decode(RegEnable(s1_rdway,");
    auto test = expr(s);
    s.expect(")))");
    auto r = regEnable("r", bits(width), index(target, 0), test);
    named("uncorrected", slice(r, width - 2, 0));
    named("uncorrectable", op("xorr", r));
    s.expect("val s2_valid_vec=RegEnable(");
    auto valid = expr(s);
    s.expect(",");
    test = expr(s);
    s.expect(")");
    regEnable("s2_valid_vec", bits(ways), valid, test);
    s.expect("val s2_g_vec=RegEnable(VecInit(g.map(_(r_idx))),");
    test = expr(s);
    s.expect(")");
    target = "s2_g_vec";
    auto g = slice(op("dshr", index("g", 0), "r_idx"), 0);
    auto tmp = wire("_s2_g_vec_WIRE", vec(ways));
    assign(index(tmp, 0), g);
    regEnable(target, vec(ways), tmp, test);
    s.expect("val s2_error=(0 until "
             "coreParams.nL2TLBWays).map(way=>s2_valid_vec(way)&&s2_rdata(way)."
             "error).orR");
    target = "s2_error";
    auto bit = slice("s2_valid_vec", 0);
    env[target] =
        named("l2_error", op("and", bit, op("or", zero, "uncorrectable")));
    s.expect("when(");
    target.clear();
    auto flush = expr(s);
    s.expect("){valid.foreach{_:=");
    when(flush);
    assign(index(env.at("valid"), 0), expr(s));
    emit("}");
    s.expect("}}");
    s.expect("val s2_entry_vec=s2_rdata.map(_.uncorrected.asTypeOf(new "
             "L2TLBEntry(nL2TLBSets))) "
             "val s2_hit_vec=(0 until "
             "coreParams.nL2TLBWays).map(way=>s2_valid_vec(way)&&(r_tag===s2_"
             "entry_vec(way).tag))");
    target = "s2_entry_vec";
    unpack(target + "_0", "L2TLBEntry", "uncorrected");
    target = "s2_hit_vec";
    auto v = slice("s2_valid_vec", 0);
    named(target + "_0", op("and", v, op("eq", "r_tag", "s2_entry_vec_0.tag")));
    s.expect("val s2_hit=");
    target = "s2_hit";
    env[target] = named("l2_hit", expr(s));
    until(s, "when(s2_hit)");
    s.expect("when(s2_hit){l2_plru.access(r_idx,OHToUInt(s2_hit_vec))");
    when(env.at("s2_hit"));
    assign("state_vec[r_idx]", zero);
    statements(s, true);
    emit("}");
    s.expect("val s2_pte=Wire(new PTE) val "
             "s2_hit_entry=Mux1H(s2_hit_vec,s2_entry_vec)");
    env["s2_pte"] = wire("l2_pte", "PTE");
    env["s2_hit_entry"] = "s2_entry_vec_0";
    until(s, "s2_pte.g:=");
    s.expect("s2_pte.g:=Mux1H(s2_hit_vec,s2_g_vec)");
    assign("l2_pte.g", index("s2_g_vec", 0));
    until(s, "(s2_hit,s2_error,s2_pte,Some(ram))");
    s.expect("(s2_hit,s2_error,s2_pte,Some(ram))}");
    until(s, "val pageGranularityPMPs");
  }
  // The two adjacent address sets have identical read, write and execute
  // permissions, and differ in cacheability. Coalescing removes one high
  // address bit in the homogeneous predicate, while cacheability depends
  // only on that bit. These permission cones are emitted even if unused.
  string contains(const string &address, uint64_t base, int64_t mask) {
    auto offset = op("cvt", op("xor", address, lit(base)));
    auto width = std::bit_width(uint64_t(mask < 0 ? ~mask : mask)) + 1;
    auto match = op("and", offset,
                    "(" + to_string(mask) + ").S(" + to_string(width) + ".W)");
    return op("eq", op("asSInt", match), "(0).S(1.W)");
  }
  void pma(Scala &s) {
    Scala lookup(readSource(tree.rocket / "rocket/TLBPermissions.scala"));
    lookup.seek("val "
                "grouped=groupRegions(managers).mapValues(_.filter(_.alignment>"
                "=pageSize))");
    lookup.seek("val homo=AddressSet.unify(grouped.values.flatten.toList)"
                "(x:UInt)=>TLBPermissions(homogeneous=homo.map(_.contains(x))."
                "foldLeft(false.B)(_ || _),"
                "r=rfn(x),w=wfn(x),x=xfn(x),c=cfn(x),a=afn(x),l=lfn(x))");
    s.expect("val pageGranularityPMPs=pmpGranularity >= (1 << pgIdxBits) "
             "require(!usingHypervisor || pageGranularityPMPs,s");
    s.next();
    s.expect(") val pmaPgLevelHomogeneous=(0 until pgLevels) map {i=>"
             "val pgSize=BigInt(1) << (pgIdxBits+((pgLevels-1-i)*pgLevelBits))"
             "if(pageGranularityPMPs && i==pgLevels-1)");
    s.skipBlock();
    s.expect("else{TLBPageLookup(edge.manager.managers,xLen,p(CacheBlockBytes),"
             "pgSize,xLen/8)(");
    auto source = s.before(").homogeneous");
    s.expect(").homogeneous}}");
    require(boundary.regions.size() == 2, "expected two PTW regions");
    auto &high = boundary.regions[0], &low = boundary.regions[1];
    auto top = uint64_t(1) << (paddr - 1);
    require(low.base == 0 && low.mask == top - 1 && high.mask == low.mask &&
                high.base == top && low.get.max && high.get.max &&
                low.putFull.max && high.putFull.max && low.executable &&
                high.executable && high.acquireB.max && !low.acquireB.max,
            "unsupported PTW page mapping");
    vector<string> perms;
    target = "pmaPgLevelHomogeneous";
    for (unsigned i = 0; i < levels; ++i) {
      require(page + (levels - i - 1) * levelBits < paddr,
              "oversized PTW page");
      Scala addr(source);
      auto physical = expr(addr);
      require(addr.peek().empty(), "unexpected TLB page lookup suffix");
      auto healthy =
          op("or", zero,
             contains(physical, low.base, ~int64_t(high.base | high.mask)));
      perms.push_back(named(target + "_" + to_string(i), healthy));
      for (int j = 0; j < 3; ++j)
        negate(zero);
      negate(op("or", zero, contains(physical, low.base, high.base)));
    }
    s.expect("val pmaHomogeneous=pmaPgLevelHomogeneous(");
    target = "pmaHomogeneous";
    auto index = expr(s);
    s.expect(")");
    named(target, select(perms, index));
  }
  void pmp(Scala &s) {
    Scala pmp(readSource(tree.rocket / "rocket/PMP.scala"));
    pmp.seek("def napot=cfg.a(1) def torNotNAPOT=cfg.a(0)");
    pmp.seek(
        "private def comparand= ~(~(addr << lgAlign) | (pmpGranularity-1).U)");
    pmp.seek("val maskHomogeneous=pgLevelMap{idxBits=>if(idxBits>paddrBits) "
             "false.B else mask(idxBits-1)}(pgLevel)"
             "maskHomogeneous || (pgLevelMap{idxBits=>((x ^ comparand) >> "
             "idxBits) =/= 0.U}(pgLevel))");
    pmp.seek("f(pgIdxBits+(pgLevels-1-i)*pgLevelBits)");
    pmp.seek("val beginsAfterLower= !(x < prev.comparand) val "
             "beginsAfterUpper= !(x < comparand)"
             "val pgMask=pgLevelMap { "
             "idxBits=>(((BigInt(1)<<paddrBits)-(BigInt(1)<<idxBits)) max 0).U "
             "}(pgLevel)"
             "val endsBeforeLower=(x & pgMask) < (prev.comparand & pgMask)"
             "val endsBeforeUpper=(x & pgMask) < (comparand & pgMask)");
    Scala range(pmp.before("}"));
    pmp.seek("Mux(napot,pow2Homogeneous(x,pgLevel),!torNotNAPOT || "
             "rangeHomogeneous(x,pgLevel,prev))");
    pmp.seek(
        "pmps.foldLeft((true.B,0.U.asTypeOf(new PMP))){case((h,prev),pmp)=>"
        "(h && pmp.homogeneous(addr,pgLevel,prev),pmp)}._1");
    s.expect("val pmpHomogeneous=new PMPHomogeneityChecker(");
    auto entries = s.ref();
    s.expect(").apply(");
    const string prefix = "pmpHomogeneous";
    target = prefix;
    auto x = expr(s);
    s.expect(",");
    auto level = expr(s);
    s.expect(")");
    auto prev = wire("_" + prefix + "_WIRE", "PMP");
    for (auto &[field, _] : program.bundles.at("PMP").leaves) {
      auto w = (field == ".mask"                           ? paddr
                : field == ".addr"                         ? paddr - 2
                : field == ".cfg.res" || field == ".cfg.a" ? 2u
                                                           : 1u);
      assign(prev + field, lit(0, w));
    }
    auto fold = one;
    for (unsigned i = 0; i < pmpCount; ++i) {
      auto entry = index(entries, i);
      auto comparand = [&](const string &value) {
        auto shifted = op("shl", value + ".addr", "2");
        return op("not", op("or", op("not", shifted), lit(3)));
      };
      auto pgLevelMap = [&](auto fn) {
        vector<string> values;
        for (unsigned j = 0; j < levels; ++j)
          values.push_back(fn(page + (levels - j - 1) * levelBits));
        return select(values, level);
      };
      auto napot = slice(entry + ".cfg.a", 1);
      target = prefix + "_maskHomogeneous";
      auto mask = named(target, pgLevelMap([&](unsigned n) {
                          return slice(entry + ".mask", n - 1);
                        }));
      target = prefix;
      auto different = pgLevelMap([&](unsigned n) {
        return op("neq",
                  op("shr", op("xor", x, comparand(entry)), to_string(n)),
                  zero);
      });
      auto pow2 = op("or", mask, different);
      auto notTOR = negate(slice(entry + ".cfg.a", 0));
      auto starts = [&](const string &id, const string &addr) {
        target = prefix + "_" + id;
        env[id] = named(target, negate(op("lt", x, comparand(addr))));
      };
      starts("beginsAfterLower", prev);
      starts("beginsAfterUpper", entry);
      target = prefix + "_pgMask";
      auto pgMask = named(target, pgLevelMap([&](unsigned n) {
                            return lit((1ull << paddr) - (1ull << n));
                          }));
      auto ends = [&](const string &id, const string &addr) {
        target = prefix + "_" + id;
        auto begin = op("and", x, pgMask);
        env[id] =
            named(target, op("lt", begin, op("and", comparand(addr), pgMask)));
      };
      ends("endsBeforeLower", prev);
      ends("endsBeforeUpper", entry);
      target = prefix;
      auto body = range;
      auto rangeResult = expr(body);
      require(body.peek().empty(), "unexpected PMP range predicate suffix");
      auto homogeneous = op("mux", napot, pow2, op("or", notTOR, rangeResult));
      fold = op("and", fold, homogeneous);
      prev = entry;
    }
    env[prefix] = named(target, fold);
  }
  void run() {
    std::istringstream input(readSource(tree.rocket / "rocket/PTW.scala"));
    string source, line;
    while (std::getline(input, line)) {
      lines.emplace_back(program_detail::trim(line));
      if (lines.back().starts_with("assert("))
        line.insert(line.find("assert("),
                    "atLine " + to_string(lines.size()) + " ");
      source += line + "\n";
    }
    Scala s(source);
    start(s);
    address(s);
    tlb(s);
    pma(s);
    pmp(s);
    statements(s, true);
    s.seek("private def makePTE(ppn:UInt,default:PTE)={val "
           "pte=WireDefault(default) pte.ppn:=ppn pte}");
    s.seek(
        "private def makeHypervisorRootPTE(hgatp:PTBR,vpn:UInt,default:PTE)={"
        "val count=pgLevels.U-minPgLevels.U-hgatp.additionalPgLevels "
        "val idxs=(0 to "
        "pgLevels-minPgLevels).map(i=>(vpn>>(pgLevels-i)*pgLevelBits)) "
        "val lsbs=WireDefault(UInt(maxHypervisorExtraAddrBits.W),idxs(count)) "
        "val pte=WireDefault(default) "
        "pte.ppn:=Cat(hgatp.ppn>>maxHypervisorExtraAddrBits,lsbs) pte }");
    s.seek("private def checkInvalidHypervisorGPA(hgatp:PTBR,vpn:UInt)={"
           "val count=pgLevels.U-minPgLevels.U-hgatp.additionalPgLevels "
           "val idxs=(0 to "
           "pgLevels-minPgLevels).map(i=>(vpn>>((pgLevels-i)*pgLevelBits)+"
           "maxHypervisorExtraAddrBits)) "
           "idxs.extract(count)=/=0.U }");
  }
};
} // namespace
void buildPTW(Program &p, const Tree &t, const Boundary &b, const Value &tile) {
  PTW(p, t, b, tile).run();
}
} // namespace native::upstream
