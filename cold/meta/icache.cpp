#include "execution.h"
#include "rocket_tile.h"
#include <bit>
#include <sstream>

// BOOM and Rocket ICache. The Scala evaluator here adds SyncReadMem ports,
// DescribedSRAM, way-wise collections and the TileLink reader primitives
// to the expressions used by this generator.
namespace native::upstream {
namespace {
const string zero = "0.U(1.W)", one = "1.U(1.W)";
unsigned lg(unsigned n) {
  require(n && std::has_single_bit(n), "expected power of two in ICache");
  return std::bit_width(n) - 1;
}
string lit(uint64_t n, unsigned width = 0) {
  if (!width)
    width = std::max<unsigned>(1, std::bit_width(n));
  return to_string(n) + ".U(" + to_string(width) + ".W)";
}
bool numeric(string_view s) {
  return !s.empty() && s.size() < 9 &&
         s.find_first_not_of("0123456789") == string_view::npos;
}
unsigned number(const string &s) {
  require(numeric(s), "expected Scala integer in ICache, found " + s);
  return std::stoul(s);
}
string flat(string x) {
  for (auto &c : x)
    if (c == '.' || c == '[')
      c = '_';
  std::erase(x, ']');
  return x;
}
struct Cache : Module {
  const Boundary &boundary;
  const diplomacy::Edge &edge;
  const Tree &tree;
  const Value &core;
  unsigned ways, sets, word, block, off, untag, tag, cycles, depth;
  std::map<string, string> names;
  std::map<string, unsigned> serial;
  string target, assertion;
  unsigned line = 0;
  bool rocket, v3;
  unsigned opcode;
  Cache(Program &p, const Tree &tree, const Boundary &b, const Value &tile)
      : Module(p, "ICache", "ICache", "auto",
               tile.type == "RocketTileParams" ? "RocketICacheAuto"
               : tree.boom.filename() == "v3"  ? "AutoBundle_9"
                                               : "AutoBundle_11"),
        boundary(b), edge(b.from("frontend.masterNode")), tree(tree),
        core(tile.at("core")), rocket(tile.type == "RocketTileParams"),
        v3(!rocket && tree.boom.filename() == "v3") {
    auto &cfg = tile.at("icache");
    ways = cfg.at("nWays").asInt();
    sets = cfg.at("nSets").asInt();
    word = cfg.at("fetchBytes").asInt() * 8;
    block = cfg.at("blockBytes").asInt();
    require(ways >= 2 && ways <= 64 && sets >= 2 && sets <= 4096 &&
                (rocket ? word == 32 : word == edge.dataBits) &&
                edge.dataBits == 128 && edge.beatBytes == 16 &&
                edge.addressBits == 32 && edge.minLatency > 0 && !edge.hasBCE &&
                edge.sizeBits == 4 && edge.sourceBits == 1 &&
                edge.sinkBits == 4 && core.at("useVM").asBool(),
            "unsupported linked ICache geometry");
    lg(ways);
    off = lg(block);
    untag = off + lg(sets);
    tag = edge.addressBits - untag;
    require(untag <= 12 && block >= edge.beatBytes,
            "invalid ICache page index");
    cycles = block / edge.beatBytes;
    depth = sets * cycles;
    names = {{"io", "io"},
             {"tl_out", "masterNodeOut"},
             {"nWays", to_string(ways)},
             {"blockOffBits", to_string(off)},
             {"untagBits", to_string(untag)},
             {"tagBits", to_string(tag)},
             {"wordBits", to_string(word)},
             {"refillCycles", to_string(cycles)},
             {"lgCacheBlockBytes", to_string(off)},
             {"DontCare", "DontCare"}};
    cls.ports.replace(0, 4, program_detail::word(4));
    cls.ports +=
        program_detail::field("io", true) +
        p.bundles.at(rocket ? "RocketICacheBundle" : "ICacheBundle").encoded;
    def("masterNodeOut", "Wire(TLBundle_2)");
    emit("invalidate(TLBundle_2, masterNodeOut)");
    assign("auto.master_out", "masterNodeOut");
    Scala messages(readSource(tree.rocket / "tilelink/Bundles.scala"));
    messages.seek("def Get =");
    opcode = number(messages.next());
    messages.expect(".U");
  }
  string fresh(const string &name) { return numbered(name, serial[name]++); }
  string stem() const { return target.empty() ? "_T" : "_" + target + "_T"; }
  string node(const string &id, const string &rhs) {
    auto k = fresh(id);
    def(k, rhs);
    return k;
  }
  string op(const string &fn, const string &x, const string &y = "",
            const string &z = "") {
    return node(stem(), fn + "(" + x + (y.empty() ? "" : ", " + y) +
                            (z.empty() ? "" : ", " + z) + ")");
  }
  string named(const string &dst, const string &id) {
    auto &n = serial[stem()];
    if (n && id == numbered(stem(), n - 1) &&
        cls.body.back().starts_with("val " + id + " = ")) {
      --n;
      auto out = fresh(dst);
      cls.body.back().replace(4, id.size(), out);
      return out;
    }
    return id;
  }
  string slice(const string &v, unsigned hi, int lo = -1) {
    return op("bits", v, to_string(hi), to_string(lo < 0 ? hi : unsigned(lo)));
  }
  string vectorType(unsigned w) {
    return "Vec(" + to_string(ways) + ", " + bits(w) + ")";
  }
  string negate(const string &v) { return op("eq", v, zero); }
  void when(const string &test) { emit("when (" + test + ") {"); }
  string fire(const string &id) {
    return op("and", id + ".ready", id + ".valid");
  }
  vector<string> lanes(const string &v, unsigned n) {
    vector<string> r;
    for (unsigned i = 0; i < n; ++i)
      r.push_back(index(v, i));
    return r;
  }
  string reduce(const vector<string> &v) {
    auto acc = v.at(0);
    for (size_t i = 1; i < v.size(); ++i)
      acc = op("or", acc, v[i]);
    return acc;
  }
  string pack(const string &id, const vector<string> &v, unsigned start = 0,
              unsigned n = 0) {
    if (!n)
      n = v.size();
    if (n == 1)
      return v.at(start);
    auto lo = pack(id + "_lo", v, start, n / 2);
    auto hi = pack(id + "_hi", v, start + n / 2, n / 2);
    auto result = op("cat", hi, lo);
    return id == target ? result : named(id, result);
  }
  string oneHot(const string &v, unsigned n) {
    if (n == 2)
      return slice(v, 1);
    auto hi = named(target + "_hi", slice(v, n - 1, n / 2));
    auto lo = named(target + "_lo", slice(v, n / 2 - 1, 0));
    auto top = op("orr", hi);
    return op("cat", top, oneHot(op("or", hi, lo), n / 2));
  }
  string popCount(const string &v, unsigned i, unsigned n) {
    if (n == 1)
      return index(v, i);
    auto lo = popCount(v, i, n / 2);
    auto hi = popCount(v, i + n / 2, n / 2);
    return slice(op("add", lo, hi), lg(n), 0);
  }
  string reg(const string &id, const string &t, const string &v,
             const string &init = "") {
    auto r = node(id, init.empty()
                          ? "Reg(" + t + ", clock)"
                          : "RegInit(" + t + ", clock, reset, " + init + ")");
    if (!v.empty())
      assign(r, v);
    return r;
  }
  // Lower edge.count by evaluating the first/last helper against the
  // negotiated transfer and beat sizes of the cache's master port.
  void count(Scala &s) {
    s.expect("(_,_,");
    auto done = s.id();
    s.expect(",");
    auto count = s.id();
    s.expect(") = edge_out.count(");
    auto d = ref(s);
    s.expect(")");
    Scala code(readSource(tree.rocket / "tilelink/Edges.scala"));
    code.seek("def hasData(");
    code.seek("case d:TLBundleD => d.opcode(0)");
    code.seek("def numBeats1(");
    code.seek("val "
              "decode=UIntToOH1(size(bundle),maxLgSize)>>log2Ceil(manager."
              "beatBytes) Mux(hasData(bundle),decode,0.U)");
    code.seek("val beats1=numBeats1(bits) val "
              "counter=RegInit(0.U(log2Up(maxTransfer/manager.beatBytes).W))"
              "val counter1=counter-1.U val first=counter===0.U val "
              "last=counter===1.U || beats1===0.U "
              "val done=last && fire val count=(beats1 & ~counter1) "
              "when(fire){counter:=Mux(first,beats1,counter1)}");
    target.clear();
    auto active = fire(d);
    auto max = lg(edge.maxTransfer), beat = lg(edge.beatBytes);
    require(max > beat && max < 32, "unsupported TileLink transfer");
    target = "r_beats1_decode";
    auto shifted = op("dshl", lit((1u << max) - 1), d + ".bits.size");
    auto decoded =
        named(target, op("shr", op("not", slice(shifted, max - 1, 0)),
                         to_string(beat)));
    auto hasData = named("r_beats1_opdata", slice(d + ".bits.opcode", 0));
    auto beats = named("r_beats1", op("mux", hasData, decoded, zero));
    auto r = reg("r_counter", bits(max - beat), "", lit(0, max - beat));
    target = "r_counter1";
    auto next = named(target, op("tail", op("sub", r, one), "1"));
    auto first = named("r_1", negate(r));
    target = "r_last";
    auto single = op("eq", r, one);
    auto last = named("r_2", op("or", single, negate(beats)));
    names[done] = named(done, op("and", last, active));
    target = "r_count";
    names[count] = named(count, op("and", beats, op("not", next)));
    target = r;
    when(active);
    assign(r, op("mux", first, beats, next));
    emit("}");
  }
  string mask(const string &addr, const string &size) {
    Scala src(readSource(tree.rocket / "util/Misc.scala"));
    src.seek("object MaskGen");
    src.seek("val sizeOH=UIntToOH(lgSize | 0.U(log2Up(beatBytes).W), "
             "log2Up(beatBytes)) | (groupBy*2-1).U");
    src.seek("val sub=helper(i-1) val size=sizeOH(lgBytes-i) val "
             "bit=addr_lo(lgBytes-i) val nbit = !bit "
             "Seq.tabulate(1 << i){ j => val (sub_acc,sub_eq)=sub(j/2)"
             "val eq=sub_eq && (if(j%2==1)bit else nbit) val acc=sub_acc || "
             "(size && eq) (acc,eq)");
    unsigned n = lg(edge.beatBytes);
    string prefix = target;
    target += "_sizeOH";
    auto shift = named(target + "_shiftAmount",
                       slice(op("or", size, lit(0, n)), lg(n) - 1, 0));
    auto onehot =
        named(target, op("or", slice(op("dshl", one, shift), n - 1, 0), one));
    string base = prefix;
    for (unsigned i = 0; i < n; ++i)
      base += "_sub";
    vector<string> acc{named(base + "_0_1", op("geq", size, lit(n)))}, eq{one};
    for (unsigned i = n; i-- > 0;) {
      base.resize(base.size() - 4);
      auto flag = named(base + "_size", slice(onehot, i));
      auto bit = named(base + "_bit", slice(addr, i));
      auto inv = named(base + "_nbit", negate(bit));
      target = base + "_acc";
      vector<string> a, e;
      for (unsigned j = 0; j < 2 * acc.size(); ++j) {
        auto id = base + "_" + to_string(j);
        auto match = named(i ? id + "_2" : base + "_eq",
                           op("and", eq[j / 2], j % 2 ? bit : inv));
        e.push_back(match);
        a.push_back(named(i ? id + "_1" : target,
                          op("or", acc[j / 2], op("and", flag, match))));
      }
      eq = std::move(e);
      acc = std::move(a);
    }
    target = prefix;
    return pack(prefix, acc);
  }
  string get(Scala &s) {
    s.expect("fromSource=");
    auto src = expr(s);
    s.expect(",toAddress=");
    auto addr = expr(s);
    s.expect(",lgSize=");
    auto size = expr(s);
    s.expect(")._2");
    Scala code(readSource(tree.rocket / "tilelink/Edges.scala"));
    code.seek("def Get(fromSource:UInt,toAddress:UInt,lgSize:UInt)");
    code.seek(
        "val legal=manager.supportsGetFast(toAddress,lgSize) val a=Wire(new "
        "TLBundleA(bundle))"
        "a.opcode:=TLMessages.Get a.param:=0.U a.size:=lgSize "
        "a.source:=fromSource a.address:=toAddress "
        "a.user:=DontCare a.echo:=DontCare a.mask:=mask(toAddress,lgSize) "
        "a.data:=DontCare a.corrupt:=false.B");
    auto a = target + "_a";
    target += "_legal";
    vector<string> tests;
    for (auto &r : boundary.regions) {
      if (!r.get.max)
        continue;
      auto lower = op("leq", lit(lg(r.get.min)), size);
      auto upper = op("leq", size, lit(lg(r.get.max)));
      auto supported = op("or", zero, op("and", lower, upper));
      auto offset = op("cvt", op("xor", addr, lit(r.base)));
      auto mask = (~r.mask) & ((1ull << edge.addressBits) - 1);
      auto x = op("asSInt", op("and", offset,
                               "(" + to_string(mask) + ").S(" +
                                   to_string(edge.addressBits + 1) + ".W)"));
      tests.push_back(op("and", supported, op("eq", x, "(0).S(1.W)")));
    }
    require(!tests.empty(), "no Get-capable TileLink manager");
    string legal = zero;
    for (auto &test : tests)
      legal = op("or", legal, test);
    named(target, legal);
    def(a, "Wire(TLBundleA_2)");
    assign(a + ".opcode", lit(opcode));
    assign(a + ".param", zero);
    assign(a + ".size", size);
    assign(a + ".source", src);
    assign(a + ".address", addr);
    target = a + "_mask";
    assign(a + ".mask", mask(addr, size));
    assign(a + ".data", "DontCare");
    assign(a + ".corrupt", zero);
    return a;
  }
  // Uncached clients expose no physical B/C/E wires. Chisel still builds a
  // typed zero value before driving the requested ready/valid field.
  string tieoff(char channel) {
    string type = "DecoupledIO_TLBundle" + string(1, channel) +
                  (channel == 'E' ? "" : "_3");
    auto width = [&](const string &path) -> unsigned {
      if (path == ".bits.data")
        return edge.dataBits;
      if (path == ".bits.mask")
        return edge.beatBytes;
      if (path == ".bits.address")
        return edge.addressBits;
      if (path == ".bits.size")
        return edge.sizeBits;
      if (path == ".bits.param")
        return channel == 'B' ? 2 : 3;
      if (path == ".bits.opcode")
        return 3;
      if (path == ".bits.sink")
        return edge.sinkBits;
      if (path == ".bits.source")
        return edge.sourceBits;
      require(path == ".bits.corrupt" || path == ".ready" || path == ".valid",
              "unsupported TileLink path " + path);
      return 1;
    };
    auto initial = node("_WIRE", "Wire(" + type + ")");
    for (const auto &[path, _] : aggregate(program, type).leaves)
      assign(initial + path, lit(0, width(path)));
    auto result = node("_WIRE", "Wire(" + type + ")");
    for (string path : {".bits", ".valid", ".ready"})
      assign(result + path, initial + path);
    return result;
  }
  string read(const string &mem, const string &addr, const string &enable,
              bool tags) {
    auto id = node(tags || rocket || v3 ? "_" + target + "_WIRE" : "_WIRE",
                   "Wire(" + bits(lg(tags ? sets : depth)) + ")");
    assign(id, "DontCare");
    when(enable);
    assign(id, addr);
    auto out = node(tags || rocket ? target
                    : v3           ? target + "_MPORT"
                                   : "MPORT",
                    "memPort(" + mem + ", read, " + id + ", clock)");
    emit("}");
    return out;
  }
  void write(const string &mem, const string &addr, const string &data,
             const vector<string> &mask) {
    auto port =
        node("MPORT", "memPort(" + mem + ", write, " + addr + ", clock)");
    for (unsigned i = 0; i < ways; ++i) {
      when(mask.at(i));
      assign(index(port, i), index(data, i));
      emit("}");
    }
  }
  string fill(const string &id, unsigned width, const vector<string> &values) {
    auto v = node(id, "Wire(" + vectorType(width) + ")");
    for (unsigned i = 0; i < ways; ++i)
      assign(index(v, i), values.at(i));
    return v;
  }
  string lookup(const string &v) {
    auto it = names.find(v);
    if (it == names.end())
      throw std::runtime_error("unknown ICache name " + v);
    return it->second;
  }
  string arrayName(Scala &s) {
    auto id = s.id();
    if (v3 && id.starts_with("dataArraysB")) {
      s.expect("(");
      auto idx = number(expr(s));
      s.expect(")");
      id += to_string(idx);
    }
    return lookup(id);
  }
  string ref(Scala &s) {
    auto x = arrayName(s);
    while (s.take(".")) {
      auto field = s.id();
      if (rocket) {
        if (field == "error")
          return op("or", zero, zero);
        if (field == "uncorrectable" || field == "correctable")
          return zero;
        if (field == "uncorrected")
          return x;
        if (field == "asBool")
          return slice(x, 0);
        if (field == "asUInt") {
          s.expect(".orR");
          return op("orr", pack(target, lanes(x, ways)));
        }
      }
      if (field == "fire")
        return fire(x);
      if (field == "U")
        return lit(number(x));
      if (field == "reduce") {
        s.expect("(_||_)");
        return reduce(lanes(x, ways));
      }
      if (field == "bitSet") {
        s.expect("(");
        auto bit = expr(s);
        s.expect(",");
        auto set = expr(s);
        s.expect(")");
        auto flag = op("dshl", one, bit);
        auto added = op("or", x, flag);
        auto removed = op("not", op("or", op("not", x), flag));
        return op("mux", set, added, removed);
      }
      if (field == "read") {
        s.expect("(");
        auto addr = expr(s);
        s.expect(",");
        auto ren = expr(s);
        s.expect(")");
        return read(x, addr, ren,
                    x == "tag_array" || (rocket && x == lookup("tag_array")));
      }
      if (x == "masterNodeOut" &&
          (field == "b" || field == "c" || field == "e")) {
        x = tieoff(std::toupper(static_cast<unsigned char>(field[0])));
      } else
        x += "." + field;
    }
    if (s.take("(")) {
      auto arg = expr(s);
      if (s.take(",")) {
        auto lo = expr(s);
        s.expect(")");
        require(number(arg) >= number(lo), "reversed ICache slice");
        return slice(x, number(arg), number(lo));
      }
      s.expect(")");
      if (numeric(arg))
        return index(x, number(arg));
      return slice(op("dshr", x, arg), 0);
    }
    return x;
  }
  string atom(Scala &s) {
    if (rocket)
      if (auto v = rocketAtom(s); !v.empty())
        return v;
    if (s.take("true.B"))
      return one;
    if (s.take("false.B"))
      return zero;
    if (s.take("!"))
      return negate(atom(s));
    if (s.take("(")) {
      auto x = expr(s);
      s.expect(")");
      return x;
    }
    if (numeric(s.peek())) {
      auto n = s.next();
      if (s.take(".U"))
        return lit(number(n));
      return n;
    }
    if (s.take("log2Ceil(")) {
      auto n = number(expr(s));
      s.expect(")");
      return to_string(lg(n));
    }
    if (s.take("edge_out.hasData(")) {
      auto arg = ref(s);
      s.expect(")");
      return named(target + "_opdata", slice(arg + ".opcode", 0));
    }
    if (s.take("edge_out.Get("))
      return get(s);
    if (s.take("RegNext(")) {
      auto x = expr(s);
      string init;
      if (s.take(","))
        init = expr(s);
      s.expect(")");
      auto type = x == "s1_tag_hit"        ? vec(ways)
                  : x.starts_with("MPORT") ? vectorType(word / 2)
                                           : "U1";
      if ((names.contains("mem_idx0") && x == names.at("mem_idx0")) ||
          (names.contains("mem_idx1") && x == names.at("mem_idx1")))
        type = bits(lg(depth));
      auto id = target == "s2_miss" || target == "s1_bankid" ||
                        target == "s2_request_refill"
                    ? target + "_REG"
                : target.empty() ? "REG"
                                 : target;
      if (v3 && target.starts_with("s2_dout_")) {
        id = target + "_REG";
        type = "U";
      }
      return reg(id, type, x, init);
    }
    if (s.take("RegEnable(")) {
      auto x = expr(s);
      s.expect(",");
      auto pred = expr(s);
      s.expect(")");
      auto t = bits(edge.addressBits);
      bool packed = rocket && s.take(".asUInt.orR");
      if (rocket)
        t = x == "io.req.bits.addr" || x == "s1_vaddr" ? "U39"
            : x == "s1_dout"                           ? vectorType(word)
            : x == "s1_tag_disparity" || target == "s2_tag_hit" ? vec(ways)
            : x == "io.s1_paddr" ? bits(edge.addressBits)
                                 : "U1";
      auto out = reg(packed ? target + "_r" : target, t, "");
      when(pred);
      assign(out, x);
      emit("}");
      return packed ? op("orr", pack(target, lanes(out, ways))) : out;
    }
    if (s.take("Cat(")) {
      auto hi = expr(s);
      s.expect(",");
      auto lo = expr(s);
      if (rocket && s.take(",")) {
        hi = named(target + "_hi", op("cat", hi, lo));
        lo = expr(s);
      }
      s.expect(")");
      auto cat = op("cat", hi, lo);
      if (rocket && s.take(".pad(")) {
        auto w = number(expr(s));
        s.expect(")");
        if (w > lg(sets) +
                    std::max<unsigned>(1, std::bit_width(number(lookup("i")))))
          cat = op("pad", cat, to_string(w));
      }
      return cat;
    }
    if (s.take("Mux(")) {
      auto pred = expr(s);
      s.expect(",");
      auto a = expr(s);
      s.expect(",");
      auto b = expr(s);
      s.expect(")");
      auto v = op("mux", pred, a, b);
      if (rocket && s.take("(")) {
        auto hi = number(expr(s));
        s.expect(",");
        auto lo = number(expr(s));
        s.expect(")");
        return slice(v, hi, lo);
      }
      return v;
    }
    if (s.take("OHToUInt(")) {
      auto arg = expr(s);
      s.expect(")");
      return oneHot(pack(target, lanes(arg, ways)), ways);
    }
    if (s.take("Mux1H(")) {
      auto sel = expr(s);
      s.expect(",");
      auto data = expr(s);
      s.expect(")");
      vector<string> parts;
      for (unsigned i = 0; i < ways; ++i)
        parts.push_back(op("mux", index(sel, i), index(data, i), zero));
      auto result = reduce(parts);
      auto v = node(target, "Wire(" + bits(word) + ")");
      assign(v, result);
      return v;
    }
    if (s.take("PopCount(")) {
      auto arg = expr(s);
      s.expect(")");
      return popCount(arg, 0, ways);
    }
    if (s.take("bank(")) {
      auto addr = expr(s);
      s.expect(")");
      return slice(addr, lg(edge.beatBytes / 2));
    }
    if (s.peek() == "b0Row" || s.peek() == "b1Row") {
      auto row = s.id();
      s.expect("(");
      auto addr = expr(s);
      s.expect(")");
      auto hi = slice(addr, untag - 1, off - lg(cycles));
      if (row == "b1Row")
        return hi;
      return op("tail", op("add", hi, slice(addr, lg(edge.beatBytes / 2))),
                "1");
    }
    return ref(s);
  }
  string expr(Scala &s, int precedence = 0) {
    static const std::map<string_view, std::pair<int, string>> operators{
        {">", {3, "gt"}},   {"*", {5, "mul"}},  {"||", {0, "or"}},
        {"|", {0, "or"}},   {"&&", {1, "and"}}, {"===", {2, "eq"}},
        {"<=", {3, "leq"}}, {"<<", {3, "shl"}}, {">>", {3, "shr"}},
        {"+", {4, "add"}},  {"-", {4, "sub"}},  {"/", {5, "div"}}};
    auto a = atom(s);
    for (;;) {
      auto it = operators.find(s.peek());
      if (it == operators.end() || it->second.first < precedence)
        return a;
      auto [prec, fn] = it->second;
      s.next();
      auto b = expr(s, prec + 1);
      if (numeric(a) && numeric(b)) {
        auto x = number(a), y = number(b);
        if (fn == "add")
          x += y;
        else if (fn == "mul")
          x *= y;
        else if (fn == "sub" && x >= y)
          x -= y;
        else if (fn == "div" && y)
          x /= y;
        else
          s.fail("invalid ICache static expression");
        a = to_string(x);
      } else {
        a = op(fn, a, b);
        if (fn == "add" || fn == "sub")
          a = op("tail", a, "1");
      }
    }
  }
  void assertionStmt(Scala &s) {
    target.clear();
    s.expect("(");
    auto test = expr(s);
    s.expect(")");
    auto active = negate(op("asUInt", "reset"));
    when(active);
    when(negate(test));
    def("printf", "printf(clock, \"Assertion failed\\n    at icache.scala:" +
                      to_string(line) + " " + assertion + "\\n\")");
    emit("}");
    def("assert", "assert(clock, " + test + ", \"\")");
    emit("}");
  }
  void declare(Scala &s) {
    if (s.peek() == "(") {
      count(s);
      return;
    }
    target = s.id();
    s.expect("=");
    string v;
    if (s.take("Reg(Bool())"))
      v = reg(target, "U1", "");
    else if (s.take("RegInit(")) {
      if (s.take("0.U((nSets*nWays).W)"))
        v = reg(target, bits(ways * sets), "", lit(0, ways * sets));
      else
        v = reg(target, "U1", "", expr(s));
      s.expect(")");
    } else if (s.take("Wire(")) {
      string t;
      if (s.take("Bool()"))
        t = "U1";
      else {
        s.expect("Vec(nWays,");
        if (s.take("Bool()"))
          t = vec(ways);
        else if (s.take("UInt(wordBits.W)"))
          t = vectorType(word);
        else {
          s.expect("UInt((wordBits/nBanks).W)");
          t = vectorType(word / 2);
        }
        s.expect(")");
      }
      s.expect(")");
      v = node(target, "Wire(" + t + ")");
    } else if (s.take("if(isDM) 0.U else LFSR(")) {
      auto n = number(s.next());
      s.expect(",");
      auto enable = expr(s);
      s.expect(")(");
      auto hi = number(expr(s));
      s.expect(",0)");
      require(n == 16 && hi < n, "unsupported linked LFSR width");
      auto prng = target + "_prng";
      instantiate(prng, "MaxPeriodFibonacciLFSR");
      assign(prng + ".io.seed.valid", zero);
      for (unsigned i = 0; i < n; ++i)
        assign(index(prng + ".io.seed.bits", i), "DontCare");
      assign(prng + ".io.increment", enable);
      v = slice(pack(target, lanes(prng + ".io.out", n)), hi, 0);
    } else if (s.take("SyncReadMem(nSets,Vec(nWays,UInt(tagBits.W)))")) {
      v = node(target,
               "SyncReadMem(" + to_string(sets) + ", " + vectorType(tag) + ")");
    } else if (s.take("if(")) {
      bool enabled;
      if (s.take("icacheSinglePorted"))
        enabled = core.at("icacheSinglePorted").asBool();
      else {
        s.expect("nBanks==2");
        enabled = true;
      }
      s.expect(")");
      if (enabled) {
        s.expect("{");
        v = expr(s);
        s.expect("}else");
        s.skipBlock();
      } else {
        s.skipBlock();
        s.expect("else{");
        v = expr(s);
        s.expect("}");
      }
    } else if (s.take("VecInit(Seq.fill(nWays){")) {
      auto body = s.before("}");
      s.expect("})");
      vector<string> values;
      for (unsigned i = 0; i < ways; ++i) {
        Scala elem(body);
        values.push_back(expr(elem));
        require(elem.peek().empty(), "unexpected VecInit suffix");
      }
      v = fill(target, word / 2, values);
    } else if (s.take("UIntToOH(")) {
      auto selector = expr(s);
      s.expect(")(nWays-1,0).asBools");
      auto shifted = slice(op("dshl", one, selector), ways - 1, 0);
      for (unsigned i = 0; i < ways; ++i)
        named(target + "_" + to_string(i), slice(shifted, i));
      v = target;
    } else if (s.take("s2_way_mux.getWidth"))
      v = to_string(word);
    else
      v = expr(s);
    names[target] = named(target, v);
  }
  void memoryWrite(Scala &s) {
    auto mem = arrayName(s);
    s.expect(".write(");
    target.clear();
    auto addr = expr(s);
    s.expect(",");
    if (v3 && mem != "tag_array") {
      auto data = expr(s);
      s.expect(")");
      auto port =
          node("MPORT", "memPort(" + mem + ", write, " + addr + ", clock)");
      assign(port, data);
      return;
    }
    string data;
    vector<string> mask;
    if (s.take("VecInit(Seq.fill(nWays)(")) {
      auto x = expr(s);
      s.expect(")),Seq.tabulate(nWays)(");
      data = fill("_WIRE", tag, vector<string>(ways, x));
      auto select = ref(s);
      s.expect("=== _.U)");
      for (unsigned i = 0; i < ways; ++i)
        mask.push_back(op("eq", select, lit(i)));
    } else {
      data = expr(s);
      s.expect(",");
      auto id = s.id();
      for (unsigned i = 0; i < ways; ++i)
        mask.push_back(lookup(id) + "_" + to_string(i));
    }
    s.expect(")");
    write(mem, addr, data, mask);
  }
  void statements(Scala &s, bool block = false) {
    while (!s.peek().empty()) {
      if (block && s.take("}"))
        return;
      if (s.take("val")) {
        declare(s);
      } else if (s.take("when(")) {
        target.clear();
        when(expr(s));
        s.expect("){");
        statements(s, true);
        emit("}");
      } else if (s.take("assert")) {
        assertionStmt(s);
      } else if (s.take("require(edge_out.manager.minLatency>0)")) {
        require(edge.minLatency > 0, "zero-cycle ICache manager");
      } else if (s.take("for(")) {
        auto loop = s.id();
        s.expect("<- 0 until nWays){");
        auto body = s.before("}");
        s.expect("}");
        for (unsigned i = 0; i < ways; ++i) {
          names[loop] = to_string(i);
          Scala iteration(body);
          statements(iteration);
        }
        names.erase(loop);
      } else if ((v3 && s.peek().starts_with("dataArraysB")) ||
                 s.peek() == "tag_array" || s.peek() == "array_0" ||
                 s.peek() == "array_1") {
        memoryWrite(s);
      } else if (s.peek() == "mem_idx0" || s.peek() == "mem_idx1") {
        auto id = s.id();
        s.expect("=");
        target.clear();
        names[id] = expr(s);
      } else if (s.take("if(")) {
        auto cond = s.id();
        s.expect(")");
        require(cond == "enableICacheDelay" || cond == "icacheSinglePorted",
                "unsupported ICache condition " + cond);
        if (core.at(cond).asBool()) {
          s.expect("{");
          statements(s, true);
          s.expect("else");
          s.skipBlock();
        } else {
          s.skipBlock();
          s.expect("else{");
          statements(s, true);
        }
      } else {
        auto dst = ref(s);
        s.expect(":=");
        target = dst.starts_with("rdata_") ? "" : flat(dst);
        assign(dst, expr(s));
      }
    }
    require(!block, "unterminated ICache block");
  }
  // The earlier ICache uses a separate unmasked SRAM per way and bank.
  // The linked edge returns a whole fetch word, so both banks refill together.
  void bankedArrays(Scala &s) {
    require(word == edge.dataBits && !core.at("enableICacheDelay").asBool(),
            "unsupported banked ICache timing");
    s.expect("val ramDepth=if(refillsToOneBank && nBanks==2)");
    s.skipBlock();
    s.expect("else{nSets*refillCycles} val dataArrays=if(nBanks==1)");
    s.skipBlock();
    s.expect("else{");
    vector<string> arrays;
    for (unsigned bank = 0; bank < 2; ++bank) {
      if (bank)
        s.expect("++");
      s.expect("(0 until nWays).map{x=>DescribedSRAM(name=s");
      auto naming = s.next();
      require(naming.starts_with("\"") && naming.ends_with("${x}\""),
              "unsupported ICache naming");
      auto stem = naming.substr(1, naming.size() - 6);
      s.expect(",desc=");
      s.next();
      s.expect(",size=ramDepth,data=UInt((wordBits/nBanks).W))}");
      for (unsigned i = 0; i < ways; ++i)
        arrays.push_back(node(stem + to_string(i), "SyncReadMem(" +
                                                       to_string(depth) + ", " +
                                                       bits(word / 2) + ")"));
    }
    s.expect("} if(nBanks==1)");
    s.skipBlock();
    s.expect("else {");
    for (unsigned bank = 0; bank < 2; ++bank) {
      s.expect("val");
      auto name = s.id();
      s.expect("=dataArrays.");
      s.expect(bank ? "drop(nWays)" : "take(nWays)");
      for (unsigned i = 0; i < ways; ++i)
        names[name + to_string(i)] = arrays.at(bank * ways + i);
    }
    s.expect("require(nBanks==2)");
    for (unsigned bank = 0; bank < 2; ++bank) {
      s.expect(bank ? "def b1Row" : "def b0Row");
      s.expect("(addr:UInt)=if(refillsToOneBank)");
      s.skipBlock();
      s.expect("else {addr(untagBits-1,blockOffBits-log2Ceil(refillCycles))");
      if (!bank)
        s.expect("+bank(addr)");
      s.expect("}");
    }
    Scala select(s.before("for("));
    statements(select);
    s.expect("for(");
    auto index = s.id();
    s.expect("<-0 until nWays)");
    auto loop = s;
    s.skipBlock();
    s.expect("}");
    for (unsigned i = 0; i < ways; ++i) {
      auto body = loop;
      body.expect("{");
      names[index] = to_string(i);
      Scala controls(body.before("var mem_idx0"));
      statements(controls);
      body.expect(
          "var mem_idx0:UInt=null var mem_idx1:UInt=null if(refillsToOneBank)");
      body.skipBlock();
      body.expect("else{");
      statements(body, true);
      statements(body, true);
    }
    names.erase(index);
  }
  void dataArrays(Scala &s) {
    s.expect("val ramDepth = nSets*refillCycles val "
             "dataArrays=Seq.tabulate(nBanks){b=>"
             "DescribedSRAM(name=s");
    auto naming = s.next();
    require(naming.ends_with("${b}\"") && naming.starts_with("\""),
            "unsupported data array name");
    auto base = naming.substr(1, naming.size() - 6);
    s.expect(",desc=");
    s.next();
    s.expect(",size=ramDepth,data=Vec(nWays,UInt((wordBits/nBanks).W)))}");
    vector<string> arrays;
    for (unsigned i = 0; i < 2; ++i)
      arrays.push_back(
          node(base + to_string(i), "SyncReadMem(" + to_string(depth) + ", " +
                                        vectorType(word / 2) + ")"));
    s.expect("if(nBanks==1)");
    s.skipBlock();
    s.expect("else{");
    for (unsigned i = 0; i < 2; ++i) {
      s.expect("val");
      auto id = s.id();
      s.expect("=dataArrays(");
      names[id] = arrays.at(number(s.next()));
      s.expect(")");
    }
    s.expect("require(nBanks==2)"
             "def "
             "b0Row(addr:UInt)=addr(untagBits-1,blockOffBits-log2Ceil("
             "refillCycles))+bank(addr)"
             "def "
             "b1Row(addr:UInt)=addr(untagBits-1,blockOffBits-log2Ceil("
             "refillCycles))");
    Scala controls(s.before("var mem_idx0"));
    statements(controls);
    s.expect("var mem_idx0:UInt=null var mem_idx1:UInt=null");
    statements(s, true);
  }
#include "rocket_icache.h"
  void run() {
    Scala widths(readSource(tree.rocket / "tile/L1Cache.scala"));
    widths.seek(
        "def nSets=cacheParams.nSets def blockOffBits=lgCacheBlockBytes def "
        "idxBits=log2Up(cacheParams.nSets)"
        "def untagBits=blockOffBits+idxBits def pgUntagBits=if(usingVM) "
        "untagBits min pgIdxBits else untagBits "
        "def tagBits=tlBundleParams.addressBits-pgUntagBits def "
        "nWays=cacheParams.nWays");
    Scala front(readSource(tree.boom / "ifu/frontend.scala"));
    front.seek("val nBanks=if(cacheParams.fetchBytes<=8)1 else 2");
    front.seek("val bankBytes=fetchBytes/nBanks");
    front.seek(
        "def bank(addr:UInt)=if(nBanks==2)addr(log2Ceil(bankBytes)) else 0.U");
    front.seek("val icache=LazyModule(new boom." +
               tree.boom.filename().string() +
               ".ifu.ICache(icacheParams,staticIdForMetadataUseOnly))");
    auto source = readSource(tree.boom / "ifu/icache.scala");
    auto pos = source.find("assert(PopCount");
    require(pos != string::npos, "missing ICache PopCount assertion");
    assertion = string(
        program_detail::trim(source.substr(pos, source.find('\n', pos) - pos)));
    line = 1 + std::count(source.begin(), source.begin() + pos, '\n');
    Scala s(source);
    s.seek("class ICacheModule(outer: ICache) extends LazyModuleImp(outer) "
           "with HasBoomFrontendParameters {");
    if (!v3)
      s.expect(
          "override def tlBundleParams=outer.masterNode.out.head._2.bundle");
    s.expect("val "
             "enableICacheDelay=tileParams.core.asInstanceOf[BoomCoreParams]."
             "enableICacheDelay");
    if (!v3)
      s.expect("val "
               "icacheSinglePorted=tileParams.core.asInstanceOf[BoomCoreParams]"
               ".icacheSinglePorted");
    s.expect("val io=IO(new ICacheBundle(outer)) "
             "val(tl_out,edge_out)=outer.masterNode.out(0)"
             "require(isPow2(nSets) && isPow2(nWays)) require(usingVM) "
             "require(pgIdxBits >= untagBits)"
             "val wordBits=outer.icacheParams.fetchBytes*8 "
             "require(tl_out.d.bits.data.getWidth == wordBits");
    if (v3)
      s.expect(
          "||(2*tl_out.d.bits.data.getWidth==wordBits&&nBanks==2))"
          "val refillsToOneBank=(2*tl_out.d.bits.data.getWidth==wordBits)");
    else
      s.expect(")");
    Scala tags(s.before("val ramDepth"));
    statements(tags);
    if (v3)
      bankedArrays(s);
    else
      dataArrays(s);
    Scala response(s.before("override def toString:"));
    statements(response);
  }
};
} // namespace
void buildICache(Program &p, const Tree &tree, const Boundary &b,
                 const Value &tile) {
  Cache(p, tree, b, tile).run();
}

void buildRocketICache(Program &p, const Tree &tree, const Boundary &b,
                       const Value &tile) {
  auto &cfg = tile.at("icache");
  require(
      tile.type == "RocketTileParams" && cfg.at("latency").asInt() == 2 &&
          !cfg.at("prefetch").asBool() && cfg.at("cacheIdBits").asInt() == 0 &&
          cfg.at("itimAddr").type == "None" &&
          cfg.at("rowBits").asInt() ==
              int(b.from("frontend.masterNode").dataBits) &&
          cfg.at("tagECC").type == "None" && cfg.at("dataECC").type == "None",
      "unsupported Rocket ICache parameters");
  Cache(p, tree, b, tile).rocketRun();
}
} // namespace native::upstream
