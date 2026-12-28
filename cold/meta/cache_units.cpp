#include "cache_units.h"
#include <array>
#include <bit>

namespace native::upstream {
namespace {
const string probe = "BoomProbeUnit", writeback = "BoomWritebackUnit";

unsigned logBits(unsigned n) {
  require(n > 0, "zero-width cache parameter");
  return std::bit_width(n - 1);
}
unsigned natural(Scala &s) {
  auto n = program_detail::integer(s.next());
  require(n >= 0 && n < 65536, "invalid cache integer literal");
  return n;
}
string literal(unsigned n, unsigned width = 0) {
  width = width ? width : std::max<unsigned>(1, std::bit_width(n));
  require(unsigned(std::bit_width(n)) <= width, "overflowing cache literal");
  return to_string(n) + ".U(" + to_string(width) + ".W)";
}
const string zero = literal(0), one = literal(1);
string temp(string path) {
  std::replace(path.begin(), path.end(), '.', '_');
  return path.empty() ? "_T" : "_" + path + "_T";
}

struct Cache {
  const Boundary &b;
  const diplomacy::Edge &edge;
  unsigned rows, ways, block, rowBits, mshrs, cycles;
  bool shuttle;
  Cache(const Boundary &boundary, const Value &dc, bool rocket = false,
        bool buffered = true, bool shuttle = false)
      : b(boundary), edge(b.from("dcache.node")), rows(dc.at("nSets").asInt()),
        ways(dc.at("nWays").asInt()), block(dc.at("blockBytes").asInt()),
        rowBits(dc.at("rowBits").asInt()), mshrs(dc.at("nMSHRs").asInt()),
        cycles(0), shuttle(shuttle) {
    if (rocket || shuttle)
      b.requireManagers();
    else
      b.requireLargeBoom(buffered);
    require(edge.beatBytes && block % edge.beatBytes == 0,
            "invalid cache beat size");
    cycles = block / edge.beatBytes;
    require(block == edge.probeBytes && rowBits == edge.dataBits &&
                rows == 64 && ways == (rocket || shuttle ? 4u : 8u) &&
                dc.at("nMMIOs").asInt() == 1 &&
                mshrs + (shuttle ? 1 : 2) == edge.endSourceId,
            "incompatible cache writeback shape");
  }
};

// Resolve the common Scala IO declaration syntax. The underlying payload
// types are shared with BOOM's linked cache and TileLink queue interfaces.
string cachePorts(Program &p, Scala &s, const Cache &c, const string &name,
                  const string &linked) {
  s.seek("val io = IO(new Bundle {");
  vector<string> fields;
  while (s.take("val")) {
    auto id = s.id();
    s.expect("=");
    auto direction = s.id();
    bool flip = direction == "Input" || direction == "Flipped";
    require(flip || direction == "Output" || direction == "Decoupled",
            "unsupported cache IO: " + direction);
    s.expect("(");
    bool isVec = s.take("Vec(lsuWidth,") || s.take("Vec(memWidth,");
    bool decoupled = direction == "Decoupled" || s.take("Decoupled(");
    bool valid = s.take("Valid(");
    string ty;
    if (s.take("Bool()"))
      ty = "U1";
    else if (s.take("UInt(") || s.take("Bits(")) {
      if (s.take(")"))
        ty = "U";
      else {
        auto width = s.id();
        if (width == "paddrBits")
          ty = bits(c.b.addressBits);
        else if (width == "tagBits")
          ty = bits(c.b.addressBits - logBits(c.rows) - logBits(c.block));
        else if (width == "coreDataBits")
          ty = bits(c.rowBits);
        else if (width == "coreDataBytes")
          ty = bits(c.rowBits / 8);
        else if (width == "robAddrSz")
          ty = "U7";
        else if (width == "nWays")
          ty = bits(c.ways);
        else if (width == "encRowBits")
          ty = bits(c.rowBits);
        else if (width == "coreMaxAddrBits")
          ty = "U40";
        else
          s.fail("unsupported cache width " + width);
        s.expect(".W)");
      }
    } else {
      s.expect("new");
      ty = s.id();
      if (ty.starts_with("TLBundle") || ty == "WritebackReq")
        s.expect("(edge.bundle)");
      else
        s.take("()");
    }
    if (linked.empty()) {
      if (ty == "TLBundleA" || ty == "TLBundleD")
        ty += "_2";
      if (ty == "L1RefillReq")
        ty = "L1DataReadReq";
    }
    if (decoupled)
      ty = "DecoupledIO_" + ty;
    if (valid)
      ty = "Valid_" + ty;
    if (valid || (decoupled && direction != "Decoupled"))
      s.expect(")");
    s.expect(")");
    if (isVec) {
      ty = "Vec(1, " + ty + ")";
      s.expect(")");
    }
    fields.push_back((flip ? "flip " : "") + id + ": " + ty);
  }
  s.expect("})");
  record(p, name + "IO", fields);
  require(linked.empty() ||
              p.bundles.at(name + "IO").encoded == p.bundles.at(linked).encoded,
          name + " incompatible with linked cache IO");
  return name + "IO";
}

struct Commands {
  std::map<string, string> codes;
  vector<string> logical, arith, read, write;
  explicit Commands(const Tree &tree) {
    Scala s(readSource(tree.rocket / "rocket/Consts.scala"));
    s.seek("trait MemoryOpConstants");
    s.seek("val M_SZ=");
    unsigned width = natural(s);
    s.seek("def M_X=BitPat(");
    s.next();
    s.expect(")");
    s.take(";");
    while (s.peek() == "def") {
      auto decl = s;
      decl.expect("def");
      auto id = decl.id();
      if (!id.starts_with("M_"))
        break;
      s.expect("def " + id + "=");
      auto b = s.next();
      require(b.starts_with("\"b") && b.ends_with("\"") &&
                  b.size() == width + 3 && width <= 16,
              "invalid command bits " + b);
      unsigned n = 0;
      for (unsigned i = 0; i < width; ++i) {
        char digit = b[i + 2];
        require(digit == '0' || digit == '1', "invalid command bit");
        n = (n << 1) + (digit - '0');
      }
      codes.emplace(id, literal(n));
      s.expect(".U");
      s.take(";");
    }
    auto list = [&](string id) {
      vector<string> values;
      s.seek("def " + id + "(cmd: UInt)=cmd.isOneOf(");
      do {
        values.push_back(codes.at(s.id()));
      } while (s.take(","));
      s.expect(")");
      return values;
    };
    logical = list("isAMOLogical");
    arith = list("isAMOArithmetic");
    s.expect("def isAMO(cmd:UInt)=isAMOLogical(cmd) || isAMOArithmetic(cmd)");
    read = list("isRead");
    s.expect("|| isAMO(cmd)");
    s.expect("def isWrite(cmd:UInt)=");
    while (s.take("cmd ===")) {
      write.push_back(codes.at(s.id()));
      s.expect("||");
    }
    require(!write.empty(), "missing write command list");
    s.expect("isAMO(cmd)");
  }
};

// Interpret the edge message constructors from Edges.scala. The opcode
// constants are bound separately in Bundles.scala. Empty BundleMap members
// have no leaves to invalidate on this interface.
struct TileLink {
  string edges, bundles;
  explicit TileLink(const Tree &tree)
      : edges(readSource(tree.rocket / "tilelink/Edges.scala")),
        bundles(readSource(tree.rocket / "tilelink/Bundles.scala")) {}
  string opcode(const string &op) const {
    Scala s(bundles);
    s.seek("object TLMessages");
    s.seek("def " + op + "=");
    auto value = natural(s);
    s.expect(".U");
    return literal(value);
  }
  void reply(Module &m, const string &name, const string &op,
             const string &param, const string &size, const string &from,
             const string &address, const string &data,
             const string &ty = "TLBundleC") const {
    Scala s(edges);
    bool release = op == "ReleaseData" || op == "Release";
    auto prefix = release ? "shrinkPermissions" : "reportPermissions";
    s.seek("val c=Wire(new TLBundleC(bundle)) c.opcode:=TLMessages." + op);
    m.def(name, "Wire(" + ty + ")");
    m.assign(name + ".opcode", opcode(op));
    std::map<string, string> args = {
        {prefix, param},         {"lgSize", size}, {"fromSource", from},
        {"toAddress", address},  {"data", data},   {"corrupt", zero},
        {"DontCare", "DontCare"}};
    std::set<string> fields{"param", "size", "source", "address",
                            "user",  "echo", "data",   "corrupt"};
    while (s.take("c.")) {
      auto key = s.id();
      s.expect(":=");
      require(fields.erase(key), "unknown TileLink reply field " + key);
      auto value = s.take("false.B") ? zero : args.at(s.id());
      if (key == "user" || key == "echo") {
        require(value == "DontCare", "nonempty TileLink metadata");
        continue;
      }
      m.assign(name + "." + key, value);
    }
    require(fields.empty(), "missing TileLink reply field");
  }
};

// Execute the state declarations, imperative assignments and nested
// when/elsewhen statements of the two cooperating cache units. Enum labels
// are Scala vals, so reordering the list changes every state comparison.
struct Machine {
  Module &m;
  Scala &s;
  const Cache &cache;
  const TileLink &tl;
  const Commands *commands = nullptr;
  std::map<string, string> signals;
  std::map<string, unsigned> next;
  Machine(Module &module, Scala &src, const Cache &params, const TileLink &link)
      : m(module), s(src), cache(params), tl(link) {}
  string def(const string &name, const string &value) {
    auto id = numbered(name, next[name]++);
    m.def(id, value);
    return id;
  }
  string op(const string &name, const string &opcode, const string &x,
            const string &y = "", const string &z = "") {
    return def(name, opcode + "(" + x + (y.empty() ? "" : "," + y) +
                         (z.empty() ? "" : "," + z) + ")");
  }
  string slice(const string &t, const string &x, unsigned hi, unsigned lo) {
    return op(t, "bits", x, to_string(hi), to_string(lo));
  }
  string neg(const string &t, const string &v) { return op(t, "eq", v, zero); }
  string fire(const string &t, const string &v) {
    return op(t, "and", v + ".ready", v + ".valid");
  }
  void init(const string &id, unsigned width, const string &value) {
    m.def(id, "RegInit(" + bits(width) + ",clock,reset," + value + ")");
    signals[id] = id;
  }
  void reg(const string &id, const string &type) {
    m.def(id, "Reg(" + type + ",clock)");
    signals[id] = id;
  }
  void states() {
    s.expect("val");
    bool group = s.take("(");
    vector<string> labels;
    while (!s.take("Nil")) {
      auto name = s.id();
      require(name.starts_with("s_"), "invalid BOOM cache state " + name);
      labels.push_back(name);
      s.expect("::");
    }
    if (group)
      s.expect(")");
    s.expect("=Enum(");
    auto size = natural(s);
    s.expect(")");
    require(size > 1 && labels.size() == size,
            "inconsistent cache state count");
    for (unsigned i = 0; i < size; ++i)
      require(signals.emplace(labels[i], literal(i, logBits(size))).second,
              "duplicate cache state");
    s.expect("val state=RegInit(");
    auto initial = s.id();
    s.expect(")");
    init("state", logBits(size), signals.at(initial));
  }
  void when(const string &enabled) { m.emit("when (" + enabled + ") {"); }
  void end() { m.emit("}"); }
  string contains(const string &t, const string &value,
                  const vector<string> &list) {
    vector<string> checks;
    for (auto &item : list)
      checks.push_back(op(t, "eq", value, item));
    auto result = checks.front();
    for (unsigned i = 1; i < checks.size(); ++i)
      result = op(t, "or", result, checks[i]);
    return result;
  }
  string access(string t, bool read, bool named = false,
                string cmd = "req.uop.mem_cmd") {
    require(commands, "memory command outside I/O MSHR");
    auto tmp = named ? temp(t) : t;

    string basic = read ? contains(tmp, cmd, commands->read) : "";
    auto logical = contains(tmp, cmd, commands->logical);
    auto arithmetic = contains(tmp, cmd, commands->arith);
    auto amo = op(tmp, "or", logical, arithmetic);
    return read ? op(t, "or", basic, amo) : amo;
  }
  string isWrite(const string &t, const string &cmd, const string &last = "") {
    auto result = op(t, "eq", cmd, commands->write.front());
    for (unsigned i = 1; i < commands->write.size(); ++i)
      result = op(t, "or", result, op(t, "eq", cmd, commands->write[i]));
    auto logical = contains(t, cmd, commands->logical);
    auto arith = contains(t, cmd, commands->arith);
    return op(last.empty() ? t : last, "or", result,
              op(t, "or", logical, arith));
  }
  void bulk(const string &to, const string &from) {
    for (string part : {".bits", ".valid"})
      m.assign(to + part, from + part);
    m.assign(from + ".ready", to + ".ready");
  }
  virtual ~Machine() = default;
  virtual string atom(const string &t) {
    if (s.take("isRead(req.cmd)"))
      return access(t, true, false, "req.cmd");
    if (s.take("isAMO(req.cmd)"))
      return access(t, false, false, "req.cmd");
    if (s.take("isWrite(req.cmd)"))
      return isWrite(t, "req.cmd");
    if (s.take("isRead(req.uop.mem_cmd)"))
      return access(t, true);
    if (s.take("isAMO(req.uop.mem_cmd)"))
      return access(t, false);
    if (s.take("wordFromBeat(req.addr,io.mem_ack.bits.data)")) {
      unsigned word = 8;
      auto idx = cache.edge.beatBytes == word
                     ? zero
                     : slice("_grant_word_shift_T", "req.addr",
                             logBits(cache.edge.beatBytes) - 1, logBits(word));
      auto shift = op("grant_word_shift", "cat", idx,
                      literal(0, logBits(word) + logBits(word)));
      return slice(t, op(t, "dshr", "io.mem_ack.bits.data", shift),
                   word * 8 - 1, 0);
    }
    if (s.take("!"))
      return neg(t, atom(t));
    if (s.take("(refillCycles > 1).B"))
      return literal(cache.cycles > 1);
    if (s.take("Mux(") || s.take("Mux[UInt](")) {
      auto sel = expr(t);
      s.expect(",");
      auto yes = expr(t);
      s.expect(",");
      auto no = expr(t);
      s.expect(")");
      return op(t, "mux", sel, yes, no);
    }
    if (s.take("true.B"))
      return one;
    if (s.take("false.B"))
      return zero;
    if (s.take("DontCare"))
      return "DontCare";
    if (s.take("refillCycles.U"))
      return literal(cache.cycles);
    if (s.take("(refillCycles-1).U"))
      return literal(cache.cycles - 1);
    if (s.take("~(0.U(nWays.W))"))
      return op(t, "not", literal(0, cache.ways));
    if (s.take("(if(refillCycles > 1) "
               "Cat(req.idx,data_req_cnt(log2Up(refillCycles)-1,0)) else "
               "req.idx) << rowOffBits")) {
      string idx = "req.idx";
      if (cache.cycles > 1)
        idx = op(t, "cat", idx,
                 slice(t, "data_req_cnt", logBits(cache.cycles) - 1, 0));
      return op(t, "shl", idx, to_string(logBits(cache.rowBits / 8)));
    }
    if (s.take("state.isOneOf(")) {
      vector<string> matches;
      do {
        matches.push_back(op(t, "eq", "state", signals.at(s.id())));
      } while (s.take(","));
      s.expect(")");
      auto any = matches.front();
      for (size_t i = 1; i < matches.size(); ++i)
        any = op(t, "or", any, matches[i]);
      return any;
    }
    if (s.take("(")) {
      auto v = expr(t);
      s.expect(")");
      return v;
    }
    if (!s.peek().empty() &&
        std::isdigit(static_cast<unsigned char>(s.peek().front()))) {
      auto n = natural(s);
      s.expect(".U");
      return literal(n);
    }
    auto ref = s.ref();
    if (ref.ends_with(".fire"))
      return fire(t, ref.substr(0, ref.size() - 5));
    auto root = ref.substr(0, ref.find('.'));
    if (root == "io")
      return ref;
    if (!signals.contains(root))
      s.fail("unknown cache signal " + ref);
    return signals.at(root) + ref.substr(root.size());
  }
  string expr(const string &t, unsigned level = 0) {
    auto v = atom(t);
    static const std::map<string, std::pair<unsigned, string>> ops = {
        {"||", {1, "or"}},   {"&&", {2, "and"}}, {"===", {3, "eq"}},
        {"=/=", {3, "neq"}}, {"<", {4, "lt"}},   {">", {4, "gt"}},
        {"+", {5, "add"}},   {"-", {5, "sub"}}};
    for (;;) {
      auto opIt = ops.find(string(s.peek()));
      if (opIt == ops.end() || opIt->second.first <= level)
        return v;
      s.next();
      auto &[prec, code] = opIt->second;
      auto right = expr(t, prec);
      v = op(t, code, v, right);
      if (code == "add" || code == "sub")
        v = op(t, "tail", v, "1");
    }
  }
  virtual void assignment() {
    string lhs = s.ref(), base = lhs;
    if (lhs == "wb_buffer") {
      s.expect("(");
      auto addr = s.id();
      s.expect(")");
      lhs += "[" + slice("_T", signals.at(addr), logBits(cache.cycles) - 1, 0) +
             "]";
    }
    s.expect(":=");
    if (s.take("edge.ProbeAck(req,report_param)")) {
      string name = base;
      std::replace(name.begin(), name.end(), '.', '_');
      auto ack = numbered(name + "_c", next[name + "_c"]++);
      tl.reply(m, ack, "ProbeAck", "report_param", "req.size", "req.source",
               "req.address", "DontCare");
      m.assign(lhs, ack);
      return;
    }
    auto rhs = expr(temp(base));
    static const std::map<string, string> payload = {
        {"io.meta_write.bits", "L1MetaWriteReq"},
        {"io.mem_acquire.bits", "TLBundleA"},
        {"io.refill.bits", "L1DataWriteReq"},
        {"io.replay.bits", "BoomDCacheReqInternal"},
        {"io.wb_req.bits", "WritebackReq"},
        {"io.resp.bits", "BoomDCacheResp"},
        {"io.lb_write.bits", "LineBufferWriteReq"},
        {"io.release.bits", "TLBundleC"},
        {"io.meta_read.bits", "L1MetaReadReq"},
        {"io.data_req.bits", "L1DataReadReq"},
        {"io.lsu_release.bits", "TLBundleC"}};
    if (rhs == "DontCare" && payload.contains(base))
      m.emit("invalidate(" + payload.at(base) + "," + base + ")");
    else
      m.assign(lhs, rhs);
  }
  void bind(const string &id) {
    auto t = temp(id);
    auto value = expr(t);
    if (next[t] && value == numbered(t, next[t] - 1)) {
      auto &line = m.cls.body.back();
      require(line.starts_with("val " + value + " = "),
              "unexpected cache binding " + id);
      --next[t];
      line.replace(4, value.size(), id);
      value = id;
    }
    signals[id] = value;
  }
  void statements() {
    while (!s.take("}")) {
      if (s.take("when"))
        conditional();
      else
        assignment();
    }
  }
  void body() {
    s.expect("{");
    statements();
  }
  void conditional() {
    s.expect("(");
    auto test = expr("_T");
    s.expect(")");
    when(test);
    body();
    if (s.take(".elsewhen")) {
      m.emit("} else {");
      conditional();
    } else if (s.take(".otherwise")) {
      m.emit("} else {");
      body();
    }
    end();
  }
  void finish() {
    s.expect("when");
    conditional();
    s.expect("}");
  }
};

// TLEdge.count uses the maximum negotiated transfer, independently of
// the number of data-array reads per local release.
string tlBeats(Machine &g, const string &port, char channel,
               const string &name = "") {
  if (channel == 'E')
    return zero;
  const auto &edge = g.cache.edge;
  auto width = logBits(edge.maxTransfer);
  auto prefix = name.empty() ? name : name + "_";
  auto t = temp(prefix + "decode");
  auto valid = g.op(t, "dshl", literal(edge.maxTransfer - 1, width),
                    port + ".bits.size");
  auto mask = g.op(t, "not", g.slice(t, valid, width - 1, 0));
  auto size =
      g.op(prefix + "decode", "shr", mask, to_string(logBits(edge.beatBytes)));
  auto data = prefix + "opdata", opcode = port + ".bits.opcode";
  auto has = channel == 'A' ? g.neg(data, g.slice(temp(data), opcode, 2, 2))
                            : g.slice(data, opcode, 0, 0);
  return g.op(name.empty() ? "_T" : name, "mux", has, size, zero);
}
string beats(Machine &fsm, const string &port = "io.release",
             char channel = 'C', const string &scope = "",
             const vector<string> &results = {}, bool validOnly = false) {
  auto &e = fsm.cache.edge;
  Scala count(fsm.tl.edges);
  count.seek("def numBeats1(x: TLChannel)");
  count.seek("val decode=UIntToOH1(size(bundle),maxLgSize) >> "
             "log2Ceil(manager.beatBytes) Mux(hasData(bundle),decode,0.U)");
  count.seek("val beats1=numBeats1(bits) val "
             "counter=RegInit(0.U(log2Up(maxTransfer / manager.beatBytes).W))"
             "val counter1=counter - 1.U val first=counter === 0.U val "
             "last=counter === 1.U || beats1 === 0.U "
             "val done=last && fire val count=(beats1 & ~counter1) "
             "when(fire){counter:=Mux(first,beats1,counter1)}");
  auto prefix = scope.empty() ? "r" : scope;
  auto fired = validOnly ? port + ".valid" : fsm.fire(temp(scope), port);
  auto n = tlBeats(fsm, port, channel, prefix + "_beats1");
  auto width = logBits(e.maxTransfer / e.beatBytes);
  string counter = prefix + "_counter", dec = prefix + "_counter1";
  auto reg = numbered(counter, fsm.next[counter]++);
  fsm.init(reg, width, literal(0, width));
  auto next = fsm.op(dec, "tail", fsm.op(temp(dec), "sub", reg, one), "1");
  auto first = fsm.neg(!results.empty() ? results.at(1)
                       : scope.empty()  ? "r_1"
                                        : prefix + "_first",
                       reg);
  auto t = temp(prefix + "_last");
  auto single = fsm.op(t, "eq", reg, one);
  auto last = fsm.op(!results.empty() ? results.at(2)
                     : !scope.empty() ? prefix + "_last"
                     : channel == 'D' ? "r_2"
                                      : "last_beat",
                     "or", single, fsm.neg(t, n));
  auto done = fsm.op(!results.empty() ? results.at(3)
                     : !scope.empty() ? prefix + "_done"
                     : channel == 'D' ? "refill_done"
                                      : "all_beats_done",
                     "and", last, fired);
  auto countBits =
      fsm.op(!results.empty() ? (channel == 'C' ? results.at(4) : "r_4")
             : !scope.empty() ? prefix + "_count"
             : channel == 'D' ? "r_4"
                              : "beat_count",
             "and", n, fsm.op(temp(prefix + "_count"), "not", next));
  fsm.when(fired);
  fsm.m.assign(reg, fsm.op(temp(counter), "mux", first, n, next));
  fsm.end();
  if (!results.empty() && channel == 'D')
    fsm.op(results.at(4), "shl", countBits, to_string(logBits(e.beatBytes)));
  return done;
}
void legalRelease(Machine &g, const Tree &tree, const string &lgSize,
                  string name = "voluntaryRelease_legal",
                  string address = "r_address") {
  Scala parameters(readSource(tree.rocket / "tilelink/Parameters.scala"));
  parameters.seek("val mask = if(safe) ~BigInt(0) else "
                  "AddressDecoder(supportCases.map(_._2))");
  parameters.seek("((Some(s)==range).B || s.containsLg(lgSize)) && "
                  "a.map(_.contains(address)).reduce(_||_)"
                  "}.foldLeft(false.B)(_||_)");
  const auto &r = g.cache.b.regions;
  // The two negotiated address sets are separated by their top bit.
  auto discriminator = r[0].base ^ r[1].base;
  string mask = "(" + to_string(discriminator) + ").S(" +
                to_string(std::bit_width(discriminator) + 1) + ".W)";
  string t = temp(name);
  vector<string> matches;
  for (auto &region : r) {
    auto sizes = region.acquireB;
    auto ok =
        sizes.min ? g.op(t, "eq", literal(logBits(sizes.min)), lgSize) : zero;
    auto size = g.op(t, "or", zero, ok);
    auto addr = g.op(t, "xor", address, literal(region.base));
    auto selected = g.op(t, "and", g.op(t, "cvt", addr), mask);
    auto eq = g.op(t, "eq", g.op(t, "asSInt", selected), "(0).S(1.W)");
    matches.push_back(g.op(t, "and", size, eq));
  }
  auto any = zero;
  for (unsigned i = 0; i < matches.size(); ++i)
    any = g.op(i + 1 == matches.size() ? name : t, "or", any, matches[i]);
}

void emitWriteback(Program &p, const Tree &tree, Scala s, const Cache &c,
                   const TileLink &tl) {
  s.seek("class BoomWritebackUnit");
  auto io = cachePorts(p, s, c, writeback,
                       tree.boom.filename() == "v3" ? "Bundle_3" : "Bundle");
  s.expect("val req=Reg(new WritebackReq(edge.bundle))");
  Module m(p, writeback, writeback, "io", io);
  Machine g(m, s, c, tl);
  g.reg("req", "WritebackReq");
  g.states();
  s.expect("val r1_data_req_fired=RegInit(false.B) val "
           "r2_data_req_fired=RegInit(false.B)"
           "val r1_data_req_cnt=Reg(UInt(log2Up(refillCycles+1).W)) val "
           "r2_data_req_cnt=Reg(UInt(log2Up(refillCycles+1).W))"
           "val data_req_cnt=RegInit(0.U(log2Up(refillCycles+1).W))"
           "val (_,last_beat,all_beats_done,beat_count)=edge.count(io.release)"
           "val wb_buffer=Reg(Vec(refillCycles,UInt(encRowBits.W))) val "
           "acked=RegInit(false.B)");
  auto width = logBits(c.cycles + 1);
  for (string name : {"r1_data_req_fired", "r2_data_req_fired"})
    g.init(name, 1, zero);
  for (string name : {"r1_data_req_cnt", "r2_data_req_cnt"})
    g.reg(name, bits(width));
  g.init("data_req_cnt", width, literal(0, width));
  beats(g);
  g.reg("wb_buffer",
        "Vec(" + to_string(c.cycles) + ", " + bits(c.rowBits) + ")");
  g.init("acked", 1, zero);
  while (s.peek() == "io")
    g.assignment();
  s.expect(
      "val r_address=Cat(req.tag,req.idx)<<blockOffBits val id=cfg.nMSHRs");
  g.op("r_address", "shl", g.op("_r_address_T", "cat", "req.tag", "req.idx"),
       to_string(logBits(c.block)));
  for (bool voluntary : {false, true}) {
    string name = voluntary ? "voluntaryRelease" : "probeResponse";
    s.expect("val " + name + "=edge." + (voluntary ? "Release" : "ProbeAck") +
             "(fromSource=");
    bool fixed = s.take("id.U");
    if (!fixed)
      s.expect("req.source");
    s.expect(string(",toAddress=r_address,lgSize=lgCacheBlockBytes.U,") +
             (voluntary ? "shrinkPermissions" : "reportPermissions") +
             "=req.param,data=wb_buffer(data_req_cnt))");
    if (voluntary)
      s.expect("._2");
    auto index = g.slice(temp(name), "data_req_cnt", logBits(c.cycles) - 1, 0);
    auto size = literal(logBits(c.block));
    if (voluntary)
      legalRelease(g, tree, size);
    tl.reply(m, name, voluntary ? "ReleaseData" : "ProbeAckData", "req.param",
             size, fixed ? literal(c.mshrs) : "req.source", "r_address",
             "wb_buffer[" + index + "]");
    g.signals[name] = name;
  }
  g.finish();
}

// Read the actual ordered permission table and elaborate MuxTLookup as a
// cascade of 3-tuples. First matching entry wins, as in util/Misc.scala.
void shrink(Machine &g, const Tree &tree, const string &state,
            const string &param, const string &base,
            const std::array<string, 3> &result, const string &metaResult) {
  Scala meta(readSource(tree.rocket / "tilelink/Metadata.scala")),
      perms(g.tl.bundles);
  Scala mux(readSource(tree.rocket / "util/Misc.scala"));
  mux.seek("object MuxTLookup");
  mux.seek("for((k,v)<-mapping.reverse) res=MuxT(k === key,v,res)");
  std::map<string, string> values;
  auto bind = [&](Scala &s, string id, unsigned width, string type) {
    s.seek("def " + id + "=");
    values.emplace(id, literal(natural(s), width));
    s.expect(".U(" + type + ".W)");
  };
  meta.seek("object ClientStates {val width=2");
  for (string id : {"Nothing", "Branch", "Trunk", "Dirty"})
    bind(meta, id, 2, "width");
  perms.seek("object TLPermissions");
  for (string id : {"toT", "toB", "toN"})
    bind(perms, id, 2, "bdWidth");
  for (string id : {"TtoB", "TtoN", "BtoN", "TtoT", "BtoB", "NtoN"})
    bind(perms, id, 3, "cWidth");
  meta.seek("private def shrinkHelper(param:UInt)");
  meta.seek("MuxTLookup(Cat(param,state),(false.B,0.U,0.U),Seq(");
  struct Rule {
    string key;
    std::array<string, 3> response;
  };
  vector<Rule> rules;
  auto key = g.op(temp(base), "cat", param, state);
  do {
    meta.expect("Cat(");
    auto to = values.at(meta.id());
    meta.expect(",");
    auto from = values.at(meta.id());
    meta.expect(")->(");
    bool dirty = meta.take("true");
    if (!dirty)
      meta.expect("false");
    meta.expect(".B,");
    auto report = values.at(meta.id());
    meta.expect(",");
    auto next = values.at(meta.id());
    meta.expect(")");
    rules.push_back(
        {g.op(temp(base), "cat", to, from), {literal(dirty), report, next}});
  } while (meta.take(","));
  meta.expect(")) }");
  meta.seek("def onProbe(param:UInt):(Bool,UInt,ClientMetadata)={ val "
            "r=shrinkHelper(param) (r._1,r._2,ClientMetadata(r._3)) }");
  require(rules.size() == 12, "incomplete TileLink permissions");
  std::array<string, 3> current = {zero, zero, zero};
  for (auto it = rules.rbegin(); it != rules.rend(); ++it) {
    auto hit = g.op(temp(base), "eq", it->key, key);
    for (unsigned j = 0; j < 3; ++j) {

      auto id = (it + 1 == rules.rend()) ? result[j] : temp(base);
      current[j] = g.op(id, "mux", hit, it->response[j], current[j]);
    }
  }
  auto wire = g.def(metaResult, "Wire(ClientMetadata)");
  g.m.assign(wire + ".state", current[2]);
}

void emitProbe(Program &p, const Tree &tree, const string &source, Scala s,
               const Cache &c, const TileLink &tl) {
  bool rocket = c.shuttle;
  auto name = rocket ? string("ProbeUnit") : probe;
  s.seek("class " + name);
  auto io = cachePorts(p, s, c, name,
                       rocket                         ? ""
                       : tree.boom.filename() == "v3" ? "Bundle_4"
                                                      : "Bundle_2");
  Module m(p, name, name, "io", io);
  Machine g(m, s, c, tl);
  g.states();
  s.expect(
      "val req=Reg(new TLBundleB(edge.bundle)) val "
      "req_idx=req.address(idxMSB,idxLSB) val req_tag=req.address >> untagBits "
      "val way_en=Reg(");
  s.expect(rocket ? "Bits()" : "UInt()");
  s.expect(
      ") val tag_matches=way_en.orR "
      "val old_coh=Reg(new ClientMetadata) val miss_coh=ClientMetadata.onReset "
      "val reply_coh=Mux(tag_matches,old_coh,miss_coh) val "
      "(is_dirty,report_param,new_coh)=reply_coh.onProbe(req.param)");
  g.reg("req", "TLBundleB");
  auto offset = logBits(c.block), untag = offset + logBits(c.rows);
  g.slice("req_idx", "req.address", untag - 1, offset);
  g.op("req_tag", "shr", "req.address", to_string(untag));
  g.reg("way_en", "U");
  g.op("tag_matches", "orr", "way_en");
  g.reg("old_coh", "ClientMetadata");
  m.def("miss_coh", "Wire(ClientMetadata)");
  m.assign("miss_coh.state", literal(0, 2));
  g.op("reply_coh", "mux", "tag_matches", "old_coh", "miss_coh");
  shrink(g, tree, "reply_coh.state", "req.param", "r",
         {"is_dirty", "report_param", "r_3"}, "new_coh");
  for (string id : {"req_idx", "req_tag", "tag_matches", "new_coh", "is_dirty",
                    "report_param"})
    g.signals[id] = id;
  while (s.peek() == "io")
    g.assignment();
  const string assertion =
      "assert(!io.rep.valid || !edge.hasData(io.rep.bits),";
  s.expect(assertion);
  auto msg = s.next();
  s.expect(")");
  require(msg.size() > 2 && msg.front() == '"' && msg.back() == '"',
          "unsupported assertion");
  auto at = source.find(assertion);
  require(at != string::npos, "missing probe assertion");
  string line =
      to_string(1 + std::count(source.begin(), source.begin() + at, '\n'));
  auto disabled = g.neg("_T", "io.rep.valid");
  auto noData = g.neg("_T", g.slice("opdata", "io.rep.bits.opcode", 0, 0));
  auto ok = g.op("_T", "or", disabled, noData);
  g.when(g.neg("_T", g.op("_T", "asUInt", "reset")));
  g.when(g.neg("_T", ok));
  m.def("printf",
        "printf(clock,\"Assertion failed: " + msg.substr(1, msg.size() - 2) +
            "\\n    at " + (rocket ? "NBDcache.scala:" : "dcache.scala:") +
            line + " " + assertion + "\\n\")");
  g.end();
  m.def("assert", "assert(clock," + ok + ",\"\")");
  g.end();
  while (s.peek() == "io")
    g.assignment();
  g.statements();
}
const string ioMshr = "BoomIOMSHR";

// Lower MaskGen's binary tree. A pair tracks whether the parent transfer is
// large enough to cover its entire interval and which address prefix matches.
string byteMask(Machine &g, const string &prefix, unsigned bytes,
                string addr = "req.addr", string size = "req.uop.mem_size") {
  unsigned n = logBits(bytes);

  auto st = temp(prefix + "_sizeOH");
  auto arg = g.op(st, "or", size, literal(0, n));
  auto narrowed =
      g.slice(prefix + "_sizeOH_shiftAmount", arg, logBits(n) - 1, 0);
  auto onehot = g.slice(st, g.op(st, "dshl", one, narrowed), n - 1, 0);
  auto oh = g.op(prefix + "_sizeOH", "or", onehot, one);
  using Pair = std::pair<string, string>;
  auto scope = [&](unsigned i) {
    auto result = prefix;
    while (i++ < n)
      result += "_sub";
    return result;
  };
  vector<Pair> level{{g.op(scope(0) + "_0_1", "geq", size, literal(n)), one}};
  for (unsigned i = 1; i <= n; ++i) {
    auto path = scope(i);
    auto enabled = g.slice(path + "_size", oh, n - i, n - i);
    auto bit = g.slice(path + "_bit", addr, n - i, n - i);
    auto inverse = g.neg(path + "_nbit", bit);
    vector<Pair> next;
    for (unsigned j = 0; j < (1u << i); ++j) {
      auto &[acc, eq] = level[j / 2];
      auto item = path + "_" + to_string(j);
      auto match = g.op(i == n ? path + "_eq" : item + "_2", "and", eq,
                        j % 2 ? bit : inverse);
      auto current = g.op(temp(path + "_acc"), "and", enabled, match);
      next.emplace_back(
          g.op(i == n ? path + "_acc" : item + "_1", "or", acc, current),
          match);
    }
    level = std::move(next);
  }
  auto concatenate = [&](auto &self, unsigned begin, unsigned end,
                         string name) -> string {
    if (end - begin == 1)
      return level[begin].first;
    auto middle = (begin + end) / 2;
    auto lo = self(self, begin, middle, name + "_lo");
    auto hi = self(self, middle, end, name + "_hi");
    return g.op(name == prefix ? temp(prefix) : name, "cat", hi, lo);
  };
  return concatenate(concatenate, 0, bytes, prefix);
}

void checkMaskGenerator(const Tree &tree) {
  Scala s(readSource(tree.rocket / "util/Misc.scala"));
  s.seek("object MaskGen");
  s.seek("val lgBytes=log2Ceil(beatBytes) val sizeOH=UIntToOH(lgSize | "
         "0.U(log2Up(beatBytes).W),log2Up(beatBytes)) | (groupBy*2-1).U");
  s.seek("if(i==0){Seq((lgSize>=lgBytes.asUInt,true.B))}else{val "
         "sub=helper(i-1) val size=sizeOH(lgBytes-i) "
         "val bit=addr_lo(lgBytes-i) val nbit= !bit "
         "Seq.tabulate(1<<i){j=>val(sub_acc,sub_eq)=sub(j/2)"
         "val eq=sub_eq && (if(j%2==1) bit else nbit) val acc=sub_acc || (size "
         "&& eq) (acc,eq) } } }"
         "if(groupBy==beatBytes)1.U else "
         "Cat(helper(lgBytes-log2Ceil(groupBy)).map(_._1).reverse)");
}

// Both operation types are legal in both regions on this boundary, with
// different maximum transaction sizes. The legality node is generated even
// when the caller only selects tuple field _2 (the A-channel payload).
void legalAccess(Machine &g, const string &name, bool put,
                 const string &addr = "req.addr",
                 const string &size = "req.uop.mem_size",
                 bool partial = false) {
  vector<string> matches;
  string p = name + "_legal", t = temp(p);
  auto &regions = g.cache.b.regions;
  auto mask = regions[0].base ^ regions[1].base;
  for (auto &region : regions) {
    auto sizes = partial ? region.putPartial
                 : put   ? region.putFull
                         : region.get;
    require(sizes.min == 1 && sizes.max > 1,
            "requires full-width manager accesses");
    auto ge = g.op(t, "leq", literal(logBits(sizes.min)), size);
    auto le = g.op(t, "leq", size, literal(logBits(sizes.max)));
    auto legal = g.op(t, "or", zero, g.op(t, "and", ge, le));
    auto x = g.op(t, "xor", addr, literal(region.base));
    auto signedMask = "(" + to_string(mask) + ").S(" +
                      to_string(std::bit_width(mask) + 1) + ".W)";
    auto selected = g.op(t, "and", g.op(t, "cvt", x), signedMask);
    auto match = g.op(t, "eq", g.op(t, "asSInt", selected), "(0).S(1.W)");
    matches.push_back(g.op(t, "and", legal, match));
  }
  auto any = zero;
  for (unsigned i = 0; i < matches.size(); ++i)
    any = g.op(i + 1 == matches.size() ? p : t, "or", any, matches[i]);
}

void accessPayload(Machine &g, const string &name, unsigned id, bool put,
                   const vector<string> &args = {},
                   const Tree *acquire = nullptr) {
  Scala s(g.tl.edges);
  string fn = acquire ? "AcquireBlock" : put ? "Put" : "Get";
  bool partial = args.size() == 6;
  auto kind = acquire   ? "AcquireB"
              : partial ? "PutPartial"
              : put     ? "PutFull"
                        : "Get";
  s.seek("val legal=manager.supports" + string(kind) +
         "Fast(toAddress,lgSize) val a=Wire(new TLBundleA(bundle))");
  string address = args.empty() ? "req.addr" : args.at(2);
  string size = args.empty() ? "req.uop.mem_size" : args.at(3);
  string wire = acquire ? name + "_a" : name;
  if (acquire)
    legalRelease(g, *acquire, size, name + "_legal", address);
  else
    legalAccess(g, name, put, address, size, partial);
  g.m.def(wire, "Wire(" + (args.empty() ? string("TLBundleA") : args[0]) + ")");
  std::map<string, string> bindings = {
      {"toAddress", address},
      {"lgSize", size},
      {"fromSource", args.empty() ? literal(id) : args.at(1)},
      {"data", args.empty() ? "a_data"
               : put        ? args.at(4)
                            : ""},
      {"corrupt", zero},
      {"DontCare", "DontCare"}};
  if (partial)
    bindings["mask"] = args.at(5);
  if (acquire)
    bindings["growPermissions"] = args.at(4);
  std::set<string> fields{"opcode", "param", "size", "source", "address",
                          "user",   "echo",  "mask", "data",   "corrupt"};
  while (s.take("a.")) {
    auto key = s.id();
    require(fields.erase(key), "unexpected " + fn + " field " + key);
    s.expect(":=");
    string value;
    if (s.take("TLMessages."))
      value = g.tl.opcode(s.id());
    else if (s.take("0.U") || s.take("false.B"))
      value = zero;
    else if (s.take("mask(toAddress,lgSize)"))
      value =
          byteMask(g, name + "_a_mask", g.cache.edge.beatBytes, address, size);
    else
      value = bindings.at(s.id());
    if (key == "user" || key == "echo") {
      require(value == "DontCare", "unexpected A-channel metadata");
      continue;
    }
    g.m.assign(wire + "." + key, value);
  }
  require(fields.empty(), "missing A-channel field");
  s.expect("(legal,a)");
  g.signals[name] = name;
}

void checkLoadGen(const Tree &tree) {
  Scala l(readSource(tree.rocket / "rocket/AMOALU.scala"));
  l.seek("class LoadGen");
  l.seek("private val size=new StoreGen(typ,addr,dat,maxSize).size");
  l.seek(
      "var res=dat for(i<-log2Up(maxSize)-1 to logMinSize by -1){val pos=8<<i "
      "val shifted=Mux(addr(i),res(2*pos-1,pos),res(pos-1,0))"
      "val doZero=(i==0).B && zero "
      "val zeroed=Mux(doZero,0.U,shifted)"
      "res=Cat(Mux(size === i.U || doZero,Fill(8*maxSize-pos,signed && "
      "zeroed(pos-1)),res(8*maxSize-1,pos)),zeroed) } res }");
  l.seek("def data=genData(0)");
}

// LoadGen.data is a def. Generate it at the point of use, under the
// enclosing assignment's naming scope, after the request has been built.
string loadData(Machine &g, unsigned bytes, string res = "grant_word",
                string addr = "req.addr", string signBit = "req.uop.mem_signed",
                const string &size = "size", const string &zeroBit = zero,
                const string &name = "io_resp_bits_data",
                unsigned logMinSize = 0) {
  string t = temp(name);
  for (unsigned i = logBits(bytes); i-- > logMinSize;) {
    auto pos = 8u << i;
    auto st = temp(name + "_shifted");
    auto upper = g.slice(st, addr, i, i);
    auto hi = g.slice(st, res, 2 * pos - 1, pos);
    auto lo = g.slice(st, res, pos - 1, 0);
    auto shifted = g.op(name + "_shifted", "mux", upper, hi, lo);
    auto isZero = g.op(name + "_doZero", "and", literal(i == 0), zeroBit);
    auto zeroed = g.op(name + "_zeroed", "mux", isZero, zero, shifted);
    auto occupy = g.op(t, "or", g.op(t, "eq", size, literal(i)), isZero);
    auto sign = g.op(t, "and", signBit, g.slice(t, zeroed, pos - 1, pos - 1));
    unsigned rest = 8 * bytes - pos;
    auto all =
        to_string((uint64_t{1} << rest) - 1) + ".U(" + to_string(rest) + ".W)";
    auto extension = g.op(t, "mux", sign, all, literal(0, rest));
    auto high =
        g.op(t, "mux", occupy, extension, g.slice(t, res, 8 * bytes - 1, pos));
    res = g.op(t, "cat", high, zeroed);
  }
  return res;
}

void memoryAssert(Machine &g, const string &source, const string &condition,
                  const string &predicate, string prefix,
                  const string &file = "mshrs.scala",
                  const string &message = "") {
  auto pos = source.find(condition);
  require(pos != string::npos, "missing cache assertion");
  string line =
      to_string(1 + std::count(source.begin(), source.begin() + pos, '\n'));
  auto t = prefix.empty() ? "_T" : temp(prefix);
  g.when(g.neg(t, g.op(t, "asUInt", "reset")));
  g.when(g.neg(t, predicate));
  if (!prefix.empty())
    prefix += "_";

  string escaped;
  for (char ch : condition) {
    if (ch == '"' || ch == '\\')
      escaped += '\\';
    escaped += ch;
  }
  auto suffix = message.empty() ? message : ": " + message;
  g.def(prefix + "printf", "printf(clock,\"Assertion failed" + suffix +
                               "\\n    at " + file + ":" + line + " " +
                               escaped + "\\n\")");
  g.end();
  g.def(prefix + "assert", "assert(clock," + predicate + ",\"\")");
  g.end();
}

void emitIoMshr(Program &p, const Tree &tree, const Cache &c,
                const TileLink &tl) {
  bool shuttle = c.shuttle;
  auto dir = shuttle ? tree.shuttle() / "dmem" : tree.boom / "lsu";
  string file = shuttle ? "IOHandler.scala" : "mshrs.scala";
  string name = shuttle ? "IOHandler" : ioMshr;
  auto source = readSource(dir / file);
  Scala s(source), creation(readSource(dir / (shuttle ? "MSHRs.scala" : file)));
  creation.seek("val mmios=(0 until nIOMSHRs) map {i=>val id=cfg.nMSHRs+");
  auto extra = creation.take("1+");
  creation.expect("i val mshr=Module(new " + name + "(id))");
  auto id = c.mshrs + extra;
  require(id < c.edge.endSourceId,
          "IO MSHR source ID exceeds negotiated range");
  s.seek("class " + name + "(id:Int)");
  auto io = cachePorts(p, s, c, name,
                       shuttle                        ? ""
                       : tree.boom.filename() == "v3" ? "Bundle_8"
                                                      : "Bundle_6");
  Module m(p, name, name, "io", io);
  Machine g(m, s, c, tl);
  Commands commands(tree);
  g.commands = &commands;
  checkMaskGenerator(tree);
  checkLoadGen(tree);
  s.expect("def beatOffset(addr:UInt)=addr.extract(beatOffBits-1,wordOffBits)"
           "def wordFromBeat(addr:UInt,dat:UInt)={val "
           "shift=Cat(beatOffset(addr),0.U((wordOffBits+");
  if (!s.take("log2Up"))
    s.expect("log2Ceil");
  s.expect("(wordBytes)).W))(dat>>shift)(wordBits-1,0)} val req=Reg(new");
  auto type = s.id();
  s.expect(") val grant_word=Reg(UInt(wordBits.W))");
  constexpr unsigned bytes = 8;
  g.reg("req", type);
  g.reg("grant_word", bits(bytes * 8));
  g.states();
  g.assignment();
  s.expect("val loadgen=new LoadGen(");
  auto size = s.ref();
  s.expect(",");
  auto sign = s.ref();
  s.expect(",req.addr,grant_word,false.B,wordBytes)"
           "val a_source=id.U val a_address=req.addr val a_size=" +
           size + " val a_data=Fill(beatWords,req.data)");
  m.def("size", "Wire(" + bits(logBits(logBits(bytes) + 1)) + ")");
  m.assign("size", size);
  require(c.edge.beatBytes == bytes || c.edge.beatBytes == 2 * bytes,
          "unsupported words per TileLink beat");
  string data = "req.data";
  if (c.edge.beatBytes == 2 * bytes)
    data = g.op("a_data", "cat", "req.data", "req.data");
  s.expect("val get=edge.Get(a_source,a_address,a_size)._2 val "
           "put=edge.Put(a_source,a_address,a_size,a_data)._2");
  string channel = shuttle ? "TLBundleA_2" : "TLBundleA";
  accessPayload(g, "get", id, false, {channel, literal(id), "req.addr", size});
  accessPayload(g, "put", id, true,
                {channel, literal(id), "req.addr", size, data});
  s.expect("val atomics=if(edge.manager.anySupportLogical)");
  // The negotiated TRACKED/UNCACHED managers advertise neither logical nor
  // arithmetic operations. Evaluate the assertion and zero payload branch.
  s.skipBlock();
  s.expect("else {");
  string command = shuttle ? "req.cmd" : "req.uop.mem_cmd";
  string atomic = "assert(state === s_idle || !isAMO(" + command + "))";
  s.expect(atomic);
  string t = "_atomics_T";
  auto idle = g.op(t, "eq", "state", g.signals.at("s_idle"));
  auto allowed =
      g.op(t, "or", idle, g.neg(t, g.access(t, false, false, command)));
  memoryAssert(g, source, atomic, allowed, "atomics", file);
  s.expect("(0.U).asTypeOf(new TLBundleA(edge.bundle)) }");
  m.def("atomics", "Wire(" + channel + ")");
  std::map<string, unsigned> widths = {{"opcode", 3},
                                       {"param", 3},
                                       {"size", c.edge.sizeBits},
                                       {"source", c.edge.sourceBits},
                                       {"address", c.edge.addressBits},
                                       {"mask", c.edge.beatBytes},
                                       {"data", c.edge.dataBits},
                                       {"corrupt", 1}};
  for (auto &[field, flip] : p.bundles.at(channel).leaves)
    m.assign("atomics" + field, literal(0, widths.at(field.substr(1))));
  g.signals["atomics"] = "atomics";
  string sc = "assert(state === s_idle || " + command + " =/= M_XSC)";
  s.expect(sc);
  auto valid = g.op("_T", "eq", "state", g.signals.at("s_idle"));
  auto normal = g.op("_T", "neq", command, commands.codes.at("M_XSC"));
  memoryAssert(g, source, sc, g.op("_T", "or", valid, normal), "", file);
  if (shuttle) {
    g.signals["get"] = "get";
    g.signals["put"] = "put";
    while (s.peek() == "io") {
      if (s.take("io.resp.bits.data:=loadgen.data"))
        m.assign("io.resp.bits.data",
                 loadData(g, bytes, "grant_word", "req.addr", sign));
      else
        g.assignment();
    }
    g.statements();
    return;
  }
  g.assignment();
  g.assignment();
  s.expect("val send_resp=isRead(req.uop.mem_cmd)");
  g.signals["send_resp"] = g.access("send_resp", true, true);
  g.assignment();
  g.assignment();
  auto after = s;
  bool last = !after.take("io.resp.bits.data");
  if (last)
    g.assignment();
  s.expect("io.resp.bits.data:=loadgen.data");
  m.assign("io.resp.bits.data", loadData(g, bytes));
  if (!last)
    g.assignment();
  while (s.take("when"))
    g.conditional();
  s.expect("}");
}

// The one-lane LSU instantiation. Caches exchange decoupled bundles made
// up of both input and output fields, so a bulk connect follows each leaf.
// branch.cpp elaborates the queue predicate at this same constructor site.
// The caller only needs to consume the closure to reach the next argument.
void flushClosure(Scala &s) {
  auto param = s.id();
  s.expect("=>" + param + ".");
  auto field = s.id();
  require(field == "uses_ldq" || field == "uses_stq",
          "unknown MSHR queue flush predicate");
}

const string mshrFile = "BoomMSHRFile";
struct MshrFile : Machine {
  const Tree &tree;
  unsigned sdq;
  bool v3 = tree.boom.filename() == "v3";
  string widthParam = v3 ? "memWidth" : "lsuWidth",
         request = v3 ? "io.req[0]" : "req";
  MshrFile(Module &mod, Scala &src, const Cache &c, const TileLink &tl,
           const Tree &files, unsigned n)
      : Machine(mod, src, c, tl), tree(files), sdq(n) {}
  string joined(string t, const vector<string> &v, string last = "",
                string opcode = "or") {
    auto x = v.at(0);
    for (unsigned i = 1; i < v.size(); ++i)
      x = op(!last.empty() && i + 1 == v.size() ? last : t, opcode, x, v[i]);
    return x;
  }
  vector<string> elems(const string &n, unsigned count,
                       const string &suffix = "") {
    vector<string> xs;
    for (unsigned i = 0; i < count; ++i)
      xs.push_back(index(n, i) + suffix);
    return xs;
  }
  string vecInit(const string &name, const vector<string> &values) {
    auto wire = def(name, "Wire(" + vec(values.size()) + ")");
    for (unsigned i = 0; i < values.size(); ++i)
      m.assign(index(wire, i), values[i]);
    return wire;
  }
  string mux1h(const string &base, const string &typ, const string &which,
               const vector<string> &values) {
    auto t = "_" + base + "_T";
    vector<string> selected;
    for (unsigned i = 0; i < values.size(); ++i)
      selected.push_back(op(t, "mux", index(which, i), values[i], zero));
    auto data = joined(t, selected);
    auto wire = def("_" + base + "_WIRE", "Wire(" + typ + ")");
    m.assign(wire, data);
    return wire;
  }
  string regNext(const string &name, const string &value,
                 const string &typ = "U") {
    auto wire = def(name, "Reg(" + typ + ",clock)");
    m.assign(wire, value);
    return wire;
  }
  string priority(const string &name, const vector<string> &inputs,
                  bool oneHot = false) {
    auto width = oneHot ? inputs.size() : logBits(inputs.size());
    auto value = [&](unsigned i) {
      return literal(oneHot ? 1u << i : i, oneHot ? width : 0);
    };
    string expr = oneHot ? literal(0, width) : value(inputs.size() - 1);
    for (unsigned n = inputs.size() - (oneHot ? 0 : 1); n-- > 0;)
      expr = op(name.starts_with("_") ? name
                : n                   ? temp(name)
                                      : name,
                "mux", inputs[n], value(n), expr);
    return expr;
  }
  vector<string> perBit(const string &t, const string &src, unsigned count) {
    vector<string> out;
    for (unsigned i = 0; i < count; ++i)
      out.push_back(slice(t, src, i, i));
    return out;
  }
  // Resolve v3's shared SRAM and arbitration from the two LineBufferReq
  // constructors. Read and write are mutually exclusive in the Scala body.
  void lineBuffer() {
    Scala params(readSource(tree.boom / "common/parameters.scala"));
    params.seek("val nLBEntries=dcacheParams.nMSHRs");
    Scala request(readSource(tree.boom / "lsu/mshrs.scala"));
    request.seek("class LineBufferReadReq");
    request.seek("def lb_addr=Cat(");
    auto hi = request.id();
    request.expect(",");
    auto lo = request.id();
    request.expect(")");
    auto address = [&](string scope, string owner) {
      auto bits = owner + ".io.out.bits.";
      return op(scope, "cat", bits + hi, bits + lo);
    };
    s.expect("val lb=Mem(nLBEntries*cacheDataBeats,UInt(encRowBits.W))");
    m.def("lb", "Mem(" + to_string(cache.mshrs * cache.cycles) + "," +
                    bits(cache.rowBits) + ")");
    for (int i = 0; i < 2; ++i) {
      s.expect("val");
      auto name = s.id();
      s.expect("=Module(new Arbiter(new");
      auto ty = s.id();
      s.expect(",cfg.nMSHRs))");
      m.instantiate(name, "Arbiter" + to_string(cache.mshrs) + "_" + ty);
    }
    assignment();
    assignment();
    s.expect("val lb_read_data=WireInit(0.U(encRowBits.W))");
    m.def("lb_read_data", "Wire(" + bits(cache.rowBits) + ")");
    m.assign("lb_read_data", literal(0, cache.rowBits));
    s.expect("when(lb_write_arb.io.out.fire){lb.write(lb_write_arb.io.out.bits."
             "lb_addr,lb_write_arb.io.out.bits.data)}.otherwise{");
    when(fire("_T", "lb_write_arb.io.out"));
    auto addr = address("_T", "lb_write_arb");
    m.def("MPORT_1", "memPort(lb,write," + addr + ",clock)");
    m.assign("MPORT_1", "lb_write_arb.io.out.bits.data");
    m.emit("} else {");
    assignment();
    s.expect("when(lb_read_arb.io.out.fire){lb_read_data:=lb.read(lb_read_arb."
             "io.out.bits.lb_addr)}}");
    when(fire("_T", "lb_read_arb.io.out"));
    addr = address("_lb_read_data_T", "lb_read_arb");
    m.def("lb_read_data_MPORT", "memPort(lb,read," + addr + ",clock)");
    m.assign("lb_read_data", "lb_read_data_MPORT");
    end();
    end();
  }
  void initial(const Value &core) {
    s.expect("val req_idx=OHToUInt(io.req.map(_.valid)) val req=");
    if (v3)
      s.expect("io.req(req_idx)");
    else {
      s.expect("WireInit(io.req(req_idx))");
      m.def("req", "Wire(DecoupledIO_BoomDCacheReqInternal)");
      for (string part : {".bits", ".valid", ".ready"})
        m.assign("req" + part, "io.req[0]" + part);
    }
    s.expect("val req_is_probe=io.req_is_probe(0) for(w<-0 until " +
             widthParam + ") io.req(w).ready:=false.B");
    m.assign("io.req[0].ready", zero);
    s.expect("val prefetcher:DataPrefetcher=if(enablePrefetching) Module(new "
             "NLPrefetcher) else Module(new");
    require(!core.at("enablePrefetching").asBool(),
            "linked prefetcher must be disabled");
    m.instantiate("prefetcher", s.id());
    s.expect(") io.prefetch <> prefetcher.io.prefetch");
    bulk("io.prefetch", "prefetcher.io.prefetch");
    s.expect("val "
             "cacheable=edge.manager.supportsAcquireBFast(req.bits.addr,"
             "lgCacheBlockBytes.U)");
    string t = "_cacheable_T";
    auto size = literal(logBits(cache.block));
    vector<string> hits;
    const auto &regions = cache.b.regions;
    auto mask = regions[0].base ^ regions[1].base;
    for (auto &r : regions) {
      auto hit = r.acquireB.max
                     ? op(t, "eq", size, literal(logBits(r.acquireB.max)))
                     : zero;
      auto supports = op(t, "or", zero, hit);
      auto x = op(t, "xor", request + ".bits.addr", literal(r.base));
      auto v = op(t, "and", op(t, "cvt", x),
                  "(" + to_string(mask) + ").S(" +
                      to_string(std::bit_width(mask) + 1) + ".W)");
      auto select = op(t, "eq", op(t, "asSInt", v), "(0).S(1.W)");
      hits.push_back(op(t, "and", supports, select));
    }
    hits.insert(hits.begin(), zero);
    joined(t, hits, "cacheable");
    s.expect("val sdq_val=RegInit(0.U(cfg.nSDQ.W)) val "
             "sdq_alloc_id=PriorityEncoder(~sdq_val(cfg.nSDQ-1,0))"
             " val sdq_rdy= !sdq_val.andR val sdq_enq=req.fire && cacheable && "
             "isWrite(req.bits.uop.mem_cmd)"
             " val sdq=Mem(cfg.nSDQ,UInt(coreDataBits.W)) "
             "when(sdq_enq){sdq(sdq_alloc_id):=req.bits.data}");
    init("sdq_val", sdq, literal(0, sdq));
    t = "_sdq_alloc_id_T";
    priority("sdq_alloc_id",
             perBit(t, op(t, "not", slice(t, "sdq_val", sdq - 1, 0)), sdq));
    neg("sdq_rdy", op("_sdq_rdy_T", "andr", "sdq_val"));
    t = "_sdq_enq_T";
    auto enq = op(t, "and", fire(t, request), "cacheable");
    op("sdq_enq", "and", enq, isWrite(t, request + ".bits.uop.mem_cmd"));
    m.def("sdq", "Mem(" + to_string(sdq) + ",U64)");
    when("sdq_enq");
    m.def("MPORT", "memPort(sdq,infer,sdq_alloc_id,clock)");
    m.assign("MPORT", request + ".bits.data");
    end();
    auto n = cache.mshrs;
    if (v3)
      lineBuffer();
    else {
      s.expect(
          "val lb=Reg(Vec(nLBEntries,Vec(cacheDataBeats,UInt(encRowBits.W))))");
      reg("lb", "Vec(" + to_string(n) + ",Vec(" + to_string(cache.cycles) +
                    "," + bits(cache.rowBits) + "))");
    }
    s.expect("def widthMap[T <: Data](f:Int=>T)=VecInit((0 until " +
             widthParam + ").map(f))");
    for (string name : {"idx", "tag", "way"}) {
      s.expect("val " + name + "_matches=Wire(Vec(" + widthParam +
               ",Vec(cfg.nMSHRs,Bool())))");
      def(name + "_matches", "Wire(Vec(1, " + vec(n) + "))");
    }
    for (string name : {"tag", "idx", "way"}) {
      s.expect("val " + name + "_match=widthMap(w=>");
      string v;
      if (name == "idx") {
        s.expect("idx_matches(w).reduce(_||_))");
        v = joined("_idx_match_T", elems("idx_matches[0]", n));
      } else {
        s.expect("Mux1H(idx_matches(w)," + name + "_matches(w)))");
        v = mux1h(name + "_match", "U1", "idx_matches[0]",
                  elems(name + "_matches[0]", n));
      }
      vecInit(name + "_match", {v});
    }
    s.expect("val wb_tag_list=Wire(Vec(cfg.nMSHRs,UInt(tagBits.W)))");
    def("wb_tag_list", "Wire(Vec(" + to_string(n) + ", " +
                           bits(cache.edge.addressBits - logBits(cache.block) -
                                logBits(cache.rows)) +
                           "))");
    for (unsigned i = 0; i < 6; ++i) {
      s.expect("val");
      auto name = s.id();
      s.expect("=Module(new Arbiter(new");
      auto ty = s.id();
      s.take("(edge.bundle)");
      s.expect(",cfg.nMSHRs");
      auto count = n + s.take("+nIOMSHRs");
      s.expect("))");
      m.instantiate(name, "Arbiter" + to_string(count) + "_" + ty);
    }
    s.expect("val commit_vals=Wire(Vec(cfg.nMSHRs,Bool())) val "
             "commit_addrs=Wire(Vec(cfg.nMSHRs,UInt(coreMaxAddrBits.W)))"
             " val commit_cohs=Wire(Vec(cfg.nMSHRs,new ClientMetadata)) var "
             "sec_rdy=false.B");
    def("commit_vals", "Wire(" + vec(n) + ")");
    def("commit_addrs", "Wire(Vec(" + to_string(n) + ",U40))");
    def("commit_cohs", "Wire(Vec(" + to_string(n) + ",ClientMetadata))");
    for (string x : {"fence_rdy", "probe_rdy", "mem_grant.ready"}) {
      s.expect("io." + x + ":=");
      auto bit = s.take("true.B");
      if (!bit)
        s.expect("false.B");
      m.assign("io." + x, literal(bit));
    }
    s.expect("val mshr_alloc_idx=Wire(UInt()) val pri_rdy=WireInit(false.B)"
             " val pri_val=req.valid && sdq_rdy && cacheable && "
             "!idx_match(req_idx)");
    def("mshr_alloc_idx", "Wire(U)");
    def("pri_rdy", "Wire(U1)");
    m.assign("pri_rdy", zero);
    t = "_pri_val_T";
    auto ready = op(t, "and", request + ".valid", "sdq_rdy");
    ready = op(t, "and", ready, "cacheable");
    op("pri_val", "and", ready, neg(t, "idx_match[0]"));
  }
  string secondary = zero, mmio = zero;
  vector<string> acquire, finish;
  void channel(const string &x, const string &y) {
    s.expect(x + " <> " + y);
    bulk(x, y);
  }
  void cached(unsigned i) {
    auto number = to_string(i), name = "mshrs_" + number, port = name + ".io.";
    auto n = cache.mshrs;
    s.expect("val mshr=Module(new");
    m.instantiate(name, s.id());
    s.expect(") mshr.io.id:=i.U(log2Ceil(cfg.nMSHRs).W) for(w<-0 until " +
             widthParam + "){");
    m.assign(port + "id", literal(i, logBits(n)));
    string addr = "io.req[0].bits.addr";
    auto offset = logBits(cache.block), untag = logBits(cache.rows) + offset;
    for (string field : {"idx", "tag", "way"}) {
      auto lhs = field + "_matches";
      auto t = temp(lhs + "_0_" + number);
      s.expect(lhs + "(w)(i):=mshr.io." + field + ".valid && mshr.io." + field +
               ".bits === io.req(w).bits.");
      string rhs;
      if (field == "idx") {
        s.expect("addr(untagBits-1,blockOffBits)");
        rhs = slice(t, addr, untag - 1, offset);
      }
      if (field == "tag") {
        s.expect("addr>>untagBits");
        rhs = op(t, "shr", addr, to_string(untag));
      }
      if (field == "way") {
        s.expect("way_en");
        rhs = "io.req[0].bits.way_en";
      }
      auto eq = op(t, "eq", port + field + ".bits", rhs);
      m.assign(index(lhs + "[0]", i),
               op(t, "and", port + field + ".valid", eq));
    }
    s.expect("} wb_tag_list(i):=mshr.io.wb_req.bits.tag "
             "mshr.io.req_pri_val:=(i.U === mshr_alloc_idx) && pri_val"
             " when(i.U === mshr_alloc_idx){pri_rdy:=mshr.io.req_pri_rdy}");
    m.assign(index("wb_tag_list", i), port + "wb_req.bits.tag");
    string t = "_mshr_io_req_pri_val_T";
    m.assign(
        port + "req_pri_val",
        op(t, "and", op(t, "eq", literal(i), "mshr_alloc_idx"), "pri_val"));
    when(op("_T", "eq", literal(i), "mshr_alloc_idx"));
    m.assign("pri_rdy", port + "req_pri_rdy");
    end();
    s.expect("mshr.io.req_sec_val:=req.valid && sdq_rdy && tag_match(req_idx) "
             "&& idx_matches(req_idx)(i) && cacheable"
             "  mshr.io.req:=req.bits mshr.io.req_is_probe:=req_is_probe "
             "mshr.io.req.sdq_id:=sdq_alloc_id");
    auto match = index("idx_matches[0]", i);
    auto sec = joined(
        "_mshr_io_req_sec_val_T",
        {request + ".valid", "sdq_rdy", "tag_match[0]", match, "cacheable"}, "",
        "and");
    m.assign(port + "req_sec_val", sec);
    m.connect("BoomDCacheReqInternal", port + "req", request + ".bits");
    m.assign(port + "req_is_probe", "io.req_is_probe[0]");
    m.assign(port + "req.sdq_id", "sdq_alloc_id");
    s.expect("mshr.io.clear_prefetch:=((io.clear_all && !req.valid) || "
             " (req.valid && idx_matches(req_idx)(i) && cacheable && "
             "!tag_match(req_idx)) || "
             " (req_is_probe && idx_matches(req_idx)(i)))");
    t = "_mshr_io_clear_prefetch_T";
    auto clear = op(t, "and", "io.clear_all", neg(t, request + ".valid"));
    auto same =
        op(t, "and", op(t, "and", request + ".valid", match), "cacheable");
    clear = op(t, "or", clear, op(t, "and", same, neg(t, "tag_match[0]")));
    clear = op(t, "or", clear, op(t, "and", "io.req_is_probe[0]", match));
    m.assign(port + "clear_prefetch", clear);
    auto copy = [&](string field, string type = "") {
      s.expect("mshr.io." + field + ":=io." + field);
      if (type.empty())
        m.assign(port + field, "io." + field);
      else
        m.connect(type, port + field, "io." + field);
    };
    copy("brupdate", "BrUpdateInfo");
    copy("exception");
    copy("rob_pnr_idx");
    copy("rob_head_idx");
    copy("prober_state", "Valid_U40");
    copy("wb_resp");
    auto arb = [&](string id) {
      auto lhs = id + "_arb.io.in";
      s.expect(lhs + "(i) <> mshr.io." + id);
      m.assign(index(lhs, i), port + id);
    };
    arb("meta_write");
    arb("meta_read");
    copy("meta_resp", "Valid_L1Metadata");
    arb("wb_req");
    arb("replay");
    arb("refill");
    if (v3) {
      arb("lb_read");
      s.expect("mshr.io.lb_resp:=lb_read_data");
      m.assign(port + "lb_resp", "lb_read_data");
      arb("lb_write");
    } else {
      s.expect(
          "mshr.io.lb_resp:=lb(i)(mshr.io.lb_read.offset) "
          "when(mshr.io.lb_write.valid){"
          " lb(i)(mshr.io.lb_write.bits.offset):=mshr.io.lb_write.bits.data}");
      auto line = index("lb", i);
      m.assign(port + "lb_resp", line + "[" + port + "lb_read.offset]");
      when(port + "lb_write.valid");
      m.assign(line + "[" + port + "lb_write.bits.offset]",
               port + "lb_write.bits.data");
      end();
    }
    for (string kind : {"val", "addr", "coh"}) {
      auto field = "commit_" + kind;
      s.expect(field + "s(i):=mshr.io." + field);
      m.assign(index(field + "s", i), port + field);
    }
    s.expect(
        "mshr.io.mem_grant.valid:=false.B mshr.io.mem_grant.bits:=DontCare "
        " when(io.mem_grant.bits.source === i.U){mshr.io.mem_grant <> "
        "io.mem_grant}"
        " sec_rdy=sec_rdy || (mshr.io.req_sec_rdy && mshr.io.req_sec_val)");
    m.assign(port + "mem_grant.valid", zero);
    for (auto &[path, _] : m.program.bundles.at("TLBundleD").leaves)
      m.assign(port + "mem_grant.bits" + path, "DontCare");
    when(op("_T", "eq", "io.mem_grant.bits.source", literal(i)));
    m.assign(port + "mem_grant", "io.mem_grant");
    end();
    secondary = op("_T", "or", secondary,
                   op("_T", "and", port + "req_sec_rdy", port + "req_sec_val"));
    arb("resp");
    s.expect("when(!mshr.io.req_pri_rdy){io.fence_rdy:=false.B}"
             " for(w<-0 until " +
             widthParam +
             "){when(!mshr.io.probe_rdy && "
             "idx_matches(w)(i) && io.req_is_probe(w)){"
             " io.probe_rdy:=false.B}}mshr }");
    when(neg("_T", port + "req_pri_rdy"));
    m.assign("io.fence_rdy", zero);
    end();
    when(joined("_T",
                {neg("_T", port + "probe_rdy"), match, "io.req_is_probe[0]"},
                "", "and"));
    m.assign("io.probe_rdy", zero);
    end();
    acquire.push_back(port + "mem_acquire");
    finish.push_back(port + "mem_finish");
  }
  void allocate() {
    s.expect("val mshrs=(0 until cfg.nMSHRs) map { i=>");
    auto body = s;
    auto n = cache.mshrs, width = logBits(n);
    for (unsigned i = 0; i < n; ++i) {
      if (i)
        s = body;
      cached(i);
    }
    s.expect(
        "val mshr_head=RegInit(0.U(log2Ceil(cfg.nMSHRs).W))"
        " mshr_alloc_idx:=RegNext(AgePriorityEncoder(mshrs.map(m=>m.io.req_pri_"
        "rdy),mshr_head))"
        " when(pri_rdy && pri_val){mshr_head:=WrapInc(mshr_head,cfg.nMSHRs)}");
    Scala util(readSource(tree.boom / "util/util.scala"));
    util.seek("object WrapInc");
    util.seek("if(isPow2(n)){(value+1.U)(log2Ceil(n)-1,0)}");
    util.seek("object AgePriorityEncoder");
    util.seek("val n=in.size val width=log2Ceil(in.size) val n_padded=1<<width "
              " val temp_vec=(0 until n_padded).map(i=>if(i<n)in(i)&&i.U>=head "
              "else false.B) ++ in"
              " val idx=PriorityEncoder(temp_vec) idx(width-1,0)");
    require(std::has_single_bit(n), "MSHR count must be power of two");
    init("mshr_head", width, literal(0, width));
    vector<string> candidates, all;
    for (unsigned i = 0; i < n; ++i) {
      auto id = to_string(i), r = "mshrs_" + id + ".io.req_pri_rdy";
      auto mask =
          op("_mshr_alloc_idx_temp_vec_T", "geq", literal(i), "mshr_head");
      candidates.push_back(op("mshr_alloc_idx_temp_vec_" + id, "and", r, mask));
      all.push_back(r);
    }
    candidates.insert(candidates.end(), all.begin(), all.end());
    auto idx = priority("mshr_alloc_idx_idx", candidates);
    m.assign("mshr_alloc_idx",
             regNext("mshr_alloc_idx_REG",
                     slice("_mshr_alloc_idx_T", idx, width - 1, 0)));
    string t = "_mshr_head_T";
    when(op("_T", "and", "pri_rdy", "pri_val"));
    auto inc = op(t, "tail", op(t, "add", "mshr_head", one), "1");
    m.assign("mshr_head", slice(t, inc, width - 1, 0));
    end();
    for (string v : {"meta_write", "meta_read", "wb_req"})
      channel("io." + v, v + "_arb.io.out");
  }
  void uncached() {
    s.expect("val mmio_alloc_arb=Module(new Arbiter(Bool(),nIOMSHRs)) var "
             "mmio_rdy=false.B "
             " val mmios=(0 until nIOMSHRs) map {i=>val id=cfg.nMSHRs+1+i val "
             "mshr=Module(new BoomIOMSHR(id))");
    m.instantiate("mmio_alloc_arb", "Arbiter1_Bool");
    m.instantiate("mmios_0", ioMshr);
    auto id = literal(cache.mshrs + 1);
    s.expect("mmio_alloc_arb.io.in(i).valid:=mshr.io.req.ready "
             "mmio_alloc_arb.io.in(i).bits:=DontCare "
             " mshr.io.req.valid:=mmio_alloc_arb.io.in(i).ready "
             "mshr.io.req.bits:=req.bits "
             " mmio_rdy=mmio_rdy || mshr.io.req.ready");
    string pre = "mmios_0.io.", input = "mmio_alloc_arb.io.in[0].";
    m.assign(input + "valid", pre + "req.ready");
    m.assign(input + "bits", "DontCare");
    m.assign(pre + "req.valid", input + "ready");
    m.connect("BoomDCacheReq", pre + "req.bits", request + ".bits");
    mmio = op("_T", "or", zero, pre + "req.ready");
    s.expect(
        "mshr.io.mem_ack.bits:=io.mem_grant.bits "
        "mshr.io.mem_ack.valid:=io.mem_grant.valid && io.mem_grant.bits.source "
        "=== id.U"
        "  when(io.mem_grant.bits.source === id.U){io.mem_grant.ready:=true.B}"
        " resp_arb.io.in(cfg.nMSHRs+i) <> mshr.io.resp "
        "when(!mshr.io.req.ready){io.fence_rdy:=false.B} mshr }"
        " mmio_alloc_arb.io.out.ready:=req.valid && !cacheable");
    m.connect("TLBundleD", pre + "mem_ack.bits", "io.mem_grant.bits");
    string t = "_mshr_io_mem_ack_valid_T";
    m.assign(pre + "mem_ack.valid",
             op(t, "and", "io.mem_grant.valid",
                op(t, "eq", "io.mem_grant.bits.source", id)));
    when(op("_T", "eq", "io.mem_grant.bits.source", id));
    m.assign("io.mem_grant.ready", one);
    end();
    m.assign(index("resp_arb.io.in", cache.mshrs), pre + "resp");
    when(neg("_T", pre + "req.ready"));
    m.assign("io.fence_rdy", zero);
    end();
    t = "_mmio_alloc_arb_io_out_ready_T";
    m.assign("mmio_alloc_arb.io.out.ready",
             op(t, "and", request + ".valid", neg(t, "cacheable")));
    acquire.push_back(pre + "mem_access");
  }
  string readyPolicy(const vector<string> &requests) {
    auto cat = [&](auto &&self, unsigned first, unsigned last,
                   string name) -> string {
      if (last - first == 1)
        return requests[first];
      unsigned mid = (first + last) / 2;
      auto lower = self(self, first, mid, name + "_lo");
      auto upper = self(self, mid, last, name + "_hi");
      return op(name == "readys" ? temp(name) : name, "cat", upper, lower);
    };
    unsigned n = requests.size();
    string t = "_readys_T";
    auto x = cat(cat, 0, n, "readys");
    for (unsigned shift = 1; shift < n; shift *= 2) {
      auto hi = op(t, "shl", x, to_string(shift));
      x = op(t, "or", x, slice(t, hi, n - 1, 0));
    }
    x = op(t, "shl", slice(t, x, n - 1, 0), "1");
    x = op(t, "not", slice(t, x, n - 1, 0));
    return vecInit("readys", perBit(t, x, n));
  }
  // TLArbiter.lowestFromSeq invokes a policy once per new request, then
  // holds the chosen source through all remaining beats of that transaction.
  void arbitrate(const string &source, const string &sink,
                 const vector<string> &ports, char channel) {
    auto &e = cache.edge;
    Scala a(source);
    a.seek("val lowestIndexFirst:Policy=(width,valids,select)=> "
           "~(leftOR(valids)<<1)(width-1,0)");
    if (channel == 'C') {
      a.seek("def lowest[");
      a.seek("apply(lowestIndexFirst)(sink,sources.toList.map(s=>(edge."
             "numBeats1(s.bits),s)):_*)");
    } else {
      a.seek("def lowestFromSeq");
      a.seek(
          "apply(lowestIndexFirst)(sink,sources.map(s=>(edge.numBeats1(s.bits)"
          ",s)):_*)");
    }
    unsigned n = ports.size();
    require(n > 1, "expected several TL sources");
    vector<string> valids, beats;
    for (auto &x : ports) {
      valids.push_back(x + ".valid");
      beats.push_back(tlBeats(*this, x, channel));
    }
    auto baseName = sink;
    std::replace(baseName.begin(), baseName.end(), '.', '_');
    a.seek("val pairs=sources.toList val beatsIn=pairs.map(_._1) val "
           "sourcesIn=pairs.map(_._2)"
           " val beatsLeft=RegInit(0.U) val idle=beatsLeft === 0.U val "
           "latch=idle && sink.ready"
           " val valids=sourcesIn.map(_.valid) val "
           "readys=VecInit(policy(valids.size,Cat(valids.reverse),latch)."
           "asBools)");
    auto left = def("beatsLeft", "RegInit(U,clock,reset," + zero + ")");
    auto idle = op("idle", "eq", left, zero);
    auto latch = op("latch", "and", idle, sink + ".ready");
    auto ready = readyPolicy(valids);
    a.expect("val winner=VecInit((readys zip valids) map {case (r,v)=>r&&v}) "
             "require(readys.size == valids.size)"
             " val prefixOR=winner.scanLeft(false.B)(_||_).init");
    vector<string> selected, prefix{zero}, exclusive;
    for (unsigned i = 0; i < n; ++i)
      selected.push_back(op("_winner_T", "and", index(ready, i), valids[i]));
    auto winner = vecInit("winner", selected);
    auto w = elems(winner, n);
    for (unsigned i = 0; i < n; ++i) {
      auto out = i + 1 == n ? "_prefixOR_T" : "prefixOR_" + to_string(i + 1);
      prefix.push_back(op(out, "or", prefix.back(), w[i]));
    }
    string expectOne = "assert((prefixOR zip winner) map { case (p,w) => !p || "
                       "!w } reduce {_ && _})";
    string expectHit = "assert (!valids.reduce(_||_) || winner.reduce(_||_))";
    a.expect(expectOne);
    a.expect(expectHit);
    for (unsigned i = 0; i < n; ++i) {
      auto prior = neg("_T", prefix[i]);
      exclusive.push_back(op("_T", "or", prior, neg("_T", w[i])));
    }
    memoryAssert(*this, source, expectOne, joined("_T", exclusive, "", "and"),
                 "", "Arbiter.scala");
    auto none = neg("_T", joined("_T", valids));
    auto some = joined("_T", w);
    memoryAssert(*this, source, expectHit, op("_T", "or", none, some), "",
                 "Arbiter.scala");
    a.expect(
        "val maskedBeats=(winner zip beatsIn) map { case(w,b)=>Mux(w,b,0.U) }"
        " val initBeats=maskedBeats.reduce(_|_) "
        "beatsLeft:=Mux(latch,initBeats,beatsLeft-sink.fire)");
    vector<string> masked;
    for (unsigned i = 0; i < n; ++i)
      masked.push_back(
          op("maskedBeats_" + to_string(i), "mux", w[i], beats[i], zero));
    auto init = joined("_initBeats_T", masked, "initBeats");
    string t = "_beatsLeft_T";
    auto rem = op(t, "tail", op(t, "sub", left, fire(t, sink)), "1");
    m.assign(left, op(t, "mux", latch, init, rem));
    a.expect(
        "val state=RegInit(VecInit(Seq.fill(sources.size)(false.B))) val "
        "muxState=Mux(idle,winner,state)"
        " state:=muxState val allowed=Mux(idle,readys,state)"
        " (sourcesIn zip allowed) foreach {case(s,r)=>s.ready:=sink.ready&&r}"
        " sink.valid:=Mux(idle,valids.reduce(_||_),Mux1H(state,valids)) "
        "sink.bits :<= Mux1H(muxState,sourcesIn.map(_.bits))");
    auto initial = vecInit("_state_WIRE", vector<string>(n, zero));
    auto state =
        def("state", "RegInit(" + vec(n) + ",clock,reset," + initial + ")");
    auto grant = op("muxState", "mux", idle, winner, state);
    m.assign(state, grant);
    auto allowed = op("allowed", "mux", idle, ready, state);
    for (unsigned i = 0; i < n; ++i) {
      auto dst = ports[i] + ".ready";
      m.assign(dst, op(temp(dst), "and", sink + ".ready", index(allowed, i)));
    }
    auto base = baseName + "_valid";
    t = temp(base);
    auto any = joined(t, valids);
    auto active = mux1h(base, "U1", state, valids);
    m.assign(sink + ".valid", op(t, "mux", idle, any, active));
    base = baseName + "_bits";
    string wire = "_" + base + "_WIRE", type = string("TLBundle") + channel;
    if (channel == 'A' && cache.shuttle)
      type += "_2";
    auto out = def(wire, "Wire(" + type + ")");
    std::map<string, unsigned> widths = {{".corrupt", 1},
                                         {".data", e.dataBits},
                                         {".mask", e.beatBytes},
                                         {".address", e.addressBits},
                                         {".source", e.sourceBits},
                                         {".size", e.sizeBits},
                                         {".param", 3},
                                         {".opcode", 3},
                                         {".sink", e.sinkBits}};
    for (auto &[field, _] : aggregate(m.program, type).leaves) {
      if (field == ".address")
        for (auto extra : {".echo", ".user"})
          m.assign(out + extra, def(wire, "Wire(BundleMap)"));
      vector<string> values;
      for (auto &x : ports)
        values.push_back(x + ".bits" + field);
      m.assign(out + field, mux1h(base, bits(widths.at(field)), grant, values));
    }
    m.connect(type, sink + ".bits", out);
  }
  void tileLink() {
    s.expect("TLArbiter.lowestFromSeq(edge,io.mem_acquire,mshrs.map(_.io.mem_"
             "acquire) ++ mmios.map(_.io.mem_access))"
             " TLArbiter.lowestFromSeq(edge,io.mem_finish,mshrs.map(_.io.mem_"
             "finish))");
    Scala edge(tl.edges);
    edge.seek("def hasData(x:TLChannel):Bool={val opdata=x match{case "
              "a:TLBundleA=> !a.opcode(2)");
    edge.seek(
        "def numBeats1(x:TLChannel):UInt={x match{case _:TLBundleE=>0.U"
        " case bundle:TLDataChannel=>{if(maxLgSize==0){0.U}else{"
        " val "
        "decode=UIntToOH1(size(bundle),maxLgSize)>>log2Ceil(manager.beatBytes)"
        " Mux(hasData(bundle),decode,0.U) } } } }");
    Scala util(readSource(tree.rocket / "util/package.scala"));
    util.seek("def leftOR(x:UInt):UInt=leftOR(x,x.getWidth,x.getWidth)");
    util.seek("val stop=min(width,cap) def helper(s:Int,x:UInt):UInt="
              " if(s>=stop)x else helper(s+s,x | (x<<s)(width-1,0)) "
              "helper(1,x)(width-1,0)");
    auto source = readSource(tree.rocket / "tilelink/Arbiter.scala");
    arbitrate(source, "io.mem_acquire", acquire, 'A');
    arbitrate(source, "io.mem_finish", finish, 'E');
  }
  void responses() {
    s.expect("val respq=Module(new BranchKillableQueue(new "
             "BoomDCacheResp,4,");
    flushClosure(s);
    if (v3)
      s.expect(",flow=false");
    s.expect("))"
             " respq.io.brupdate:=io.brupdate respq.io.flush:=io.exception "
             "respq.io.enq <> resp_arb.io.out");
    m.instantiate("respq", v3 ? "BranchKillableQueue_Variant2"
                              : "BranchKillableQueue_Variant3");
    m.connect("BrUpdateInfo", "respq.io.brupdate", "io.brupdate");
    m.assign("respq.io.flush", "io.exception");
    m.assign("respq.io.enq", "resp_arb.io.out");
    channel("io.resp", "respq.io.deq");
    s.expect(
        "for(w<-0 until " + widthParam +
        "){io.req(w).ready:=(w.U === req_idx) &&"
        " Mux(!cacheable,mmio_rdy,sdq_rdy && Mux(idx_match(w),tag_match(w) && "
        "sec_rdy,pri_rdy))"
        " io.secondary_miss(w):=idx_match(w) && way_match(w) && !tag_match(w)"
        " io.block_hit(w):=idx_match(w) && tag_match(w)}");
    string t = "_io_req_0_ready_T";
    auto match = op(t, "eq", zero, zero);
    auto peripheral = neg(t, "cacheable");
    auto sec = op(t, "and", "tag_match[0]", secondary);
    auto ready =
        op(t, "and", "sdq_rdy", op(t, "mux", "idx_match[0]", sec, "pri_rdy"));
    m.assign("io.req[0].ready",
             op(t, "and", match, op(t, "mux", peripheral, mmio, ready)));
    t = "_io_secondary_miss_0_T";
    auto same = op(t, "and", "idx_match[0]", "way_match[0]");
    m.assign("io.secondary_miss[0]",
             op(t, "and", same, neg(t, "tag_match[0]")));
    m.assign("io.block_hit[0]",
             op("_io_block_hit_0_T", "and", "idx_match[0]", "tag_match[0]"));
    channel("io.refill", "refill_arb.io.out");
    s.expect(
        "val free_sdq=io.replay.fire && isWrite(io.replay.bits.uop.mem_cmd)");
    t = "_free_sdq_T";
    auto replay = fire(t, "io.replay");
    op("free_sdq", "and", replay, isWrite(t, "io.replay.bits.uop.mem_cmd"));
    channel("io.replay", "replay_arb.io.out");
    s.expect(
        "io.replay.bits.data:=sdq(replay_arb.io.out.bits.sdq_id) "
        "when(io.replay.valid || sdq_enq){"
        " sdq_val:=sdq_val & ~(UIntToOH(replay_arb.io.out.bits.sdq_id) & "
        "Fill(cfg.nSDQ,free_sdq)) |"
        " PriorityEncoderOH(~sdq_val(cfg.nSDQ-1,0)) & Fill(cfg.nSDQ,sdq_enq)}");
    string key = "replay_arb.io.out.bits.sdq_id";
    m.assign("io.replay.bits.data",
             def("io_replay_bits_data_MPORT",
                 "memPort(sdq,infer," + key + ",clock)"));
    when(op("_T", "or", "io.replay.valid", "sdq_enq"));
    t = "_sdq_val_T";
    auto fill = [&](string value) {
      return op(t, "mux", value, literal((1u << sdq) - 1, sdq),
                literal(0, sdq));
    };
    auto freed = op(t, "dshl", one, key);
    auto remove = op(t, "not", op(t, "and", freed, fill("free_sdq")));
    auto keep = op(t, "and", "sdq_val", remove);
    auto available = op(t, "not", slice(t, "sdq_val", sdq - 1, 0));
    auto alloc = priority(t, perBit(t, available, sdq), true);
    auto add = op(t, "and", alloc, fill("sdq_enq"));
    m.assign("sdq_val", op(t, "or", keep, add));
    end();
    s.expect(
        "prefetcher.io.mshr_avail:=RegNext(pri_rdy) "
        "prefetcher.io.req_val:=RegNext(commit_vals.reduce(_||_))"
        " prefetcher.io.req_addr:=RegNext(Mux1H(commit_vals,commit_addrs)) "
        "prefetcher.io.req_coh:=RegNext(Mux1H(commit_vals,commit_cohs)) }");
    unsigned n = cache.mshrs;
    m.assign("prefetcher.io.mshr_avail",
             regNext("prefetcher_io_mshr_avail_REG", "pri_rdy", "U1"));
    auto valid = joined("_prefetcher_io_req_val_T", elems("commit_vals", n));
    m.assign("prefetcher.io.req_val",
             regNext("prefetcher_io_req_val_REG", valid, "U1"));
    auto addr = mux1h("prefetcher_io_req_addr", "U40", "commit_vals",
                      elems("commit_addrs", n));
    m.assign("prefetcher.io.req_addr",
             regNext("prefetcher_io_req_addr_REG", addr));
    auto coh = def("_prefetcher_io_req_coh_WIRE", "Wire(ClientMetadata)");
    m.assign(coh + ".state", mux1h("prefetcher_io_req_coh", "U2", "commit_vals",
                                   elems("commit_cohs", n, ".state")));
    auto r = regNext("prefetcher_io_req_coh_REG", coh, "ClientMetadata");
    m.connect("ClientMetadata", "prefetcher.io.req_coh", r);
  }
  void run(const Value &core) {
    initial(core);
    allocate();
    uncached();
    tileLink();
    responses();
  }
};
void emitMshrFile(Program &p, const Tree &tree, const Cache &c,
                  const TileLink &tl, const Value &tile) {
  Scala s(readSource(tree.boom / "lsu/mshrs.scala"));
  s.seek("class BoomMSHRFile");
  auto io = cachePorts(p, s, c, mshrFile,
                       tree.boom.filename() == "v3" ? "Bundle_10" : "Bundle_8");
  Module m(p, mshrFile, mshrFile, "io", io);
  auto &core = tile.at("core");
  unsigned n = tile.at("dcache").at("nSDQ").asInt();
  require(
      core.at(tree.boom.filename() == "v3" ? "memWidth" : "lsuWidth").asInt() ==
              1 &&
          n > 1 && n < 32 && logBits(n) == 5,
      "unsupported cache LSU shape");
  MshrFile f(m, s, c, tl, tree, n);
  Commands cmds(tree);
  f.commands = &cmds;
  f.run(core);
}

const string missName = "BoomMSHR";
struct Metadata : Machine {
  const Tree &tree;

  const string metadata;
  std::map<string, string> values;
  std::map<string, std::pair<string, string>> categories;
  string request = "req.uop.mem_cmd", incoming = "io.req.uop.mem_cmd",
         pending = "rpq.io.deq.bits.uop.mem_cmd";
  Metadata(Module &mod, Scala &src, const Cache &c, const TileLink &tl,
           const Tree &files)
      : Machine(mod, src, c, tl), tree(files),
        metadata(readSource(files.rocket / "tilelink/Metadata.scala")) {
    Scala meta(metadata), perms(tl.bundles);
    auto bind = [&](Scala &s, string id, unsigned width, string type) {
      s.seek("def " + id + "=");
      values.emplace(id, literal(natural(s), width));
      s.expect(".U(" + type + ".W)");
    };
    meta.seek("object ClientStates {val width=2");
    for (string id : {"Nothing", "Branch", "Trunk", "Dirty"})
      bind(meta, id, 2, "width");
    perms.seek("object TLPermissions");
    for (string id : {"toT", "toB", "toN"})
      bind(perms, id, 2, "bdWidth");
    for (string id : {"NtoB", "NtoT", "BtoT"})
      bind(perms, id, 2, "aWidth");
    meta.seek("object MemoryOpCategories");
    auto boolean = [&]() {
      auto result = meta.take("true.B");
      if (!result)
        meta.expect("false.B");
      return literal(result);
    };
    for (string id : {"wr", "wi", "rd"}) {
      meta.seek("def " + id + "=Cat(");
      auto a = boolean();
      meta.expect(",");
      auto b = boolean();
      meta.expect(")");
      categories[id] = {a, b};
    }
    meta.seek("val cat=Cat(isWrite(cmd),isWriteIntent(cmd)) cat");
    meta.seek("def onReset=ClientMetadata(ClientStates.Nothing)");
    Scala cons(readSource(tree.rocket / "rocket/Consts.scala"));
    cons.seek("def isPrefetch(cmd:UInt)=cmd === M_PFR || cmd === M_PFW");
    cons.seek("def isWriteIntent(cmd:UInt)=isWrite(cmd) || cmd === M_PFW || "
              "cmd === M_XLR");
  }
  string client(const string &wire, const string &state) {
    auto n = def(wire, "Wire(ClientMetadata)");
    m.assign(n + ".state", state);
    return n;
  }
  string cat(const string &t, const string &kind) {
    auto &[a, b] = categories.at(kind);
    return op(t, "cat", a, b);
  }
  string intent(const string &t, const string &cmd, const string &last = "") {
    auto out = isWrite(t, cmd);
    out = op(t, "or", out, op(t, "eq", cmd, commands->codes.at("M_PFW")));
    return op(last.empty() ? t : last, "or", out,
              op(t, "eq", cmd, commands->codes.at("M_XLR")));
  }
  string category(const string &name, const string &cmd) {
    string t = temp(name.ends_with("_cat") ? name : name + "_cat");
    auto w = isWrite(t, cmd);
    auto i = intent(t, cmd);
    return op(name, "cat", w, i);
  }
  string control(const string &state, string name, string dirty,
                 string response, string coherence) {
    Scala meta(metadata);
    meta.seek("private def cmdToPermCap(cmd:UInt)");
    meta.seek("MuxLookup(cmd,");
    auto result = values.at(meta.id());
    meta.expect(")(Seq(");
    auto cmd = commands->codes.at("M_FLUSH");
    auto t = temp(name);
    do {
      auto opcode = commands->codes.at(meta.id());
      meta.expect("->");
      auto nextValue = values.at(meta.id());
      result = op(t, "mux", op(t, "eq", opcode, cmd), nextValue, result);
    } while (meta.take(","));
    meta.expect("))");
    meta.seek("def onCacheControl(cmd:UInt):(Bool,UInt,ClientMetadata)={val "
              "r=shrinkHelper(cmdToPermCap(cmd))"
              " (r._1,r._2,ClientMetadata(r._3))}");
    string issued = numbered(dirty, next[dirty]);
    shrink(*this, tree, state + ".state", result, name,
           {dirty, response, name + "_3"}, coherence);
    return issued;
  }
  using Pair = std::pair<string, string>;
  Pair grow(string name, const string &state, const string &cmd,
            string first = "", string second = "") {
    Scala meta(metadata);
    meta.seek("private def growStarter");
    meta.seek(
        "val c=categorize(cmd) MuxTLookup(Cat(c,state),(false.B,0.U),Seq(");
    string t = temp(name);
    if (first.empty())
      first = name + "_1";
    if (second.empty())
      second = name + "_2";
    auto key = op(t, "cat", category(name + "_c", cmd), state + ".state");
    struct Rule {
      string tag, ok, value;
    };
    vector<Rule> rules;
    do {
      meta.expect("Cat(");
      auto kind = cat(t, meta.id());
      meta.expect(",");
      auto from = values.at(meta.id());
      meta.expect(")->(");
      auto hit = meta.take("true.B");
      if (!hit)
        meta.expect("false.B");
      meta.expect(",");
      auto result = values.at(meta.id());
      meta.expect(")");
      rules.push_back({op(t, "cat", kind, from), literal(hit), result});
    } while (meta.take(","));
    meta.expect("))");
    require(rules.size() == 12, "incomplete coherence grow table");
    Pair out{zero, zero};
    for (auto it = rules.rbegin(); it != rules.rend(); ++it) {
      auto ok = op(t, "eq", it->tag, key);
      bool last = it + 1 == rules.rend();
      out.first = op(last ? first : t, "mux", ok, it->ok, out.first);
      out.second = op(last ? second : t, "mux", ok, it->value, out.second);
    }
    return out;
  }
  Pair onAccess(const string &state, const string &cmd,
                const string &prefix = "", bool param = false) {
    Scala meta(metadata);
    meta.seek("def onAccess(cmd:UInt):(Bool,UInt,ClientMetadata)={val "
              "r=growStarter(cmd)"
              " (r._1,r._2,ClientMetadata(r._2))}");
    auto [hit, result] =
        grow(prefix + "r", state, cmd, param ? "" : prefix + "is_hit",
             param ? "grow_param" : "");
    return {hit, client(prefix + (param ? "meta" : "coh_on_hit"), result)};
  }
  string finishGrant(const string &scope, const string &cmd,
                     const string &permission, const string &result) {
    Scala meta(metadata);
    meta.seek("private def growFinisher");
    meta.seek("val c=categorize(cmd) MuxLookup(Cat(c,param),Nothing)(Seq(");
    auto t = temp(scope);
    auto key = op(t, "cat", category(scope + "_c", cmd), permission);
    vector<Pair> rules;
    do {
      meta.expect("Cat(");
      auto kind = cat(t, meta.id());
      meta.expect(",");
      auto param = values.at(meta.id());
      meta.expect(")->");
      auto state = values.at(meta.id());
      rules.emplace_back(op(t, "cat", kind, param), state);
    } while (meta.take(","));
    meta.expect("))");
    meta.seek("def "
              "onGrant(cmd:UInt,param:UInt):ClientMetadata=ClientMetadata("
              "growFinisher(cmd,param))");
    auto state = values.at("Nothing");
    for (auto &[tag, value] : rules)
      state = op(t, "mux", op(t, "eq", tag, key), value, state);
    return client(result, state);
  }
};
struct Miss : Metadata {
  const string &source;
  Miss(Module &mod, Scala &src, const Cache &c, const TileLink &tl,
       const Tree &files, const string &text)
      : Metadata(mod, src, c, tl, files), source(text) {}
  void grant() {
    finishGrant("coh_on_grant", request, "io.mem_grant.bits.param",
                "coh_on_grant");
  }
  void secondaryAccess() {
    Scala meta(metadata);
    meta.seek("val r1=growStarter(first_cmd) val r2=growStarter(second_cmd)"
              " val needs_second_acq=isWriteIntent(second_cmd) && "
              "!isWriteIntent(first_cmd)"
              " val hit_again=r1._1 && r2._1 val "
              "dirties=categorize(second_cmd) === wr"
              " val biggest_grow_param=Mux(dirties,r2._2,r1._2)"
              " val dirtiest_state=ClientMetadata(biggest_grow_param)"
              " val dirtiest_cmd=Mux(dirties,second_cmd,first_cmd)"
              " (needs_second_acq,hit_again,biggest_grow_param,dirtiest_state,"
              "dirtiest_cmd)");
    auto a = grow("r1", "new_coh", request);
    auto b = grow("r2", "new_coh", incoming);
    string t = "_needs_second_acq_T";
    auto wants = intent(t, incoming);
    auto prior = neg(t, intent(t, request));
    op("cmd_requires_second_acquire", "and", wants, prior);
    op("is_hit_again", "and", a.first, b.first);
    t = "_dirties_T";
    auto kind = category("dirties_cat", incoming);
    auto dirty = op("dirties", "eq", kind, cat(t, "wr"));
    auto both = op("biggest_grow_param", "mux", dirty, b.second, a.second);
    client("dirtier_coh", both);
    op("dirtier_cmd", "mux", dirty, incoming, request);
  }
  unsigned offset() const { return logBits(cache.block); }
  unsigned untag() const { return offset() + logBits(cache.rows); }
  unsigned row() const { return logBits(cache.rowBits / 8); }
  void setup() {
    states();
    s.expect(
        "val req=Reg(new BoomDCacheReqInternal) val "
        "req_idx=req.addr(untagBits-1,blockOffBits)"
        " val req_tag=req.addr>>untagBits val "
        "req_block_addr=(req.addr>>blockOffBits)<<blockOffBits"
        " val req_needs_wb=RegInit(false.B) val "
        "new_coh=RegInit(ClientMetadata.onReset)"
        " val "
        "(_,shrink_param,coh_on_clear)=req.old_meta.coh.onCacheControl(M_FLUSH)"
        " val grow_param=new_coh.onAccess(req.uop.mem_cmd)._2"
        " val "
        "coh_on_grant=new_coh.onGrant(req.uop.mem_cmd,io.mem_grant.bits.param)"
        " val "
        "(cmd_requires_second_acquire,is_hit_again,_,dirtier_coh,dirtier_cmd)="
        "new_coh.onSecondaryAccess(req.uop.mem_cmd,io.req.uop.mem_cmd)"
        " val "
        "(_,_,refill_done,refill_address_inc)=edge.addr_inc(io.mem_grant)");
    reg("req", "BoomDCacheReqInternal");
    slice("req_idx", "req.addr", untag() - 1, offset());
    op("req_tag", "shr", "req.addr", to_string(untag()));
    auto page = op("_req_block_addr_T", "shr", "req.addr", to_string(offset()));
    op("req_block_addr", "shl", page, to_string(offset()));
    init("req_needs_wb", 1, zero);
    auto reset = client("new_coh_meta", values.at("Nothing"));
    def("new_coh", "RegInit(ClientMetadata,clock,reset," + reset + ")");
    control("req.old_meta.coh", "r", "r_1", "shrink_param", "coh_on_clear");
    onAccess("new_coh", request, "grow_param_", true);
    grant();
    secondaryAccess();
    beats(*this, "io.mem_grant", 'D');
    op("refill_address_inc", "shl", "r_4", to_string(row()));
    for (string x :
         {"state", "req_idx", "req_tag", "req_block_addr", "new_coh",
          "coh_on_clear", "shrink_param", "grow_param", "coh_on_grant",
          "cmd_requires_second_acquire", "is_hit_again", "dirtier_coh",
          "dirtier_cmd", "refill_done", "refill_address_inc", "rpq"})
      signals[x] = x;
  }
  string primaryBody;
  string primary() {
    Scala a(primaryBody);
    a.expect("{ val new_state=WireInit(old_state) grantack.valid:=false.B "
             "refill_ctr:=0.U");
    auto out = def("state_new_state", "Wire(U)");
    m.assign(out, "state");
    m.assign("grantack.valid", zero);
    m.assign("refill_ctr", zero);
    string ready = "assert(rpq.io.enq.ready)";
    a.expect(ready);
    memoryAssert(*this, source, ready, "rpq.io.enq.ready", "state");
    a.expect("req:=io.req val old_coh=io.req.old_meta.coh "
             "req_needs_wb:=old_coh.onCacheControl(M_FLUSH)._1"
             " when(io.req.tag_match){val "
             "(is_hit,_,coh_on_hit)=old_coh.onAccess(io.req.uop.mem_cmd) "
             "when(is_hit){");
    m.assign("req", "io.req");
    string old = "io.req.old_meta.coh", scope = "state_req_needs_wb";
    auto evict = control(old, scope + "_r", scope + "_r_1", scope + "_r_2",
                         scope + "_meta");
    m.assign("req_needs_wb", evict);
    when("io.req.tag_match");
    auto [hit, coh] = onAccess(old, incoming, "state_");
    when(hit);
    string check = "assert(isWrite(io.req.uop.mem_cmd))";
    a.expect(check);
    memoryAssert(*this, source, check, isWrite("_state_T", incoming), "state");
    a.expect("new_coh:=coh_on_hit new_state:=");
    m.assign("new_coh", coh);
    m.assign(out, signals.at(a.id()));
    a.expect("}.otherwise{new_coh:=old_coh new_state:=");
    m.emit("} else {");
    m.assign("new_coh", old);
    m.assign(out, signals.at(a.id()));
    end();
    a.expect("} }.otherwise{new_coh:=ClientMetadata.onReset new_state:=");
    m.emit("} else {");
    m.assign("new_coh", client("state_new_coh_meta", values.at("Nothing")));
    m.assign(out, signals.at(a.id()));
    end();
    a.expect("} new_state }");
    return out;
  }
  string refillRequest() {
    s.expect("fromSource=io.id,toAddress=Cat(req_tag,req_idx)<<blockOffBits,"
             "lgSize=lgCacheBlockBytes.U,"
             "growPermissions=grow_param)._2");
    Scala edge(tl.edges);
    edge.seek("def AcquireBlock(");
    edge.seek("val legal=manager.supportsAcquireBFast(toAddress,lgSize) val "
              "a=Wire(new TLBundleA(bundle))"
              " a.opcode:=TLMessages.AcquireBlock a.param:=growPermissions "
              "a.size:=lgSize a.source:=fromSource"
              " a.address:=toAddress a.user:=DontCare a.echo:=DontCare "
              "a.mask:=mask(toAddress,lgSize)"
              " a.data:=DontCare a.corrupt:=false.B (legal,a)");
    string base = "io_mem_acquire_bits", t = temp(base),
           size = literal(offset());
    auto addr =
        op(t, "shl", op(t, "cat", "req_tag", "req_idx"), to_string(offset()));
    legalRelease(*this, tree, size, base + "_legal", addr);
    auto out = def(base + "_a", "Wire(TLBundleA)");
    m.assign(out + ".opcode", tl.opcode("AcquireBlock"));
    m.assign(out + ".param", "grow_param");
    m.assign(out + ".size", size);
    m.assign(out + ".source", "io.id");
    m.assign(out + ".address", addr);
    m.assign(out + ".mask", byteMask(*this, base + "_a_mask",
                                     cache.edge.beatBytes, addr, size));
    m.assign(out + ".data", "DontCare");
    m.assign(out + ".corrupt", zero);
    return out;
  }
  string replayAddress(const string &name, bool named) {
    auto t = temp(name);
    auto low = slice(t, "rpq.io.deq.bits.addr", offset() - 1, 0);
    auto high =
        op(name.empty() ? "hi" : name + "_hi", "cat", "req_tag", "req_idx");
    return op(named ? name : t, "cat", high, low);
  }
  string loadAddress;
  void load() {
    s.expect(
        "val drain_load=(isRead(rpq.io.deq.bits.uop.mem_cmd) && "
        "!isWrite(rpq.io.deq.bits.uop.mem_cmd)"
        " && (rpq.io.deq.bits.uop.mem_cmd =/= M_XLR))"
        " val "
        "rp_addr=Cat(req_tag,req_idx,rpq.io.deq.bits.addr(blockOffBits-1,0))"
        " val word_idx=if(rowWords==1)0.U else "
        "rp_addr(log2Up(rowWords*coreDataBytes)-1,log2Up(wordBytes))"
        " val data=io.lb_resp val "
        "data_word=data>>Cat(word_idx,0.U(log2Up(coreDataBits).W))"
        " val loadgen=new "
        "LoadGen(rpq.io.deq.bits.uop.mem_size,rpq.io.deq.bits.uop.mem_signed,"
        " Cat(req_tag,req_idx,rpq.io.deq.bits.addr(blockOffBits-1,0)),data_"
        "word,false.B,wordBytes)");
    string t = "_drain_load_T";
    auto read = access(t, true, false, pending);
    auto drain = op(t, "and", read, neg(t, isWrite(t, pending)));
    signals["drain_load"] =
        op("drain_load", "and", drain,
           op(t, "neq", pending, commands->codes.at("M_XLR")));
    auto addr = replayAddress("rp_addr", true);
    auto idx = slice("word_idx", addr, row() - 1, logBits(8));
    auto shift = op("_data_word_T", "cat", idx, literal(0, logBits(64)));
    op("data_word", "dshr", "io.lb_resp", shift);
    loadAddress = replayAddress("", false);
    m.def("size", "Wire(U2)");
    m.assign("size", "rpq.io.deq.bits.uop.mem_size");
  }
  string atom(const string &t) override {
    if (s.take("handle_pri_req(state)"))
      return primary();
    if (s.take("enablePrefetching.B"))
      return zero;
    if (s.take("isPrefetch(io.req.uop.mem_cmd)")) {
      auto read = op(t, "eq", incoming, commands->codes.at("M_PFR"));
      return op(t, "or", read,
                op(t, "eq", incoming, commands->codes.at("M_PFW")));
    }
    if (s.take("isWrite(rpq.io.deq.bits.uop.mem_cmd)"))
      return isWrite(t, pending);
    if (s.take("req_block_addr | (refill_ctr << rowOffBits)"))
      return op(t, "or", "req_block_addr",
                op(t, "shl", "refill_ctr", to_string(row())));
    if (s.take("~(0.U(rowWords.W))"))
      return op(t, "not", literal(0, cache.rowBits / 64));
    if (s.take("(cacheDataBeats-1).U"))
      return literal(cache.cycles - 1);
    if (s.take("io.prober_state.bits(untagBits-1,blockOffBits)"))
      return slice(t, "io.prober_state.bits", untag() - 1, offset());
    if (s.take("refill_address_inc >> rowOffBits"))
      return op(t, "shr", "refill_address_inc", to_string(row()));
    if (s.take("rpq.io.deq.bits.addr >> rowOffBits"))
      return op(t, "shr", "rpq.io.deq.bits.addr", to_string(row()));
    if (s.take("edge.AcquireBlock("))
      return refillRequest();
    if (s.take("edge.hasData(io.mem_grant.bits)"))
      return slice(t == "_T" ? "opdata" : "grant_had_data_opdata",
                   "io.mem_grant.bits.opcode", 0, 0);
    if (s.take("edge.isRequest(io.mem_grant.bits)")) {
      auto bit = slice(t, "io.mem_grant.bits.opcode", 2, 2);
      return op(t, "and", bit,
                neg(t, slice(t, "io.mem_grant.bits.opcode", 1, 1)));
    }
    if (s.take("edge.GrantAck(io.mem_grant.bits)")) {
      auto out = def("grantack_bits_e", "Wire(TLBundleE)");
      m.assign(out + ".sink", "io.mem_grant.bits.sink");
      return out;
    }
    if (s.take("Cat(req_tag,req_idx,rpq.io.deq.bits.addr(blockOffBits-1,0))"))
      return replayAddress("io_replay_bits_addr", false);
    if (s.take("loadgen.data"))
      return loadData(*this, 8, "data_word", loadAddress,
                      "rpq.io.deq.bits.uop.mem_signed");
    if (s.take("ClientMetadata.onReset"))
      return client("new_coh_meta", values.at("Nothing"));
    return Machine::atom(t);
  }
  void assignment() override {
    if (s.take("io.mem_finish.bits:=DontCare")) {
      m.assign("io.mem_finish.bits.sink", "DontCare");
      return;
    }
    if (s.take("io.lb_read.bits:=DontCare")) {
      m.assign("io.lb_read.bits.offset", "DontCare");
      m.assign("io.lb_read.bits.id", "DontCare");
      return;
    }
    if (s.take("io.resp.bits:=rpq.io.deq.bits")) {
      for (string field : {"is_hella", "data", "uop"})
        m.assign("io.resp.bits." + field, "rpq.io.deq.bits." + field);
      return;
    }
    if (s.take("rpq.io.enq.bits:=io.req")) {
      m.connect("BoomDCacheReqInternal", "rpq.io.enq.bits", "io.req");
      return;
    }
    if (s.take("io.replay <> rpq.io.deq")) {
      bulk("io.replay", "rpq.io.deq");
      return;
    }
    if (s.peek() == "assert") {
      if (s.take("assert(is_hit,")) {
        auto msg = s.next();
        s.expect(")");
        require(msg.starts_with('"') && msg.ends_with('"'),
                "expected MSHR assertion string");
        memoryAssert(*this, source, "assert(is_hit, " + msg + ")",
                     signals.at("is_hit"), "", "mshrs.scala",
                     msg.substr(1, msg.size() - 2));
        return;
      }
      auto message = s.take("assert(!(!grant_had_data && req_needs_wb))");
      require(message, "unsupported MSHR assertion");
      auto failed =
          op("_T", "and", neg("_T", "grant_had_data"), "req_needs_wb");
      memoryAssert(*this, source, "assert(!(!grant_had_data && req_needs_wb))",
                   neg("_T", failed), "");
      return;
    }
    if (s.take(
            "val needs_wb=io.meta_resp.bits.coh.onCacheControl(M_FLUSH)._1")) {
      signals["needs_wb"] =
          control("io.meta_resp.bits.coh", "needs_wb_r", "needs_wb",
                  "needs_wb_r_2", "needs_wb_meta");
      return;
    }
    if (s.take("val(is_hit,_,coh_on_hit)=new_coh.onAccess(")) {
      auto cmd = s.ref();
      s.expect(")");
      require(cmd == incoming || cmd == pending,
              "unlinked access command " + cmd);
      auto [hit, value] = onAccess("new_coh", cmd);
      signals["is_hit"] = hit;
      signals["coh_on_hit"] = value;
      return;
    }
    if (s.peek() == "val") {
      load();
      return;
    }
    Machine::assignment();
  }
  void queue() {
    s.expect("val sec_rdy=(!cmd_requires_second_acquire && !io.req_is_probe && "
             "!state.isOneOf(");
    string t = "_sec_rdy_T";
    auto acquisition = neg(t, "cmd_requires_second_acquire");
    auto req = op(t, "and", acquisition, neg(t, "io.req_is_probe"));
    vector<string> busy;
    do {
      busy.push_back(signals.at(s.id()));
    } while (s.take(","));
    s.expect("))");
    signals["sec_rdy"] =
        op("sec_rdy", "and", req, neg(t, contains(t, "state", busy)));
    s.expect("val rpq=Module(new BranchKillableQueue(new "
             "BoomDCacheReqInternal,cfg.nRPQ,");
    flushClosure(s);
    s.expect(",");
    auto v3 = tree.boom.filename() == "v3";
    s.expect(v3 ? "false" : "fastDeq=true");
    s.expect(")) rpq.io.brupdate:=io.brupdate rpq.io.flush:=io.exception");
    m.instantiate("rpq",
                  v3 ? "BranchKillableQueue" : "BranchKillableQueue_Variant2");
    m.connect("BrUpdateInfo", "rpq.io.brupdate", "io.brupdate");
    m.assign("rpq.io.flush", "io.exception");
    string check = "assert(!(state === s_invalid && !rpq.io.empty))";
    s.expect(check);
    auto invalid = op("_T", "eq", "state", signals.at("s_invalid"));
    auto inUse = op("_T", "and", invalid, neg("_T", "rpq.io.empty"));
    memoryAssert(*this, source, check, neg("_T", inUse), "");
    while (s.peek() == "rpq")
      assignment();
    s.expect("val grantack=Reg(Valid(new TLBundleE(edge.bundle))) val "
             "refill_ctr=Reg(UInt(log2Ceil(cacheDataBeats).W))");
    reg("grantack", "Valid_TLBundleE");
    reg("refill_ctr", bits(logBits(cache.cycles)));
    for (string name :
         {"commit_line", "grant_had_data", "finish_to_prefetch"}) {
      s.expect("val " + name + "=Reg(Bool())");
      reg(name, "U1");
    }
    s.expect("val meta_hazard=RegInit(0.U(");
    auto width = natural(s);
    s.expect(".W))");
    init("meta_hazard", width, literal(0, width));
    while (s.take("when"))
      conditional();
    while (s.peek() == "io")
      assignment();
    s.expect("when");
    conditional();
    s.expect("def handle_pri_req(old_state:UInt):UInt=");
    primaryBody = s.before("when (state === s_invalid)");
    Machine::finish();
  }
  void go() {
    setup();
    queue();
  }
};
void emitMiss(Program &p, const Tree &tree, const Cache &c, const TileLink &tl,
              const Value &tile) {
  auto text = readSource(tree.boom / "lsu/mshrs.scala");
  Scala s(text);
  s.seek("class BoomMSHR(");
  auto io = cachePorts(p, s, c, missName,
                       tree.boom.filename() == "v3" ? "Bundle_7" : "Bundle_5");
  Module m(p, missName, missName, "io", io);
  Miss miss(m, s, c, tl, tree, text);
  Commands cmds(tree);
  miss.commands = &cmds;
  require(tile.at("dcache").at("nRPQ").asInt() == 16,
          "unsupported BOOM replay queue");
  miss.go();
}

} // namespace

string cacheIntrinsic(Module &m, const Tree &tree, const Boundary &b,
                      const Value &tile, std::map<string, unsigned> &names,
                      const string &fn, const string &sc,
                      const vector<string> &args, const string &bind) {
  Cache c(b, tile.at("dcache"), tile.type == "RocketTileParams");
  TileLink tl(tree);
  Scala s("");
  string scope;
  for (char ch : sc)
    if (ch != ']')
      scope += ch == '.' || ch == '[' ? '_' : ch;
  string result;
  if (fn == "tlCount" || fn == "tlAddress") {
    Machine g(m, s, c, tl);
    g.next.swap(names);
    beats(g, args.at(0), fn == "tlCount" ? 'C' : 'D', "", args);
    g.next.swap(names);
    return {};
  }
  if (fn == "ProbeAck" || fn == "Release") {
    Machine g(m, s, c, tl);
    g.next.swap(names);
    bool release = fn == "Release";
    if (release)
      legalRelease(g, tree, args.at(2), scope + "_legal", args.at(4));
    auto base = scope + (release ? "_c" : "");
    auto wire = numbered(base, g.next[base]++);
    tl.reply(m, wire, fn + (args.size() == 6 ? "Data" : ""), args.at(1),
             args.at(2), args.at(3), args.at(4),
             args.size() == 6 ? args.at(5) : "DontCare", args.at(0));
    g.next.swap(names);
    return wire;
  }
  if (fn == "Get" || fn == "Put" || fn == "AcquireBlock") {
    Machine g(m, s, c, tl);
    g.next.swap(names);
    checkMaskGenerator(tree);
    accessPayload(g, scope, 0, fn == "Put", args,
                  fn == "AcquireBlock" ? &tree : nullptr);
    g.next.swap(names);
    return fn == "AcquireBlock" ? scope + "_a" : scope;
  }
  if (fn == "onGrant") {
    Metadata g(m, s, c, tl, tree);
    Commands cmd(tree);
    g.commands = &cmd;
    g.next.swap(names);
    auto meta = g.finishGrant(scope, args.at(0), args.at(1), scope + "_meta");
    g.next.swap(names);
    return meta;
  }
  if (fn == "onAccess" || fn == "onProbe" || fn == "onCacheControl") {
    Metadata g(m, s, c, tl, tree);
    Commands cmd(tree);
    g.commands = &cmd;
    g.next.swap(names);
    const auto &state = args.at(0), &param = args.at(1);
    const auto &flag = args.at(2), &perm = args.at(3), &meta = args.at(4);
    if (fn == "onAccess") {
      auto pair = g.grow("r", state, param, flag, perm);
      g.client(meta, pair.second);
    } else if (fn == "onProbe")
      shrink(g, tree, state + ".state", param, "r", {flag, perm, "r_3"}, meta);
    else {
      require(param == cmd.codes.at("M_FLUSH"), "unsupported control command");
      g.control(state, "r", flag, perm, meta);
    }
    g.next.swap(names);
    return {};
  }
  if (fn == "onAccess1" || fn == "onAccess3") {
    Metadata g(m, s, c, tl, tree);
    Commands cmd(tree);
    g.commands = &cmd;
    g.next.swap(names);
    auto [hit, perm] = g.grow(scope + "_r", args.at(0), args.at(1));
    auto meta = g.client(scope + "_meta", perm);
    result = fn == "onAccess1" ? hit : meta;
    g.next.swap(names);
    return result;
  }
  if (fn == "lowestC") {
    MshrFile g(m, s, c, tl, tree, 0);
    g.next.swap(names);
    g.arbitrate(readSource(tree.rocket / "tilelink/Arbiter.scala"), args.at(0),
                {args.at(1), args.at(2)}, 'C');
    g.next.swap(names);
    return {};
  }
  Machine g(m, s, c, tl);
  g.next.swap(names);
  if (fn == "doneA" || fn == "doneC") {
    result = beats(g, args.at(0), fn.back(), scope);
  } else if (fn == "loadSize" || fn == "storeMask") {
    Scala store(readSource(tree.rocket / "rocket/AMOALU.scala"));
    store.seek("class StoreGen");
    store.seek("val size=Wire(UInt(log2Up(log2Up(maxSize)+1).W)) size:=typ val "
               "dat_padded=dat.pad(maxSize*8)");
    bool load = fn == "loadSize";
    auto size = g.def(load ? "size" : scope + "_size", "Wire(U2)");
    m.assign(size, args.at(0));
    if (load) {
      g.op("size_dat_padded", "pad", args.at(1), "64");
      result = size;
    } else {
      store.seek(
          "def mask={var res=1.U for(i<-0 until log2Up(maxSize)){"
          " val upper=Mux(addr(i),res,0.U) | Mux(size >= "
          "(i+1).U,((BigInt(1)<<(1<<i))-1).U,0.U)"
          " val lower=Mux(addr(i),0.U,res) res=Cat(upper,lower) } res }");
      result = one;
      for (unsigned i = 0; i < logBits(8); ++i) {
        auto top = scope + "_upper", bottom = scope + "_lower", t = temp(top);
        auto upper = g.op(t, "mux", g.slice(t, args.at(1), i, i), result, zero);
        auto full = g.op(t, "geq", size, literal(i + 1));
        upper =
            g.op(top, "or", upper,
                 g.op(t, "mux", full, literal((1u << (1u << i)) - 1), zero));
        auto lower =
            g.op(bottom, "mux", g.slice(temp(bottom), args.at(1), i, i), zero,
                 result);
        result = g.op(i + 1 == logBits(8) && !bind.empty() ? bind : temp(scope),
                      "cat", upper, lower);
      }
    }
  } else if (fn == "loadData" || fn == "wordData") {
    checkLoadGen(tree);
    result = loadData(g, 8, args.at(3), args.at(2), args.at(1), args.at(0),
                      args.at(4), scope, fn == "wordData" ? 2 : 0);
  } else
    throw std::runtime_error("unsupported cache intrinsic " + fn);
  g.next.swap(names);
  (void)bind;
  return result;
}

namespace {
void rocketWriteback(Program &p, const Tree &tree, Scala s, const Cache &c,
                     const TileLink &tl) {
  s.seek("class WritebackUnit");
  string name = "WritebackUnit";
  auto ports = cachePorts(p, s, c, name, "");
  Module m(p, name, name, "io", ports);
  Machine g(m, s, c, tl);
  s.expect("val req=Reg(new WritebackReq(edge.bundle))");
  g.reg("req", "WritebackReq");
  while (s.take("val")) {
    auto id = s.id();
    s.expect("=RegInit(");
    if (s.take("false.B)"))
      g.init(id, 1, zero);
    else {
      s.expect("0.U(log2Up(refillCycles+1).W))");
      auto width = logBits(c.cycles + 1);
      g.init(id, width, literal(0, width));
      break;
    }
  }
  s.expect(
      "val (_,last_beat,all_beats_done,beat_count)=edge.count(io.release)");
  beats(g);
  while (s.peek() != "val") {
    if (s.take("when"))
      g.conditional();
    else
      g.assignment();
  }
  s.expect("val fire=");
  g.bind("fire");
  while (s.peek() == "io")
    g.assignment();
  s.expect("val r_address=Cat(req.tag,req.idx)<<blockOffBits");
  g.op("r_address", "shl", g.op("_r_address_T", "cat", "req.tag", "req.idx"),
       to_string(logBits(c.block)));
  for (bool release : {false, true}) {
    s.expect("val");
    auto id = s.id();
    s.expect(release ? "=edge.Release(" : "=edge.ProbeAck(");
    s.expect("fromSource=req.source,toAddress=r_address,lgSize="
             "lgCacheBlockBytes.U,");
    s.expect(release ? "shrinkPermissions" : "reportPermissions");
    s.expect("=req.param,data=");
    auto data = s.ref();
    s.expect(")");
    if (release)
      s.expect("._2 ");
    auto size = literal(logBits(c.block));
    if (release)
      legalRelease(g, tree, size, id + "_legal");
    tl.reply(m, id, release ? "ReleaseData" : "ProbeAckData", "req.param", size,
             "req.source", "r_address", data);
    g.signals[id] = id;
  }
  g.statements();
}

struct ShuttleMiss : Miss {
  unsigned id = 0, rpq = 0;
  vector<string> before;
  using Miss::Miss;
  string atom(const string &t) override {
    if (s.take("id.U"))
      return literal(id);
    if (s.take("state.isOneOf(states_before_refill)"))
      return contains(t, "state", before);
    if (s.take("isPrefetch(io.req_bits.cmd)")) {
      auto read = op(t, "eq", incoming, commands->codes.at("M_PFR"));
      return op(t, "or", read,
                op(t, "eq", incoming, commands->codes.at("M_PFW")));
    }
    if (s.take("req_block_addr | refill_address_inc"))
      return op(t, "or", "req_block_addr", "refill_address_inc");
    if (s.take("RegNext(")) {
      auto v = expr(t);
      s.expect(")");
      auto out = def("state_REG", "Reg(U1,clock)");
      m.assign(out, v);
      return out;
    }
    if (s.take("edge.AcquireBlock(")) {
      s.expect("fromSource=id.U,toAddress=Cat(io.tag,req_idx)<<blockOffBits,"
               "lgSize=lgCacheBlockBytes.U,growPermissions=grow_param)._2 ");
      auto addr =
          op(t, "shl", op(t, "cat", "io.tag", "req_idx"), to_string(offset()));
      accessPayload(
          *this, "io_mem_acquire_bits", id, false,
          {"TLBundleA_2", literal(id), addr, literal(offset()), "grow_param"},
          &tree);
      return "io_mem_acquire_bits_a";
    }
    if (s.take("Cat(io.tag,req_idx,rpq.io.deq.bits.addr(blockOffBits-1,0))")) {
      auto low = slice(t, "rpq.io.deq.bits.addr", offset() - 1, 0);
      return op(t, "cat",
                op("io_replay_bits_addr_hi", "cat", "io.tag", "req_idx"), low);
    }
    return Miss::atom(t);
  }
  void assignment() override {
    if (s.take("val (is_hit,_,coh_on_hit)=old_coh.onAccess(io.req_bits.cmd)")) {
      auto [hit, v] = onAccess(signals.at("old_coh"), incoming);
      signals["is_hit"] = hit;
      signals["coh_on_hit"] = v;
    } else if (s.take("val needs_wb=old_coh.onCacheControl(M_FLUSH)._1")) {
      signals["needs_wb"] =
          control(signals.at("old_coh"), "needs_wb_r", "needs_wb",
                  "needs_wb_r_2", "needs_wb_meta");
    } else if (s.take("val")) {
      auto key = s.id();
      s.expect("=");
      if (s.take("Reg(Bool())"))
        reg(key, "U1");
      else if (s.take("RegInit(0.U(")) {
        auto n = natural(s);
        s.expect(".W))");
        init(key, n, literal(0, n));
      } else if (s.take("Module(new Queue(")) {
        string target;
        if (s.take("new ShuttleMSHRReq,cfg.nRPQ"))
          target = "Queue" + to_string(rpq) + "_ShuttleMSHRReq";
        else {
          s.expect("new TLBundleE(edge.bundle),1");
          target = "Queue1_TLBundleE_" + cache.edge.shortName();
        }
        s.expect("))");
        m.instantiate(key, target);
        signals[key] = key;
      } else
        bind(key);
    } else
      Machine::assignment();
  }
  void run(unsigned sourceId, unsigned depth) {
    id = sourceId;
    rpq = depth;
    request = "req.cmd";
    incoming = "io.req_bits.cmd";
    states();
    s.expect("val req=Reg(new ShuttleMSHRReq) val "
             "req_idx=req.addr(untagBits-1,blockOffBits) val "
             "req_tag=req.addr>>untagBits "
             "val req_block_addr=(req.addr>>blockOffBits)<<blockOffBits");
    reg("req", "ShuttleMSHRReq");
    slice("req_idx", "req.addr", untag() - 1, offset());
    op("req_tag", "shr", "req.addr", to_string(untag()));
    op("req_block_addr", "shl",
       op("_req_block_addr_T", "shr", "req.addr", to_string(offset())),
       to_string(offset()));
    for (auto name : {"idx_match", "probe_idx_match"}) {
      s.expect(string("val ") + name + "=req_idx===");
      auto src = s.ref();
      s.expect("(untagBits-1,blockOffBits)");
      op(name, "eq", "req_idx", slice(temp(name), src, untag() - 1, offset()));
    }
    s.expect(
        "val new_coh=RegInit(ClientMetadata.onReset)"
        "val "
        "(_,shrink_param,coh_on_clear)=req.old_meta.coh.onCacheControl(M_FLUSH)"
        "val grow_param=new_coh.onAccess(req.cmd)._2 "
        "val coh_on_grant=new_coh.onGrant(req.cmd,io.mem_grant.bits.param)"
        "val "
        "(cmd_requires_second_acquire,is_hit_again,_,dirtier_coh,dirtier_cmd)="
        "new_coh.onSecondaryAccess(req.cmd,io.req_bits.cmd)");
    auto rst = client("new_coh_meta", values.at("Nothing"));
    def("new_coh", "RegInit(ClientMetadata,clock,reset," + rst + ")");
    control("req.old_meta.coh", "r", "r_1", "shrink_param", "coh_on_clear");
    onAccess("new_coh", request, "grow_param_", true);
    grant();
    secondaryAccess();
    s.expect("val states_before_refill=Seq(");
    do
      before.push_back(signals.at(s.id()));
    while (s.take(","));
    s.expect(
        ") val "
        "(_,_,refill_done,refill_address_inc)=edge.addr_inc(io.mem_grant)");
    beats(*this, "io.mem_grant", 'D', "", {}, true);
    op("refill_address_inc", "shl", "r_4", to_string(row()));
    for (string x :
         {"req_idx", "req_tag", "req_block_addr", "idx_match",
          "probe_idx_match", "new_coh", "coh_on_clear", "shrink_param",
          "grow_param", "coh_on_grant", "cmd_requires_second_acquire",
          "is_hit_again", "dirtier_coh", "dirtier_cmd", "refill_done",
          "refill_address_inc"})
      signals[x] = x;
    statements();
  }
};
} // namespace
void buildShuttleCacheUnits(Program &p, const Tree &tree, const Boundary &b,
                            const Value &tile) {
  auto &dc = tile.at("dcache");
  Cache c(b, dc, false, false, true);
  TileLink tl(tree);
  auto source = readSource(tree.rocket / "rocket/NBDcache.scala");
  Scala s(source);
  rocketWriteback(p, tree, s, c, tl);
  emitProbe(p, tree, source, s, c, tl);
  emitIoMshr(p, tree, c, tl);
  Commands cmd(tree);
  auto misses = readSource(tree.shuttle() / "dmem/MSHR.scala");
  for (unsigned i = 0; i < c.mshrs; ++i) {
    string key = "ShuttleDCacheMSHR";
    Scala miss(misses);
    miss.seek("class ShuttleDCacheMSHR(id:Int)");
    auto id = i ? key + "_Variant" + to_string(i + 1) : key;
    auto io = cachePorts(p, miss, c, id, "");
    Module m(p, id, key, "io", io);
    ShuttleMiss g(m, miss, c, tl, tree, misses);
    g.commands = &cmd;
    g.run(i, dc.at("nRPQ").asInt());
  }
}

string linkedCacheCall(Program &p, Class &cls, const CacheContext &ctx,
                       std::map<string, unsigned> &names, const string &fn,
                       const string &scope, const vector<string> &args) {
  const auto &tree = ctx.tree;
  Cache c(ctx.boundary, ctx.tile.at("dcache"), false, false, true);
  TileLink tl(tree);
  Scala s("");
  Module m(p, cls);
  MshrFile g(m, s, c, tl, tree, 0);
  Commands commands(tree);
  g.commands = &commands;
  string result;
  g.next.swap(names);
  if (fn == "isWrite")
    result = g.isWrite(temp(scope), args.at(0));
  else if (fn == "supportsAcquireBFast") {
    legalRelease(g, tree, args.at(1), scope, args.at(0));
    result = scope;
  } else if (fn == "lowestFromSeq") {
    require(args.at(1) == "TLBundleA_2" || args.at(1) == "TLBundleE",
            "unsupported arbitration channel");
    g.arbitrate(readSource(tree.rocket / "tilelink/Arbiter.scala"), args.at(0),
                vector<string>(args.begin() + 2, args.end()), args.at(1).at(8));
  } else
    throw std::runtime_error("unsupported cache helper " + fn);
  g.next.swap(names);
  return result;
}

void cacheUnitClasses(std::set<string> &keys, const Boundary &) {
  keys.insert({probe, writeback, ioMshr, mshrFile, missName});
}
void buildCacheUnits(Program &p, const Tree &tree, const Boundary &b,
                     const Value &tile) {
  auto source = readSource(tree.boom / "lsu/dcache.scala");
  Scala s(source);
  bool v3 = tree.boom.filename() == "v3";
  Cache c(b, tile.at("dcache"), false, !v3);
  TileLink tl(tree);
  emitWriteback(p, tree, s, c, tl);
  emitProbe(p, tree, source, s, c, tl);
  emitIoMshr(p, tree, c, tl);
  emitMshrFile(p, tree, c, tl, tile);
  emitMiss(p, tree, c, tl, tile);
}
} // namespace native::upstream
