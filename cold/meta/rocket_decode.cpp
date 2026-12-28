#include "csr.h"
#include "rocket_tile.h"
#include <bitset>

// Rocket's IntCtrlSigs.decode. Interpret the generator's enabled extension
// sequence, inline each constructor's BitPat table, and apply DecodeLogic's
// per-column width inference before minimizing the shared product plane.
namespace native::upstream {
namespace {
using Patterns = std::map<string, string>;
using Row = vector<string>;
struct Control {
  Scala body;
  Patterns symbols;
  std::map<string, unsigned> sizes;
  vector<string> fields;
  std::map<string, unsigned> widths;
  unsigned dimension(Scala &s, const string &prefix) {
    auto key = s.next();
    if (key == "CSR") {
      s.expect(".");
      key += "." + s.id();
    }
    if (key.find_first_not_of("0123456789") == string::npos)
      return program_detail::integer(key);
    if (s.take(".getWidth"))
      return symbol(key).size();
    require(sizes.contains(prefix + key),
            "unknown IntCtrlSigs dimension " + key);
    return sizes.at(prefix + key);
  }
  const string &symbol(const string &key) const {
    auto i = symbols.find(key);
    require(i != symbols.end(), "unknown Rocket decode constant " + key);
    return i->second;
  }
  string pat(Scala &s, const string &prefix = "") {
    if (s.take("BitPat.dontCare(")) {
      auto n = dimension(s, prefix);
      s.expect(")");
      return string(n, '?');
    }
    if (s.take("BitPat(")) {
      auto x = pat(s, prefix);
      s.expect(")");
      return x;
    }
    if (s.take("true.B"))
      return "1";
    if (s.take("false.B"))
      return "0";
    auto key = s.next();
    if (key.starts_with("\"b") && key.ends_with("\"")) {
      auto value = key.substr(2, key.size() - 3);
      require(!value.empty() && value.find_first_not_of("01?") == string::npos,
              "invalid BitPat " + key);
      s.take(".U");
      return value;
    }
    if (key.find_first_not_of("0123456789") == string::npos) {
      unsigned x = program_detail::integer(key);
      s.expect(".U");
      unsigned w = std::max<unsigned>(1, std::bit_width(x));
      if (s.take("(")) {
        auto n = dimension(s, prefix);
        s.expect(".W)");
        require(n <= 32 && n >= w, "invalid decode literal width");
        w = n;
      }
      return std::bitset<32>(x).to_string().substr(32 - w);
    }
    if (key == "CSR") {
      s.expect(".");
      key += "." + s.id();
    }
    return symbol(prefix + key);
  }
  void constants(Scala &s, const string &prefix = "") {
    while (s.peek() == "val" || s.peek() == "def") {
      auto kind = s.next(), key = prefix + s.id();
      if (s.peek() == "(")
        return;
      s.expect("=");
      if (kind == "val")
        sizes[key] = program_detail::integer(s.next());
      else
        symbols[key] = pat(s, prefix);
      s.take(";");
    }
  }
  Control(const Tree &tree)
      : body(readSource(tree.rocket / "rocket/IDecode.scala")) {
    Scala ops(readSource(tree.rocket / "rocket/Consts.scala"));
    ops.seek("trait ScalarOpConstants{");
    constants(ops);
    ops.expect("}trait MemoryOpConstants{");
    constants(ops);
    Scala alu(readSource(tree.rocket / "rocket/ALU.scala"));
    alu.seek("object ALU{");
    constants(alu);
    Scala csr(readSource(tree.rocket / "rocket/CSR.scala"));
    csr.seek("object CSR{");
    constants(csr, "CSR.");
    body.seek("class IntCtrlSigs(implicit val p:Parameters)extends Bundle{");
    while (body.take("val")) {
      auto name = body.id();
      body.expect("=");
      unsigned width = 1;
      if (!body.take("Bool()")) {
        body.expect("Bits(");
        width = dimension(body, "");
        body.expect(".W)");
      }
      require(widths.emplace(name, width).second,
              "duplicate IntCtrlSigs field " + name);
      fields.push_back(name + ": " + bits(width));
    }
    body.expect("def default:List[BitPat]=");
  }
  Row row(Scala &s) {
    s.expect("List(");
    Row v;
    do {
      v.push_back(pat(s));
    } while (s.take(","));
    s.expect(")");
    return v;
  }
};
struct Constructor {
  string name;
  std::map<string, int> args;
};
// The operands of +: and ++: can be a Seq, an optional constructor, or a
// Scala if expression. Evaluate the condition first and only elaborate the
// branches retained by the feature flags.
struct Extensions {
  std::map<string, int> values;
  vector<Constructor> selected;
  int operand(Scala &s) {
    if (s.take("(")) {
      auto v = condition(s);
      s.expect(")");
      return v;
    }
    auto k = s.next();
    if (k.find_first_not_of("0123456789") == string::npos)
      return program_detail::integer(k);
    if (k == "coreParams" || k == "rocketParams" || k == "tile" ||
        k == "mulDivParams") {
      s.expect(".");
      if (k == "tile")
        s.expect("dcache.");
      k = s.id();
    }
    require(values.contains(k), "unknown decode feature " + k);
    return values.at(k);
  }
  bool condition(Scala &s) {
    auto v = operand(s);
    if (s.take("=="))
      v = v == operand(s);
    else if (s.take(">="))
      v = v >= operand(s);
    else if (s.take(">"))
      v = v > operand(s);
    if (s.take("&&")) {
      bool rhs = condition(s);
      return v && rhs;
    }
    return v;
  }
  void sequence(Scala &s, bool active) {
    if (s.take("new")) {
      Constructor cls{s.id(), {}};
      if (s.take("(")) {
        auto arg = condition(s);
        s.expect(")");
        cls.args["arg"] = arg;
      }
      if (active)
        selected.push_back(cls);
    } else if (s.take("if(")) {
      auto test = condition(s);
      s.expect(")");
      sequence(s, active && test);
      s.expect("else");
      sequence(s, active && !test);
    } else if (s.take("Seq(")) {
      do {
        sequence(s, active);
      } while (s.take(","));
      s.expect(")");
    } else if (!s.take("Nil")) {
      if (s.peek() == "(") {
        auto save = s;
        s.expect("(");
        unsigned depth = 1;
        while (depth) {
          auto tok = s.next();
          if (tok == "(")
            ++depth;
          else if (tok == ")")
            --depth;
        }
        bool option = s.peek() == ".";
        s = save;
        if (!option) {
          s.expect("(");
          sequence(s, active);
          s.expect(")");
        } else
          optional(s, active);
      } else
        optional(s, active);
    }
    if (s.take("++:") || s.take("+:"))
      sequence(s, active);
  }
  void optional(Scala &s, bool active) {
    auto flag = condition(s);
    s.expect(".option(");
    sequence(s, active && flag);
    s.expect(")");
    s.take(".toSeq");
  }
  Extensions(const Tree &t, const Value &tile) {
    auto &core = tile.at("core"), &fpu = core.at("fpu"),
         &mul = core.at("mulDiv"), &dc = tile.at("dcache");
    Scala base(readSource(t.rocket / "tile/Core.scala"));
    base.seek("def hasSupervisorMode:Boolean=useSupervisor||useVM");
    Scala cache(readSource(t.rocket / "rocket/HellaCache.scala"));
    cache.seek(
        "def flushOnFenceI=cfg.scratch.isEmpty && "
        "!node.edges.out(0).manager.managers.forall(m=>!m.supportsAcquireB || "
        "!m.executable || m.regionType>=RegionType.TRACKED || "
        "m.regionType<=RegionType.IDEMPOTENT)");
    cache.seek("def canSupportCFlushLine=!usingVM || "
               "cfg.blockBytes*cfg.nSets<=(1<<pgIdxBits)");
    // Boundary::requireManagers admits only a TRACKED coherent manager
    // and a second one without AcquireB. Both satisfy the forall above.
    bool vm = core.at("useVM").asBool();
    bool hasMul = mul.type == "MulDivParams", hasFP = fpu.type == "FPUParams";
    values = {
        {"xLen", core.at("xLen").asInt()},
        {"usingVM", vm},
        {"usingMulDiv", hasMul},
        {"mulUnroll", hasMul ? mul.at("mulUnroll").asInt() : 0},
        {"usingAtomics", core.at("useAtomics").asBool()},
        {"fLen", hasFP ? fpu.at("fLen").asInt() : 0},
        {"minFLen", hasFP ? fpu.at("minFLen").asInt() : 0},
        {"usingSupervisor", vm || core.at("useSupervisor").asBool()},
        {"usingHypervisor", vm && core.at("useHypervisor").asBool()},
        {"usingRoCC", false},
        {"usingVector", core.at("vector").type != "None"},
        {"flushOnFenceI", false},
        {"canSupportCFlushLine",
         !vm || dc.at("blockBytes").asInt() * dc.at("nSets").asInt() <= 4096}};
    for (string key : {"Debug", "NMI", "ConditionalZero"})
      values["using" + key] = core.at("use" + key).asBool();
    for (string key : {"haveCFlush", "haveCease", "useZba", "useZbb", "useZbs"})
      values[key] = core.at(key).asBool();
    Scala s(readSource(t.rocket / "rocket/RocketCore.scala"));
    s.seek("val pipelinedMul=");
    values["pipelinedMul"] = condition(s);
    s.expect("val decode_table={");
    sequence(s, true);
    s.expect("}flatMap(_.table)");
    s.seek("val id_ctrl=Wire(new IntCtrlSigs).decode(id_inst(0),decode_table)");
  }
};
struct IntDecoder : Control {
  Patterns instructions;
  Row defaults, signals;
  std::map<string, Row> table;
  vector<unsigned> columns;
  void extension(const Constructor &ctor) {
    auto s = body;
    auto saved = symbols;
    s.seek("class " + ctor.name);
    bool arg = false;
    if (ctor.args.contains("arg")) {
      s.expect("(");
      auto key = s.id();
      s.expect(":Boolean)");
      arg = ctor.args.at("arg");
      if (key == "pipelinedMul") {
        s.expect("(implicit val p:Parameters)extends DecodeConstants{");
        while (s.peek() == "val") {
          auto prev = s;
          s.expect("val");
          auto name = s.id();
          if (name == "table") {
            s = prev;
            break;
          }
          s.expect("=if(" + key + ")");
          auto a = pat(s);
          s.expect("else");
          auto b = pat(s);
          symbols[name] = arg ? a : b;
        }
      } else if (key == "flushDCache") {
        s.seek("private val(v,cmd)=if(flushDCache)(");
        auto a = pat(s);
        s.expect(",");
        auto b = pat(s);
        s.expect(")else(");
        auto x = pat(s);
        s.expect(",");
        auto y = pat(s);
        s.expect(")");
        symbols["v"] = arg ? a : x;
        symbols["cmd"] = arg ? b : y;
      } else {
        require(key == "supportsFlushLine",
                "unsupported IDecode constructor argument");
        s.seek("private def zapRs1(x:BitPat)=if(supportsFlushLine)x else "
               "BitPat(x.value.U)");
      }
    } else
      s.expect("(implicit val p:Parameters)extends DecodeConstants{");
    s.expect("val table:Array[(BitPat,List[BitPat])]=Array(");
    while (s.peek() != ")") {
      auto zap = s.take("zapRs1(");
      auto key = s.id();
      require(instructions.contains(key), "unknown instruction " + key);
      auto bits = instructions.at(key);
      if (zap) {
        s.expect(")");
        if (!arg)
          std::replace(bits.begin(), bits.end(), '?', '0');
      }
      s.expect("->");
      auto output = row(s);
      require(output.size() == defaults.size(), "invalid IDecode row " + key);
      for (size_t j = 0; j < columns.size(); j++)
        columns[j] = std::max<unsigned>(columns[j], output[j].size());
      require(table.emplace(bits, std::move(output)).second,
              "duplicate IDecode pattern " + key);
      if (!s.take(","))
        break;
    }
    s.expect(")}");
    symbols = std::move(saved);
  }
  string padded(const Row &v) const {
    string result;
    for (size_t j = 0; j < v.size(); ++j) {
      auto n = columns[j] - v[j].size();
      require(!n || v[j].find('?') == string::npos,
              "cannot pad don't-care BitPat");
      result += string(n, '0') + v[j];
    }
    return result;
  }
  IntDecoder(const Tree &t, const Value &tile)
      : Control(t), instructions(instructionPatterns(t)) {
    defaults = row(body);
    for (auto &v : defaults)
      columns.push_back(v.size());
    body.seek("val decoder=DecodeLogic(inst,default,table)val sigs=Seq(");
    do {
      signals.push_back(body.id());
    } while (body.take(","));
    body.expect(")sigs zip decoder map{case(s,d)=>s:=d}this}");
    require(signals.size() == columns.size(),
            "invalid IntCtrlSigs field count");
    Extensions chosen(t, tile);
    for (auto &ctor : chosen.selected)
      extension(ctor);
    Scala decoder(readSource(t.rocket / "rocket/Decode.scala"));
    decoder.seek("chisel3.util.experimental.decode.decoder(QMCMinimizer,addr,"
                 "TruthTable(mapping,default))");
    decoder.seek("val elementsGrouped=mappingIn.map(_._2).transpose");
    decoder.seek(
        "val elementIndices=elementWidths.scan(resultWidth-1){case(l,r)=>l-r}");
    decoder.seek(
        "val decoded=apply(addr,defaultsPadded.reduce(_ ## "
        "_),mappingInPadded.map{case(in,out)=>(in,out.reduce(_ ## _))})");
    decoder.seek("elementIndices.zip(elementIndices.tail).map{case(msb,lsb)=>"
                 "decoded(msb,lsb+1)}.toList");
  }
  void run(Module &m, const string &inst, const string &ctrl,
           vector<CsrProof> *proofs) {
    Patterns rows;
    for (auto &[key, row] : table)
      rows.emplace(key, padded(row));
    auto base = padded(defaults);
    require(!rows.empty() && !base.empty(), "empty Rocket decoder");
    std::map<string, unsigned> names;
    auto scope = ctrl + "_decoder";
    auto word = emitPLA(m, names, scope + "_decoded", inst, rows, base, proofs);
    unsigned from = base.size();
    for (size_t i = 0; i < columns.size(); i++) {
      require(columns[i] == widths.at(signals[i]),
              "IDecode width mismatch for " + signals[i]);
      m.def(scope + "_" + to_string(i), "bits(" + word + ", " +
                                            to_string(from - 1) + ", " +
                                            to_string(from - columns[i]) + ")");
      from -= columns[i];
    }
    for (size_t i = 0; i < signals.size(); i++)
      m.assign(ctrl + "." + signals[i], scope + "_" + to_string(i));
  }
};
} // namespace
void rocketDecodeTypes(Program &p, const Tree &t, const Value &tile) {
  require(tile.type == "RocketTileParams",
          "Rocket decode requires RocketTileParams");
  record(p, "IntCtrlSigs", Control(t).fields);
}
void rocketDecode(Module &m, const Tree &t, const Value &tile,
                  const string &inst, const string &ctrl,
                  vector<CsrProof> *proofs) {
  IntDecoder(t, tile).run(m, inst, ctrl, proofs);
}
} // namespace native::upstream
