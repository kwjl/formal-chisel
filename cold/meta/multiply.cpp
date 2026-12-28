#include "multiply.h"
#include "branch.h"
#include <bit>

namespace native::upstream {
namespace {
const string zero = "0.U(1.W)", one = "1.U(1.W)";
unsigned natural(Scala &s) {
  auto v = s.next();
  require(v.size() <= 5 && v.find_first_not_of("0123456789") == string::npos,
          "expected nonnegative Int, got " + v);
  return std::stoul(v);
}
string uint(unsigned n) {
  return to_string(n) + ".U(" +
         to_string(std::max<unsigned>(1, std::bit_width(n))) + ".W)";
}
string slice(const string &src, unsigned hi, unsigned lo) {
  return "bits(" + src + ", " + to_string(hi) + ", " + to_string(lo) + ")";
}

void divider(Program &p, const Tree &tree, Scala &units, Scala &exe) {
  exe.seek("val div = Module(new DivUnit(xLen))");
  units.seek("abstract class FunctionalUnit");
  units.seek("val io = IO(new Bundle");
  units.expect("{ val kill = Input(Bool()) val req = Flipped(new "
               "DecoupledIO(new FuncUnitReq(dataWidth)))"
               " val resp = (new DecoupledIO(new ExeUnitResp(dataWidth)))"
               " val brupdate = Input(new BrUpdateInfo())"
               " val fcsr_rm = if(needsFcsr) "
               "Input(UInt(tile.FPConstants.RM_SZ.W)) else null"
               " val brinfo = if(isAluUnit) Output(Valid(new "
               "BrResolutionInfo)) else null })");
  record(p, "DivUnit_IO",
         {"flip kill: U1", "flip req: DecoupledIO_FuncUnitReq",
          "resp: DecoupledIO_ExeUnitResp_2", "flip brupdate: BrUpdateInfo"});
  auto defaults = units;
  units.seek("class DivUnit(dataWidth:Int)(implicit p:Parameters) extends "
             "FunctionalUnit(dataWidth=dataWidth){");
  functionalStatements(p, tree, "DivUnit", defaults, units);
}

// Cover the two input bits of the Rocket MUL family, sharing implicants
// across the three outputs. Don't-cares permit growth of a product, but
// a previously covered don't-care must not create a second overlapping term.
struct Term {
  string pattern;
  unsigned outputs = 0;
};
vector<Term> cover(const vector<string> &table) {
  vector<Term> terms;
  for (unsigned out = 0; out < 3; ++out) {
    unsigned used = 0, yes = 0, no = 0;
    for (unsigned row = 0; row < 4; ++row) {
      char bit = table.at(row).at(2 - out);
      if (bit == 'Y')
        yes |= 1u << row;
      if (bit == 'N')
        no |= 1u << row;
    }
    require(yes && no, "unsupported constant multiplier decoder output");
    for (unsigned row = 0; row < 4; ++row) {
      if (!((yes & ~used) & (1u << row)))
        continue;
      unsigned group = 1u << row;
      string pat{char('0' + (row >> 1)), char('0' + (row & 1))};
      for (unsigned i = 0; i < 2; ++i) {
        auto next = group;
        for (unsigned j = 0; j < 4; ++j)
          if (group & (1u << j))
            next |= 1u << (j ^ (1u << i));
        if (next & (no | (used & ~yes)))
          continue;
        group = next;
        pat[1 - i] = '?';
      }
      used |= group;
      auto it = std::find_if(terms.begin(), terms.end(),
                             [&](const Term &t) { return t.pattern == pat; });
      if (it == terms.end())
        terms.push_back({pat, 1u << out});
      else
        it->outputs |= 1u << out;
    }
    require((used & no) == 0 && (used & yes) == yes,
            "invalid multiplier decode cover");
  }
  std::stable_partition(terms.begin(), terms.end(), [](const Term &t) {
    return t.pattern.find('?') != string::npos;
  });
  return terms;
}

void decode(Module &m, Scala &s, const Tree &tree) {
  Scala alu(readSource(tree.rocket / "rocket/ALU.scala"));
  alu.seek("object ALU { val SZ_ALU_FN = 5");
  std::map<string, unsigned> values;
  alu.seek("def FN_X = BitPat(\"b?????\")");
  for (unsigned i = 0; i < 4; ++i) {
    alu.expect("def");
    auto name = alu.id();
    alu.expect("=");
    values[name] = natural(alu);
    alu.expect(".U");
  }
  alu.seek("def FN_MUL =");
  values["FN_MUL"] = values.at(alu.id());
  for (unsigned i = 0; i < 3; ++i) {
    alu.expect("def");
    auto name = alu.id();
    alu.expect("=");
    values[name] = values.at(alu.id());
  }
  s.expect("val decode = List(");
  vector<string> table(4);
  do {
    auto opcode = values.at(s.id());
    require(opcode < 4 && table[opcode].empty(),
            "invalid multiply instruction encoding");
    s.expect("-> List(");
    do {
      auto flag = s.id();
      require(flag == "Y" || flag == "N" || flag == "X",
              "unsupported DecodeLogic value");
      table[opcode] += flag;
    } while (s.take(","));
    require(table[opcode].size() == 3, "expected three multiplier controls");
    s.expect(")");
  } while (s.take(","));
  s.expect(") val cmdHi :: lhsSigned :: rhsSigned :: Nil = "
           "DecodeLogic(in.bits.fn,List(X,X,X),decode).map(_.asBool)");
  for (auto &row : table)
    require(!row.empty(), "incomplete multiplier decode");
  auto terms = cover(table);
  m.def("decoded_plaInput", "Wire(U2)");
  m.def("decoded_invInputs", "not(decoded_plaInput)");
  m.def("decoded", "Wire(U3)");
  vector<vector<string>> input(3);
  for (unsigned i = 0; i < terms.size(); ++i) {
    auto name = "decoded_andMatrixOutputs_" + to_string(i) + "_2";
    m.def(name, "product(decoded_plaInput, decoded_invInputs, \"" +
                    terms[i].pattern + "\")");
    for (unsigned j = 0; j < 3; ++j)
      if (terms[i].outputs & (1u << j))
        input[j].push_back(name);
  }
  auto pack = [&](const string &dst, const vector<string> &x) {
    m.def(dst + "_hi", "cat(" + x[2] + ", " + x[1] + ")");
    m.def(dst, "cat(" + dst + "_hi, " + x[0] + ")");
  };
  vector<string> outputs;
  unsigned counter = 0;
  auto temp = [&](const string &rhs) {
    auto id = numbered("_decoded_orMatrixOutputs_T", counter++);
    m.def(id, rhs);
    return id;
  };
  for (auto &group : input) {
    require(!group.empty() && group.size() <= 2,
            "unsupported multiplier PLA fan-in");
    auto term = group.front();
    if (group.size() == 2)
      term = temp("cat(" + term + ", " + group.back() + ")");
    outputs.push_back(temp("orr(" + term + ")"));
  }
  pack("decoded_orMatrixOutputs", outputs);
  for (unsigned i = 0; i < 3; ++i) {
    outputs[i] = numbered("_decoded_invMatrixOutputs_T", i);
    m.def(outputs[i], slice("decoded_orMatrixOutputs", i, i));
  }
  pack("decoded_invMatrixOutputs", outputs);
  m.assign("decoded", "decoded_invMatrixOutputs");
  m.assign("decoded_plaInput", "in.bits.fn");
  for (unsigned i = 0; i < 3; ++i)
    m.def(numbered("_T", i), slice("decoded", 2 - i, 2 - i));
  unsigned i = 0;
  for (auto id : {"cmdHi", "lhsSigned", "rhsSigned"})
    m.def(id, slice(numbered("_T", i++), 0, 0));
}

// chisel3.util.Pipe with a valid register and enable-gated data each cycle.
string pipe(Module &m, string name, string valid, string data,
            const string &type, unsigned delay, bool named) {
  string prefix = name;
  for (unsigned i = 0; i < delay; ++i) {
    prefix += "_pipe";
    m.def(prefix + "_v", "RegInit(U1, clock, reset, " + zero + ")");
    m.assign(prefix + "_v", valid);
    m.def(prefix + "_b", "Reg(" + type + ", clock)");
    m.emit("when (" + valid + ") {");
    m.assign(prefix + "_b", data);
    m.emit("}");
    valid = prefix + "_v";
    data = prefix + "_b";
  }
  if (!named)
    name = prefix + "_out";
  m.def(name, "Wire(Valid_" + type + ")");
  m.assign(name + ".valid", valid);
  m.assign(name + ".bits", data);
  return name;
}

void multiplier(Program &p, const Tree &tree, unsigned width,
                unsigned latency) {
  require(latency >= 1 && latency <= 256, "unsupported multiplier latency");
  Scala s(readSource(tree.rocket / "rocket/Multiplier.scala"));
  s.seek("class PipelinedMultiplier(width:Int,latency:Int,nXpr:Int=32) extends "
         "Module {"
         "val io = IO(new Bundle { val req = Flipped(Valid(new "
         "MultiplierReq(width,log2Ceil(nXpr))))"
         "val resp = Valid(new MultiplierResp(width,log2Ceil(nXpr))) })");
  record(p, "PipelinedMultiplier_IO",
         {"flip req: Valid_MultiplierReq", "resp: Valid_MultiplierResp"});
  Module m(p, "PipelinedMultiplier", "PipelinedMultiplier", "io",
           "PipelinedMultiplier_IO");
  s.expect("val in = Pipe(io.req)");
  pipe(m, "in", "io.req.valid", "io.req.bits", "MultiplierReq", 1, true);
  decode(m, s, tree);
  s.expect("val cmdHalf = (width >");
  auto cutoff = natural(s);
  s.expect(").B && in.bits.dw === DW_32");
  Scala constants(readSource(tree.rocket / "rocket/Consts.scala"));
  constants.seek("def DW_32 =");
  bool dw = constants.take("true.B");
  if (!dw)
    constants.expect("false.B");
  m.def("_cmdHalf_T", "eq(in.bits.dw, " + (dw ? one : zero) + ")");
  m.def("cmdHalf", "and(" + (width > cutoff ? one : zero) + ", _cmdHalf_T)");
  for (string side : {"lhs", "rhs"}) {
    s.expect("val " + side + " = Cat(");
    auto control = s.id();
    require(control == "lhsSigned" || control == "rhsSigned",
            "expected sign control");
    s.expect("&&");
    auto operand = s.ref();
    require(operand == "in.bits.in1" || operand == "in.bits.in2",
            "unknown multiplier operand");
    s.expect("(width-1)," + operand + ").asSInt");
    auto tmp = "_" + side + "_T";
    m.def(tmp, slice(operand, width - 1, width - 1));
    m.def(tmp + "_1", "and(" + control + ", " + tmp + ")");
    m.def(tmp + "_2", "cat(" + tmp + "_1, " + operand + ")");
    m.def(side, "asSInt(" + tmp + "_2)");
  }
  s.expect("val prod = lhs * rhs val muxed = Mux(cmdHi,prod(2*width-1,width),"
           "Mux(cmdHalf,prod(width/2-1,0).sextTo(width),prod(width-1,0)))");
  m.def("prod", "mul(lhs, rhs)");
  auto half = width / 2;
  m.def("_muxed_T", slice("prod", width * 2 - 1, width));
  m.def("_muxed_T_1", slice("prod", half - 1, 0));
  m.def("_muxed_T_2", slice("_muxed_T_1", half - 1, half - 1));
  string suffix = ".U(" + to_string(half) + ".W)";
  m.def("_muxed_T_3", "mux(_muxed_T_2, " + to_string((1ull << half) - 1) +
                          suffix + ", 0" + suffix + ")");
  m.def("_muxed_T_4", "cat(_muxed_T_3, _muxed_T_1)");
  m.def("_muxed_T_5", slice("prod", width - 1, 0));
  m.def("_muxed_T_6", "mux(cmdHalf, _muxed_T_4, _muxed_T_5)");
  m.def("muxed", "mux(cmdHi, _muxed_T, _muxed_T_6)");
  s.expect("val resp = Pipe(in,latency-1)");
  pipe(m, "resp", "in.valid", "in.bits", "MultiplierReq", latency - 1, true);
  for (unsigned j = 0; j < 2; ++j) {
    auto dst = s.ref();
    s.expect(":=");
    m.assign(dst, s.ref());
  }
  while (!s.take("}")) {
    auto dst = s.ref();
    s.expect(":= Pipe(");
    auto valid = s.ref();
    s.expect(",");
    auto data = s.id();
    s.expect(",latency-1).bits");
    auto id = dst;
    std::replace(id.begin(), id.end(), '.', '_');
    require(data == "muxed" || data == "prod", "unknown multiplier value");
    string type = data == "prod" ? "S" + to_string(2 * width + 2) : bits(width);
    auto out = pipe(m, id, valid, data, type, latency - 1, false) + ".bits";
    if (s.take(".asUInt")) {
      auto tmp = "_" + id + "_T";
      m.def(tmp, "asUInt(" + out + ")");
      out = tmp;
    }
    m.assign(dst, out);
  }
  expandPLA(m.cls.body);
}

// The Scala vars here are expressions, not registers: each lane uses the
// preceding lane's allocation and commit masks.
void masks(Program &p, const Tree &tree, const Value &core) {
  Scala call(readSource(tree.boom / "exu/core.scala"));
  call.seek("val dec_brmask_logic = Module(new "
            "BranchMaskGenerationLogic(coreWidth))");
  Scala params(readSource(tree.boom / "common/parameters.scala"));
  params.seek("val coreWidth = decodeWidth");
  params.seek("val brTagSz = log2Ceil(maxBrCount)");
  unsigned lanes = core.at("decodeWidth").asInt(),
           branches = core.at("maxBrCount").asInt();
  require(lanes && lanes <= 32 && branches > 1 && branches <= 256,
          "unsupported branch tag dimensions");
  auto tag = bits(std::bit_width(branches - 1)), mask = bits(branches);
  auto masksType = "Vec(" + to_string(lanes) + ", " + mask + ")";
  Scala s(readSource(tree.boom / "exu/decode.scala"));
  s.seek("class BranchMaskGenerationLogic(val pl_width:Int)(implicit "
         "p:Parameters) extends BoomModule {"
         "val io = IO(new Bundle { val is_branch = Input(Vec(pl_width,Bool()))"
         "val will_fire = Input(Vec(pl_width,Bool())) val br_tag = "
         "Output(Vec(pl_width,UInt(brTagSz.W)))"
         "val br_mask = Output(Vec(pl_width,UInt(maxBrCount.W))) val is_full = "
         "Output(Vec(pl_width,Bool()))"
         "val brupdate = Input(new BrUpdateInfo()) val flush_pipeline = "
         "Input(Bool())"
         "val debug_branch_mask = Output(UInt(maxBrCount.W)) })");
  string name = "BranchMaskGenerationLogic";
  record(p, name + "_IO",
         {"flip is_branch: " + vec(lanes), "flip will_fire: " + vec(lanes),
          "br_tag: Vec(" + to_string(lanes) + ", " + tag + ")",
          "br_mask: " + masksType, "is_full: " + vec(lanes),
          "flip brupdate: BrUpdateInfo", "flip flush_pipeline: U1",
          "debug_branch_mask: " + mask});
  Module m(p, name, name, "io", name + "_IO");
  s.expect("val branch_mask = RegInit(0.U(maxBrCount.W)) var allocate_mask = "
           "branch_mask"
           " val tag_masks = Wire(Vec(pl_width,UInt(maxBrCount.W)))");
  auto cleared = "0.U(" + to_string(branches) + ".W)";
  m.def("branch_mask", "RegInit(" + mask + ", clock, reset, " + cleared + ")");
  m.def("tag_masks", "Wire(" + masksType + ")");
  auto gate = [&]() {
    auto path = s.ref();
    s.expect("(w)");
    require(path == "io.is_branch" || path == "io.will_fire",
            "invalid decode condition");
    return path;
  };
  s.expect("for(w <- 0 until pl_width){ io.is_full(w) := (allocate_mask === "
           "~(0.U(maxBrCount.W))) &&");
  auto full = gate();
  s.expect("val new_br_tag = Wire(UInt(brTagSz.W)) new_br_tag := 0.U "
           "tag_masks(w) := 0.U "
           "for(i <- maxBrCount-1 to 0 by -1) { when(~allocate_mask(i)) {"
           "new_br_tag := i.U tag_masks(w) := (");
  auto bit = uint(natural(s));
  s.expect(".U << i.U) } } io.br_tag(w) := new_br_tag allocate_mask = Mux(");
  auto reserve = gate();
  s.expect(
      ", tag_masks(w) | allocate_mask, allocate_mask) }"
      "var curr_mask = branch_mask for(w <- 0 until pl_width){"
      "io.br_mask(w) := GetNewBrMask(io.brupdate,curr_mask) curr_mask = Mux(");
  auto fire = gate();
  s.expect(",tag_masks(w) | curr_mask,curr_mask) }");
  unsigned next = 0;
  auto temp = [&](const string &expr) {
    auto id = numbered("_T", next++);
    m.def(id, expr);
    return id;
  };
  auto accumulate = [&](unsigned w, const string &test, const string &prev) {
    auto bits = temp("or(" + index("tag_masks", w) + ", " + prev + ")");
    return temp("mux(" + index(test, w) + ", " + bits + ", " + prev + ")");
  };
  string alloc = "branch_mask";
  for (unsigned w = 0; w < lanes; ++w) {
    auto suffix = to_string(w), test = "_io_is_full_" + suffix + "_T";
    m.def(test, "not(" + cleared + ")");
    m.def(test + "_1", "eq(" + alloc + ", " + test + ")");
    m.def(test + "_2", "and(" + test + "_1, " + index(full, w) + ")");
    m.assign(index("io.is_full", w), test + "_2");
    auto tagId = numbered("new_br_tag", w), tags = index("tag_masks", w);
    m.def(tagId, "Wire(" + tag + ")");
    m.assign(tagId, zero);
    m.assign(tags, zero);
    for (unsigned i = branches; i-- > 0;) {
      auto occupied = temp(slice(alloc, i, i));
      auto free = temp("not(" + occupied + ")");
      m.emit("when (" + free + ") {");
      m.assign(tagId, uint(i));
      auto shifted = numbered("_tag_masks_" + suffix + "_T", branches - 1 - i);
      m.def(shifted, "dshl(" + bit + ", " + uint(i) + ")");
      m.assign(tags, shifted);
      m.emit("}");
    }
    m.assign(index("io.br_tag", w), tagId);
    alloc = accumulate(w, reserve, alloc);
  }
  Scala util(readSource(tree.boom / "util/util.scala"));
  util.seek("object GetNewBrMask");
  util.seek("return br_mask & ~brupdate.b1.");
  auto resolve = "io.brupdate.b1." + util.id();
  util.expect("}");
  auto update = [&](const string &id, const string &curr) {
    m.def(id, "not(" + resolve + ")");
    m.def(id + "_1", "and(" + curr + ", " + id + ")");
    return id + "_1";
  };
  string current = "branch_mask";
  for (unsigned w = 0; w < lanes; ++w) {
    m.assign(index("io.br_mask", w),
             update("_io_br_mask_" + to_string(w) + "_T", current));
    current = accumulate(w, fire, current);
  }
  s.expect("when(io.flush_pipeline){ branch_mask := 0.U } .otherwise { val "
           "mask = Mux(");
  auto mispredict = s.ref();
  s.expect(",");
  auto recovery = s.ref();
  s.expect(",~(0.U(maxBrCount.W))) branch_mask := "
           "GetNewBrMask(io.brupdate,curr_mask) & mask }"
           "io.debug_branch_mask := branch_mask }");
  m.emit("when (io.flush_pipeline) {");
  m.assign("branch_mask", zero);
  m.emit("} else {");
  m.def("_mask_T", "not(" + cleared + ")");
  m.def("mask", "mux(" + mispredict + ", " + recovery + ", _mask_T)");
  auto pending = update("_branch_mask_T", current);
  m.def("_branch_mask_T_2", "and(" + pending + ", mask)");
  m.assign("branch_mask", "_branch_mask_T_2");
  m.emit("}");
  m.assign("io.debug_branch_mask", "branch_mask");
}
} // namespace
void buildPipelinedMultiplier(Program &p, const Tree &tree, unsigned width,
                              unsigned latency) {
  multiplier(p, tree, width, latency);
}
void multiplyClasses(std::set<string> &keys, const Boundary &) {
  keys.insert({"PipelinedMultiplier", "DivUnit", "BranchMaskGenerationLogic"});
}
void buildMultiply(Program &p, const Tree &tree, const Boundary &,
                   const Value &tile) {
  auto dir = tree.boom / "exu/execution-units";
  Scala exe(readSource(dir / "execution-unit.scala"));
  Scala units(readSource(dir / "functional-unit.scala"));
  const auto &core = tile.at("core");
  unsigned width = core.at("xLen").asInt();
  require(width == 64, "linked multiplier and divider require RV64");
  exe.seek("imul = Module(new PipelinedMulUnit(imulLatency,xLen))");
  if (tree.boom.filename() != "v3")
    divider(p, tree, units, exe);
  units.seek("class PipelinedMulUnit(numStages:Int,dataWidth:Int)");
  units.seek("val imul = Module(new PipelinedMultiplier(xLen,numStages))");
  multiplier(p, tree, width, core.at("imulLatency").asInt());
  masks(p, tree, core);
}
} // namespace native::upstream
