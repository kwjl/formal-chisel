#include "generator.h"
#include <bit>

namespace native::upstream {
// Evaluate the parameterized IO declaration in the inherited predictor bank.
// The aggregate leaf types are provided by the linked datapath.
string bankIO(Program &p, Scala &src, const std::map<string, int> &widths) {
  src.seek("val io = IO(new Bundle {");
  vector<string> fields;
  while (src.take("val")) {
    auto name = src.id();
    src.expect("=");
    bool flip = src.take("Input");
    if (!flip)
      src.expect("Output");
    src.expect("(");
    string ty;
    if (src.take("Bool()"))
      ty = "U1";
    else if (src.take("UInt(")) {
      auto value = src.id();
      require(widths.contains(value), "unknown predictor width " + value);
      ty = bits(widths.at(value));
      src.expect(".W)");
    } else if (src.take("Vec(")) {
      auto n = widths.at(src.id());
      src.expect(", new");
      ty = "Vec(" + to_string(n) + ", " + src.id() + ")";
      src.expect(")");
    } else if (src.take("Valid(new")) {
      ty = "Valid_" + src.id();
      src.expect(")");
    } else {
      src.expect("new");
      ty = src.id();
    }
    src.expect(")");
    fields.push_back((flip ? "flip " : "") + name + ": " + ty);
  }
  src.expect("})");
  if (!p.bundles.contains("PredictorIO"))
    record(p, "PredictorIO", fields);
  return "PredictorIO";
}

// Execute inherited val declarations in source order. RegNext retains Bool
// and aggregate types. Other integral register widths are inferred by CIRCT.
void bankBase(Module &m, Scala &src, unsigned fetchBytes, unsigned bankBytes) {
  std::map<string, string> aliases,
      types = {{"io.f0_valid", "U1"},
               {"io.update.valid", "U1"},
               {"io.update", "Valid_BranchPredictionBankUpdate"}};
  auto ref = [&]() {
    auto name = src.ref();
    auto root = name.substr(0, name.find('.'));
    return aliases.contains(root) ? aliases.at(root) + name.substr(root.size())
                                  : name;
  };
  src.expect("io.resp := io.resp_in(0) io.f3_meta := 0.U");
  m.assign("io.resp", "io.resp_in[0]");
  m.assign("io.f3_meta", "0.U(1.W)");
  while (!src.take("}")) {
    bool declaration = src.take("val");
    auto dst = src.ref();
    src.expect(declaration ? "=" : ":=");
    if (src.take("RegNext(")) {
      auto operand = ref();
      src.expect(")");
      auto type = types.contains(operand) ? types.at(operand) : "U";
      types[dst] = type;
      m.def(dst, "Reg(" + type + ", clock)");
      if (type == "Valid_BranchPredictionBankUpdate")
        m.connect(type, dst, operand);
      else
        m.assign(dst, operand);
    } else if (src.take("fetchIdx(")) {
      auto input = ref();
      src.expect(")");
      m.def(dst, "shr(" + input + ", " +
                     to_string(std::bit_width(fetchBytes - 1)) + ")");
    } else if (src.take("bankAlign(")) {
      auto input = ref();
      src.expect(")");
      auto tmp = "_" + dst + "_T";
      std::replace(tmp.begin(), tmp.end(), '.', '_');
      auto mask = bankBytes - 1;
      m.def(tmp, "not(" + input + ")");
      m.def(tmp + "_1", "or(" + tmp + ", " + to_string(mask) + ".U(" +
                            to_string(std::bit_width(mask)) + ".W))");
      auto result = declaration ? dst : tmp + "_2";
      m.def(result, "not(" + tmp + "_1)");
      if (!declaration)
        m.assign(dst, result);
    } else if (declaration)
      aliases[dst] = ref();
    else
      m.assign(dst, ref());
  }
}

namespace {
int metaSize(const Tree &tree, const Program &p, const string &bank) {
  // Read the override in the component and resolve getWidth against the
  // actual bound wire type. The metadata storage can be nested Vec/Bundle.
  static const std::map<string, string> sources = {
      {"LoopBranchPredictorBank", "loop"},
      {"TageBranchPredictorBank", "tage"},
      {"BIMBranchPredictorBank", "bim"},
      {"BTBBranchPredictorBank", "btb"},
      {"FAMicroBTBBranchPredictorBank", "faubtb"},
      {"FA2MicroBTBBranchPredictorBank", "faubtb2"}};
  require(sources.contains(bank), "unsupported predictor bank " + bank);
  Scala src(readSource(tree.boom / "ifu/bpd" / (sources.at(bank) + ".scala")));
  src.seek("class " + bank);
  src.seek("override val metaSz =");
  auto signal = src.id();
  src.expect(".asUInt.getWidth");
  const string prefix = "val " + signal + " = Wire(";
  for (auto &stmt : p.classes.at(bank).body) {
    if (!stmt.starts_with(prefix))
      continue;
    auto type = program_detail::inside(stmt, prefix, ')');
    auto w = parseType(type, p.bundles).width;
    require(w >= 0, "unresolved metadata width for " + signal);
    return int(w);
  }
  throw std::runtime_error("missing metadata wire " + bank + "." + signal);
}
} // namespace

void buildPredictor(Program &p, const Tree &tree, const Value &core,
                    int addressWidth) {
  Scala base(readSource(tree.boom / "ifu/bpd/predictor.scala"));
  base.seek("abstract class BranchPredictorBank");
  base.seek("def nInputs =");
  int inputs = program_detail::integer(base.next());
  int fetch = core.at("fetchWidth").asInt();
  int maxMeta = core.at("bpdMaxMetaLength").asInt();
  int bytes = fetch * 2;
  int banks = bytes <= 8 ? 1 : 2;
  string io =
      bankIO(p, base,
             {{"nInputs", inputs},
              {"vaddrBitsExtended", addressWidth},
              {"bankWidth", fetch / banks},
              {"bpdMaxMetaLength", maxMeta},
              {"globalHistoryLength", core.at("globalHistoryLength").asInt()},
              {"localHistoryLength", core.at("localHistoryLength").asInt()}});
  string name = "ComposedBranchPredictorBank";
  Module m(p, name, name, "io", io);
  bankBase(m, base, bytes, bytes / banks);

  Scala src(readSource(tree.boom / "ifu/bpd/composer.scala"));
  src.seek("class " + name);
  src.seek("val (components, resp) = getBPDComponents(io.resp_in(0), p)");
  const auto &pred = core.at("branchPredictor");
  std::map<string, int> widths;
  for (auto &bank : pred.at("banks").items) {
    auto id = bank.at("instance").asString();
    require(bank.at("args").items.empty(),
            "unsupported predictor bank specialization " + bank.type);
    require(widths.emplace(id, metaSize(tree, p, bank.type)).second,
            "duplicate predictor bank");
    m.instantiate(id, bank.type);
  }
  vector<string> order;
  for (auto &bank : pred.at("order").items) {
    order.push_back(bank.asString());
    if (pred.at("invalidate").asBool())
      m.emit("invalidate(" + io + ", " + order.back() + ".io)");
  }
  for (auto &connection : pred.at("connections").items) {
    auto port = connection.at("port").asInt();
    require(port >= 0 && port < inputs, "predictor port outside declared Vec");
    auto out = connection.at("src").asString();
    m.connect("BranchPredictionBankResponse",
              index(connection.at("dst").asString() + ".io.resp_in", port),
              out == "resp_in" ? "io.resp_in[0]" : out + ".io.resp");
  }
  src.expect("io.resp := resp var metas = 0.U(1.W) var meta_sz = 0 for (c <- "
             "components) {");
  m.assign("io.resp", pred.at("output").asString() + ".io.resp");
  vector<std::pair<string, string>> copies;
  while (src.take("c.io.")) {
    auto field = src.id();
    src.expect(":=");
    copies.emplace_back(field, src.ref());
  }
  src.expect("if (c.metaSz > 0) { metas = (metas << c.metaSz) | "
             "c.io.f3_meta(c.metaSz-1,0) } meta_sz = meta_sz + c.metaSz }");
  string packed = "0.U(1.W)";
  unsigned temp = 0;
  int total = 0;
  auto val = [&](const string &rhs) {
    string id = numbered("_T", temp++);
    m.def(id, rhs);
    return id;
  };
  for (const auto &id : order) {
    for (auto &[field, operand] : copies)
      m.assign(id + ".io." + field, operand);
    auto width = widths.at(id);
    if (!width)
      continue;
    auto upper = val("shl(" + packed + ", " + to_string(width) + ")");
    auto lower =
        val("bits(" + id + ".io.f3_meta, " + to_string(width - 1) + ", 0)");
    packed = val("or(" + upper + ", " + lower + ")");
    total += width;
  }
  src.expect("require(meta_sz < bpdMaxMetaLength) io.f3_meta := metas");
  require(total < maxMeta,
          "branch predictor metadata overflows bpdMaxMetaLength");
  m.assign("io.f3_meta", packed);
  src.expect(
      "var update_meta = io.update.bits.meta for (c <- components.reverse) { "
      "c.io.update := io.update c.io.update.bits.meta := update_meta "
      "update_meta = update_meta >> c.metaSz }");
  string update = "io.update.bits.meta";
  for (auto it = order.rbegin(); it != order.rend(); ++it) {
    m.connect("Valid_BranchPredictionBankUpdate", *it + ".io.update",
              "io.update");
    m.assign(*it + ".io.update.bits.meta", update);
    update = val("shr(" + update + ", " + to_string(widths.at(*it)) + ")");
  }
  src.expect("val mems = components.map(_.mems).flatten }");
}
} // namespace native::upstream
