// Scala Data constructors used at BOOM tile, frontend and execution boundaries.
// These declarations are evaluated before the hardware programs are linked.
// The argument and trait environments use source declarations where available
// and the CDE / Diplomacy configuration for inherited parameters.
#include "bundle_eval.h"

namespace native::upstream {
namespace {
using namespace elab;

Code scopeOf(Code code, string_view name, string_view kind = {}) {
  for (size_t i = 0; i + 1 < code.size(); ++i) {
    if ((code[i].text == "class" || code[i].text == "trait" ||
         code[i].text == "object") &&
        code[i + 1].text == name && (kind.empty() || code[i].text == kind)) {
      auto rest = code.subspan(i + 2);
      auto end = find(rest, "{");
      require(end < rest.size(), "missing Scala body: " + string(name));
      return rest[end].args;
    }
  }
  reject("missing Scala declaration " + string(name));
}

void bindWidths(Widths &env, Code body, std::initializer_list<string> names,
                string_view kind = "val") {
  for (auto &name : names) {
    try {
      env[name] = evalWidth(definition(body, name, kind), env);
    } catch (const std::exception &e) {
      reject("Scala width " + name + ": " + e.what());
    }
  }
}

void scalars(Widths &env, const Value &params, const string &prefix) {
  for (auto &[k, v] : params.fields) {
    if (v.type == "Int")
      env[prefix + k] = v.asInt();
    else if (v.type == "Boolean")
      env[prefix + k] = v.asBool();
  }
}

int literalWidth(Code rhs) {
  Reader r{rhs};
  if (r.take("BitPat")) {
    Reader arg{r.need("(")};
    auto text = arg.next().text;
    arg.done();
    r.done();
    require(text.starts_with("\"b") && text.ends_with("\""),
            "invalid BitPat width");
    return int(text.size()) - 3;
  }
  r.next();
  r.need(".");
  r.need("U");
  auto n = evalWidth(r.need("("), {});
  r.done();
  return n;
}

int maxCause(const Tree &tree) {
  // Causes.all is an ArrayBuffer populated by appending named constants.
  Source file(tree.rocket / "rocket/Instructions.scala");
  auto body = scopeOf(file.root, "Causes");
  Reader initializer{definition(body, "all")};
  auto statements = initializer.need("{");
  int largest = -1;
  while (!statements.empty()) {
    Reader append{statement(statements)};
    if (!append.take("res") || append.code.empty())
      continue;
    if (append.is("."))
      continue;
    if (!append.take("+=")) {
      append.need("+");
      append.need("=");
    }
    auto val = definition(body, append.next().text);
    append.done();
    string literal;
    for (auto &tok : val)
      literal += tok.text;
    size_t pos = 0;
    int n = std::stoi(literal, &pos, 0);
    require(pos == literal.size() && n >= 0, "nonconstant exception cause");
    largest = std::max(largest, n);
  }
  require(largest >= 0, "empty Causes.all");
  return largest;
}

// Resolve the numeric members inherited by BoomBundle. The expressions for
// ROB indexing, bank geometry and logical/physical register widths are taken
// from the same traits as their consumers.
Widths parameters(const Tree &tree, const Boundary &b, const Value &tile) {
  Widths env;
  auto &core = tile.at("core");
  for (auto &prefix : {"", "boomParams.", "coreParams."})
    scalars(env, core, prefix);
  scalars(env, core.at("fpu"), "");
  scalars(env, core.at("ftq"), "boomParams.ftq.");
  scalars(env, tile.at("icache"), "cacheParams.");
  env["icBlockBytes"] = env.at("cacheParams.blockBytes");
  env["fetchBytes"] = env.at("cacheParams.fetchBytes");
  env["paddrBits"] = int(b.addressBits);
  Source coreParams(tree.boom / "common/parameters.scala");
  env["tileParams.core.useVM"] = env.at("useVM");
  env["tileParams.core.useHypervisor"] = evalWidth(
      definition(scopeOf(coreParams.root, "BoomCoreParams"), "useHypervisor"),
      env);
  Source base(tree.rocket / "tile/BaseTile.scala");
  auto addr = scopeOf(base.root, "HasNonDiplomaticTileParameters");
  bindWidths(env, addr,
             {"pgIdxBits", "pgLevelBits", "maxSVAddrBits",
              "maxHypervisorExtraAddrBits", "usingVM", "usingHypervisor"},
             "def");
  auto extra = definition(addr, "hypervisorExtraAddrBits", "def");
  env["hypervisorExtraAddrBits"] = evalWidth(Reader{extra}.need("{"), env);
  bindWidths(env, addr, {"maxHVAddrBits"}, "def");
  require(env.at("usingVM"), "expected virtual memory on BOOM");
  env["vaddrBits"] = env.at("maxHVAddrBits");
  bindWidths(env, scopeOf(base.root, "HasTileParameters"),
             {"vpnBits", "vpnBitsExtended", "vaddrBitsExtended"}, "def");
  bindWidths(env,
             scopeOf(Source(tree.rocket / "tile/Core.scala").root,
                     "HasCoreParameters"),
             {"coreMaxAddrBits"}, "def");

  Source constants(tree.boom / "common/consts.scala");
  auto ops = scopeOf(constants.root, "ScalarOpConstants");
  bindWidths(
      env, ops,
      {"IQ_SZ", "BSRC_SZ", "CFI_SZ", "FC_SZ", "IQ_MEM", "IQ_ALU", "IQ_FP"});
  bindWidths(env, scopeOf(constants.root, "RISCVConstants"),
             {"LONGEST_IMM_SZ"});
  for (auto k : {"OP1_X", "OP2_X", "IS_N"})
    env[string(k) + ".getWidth"] = literalWidth(definition(ops, k));
  for (auto &issue : core.at("issueParams").items) {
    for (auto [iq, binding] : {std::pair{"IQ_MEM", "memIssueParam."},
                               std::pair{"IQ_ALU", "aluIssueParam."},
                               std::pair{"IQ_FP", "fpIssueParams."}})
      if (issue.at("iqType").asInt() == env.at(iq))
        scalars(env, issue, binding);
  }

  auto members = scopeOf(coreParams.root, "HasBoomCoreParameters");
  bindWidths(env, members,
             {"coreWidth",
              "numRobEntries",
              "numRxqEntries",
              "numLdqEntries",
              "numStqEntries",
              "maxBrCount",
              "ftqSz",
              "numIntPhysRegs",
              "numFpPhysRegs",
              "numImmPhysRegs",
              "aluWidth",
              "memWidth",
              "lsuWidth",
              "globalHistoryLength",
              "localHistoryLength",
              "bpdMaxMetaLength",
              "nRasEntries",
              "numRobRows",
              "robAddrSz",
              "logicalRegCount",
              "lregSz",
              "ipregSz",
              "fpregSz",
              "maxPregSz",
              "immPregSz",
              "ldqAddrSz",
              "stqAddrSz",
              "brTagSz"});
  bindWidths(env,
             scopeOf(Source(tree.boom / "ifu/frontend.scala").root,
                     "HasBoomFrontendParameters"),
             {"nBanks", "bankWidth"});
  env["M_SZ"] = evalWidth(
      definition(scopeOf(Source(tree.rocket / "rocket/Consts.scala").root,
                         "MemoryOpConstants"),
                 "M_SZ"),
      env);
  env["freechips.rocketchip.rocket.ALU.SZ_ALU_FN"] = evalWidth(
      definition(scopeOf(Source(tree.rocket / "rocket/ALU.scala").root, "ALU"),
                 "SZ_ALU_FN"),
      env);
  env["freechips.rocketchip.rocket.CSR.SZ"] = evalWidth(
      definition(scopeOf(Source(tree.rocket / "rocket/CSR.scala").root, "CSR"),
                 "SZ"),
      env);
  Source fpu(tree.rocket / "tile/FPU.scala");
  auto fp = scopeOf(fpu.root, "FPConstants");
  env["tile.FPConstants.FLAGS_SZ"] = evalWidth(definition(fp, "FLAGS_SZ"), env);
  env["freechips.rocketchip.tile.FPConstants.RM_SZ"] =
      evalWidth(definition(fp, "RM_SZ"), env);
  env["freechips.rocketchip.rocket.Causes.all.max"] = maxCause(tree);
  auto &icache = tile.at("icache");
  env["cacheParams.itimAddr.nonEmpty"] = icache.at("itimAddr").type != "None";
  Source ecc(tree.rocket / "util/ECC.scala");
  auto code = scopeOf(ecc.root, "Code", "object");
  auto detector = [&](const Value &setting) {
    string value = setting.type == "None" ? "none" : setting.asString();
    std::transform(value.begin(), value.end(), value.begin(),
                   [](unsigned char c) { return std::tolower(c); });
    for (size_t i = 0; i + 1 < code.size(); ++i) {
      if (code[i].text != "match")
        continue;
      Reader cases{code[i + 1].args};
      while (!cases.code.empty()) {
        auto pattern = statement(cases.code);
        Reader arm{pattern};
        arm.need("case");
        if (arm.next().text != "\"" + value + "\"")
          continue;
        arm.need("=>");
        arm.need("new");
        return evalWidth(definition(classBody(ecc.root, arm.next().text),
                                    "canDetect", "def"),
                         env);
      }
    }
    reject("unknown ICache error code " + value);
  };
  env["cacheParams.tagCode.canDetect"] = detector(icache.at("tagECC"));
  env["cacheParams.dataCode.canDetect"] = detector(icache.at("dataECC"));
  return env;
}

Widths defaults(Code decl) {
  Widths env;
  Reader args{decl};
  for (auto entry : split(args.need("("))) {
    auto eq = find(entry, "=");
    if (eq == entry.size())
      continue;
    auto key = entry.front().text;
    auto init = entry.subspan(eq + 1);
    if (init.size() == 2 && init[0].text == "Seq" && init[1].text == "(")
      env["params." + key + ".size"] = int(split(init[1].args).size());
    else
      env["params." + key] = evalWidth(init, env);
  }
  return env;
}

struct Bundles {
  const Tree &tree;
  Layout layout;
  std::map<string, Source> files;

  Bundles(Records &r, const Tree &tree, Widths env)
      : tree(tree), layout(r, std::move(env)) {
    layout.traits["HasBoomUOP"] = file("common/micro-op");
    layout.templates["FuncUnitReq"] =
        file("exu/execution-units/functional-unit");
    layout.templates["ExeUnitResp"] =
        file("exu/execution-units/execution-unit");
    auto flush = scopeOf(file("exu/rob"), "FlushTypes");
    Layout l(r);
    bindWidths(l.env, flush, {"SZ"}, "def");
    layout.aliases["FlushTypes"] = l.data(definition(flush, "apply", "def"));
  }
  Code file(const string &key) {
    return files.try_emplace(key, tree.boom / (key + ".scala"))
        .first->second.root;
  }
  void record(Code source, const string &name, const Widths &args = {},
              vector<string> anonymous = {}) {
    Layout instance = layout;
    for (auto &[k, v] : args)
      instance.env[k] = v;
    instance.anonymous = std::move(anonymous);
    instance.publish(name, instance.members(source, name, layout.traits));
    layout.instances = std::move(instance.instances);
  }
  void shared(const string &key, std::initializer_list<string> members) {
    auto src = file(key);
    for (auto &name : members)
      record(src, name);
  }
  void io(const string &key, const string &cls, vector<string> anonymous,
          std::initializer_list<string> bindings = {}) {
    auto body = classBody(file(key), cls);
    Layout instance = layout;
    instance.anonymous = std::move(anonymous);
    bindWidths(instance.env, body, bindings);
    instance.data(definition(body, "io"));
    layout.instances = std::move(instance.instances);
    require(instance.anonymous.empty(), "unused record binding for " + cls);
  }
  void predictor() {
    auto loop = classBody(file("ifu/bpd/loop"), "LoopBranchPredictorBank");
    Widths args;
    bindWidths(args, loop, {"tagSz"});
    record(loop, "LoopEntry", args);
    record(loop, "LoopMeta");

    for (auto bank : {"btb", "faubtb2", "tage"}) {
      auto source = file("ifu/bpd/" + string(bank));
      auto btb = string_view(bank) == "btb", tage = string_view(bank) == "tage";
      auto params = btb    ? "BoomBTBParams"
                    : tage ? "BoomTageParams"
                           : "BoomFA2MicroBTBParams";
      auto cls = btb    ? "BTBBranchPredictorBank"
                 : tage ? "TageBranchPredictorBank"
                        : "FA2MicroBTBBranchPredictorBank";
      auto body = classBody(source, cls);
      auto local = defaults(classDecl(source, params));
      local.insert(layout.env.begin(), layout.env.end());
      if (btb) {
        bindWidths(local, body, {"nSets", "nWays", "offsetSz", "tagSz"});
        for (auto &name : {"BTBPredictMeta", "BTBMeta", "BTBEntry"})
          record(body, name, local);
      } else if (tage) {
        bindWidths(local, body, {"tageNTables"});
        record(body, "TageMeta", local);
        record(source, "TageResp");
      } else {
        bindWidths(local, body, {"tagSz"});
        record(body, "MicroBTBMeta", local);
        record(body, "MicroBTBPredictMeta", local);
      }
    }
    shared("ifu/bpd/bim", {"BIMMeta"});
    shared("ifu/bpd/predictor",
           {"BranchPredictionBankUpdate", "BranchPrediction",
            "BranchPredictionBankResponse", "BranchPredictionBundle",
            "BranchPredictionUpdate", "BranchPredictionRequest"});
    io("ifu/bpd/local", "AbstractLocalBranchPredictorBank",
       {"Bundle_18", "Bundle_17"});
    io("ifu/bpd/predictor", "BranchPredictor", {"Bundle_20", "Bundle_19"});
  }
  void elaborate() {
    shared("common/micro-op", {"MicroOp"});
    // Do not structural-intern the instruction and data error channels:
    // the source definitions independently select optional ECC fields.
    Source icache(tree.rocket / "rocket/ICache.scala");
    record(icache.root, "ICacheErrors");
    predictor();
    shared("ifu/frontend", {"GlobalHistory", "FetchBundle", "BoomFrontendIO",
                            "BoomFrontendBundle"});
    shared("ifu/fetch-target-queue", {"FTQBundle", "FTQInfo"});
    shared("ifu/fetch-buffer", {"FetchBufferResp"});
    shared("exu/decode", {"BranchDecodeSignals"});
    shared(
        "exu/execution-units/functional-unit",
        {"BrResolutionInfo", "BrUpdateMasks", "BrUpdateInfo", "BrInfoBundle"});
    shared("exu/execution-units/execution-unit", {"Wakeup"});
    // Evaluate original construction sites to select each request and response
    // specialization, including recoded FP data. The same templates are
    // instantiated again by dependent FpPipeline and LSUCoreIO fields.
    auto exec = file("exu/execution-units/execution-unit");
    layout.data(definition(classBody(exec, "UniqueExeUnit"), "exe_int_req"));
    layout.data(definition(classBody(exec, "FPExeUnit"), "exe_fp_req"));
    io("exu/fp-pipeline", "FpPipeline", {"Bundle_73"},
       {"dispatchWidth", "numLlPorts", "numWakeupPorts"});
    shared("exu/rob", {"Exception", "CommitSignals", "CommitExceptionSignals"});
    auto rob = classBody(file("exu/rob"), "Rob");
    record(rob, "DebugRobBundle");
    record(rob, "RobCompactUop");
    shared("lsu/lsu", {"STQEntry", "LDQEntry", "LSUIO"});
    record(file("lsu/lsu"), "LSUCoreIO", {}, {"Bundle_104"});
  }
};
} // namespace

void boomTypes(Records &records, const Tree &tree, const Boundary &b,
               const Value &tile) {
  Bundles(records, tree, parameters(tree, b, tile)).elaborate();
}
} // namespace native::upstream
