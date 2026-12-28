// Dispatch uses the shared Scala interpreter. The ALU issue bank links
// the separately generated inner issue queues.
#include "issue.h"
#include "regfile.h"

namespace native::upstream {
namespace {
using namespace elab;

Val issueParams(const Value &core) {
  Val list(Val::List);
  for (auto &v : core.at("issueParams").items) {
    Val item(Val::Product, v.type);
    for (string id : {"dispatchWidth", "issueWidth", "iqType", "numEntries"})
      item.fields[id] = v.at(id).asInt();
    if (v.fields.contains("numSlowEntries")) {
      item.fields["numSlowEntries"] = v.at("numSlowEntries").asInt();
      for (string id : {"useMatrixIssue", "useFullIssueSel"})
        item.fields[id] = int(v.at(id).asBool());
    }
    list.seq.push_back(item);
  }
  return list;
}

string portType(Eval &e, Code rhs, bool &flip) {
  Reader r{rhs};
  if (r.take("Input") || r.take("Flipped") || r.take("Output")) {
    flip = rhs[0].text != "Output";
    auto t = portType(e, r.need("("), flip);
    r.done();
    return t;
  }
  if (r.take("Vec")) {
    auto args = split(r.need("("));
    r.done();
    if (args.size() != 2)
      reject("expected Vec size and data");
    auto count = e.expr(args[0]).count();
    auto elem = portType(e, args[1], flip);
    return "Vec(" + to_string(count) + ", " + elem + ")";
  }
  auto t = e.expr(rhs);
  if (t.kind != Val::Type)
    reject("expected Data in IO");
  return t.name;
}

void interface(Eval &e, const string &name, Code fields) {
  vector<string> decl;
  while (!fields.empty()) {
    Reader field{statement(fields)};
    field.need("val");
    auto key = field.next().text;
    field.need("=");
    bool flip = false;
    auto t = portType(e, field.code, flip);
    e.ports.insert(key);
    decl.push_back((flip ? "flip " : "") + key + ": " + t);
  }
  record(e.factory.p, name, decl);
}

void banked(Program &p, const Tree &tree, Env vars, const Value &core) {
  Factory f(p, tree.boom / "exu/issue-units/issue-unit-banked.scala");
  Eval e(f, std::move(vars));
  Source consts(tree.boom / "common/consts.scala");
  for (string key : {"FC_SZ", "IQ_ALU"})
    e.env[key] =
        e.expr(definition(classBody(consts.root, "ScalarOpConstants"), key));
  auto &queues = e.var("issueParams").seq;
  for (auto &q : queues)
    if (q.fields.at("iqType").integer() == e.get("IQ_ALU"))
      e.env["aluIssueParam"] = q;
  Source cpu(tree.boom / "exu/core.scala");
  auto top = classBody(cpu.root, "BoomCore");
  Reader dispatcher{definition(top, "dispatcher")};
  dispatcher.need("Module");
  Reader dispatchClass{dispatcher.need("(")};
  dispatcher.done();
  dispatchClass.need("new");
  dispatchClass.need("BasicDispatcher");
  dispatchClass.done();
  e.env["lsuWidth"] = core.at("lsuWidth").asInt();
  e.env["enableColumnALUIssue"] = int(core.at("enableColumnALUIssue").asBool());
  e.env["enableALUSingleWideDispatch"] =
      int(core.at("enableALUSingleWideDispatch").asBool());
  e.env["numIntWakeups"] = e.expr(definition(top, "numIntWakeups"));
  Reader constructor{definition(top, "alu_iss_unit")};
  constructor.need("IssueUnit");
  auto args = constructor.need("(");
  constructor.done();
  Source base(tree.boom / "exu/issue-units/issue-unit.scala");
  // Execute the companion object's factory with the arguments passed by
  // BoomCore. Consume the resulting constructor argument values directly.
  Code companion;
  for (size_t i = 0; i + 2 < base.root.size(); ++i)
    if (base.root[i].text == "object" && base.root[i + 1].text == "IssueUnit" &&
        base.root[i + 2].text == "{")
      companion = base.root[i + 2].args;
  Reader method{companion};
  method.need("def");
  method.need("apply");
  auto bound = e.arguments(args, method.need("("));
  method.need("(");
  method.need(":");
  method.need("IssueUnit");
  method.need("=");
  Eval apply(f, bound);
  auto cls = classDecl(f.source.root, "IssueUnitBanked");
  Reader declaration{cls};
  auto params = split(declaration.need("("));
  apply.link = [&](const string &family, const vector<Val> &values) {
    if (family != "IssueUnitBanked" || values.size() != params.size())
      reject("expected banked ALU issue configuration");
    for (size_t i = 0; i < params.size(); ++i)
      e.env[params[i].front().text] = values[i];
    return family;
  };
  if (apply.expr(method.need("{")).kind != Val::Inst)
    reject("invalid issue constructor");
  method.done();
  declaration.need("(");
  declaration.need("extends");
  declaration.need("IssueUnit");
  auto inherited = split(declaration.need("("));
  if (inherited.size() != 2 ||
      e.expr(inherited[0]).key() != e.var("params").key() ||
      e.expr(inherited[1]).integer() != e.get("numWakeupPorts"))
    reject("incompatible IssueUnit inheritance");
  if (e.get("singleWideDispatch"))
    reject("single wide issue not supported by linked queues");
  e.env["ftqSz"] = core.at("ftq").at("nEntries").asInt();
  e.env["xLen"] = core.at("xLen").asInt();
  auto coreWidth = e.get("coreWidth");
  if (coreWidth <= 0)
    reject("invalid decode width");
  e.env["robAddrSz"] =
      width(core.at("numRobEntries").asInt() / coreWidth) + width(coreWidth);
  auto body = classBody(base.root, "IssueUnit");
  for (string name : {"numIssueSlots", "issueWidth", "iqType", "dispatchWidth"})
    e.env[name] = e.expr(definition(body, name));
  int alu = e.get("issueWidth");
  e.env["aluWidth"] = alu;
  e.env["enableColumnALUWrites"] =
      int(alu > 1 && std::has_single_bit(unsigned(alu)));
  if (e.get("enableColumnALUWrites"))
    reject("column writes not supported by linked queues");

  Reader io{definition(body, "io")};
  io.need("IO");
  Reader decl{io.need("(")};
  io.done();
  decl.need("new");
  decl.need("Bundle");
  interface(e, "IssuePorts", decl.need("{"));
  decl.done();
  Module module(p, "IssueUnitBanked", "IssueUnitBanked", "io", "IssuePorts");
  e.module = &module;
  // The ALU specialization of the remaining port has a single issue
  // lane and accepts the full dispatch vector. Reject incompatible links.
  e.link = [&](const string &family, const vector<Val> &params) {
    auto expected = e.var("params");
    expected.fields.at("issueWidth") = 1;
    if (family != "IssueUnitCollapsing" || params.size() != 2 ||
        params[0].key() != expected.key() ||
        params[1].integer() != e.get("numWakeupPorts"))
      reject("incompatible inner issue module");
    return family + "_Variant4";
  };
  e.connect = [&](const string &dst, const string &src) {
    if (dst.ends_with(".wakeup_ports")) {
      for (int i = 0; i < e.get("numWakeupPorts"); ++i)
        module.connect("IssueValid_Wakeup", index(dst, i), index(src, i));
    } else if (dst.ends_with(".pred_wakeup_port")) {
      for (string member : {".bits", ".valid"})
        module.assign(dst + member, src + member);
    } else if (dst.ends_with(".brupdate"))
      module.connect("BrUpdateInfo", dst, src);
    else if (dst.find(".fu_types[") != string::npos) {
      for (int i = 0; i < e.get("FC_SZ"); ++i)
        module.assign(index(dst, i), index(src, i));
    } else if (dst.ends_with(".bits") && dst.find(".dis_uops[") != string::npos)
      module.connect("MicroOp", dst, src);
    else
      return false;
    return true;
  };
  e.block(declaration.need("{"));
}
} // namespace

void issueClasses(std::set<string> &out, const Boundary &) {
  out.insert("BasicDispatcher");
  out.insert("IssueUnitBanked");
}
void buildIssue(Program &p, const Tree &tree, const Boundary &,
                const Value &tileParams) {
  auto &core = tileParams.at("core");
  elab::Env vars = {{"coreWidth", core.at("decodeWidth").asInt()},
                    {"issueParams", issueParams(core)},
                    {"io", elab::sig("io")}};
  auto params = vars;
  params.erase("io");
  elab::elaborateApplications(p, tree.boom / "exu/dispatch.scala", params,
                              {{"BasicDispatcher", {}}}, {"MicroOp"});
  if (tree.boom.filename() != "v3")
    banked(p, tree, vars, core);
}
} // namespace native::upstream
