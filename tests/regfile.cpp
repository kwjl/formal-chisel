#include "../cold/meta/regfile.h"
#include "../cold/meta/issue.h"
#include <chrono>
#include <fstream>
#include <iostream>
using namespace native;
using namespace native::upstream;
// Aggregate lowering uses the ordered leaf paths and flip flags.
// Locally generated bundle names may differ from the port's names.
string canonical(const Program &p, string s) {
  if (s.starts_with("connect(")) {
    auto i = s.find(',');
    string fields;
    for (auto &[n, f] : p.bundles.at(s.substr(8, i - 8)).leaves)
      fields += n + char(f);
    s.replace(8, i - 8, fields);
  }
  return s;
}
struct Scratch {
  fs::path root;
  Scratch()
      : root(fs::temp_directory_path() /
             ("fc-rf-" + to_string(std::chrono::steady_clock::now()
                                       .time_since_epoch()
                                       .count()))) {
    require(fs::create_directory(root), "temporary path collision");
  }
  ~Scratch() {
    std::error_code ec;
    fs::remove_all(root, ec);
  }
};
int main(int argc, char **argv) {
  if (argc != 2)
    return 2;
  Tree tree(argv[1]);
  auto params = meta::evaluate(argv[1], "new WithNLargeBooms(1)")
                    .tiles.at(0)
                    .at("tileParams");
  std::set<string> skip;
  regfileClasses(skip, {});
  issueClasses(skip, {});
  Program p("cold/boom", skip), ref("cold/boom");
  for (auto &id : skip)
    p.classes[id].name = id;
  buildRegfile(p, tree, {}, params);
  buildIssue(p, tree, {}, params);
  int errors = 0;
  for (auto &id : skip) {
    auto &c = p.classes.at(id);
    auto &r = ref.classes.at(id);
    if (c.ports != r.ports || c.base != r.base) {
      std::cerr << id << " port mismatch\n";
      ++errors;
    }
    if (c.body.size() != r.body.size()) {
      std::cerr << id << " lines mismatch " << c.body.size() << " vs "
                << r.body.size() << "\n";
      ++errors;
    }
    for (size_t i = 0; i < std::min(c.body.size(), r.body.size()); ++i)
      if (canonical(p, c.body[i]) != canonical(ref, r.body[i])) {
        std::cerr << id << " line " << i << " generated " << c.body[i]
                  << " vs expected " << r.body[i] << "\n";
        ++errors;
        break;
      }
  }
  if (errors)
    return 1;
  require(skip.size() == 11, "wrong specialization count");
  Scratch scratch;
  auto edited = tree;
  edited.boom = scratch.root;
  for (auto path :
       {"exu/register-read/regfile.scala",
        "exu/execution-units/execution-unit.scala", "exu/core.scala",
        "exu/fp-pipeline.scala", "common/consts.scala", "exu/dispatch.scala",
        "exu/issue-units/issue-unit.scala",
        "exu/issue-units/issue-unit-banked.scala"}) {
    fs::create_directories((edited.boom / path).parent_path());
    fs::copy_file(tree.boom / path, edited.boom / path);
  }
  auto build = [&](const Value &tile) {
    Program out;
    out.bundles["BrInfoBundle"] = ref.bundles.at("BrInfoBundle");
    for (auto &key : skip)
      out.classes[key].name = key;
    buildRegfile(out, edited, {}, tile);
    return out;
  };
  auto patch = [&](string from, string to,
                   fs::path path = "exu/register-read/regfile.scala") {
    auto s = readSource(tree.boom / path);
    s.replace(s.find(from), from.size(), to);
    std::ofstream(edited.boom / path) << s;
  };
  auto issue = [&] {
    Program out;
    for (string key : {"BrUpdateInfo", "MicroOp", "Wakeup"})
      out.bundles[key] = ref.bundles.at(key);
    for (string key :
         {"BasicDispatcher", "IssueUnitBanked", "IssueUnitCollapsing_Variant4"})
      out.classes[key].name = key;
    buildIssue(out, edited, {}, params);
    return out;
  };
  const string dispatch = "exu/dispatch.scala";
  const string banked = "exu/issue-units/issue-unit-banked.scala";
  patch("reduce(_&_)", "reduce(_|_)", dispatch);
  require(issue().classes.at("BasicDispatcher").body !=
              p.classes.at("BasicDispatcher").body,
          "dispatch reduction ignored");
  patch("sel << 1", "sel << 2", banked);
  require(issue().classes.at("IssueUnitBanked").body !=
              p.classes.at("IssueUnitBanked").body,
          "register feedback expression ignored");
  patch("sel << 1", "sel << 1", banked);
  auto rejectedIssue = [&](string from, string to, string file,
                           string diagnostic) {
    patch(from, to, file);
    try {
      issue();
    } catch (const std::runtime_error &err) {
      require(string(err.what()).find(diagnostic) != string::npos, err.what());
      return;
    }
    throw std::runtime_error("accepted invalid issue generator: " + to);
  };
  rejectedIssue("ip.dispatchWidth == coreWidth",
                "ip.dispatchWidth == coreWidth + 1", dispatch,
                "failed require");
  patch("reduce(_&_)", "reduce(_&_)", dispatch);
  rejectedIssue("issueWidth = 1", "issueWidth = 2", banked,
                "incompatible inner issue module");
  patch("sel << 1", "sel << 1", banked);
  rejectedIssue("if (useColumnIssueUnit)", "if (false)",
                "exu/issue-units/issue-unit.scala",
                "expected banked ALU issue configuration");

  auto changed = params;
  changed.fields.at("core").fields.at("numFrfReadPorts") = Value::integer(4);
  auto wider = build(changed);
  require(wider.classes.at("FullyPortedRF").ports !=
              p.classes.at("FullyPortedRF").ports,
          "physical port count ignored");
  require(wider.classes.at("FullyPortedRF_Variant2").body ==
              p.classes.at("FullyPortedRF_Variant2").body,
          "integer file affected by FP port change");
  patch("p.ready := true.B", "p.ready := false.B");
  auto inverted = build(params);
  for (auto &key : skip)
    if (key.starts_with("FullyPortedRF"))
      require(inverted.classes.at(key).body != p.classes.at(key).body,
              "map body ignored by " + key);
  patch("use_port || port_issued(j)", "use_port && port_issued(j)");
  require(build(params).classes.at("PartiallyPortedRF").body !=
              p.classes.at("PartiallyPortedRF").body,
          "mutable array update ignored");
  patch("log2Ceil(numBanks)-1", "log2Ceil(numBanks)");
  require(build(params).classes.at("BankedRF_Variant2").body !=
              p.classes.at("BankedRF_Variant2").body,
          "bank helper ignored");
  auto reject = [&](string from, string to, string diagnostic) {
    patch(from, to);
    try {
      build(params);
    } catch (const std::runtime_error &err) {
      require(string(err.what()).find(diagnostic) != string::npos, err.what());
      return;
    }
    throw std::runtime_error("accepted invalid generator: " + to);
  };
  reject("require(isPow2(numBanks))", "require(numBanks == 1)",
         "failed require");
  reject("p.ready := true.B", "p.ready := unknown(p.bits)", "unknown function");
  reject("p.ready := true.B", "p.typo := true.B", "unknown member");
  std::cout << "Verified eleven BOOM register file, dispatch and issue modules "
               "with generator mutations\n";
}
