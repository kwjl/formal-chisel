#include "../cold/meta/collapsing.h"
#include <chrono>
#include <fstream>
#include <iostream>
using namespace native;
using namespace native::upstream;
string canonical(const Program &p, string s) {
  if (s.starts_with("connect(")) {
    auto i = s.find(',');
    string fields;
    for (auto &[n, f] : p.bundles.at(s.substr(8, i - 8)).leaves)
      fields += n + char(f);
    s.replace(8, i - 8, fields);
  }
  auto pos = s.find(" = Wire(");
  if (pos != string::npos) {
    auto t = s.substr(pos + 8, s.size() - pos - 9);
    s = s.substr(0, pos) + parseType(t, p.bundles).encoded;
  }
  return s;
}
int main(int argc, char **argv) {
  if (argc != 2)
    return 2;
  Tree tree(argv[1]);
  auto params = meta::evaluate(argv[1], "new WithNLargeBooms(1)")
                    .tiles.at(0)
                    .at("tileParams");
  std::set<string> skip;
  collapsingClasses(skip, {});
  Program p("cold/boom", skip), ref("cold/boom");
  for (auto &id : skip)
    p.classes[id].name = id;
  buildCollapsing(p, tree, {}, params);
  int errors = 0;
  for (auto &id : skip) {
    auto &c = p.classes.at(id);
    auto &r = ref.classes.at(id);
    if (c.ports != r.ports || c.base != r.base) {
      std::cerr << id << " ports mismatch\n";
      ++errors;
    }
    if (c.body.size() != r.body.size()) {
      std::cerr << id << " lines " << c.body.size() << " vs " << r.body.size()
                << "\n";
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
  require(skip.size() == 7, "expected seven queue and slot variants");
  auto temp =
      fs::temp_directory_path() /
      ("fc-issue-" +
       to_string(std::chrono::steady_clock::now().time_since_epoch().count()));
  require(fs::create_directory(temp), "temporary directory collision");
  struct Cleanup {
    fs::path dir;
    ~Cleanup() {
      std::error_code ec;
      fs::remove_all(dir, ec);
    }
  } cleanup{temp};
  auto edited = tree;
  edited.boom = temp;
  for (string path :
       {"common/consts.scala", "common/micro-op.scala", "util/util.scala",
        "exu/core.scala", "exu/fp-pipeline.scala",
        "exu/issue-units/issue-unit.scala",
        "exu/issue-units/issue-unit-age-ordered.scala",
        "exu/issue-units/issue-slot.scala"}) {
    fs::create_directories((edited.boom / path).parent_path());
    fs::copy_file(tree.boom / path, edited.boom / path);
  }
  auto mutate = [&](const string &file, string before, string after) {
    auto text = readSource(tree.boom / file);
    text.replace(text.find(before), before.size(), after);
    std::ofstream(temp / file) << text;
    Program out;
    for (auto &id : skip)
      out.classes[id].name = id;
    for (auto id : {"MicroOp", "BrUpdateInfo", "Wakeup"})
      out.bundles[id] = ref.bundles.at(id);
    buildCollapsing(out, edited, {}, params);
    return out;
  };
  auto changed =
      mutate("exu/issue-units/issue-slot.scala",
             "slot_valid = RegInit(false.B)", "slot_valid = RegInit(true.B)");
  for (auto &id : skip)
    require((changed.classes.at(id).body != p.classes.at(id).body) ==
                id.starts_with("IssueSlot"),
            "incorrect register edit scope");
  auto queue = mutate("exu/issue-units/issue-unit-age-ordered.scala",
                      "val can_allocate = fu_code_match &&",
                      "val can_allocate = fu_code_match ||");
  for (auto &id : skip)
    if (id.starts_with("IssueUnitCollapsing"))
      require(queue.classes.at(id).body != p.classes.at(id).body,
              "ignored issue selection edit");
  try {
    mutate("util/util.scala", "(i0 < i1) ^ (i0 < head)",
           "(i0 < i1) || (i0 < head)");
  } catch (const std::runtime_error &err) {
    require(string(err.what()).find("IsOlder") != string::npos, err.what());
    std::cout << "Verified seven BOOM issue specializations and source edits\n";
    return 0;
  }
  throw std::runtime_error("accepted a changed ROB age helper");
}
