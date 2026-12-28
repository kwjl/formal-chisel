#include "../cold/meta/rename.h"
#include "ready_valid.h"
#include <bitset>
#include <chrono>
#include <fstream>
#include <iostream>
using namespace native;
using namespace native::upstream;
string canonical(const Program &p, string s) {
  // Both operations serialize a sequence of field names and directions.
  // Chisel allows invalidations to reuse a bundle with the same leaf shape.
  if (s.starts_with("connect(") || s.starts_with("invalidate(")) {
    auto start = s.find('(') + 1;
    auto i = s.find(',');
    string fields;
    for (auto &[n, f] : p.bundles.at(s.substr(start, i - start)).leaves)
      fields += n + char(f);
    s.replace(start, i - start, fields);
  }
  auto pos = s.find(" = Wire(");
  if (pos != string::npos) {
    auto t = s.substr(pos + 8, s.size() - pos - 9);
    s = s.substr(0, pos) + parseType(t, p.bundles).encoded;
  }
  auto reg = s.find(" = Reg(");
  if (reg != string::npos) {
    auto end = s.rfind(", clock)");
    auto t = s.substr(reg + 7, end - reg - 7);
    s = s.substr(0, reg) + parseType(t, p.bundles).encoded;
  }
  return s;
}
// Verify that the decoder cover preserves every specified truth-table bit,
// including an active-low default and partial input and output patterns.
void decoderTest() {
  std::map<string, string> rows = {{string(29, '?') + "00?", "001"},
                                   {string(29, '?') + "010", "101"},
                                   {string(29, '?') + "100", "1?0"},
                                   {string(29, '?') + "101", "010"}};
  auto table = rename_decode::minimize(rows, "01?");
  for (unsigned n = 0; n < 8; ++n) {
    auto s = std::bitset<32>(n).to_string();
    auto matches = [&](const string &pattern) {
      for (unsigned i = 0; i < 32; ++i)
        if (pattern[i] != '?' && pattern[i] != s[i])
          return false;
      return true;
    };
    auto expected = table.defaults;
    for (auto &[pattern, out] : rows)
      if (matches(pattern))
        expected = out;
    unsigned active = 0;
    for (auto &term : table.terms)
      if (matches(term.pattern))
        active |= term.outputs;
    auto actual = std::bitset<3>(active ^ 2).to_string();
    for (unsigned i = 0; i < 3; ++i)
      require(expected[i] == '?' || actual[i] == expected[i],
              "incorrect QMC cover");
  }
  rows[string(32, '?')] = "100";
  try {
    rename_decode::minimize(rows, table.defaults);
  } catch (const std::runtime_error &e) {
    require(string(e.what()).find("overlapping") != string::npos, e.what());
    return;
  }
  throw std::runtime_error("accepted overlapping decode rows");
}
int main(int argc, char **argv) {
  if (argc != 2)
    return 2;
  Tree tree(argv[1]);
  auto params = meta::evaluate(argv[1], "new WithNLargeBooms(1)")
                    .tiles.at(0)
                    .at("tileParams");
  std::set<string> skip;
  renameClasses(skip, {});
  Program p("cold/boom", skip), ref("cold/boom");
  for (auto &id : skip)
    p.classes[id].name = id;
  buildRename(p, tree, {}, params);
  int errors = 0;
  for (auto &id : skip) {
    auto &c = p.classes.at(id);
    auto &r = ref.classes.at(id);
    if (c.ports != r.ports || c.base != r.base) {
      std::cerr << id << " ports mismatch\n";
      ++errors;
    }
    auto expected = referenceBody(ref, r);
    if (c.body.size() != expected.size()) {
      std::cerr << id << " lines " << c.body.size() << " vs " << expected.size()
                << "\n";
      ++errors;
    }
    for (size_t i = 0; i < std::min(c.body.size(), expected.size()); ++i)
      if (canonical(p, c.body[i]) != canonical(ref, expected[i])) {
        std::cerr << id << " line " << i << " generated " << c.body[i]
                  << " vs expected " << expected[i] << "\n";
        ++errors;
        break;
      }
  }
  if (errors)
    return 1;
  decoderTest();
  require(skip.size() == 19, "expected 11 rename and five fetch/decode "
                             "variants plus ROB, LSU and core");
  auto temp =
      fs::temp_directory_path() /
      ("fc-rename-" +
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
       {"lsu/lsu.scala", "exu/rob.scala",
        "exu/execution-units/functional-unit.scala",
        "exu/execution-units/execution-unit.scala", "common/parameters.scala",
        "common/consts.scala", "common/micro-op.scala", "util/util.scala",
        "exu/core.scala", "exu/fp-pipeline.scala", "exu/decode.scala",
        "ifu/frontend.scala", "ifu/fetch-buffer.scala",
        "ifu/fetch-target-queue.scala", "ifu/bpd/predictor.scala",
        "exu/rename/rename-stage.scala", "exu/rename/rename-busytable.scala",
        "exu/rename/rename-freelist.scala",
        "exu/rename/rename-maptable.scala"}) {
    fs::create_directories((temp / path).parent_path());
    fs::copy_file(tree.boom / path, temp / path);
  }
  auto mutate = [&](const string &file, string before, string after) {
    auto text = readSource(temp / file);
    text.replace(text.find(before), before.size(), after);
    std::ofstream(temp / file) << text;
  };
  auto evaluate = [&]() {
    Program out("cold/boom", skip);
    for (auto &id : skip)
      out.classes[id].name = id;
    buildRename(out, edited, {}, params);
    return out;
  };
  mutate("exu/rename/rename-busytable.scala", "w.valid && !w.bits.rebusy",
         "w.valid || !w.bits.rebusy");
  mutate("exu/rename/rename-maptable.scala", "i => i.U(pregSz.W)",
         "i => 0.U(pregSz.W)");
  mutate("exu/rename/rename-freelist.scala", "com_deallocs | br_deallocs",
         "com_deallocs & br_deallocs");
  mutate("exu/rename/rename-stage.scala", "f && r", "f || r");
  mutate("ifu/fetch-buffer.scala", "io.enq.ready := do_enq",
         "io.enq.ready := !do_enq");
  mutate("exu/decode.scala", "io.out.is_call := (cs_is_jal ||",
         "io.out.is_call := (cs_is_jal &&");
  mutate("exu/decode.scala", "ADDI               -> List(Y, N, fc2oh(FC_ALU)",
         "ADDI               -> List(Y, N, fc2oh(FC_DIV)");
  mutate("ifu/fetch-target-queue.scala", "val first_empty = RegInit(true.B)",
         "val first_empty = RegInit(false.B)");
  mutate("exu/rob.scala", "will_commit(w)       := can_commit(w) &&",
         "will_commit(w)       := can_commit(w) ||");
  mutate("ifu/frontend.scala", "icache.io.invalidate := io.cpu.flush_icache",
         "icache.io.invalidate := !io.cpu.flush_icache");
  mutate("exu/core.scala", "io.ifu.redirect_val         := false.B",
         "io.ifu.redirect_val         := true.B");
  mutate("lsu/lsu.scala", "val clear_store     = WireInit(false.B)",
         "val clear_store     = WireInit(true.B)");
  auto changed = evaluate();
  for (auto &id : skip)
    require(changed.classes.at(id).body != p.classes.at(id).body,
            "ignored Scala edit in " + id);
  mutate("exu/decode.scala", "io.deq.uop := uop",
         "io.deq.uop := unsupportedName");
  try {
    evaluate();
  } catch (const std::runtime_error &e) {
    require(string(e.what()).find("unsupportedName") != string::npos, e.what());
    std::cout << "Verified 19 BOOM rename, fetch and decode variants, source "
                 "edits and QMC cover\n";
    return 0;
  }
  throw std::runtime_error("accepted unsupported expression");
}
