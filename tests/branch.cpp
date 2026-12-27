#include "branch.h"
#include <chrono>
#include <fstream>
#include <iostream>

namespace {
using namespace native;
using namespace native::upstream;

struct Scratch {
  fs::path dir;
  Scratch() {
    auto stamp = std::chrono::steady_clock::now().time_since_epoch().count();
    dir = fs::temp_directory_path() / ("fc-branch-" + to_string(stamp));
    require(fs::create_directory(dir), "temporary directory already exists");
  }
  ~Scratch() {
    std::error_code ignored;
    fs::remove_all(dir, ignored);
  }
};

void edit(string &text, const string &src, const string &dst) {
  auto at = text.find(src);
  require(at != string::npos, "missing test expression " + src);
  text.replace(at, src.size(), dst);
}

void mutations(Tree tree, Value tile, const std::set<string> &keys,
               const Program &reference) {
  Scratch scratch;
  fs::create_directory(scratch.dir / "util");
  fs::create_directory(scratch.dir / "lsu");
  fs::create_directory_symlink(fs::absolute(tree.boom / "exu"),
                               scratch.dir / "exu");
  fs::create_symlink(fs::absolute(tree.boom / "lsu/lsu.scala"),
                     scratch.dir / "lsu/lsu.scala");
  auto util = readSource(tree.boom / "util/util.scala");
  auto mshr = readSource(tree.boom / "lsu/mshrs.scala");
  tree.boom = scratch.dir;
  edit(util, "io.deq.ready || !valids(deq_ptr.value)",
       "io.deq.ready && !valids(deq_ptr.value)");
  edit(util,
       "io.req.valid && !IsKilledByBranch(io.brupdate, io.flush, io.req.bits)",
       "io.req.valid && !IsKilledByBranch(io.brupdate, false.B, io.req.bits)");
  edit(mshr, "cfg.nRPQ, u => u.uses_ldq", "cfg.nRPQ, u => u.uses_stq");
  std::ofstream(tree.boom / "util/util.scala") << util;
  std::ofstream(tree.boom / "lsu/mshrs.scala") << mshr;
  auto generate = [&]() {
    Program p;
    p.bundles = reference.bundles;
    for (auto &key : keys)
      p.classes[key].name = key;
    buildBranch(p, tree, {}, tile);
    return p;
  };
  tile.fields.at("dcache").fields.at("nRPQ") = Value::integer(9);
  tile.fields.at("core").fields.at("imulLatency") = Value::integer(1);
  auto changed = generate();
  auto has = [&](const string &key, const string &line) {
    const auto &body = changed.classes.at(key).body;
    return std::find(body.begin(), body.end(), line) != body.end();
  };
  string queue = "BranchKillableQueue", pipeline = "BranchKillablePipeline";
  require(
      has(queue, "val ram = Mem(8, BoomDCacheReqInternal)") &&
          has(queue, "val _do_deq_T_1 = and(io.deq.ready, _do_deq_T)") &&
          has(queue,
              "val _do_enq_T_6 = and(io.flush, io.enq.bits.uop.uses_stq)") &&
          has(queue + "_Variant2",
              "val _out_valid_T_5 = and(io.flush, out_uop.uses_stq)"),
      "queue constructor, expression or captured flush function was ignored");
  require(has(pipeline, "val uops = Reg(Vec(1, Valid_FuncUnitReq), clock)") &&
              has(pipeline,
                  "val _uops_0_valid_T_2 = or(_uops_0_valid_T_1, 0.U(1.W))") &&
              !has(pipeline, "val _T_1 = asUInt(reset)"),
          "pipeline latency or flush edit was ignored");
  tile.fields.at("core").fields.at("imulLatency") = Value::integer(0);
  try {
    generate();
  } catch (const std::runtime_error &e) {
    require(string(e.what()).find("BranchKillablePipeline stages") !=
                string::npos,
            string("unexpected rejection: ") + e.what());
    return;
  }
  throw std::runtime_error("accepted zero pipeline stages");
}

void test(const fs::path &root) {
  Tree tree(root);
  auto cfg = meta::evaluate(root, "new WithNLargeBooms(64)");
  Boundary b;
  std::set<string> keys;
  branchClasses(keys, b);
  require(keys.size() == 9, "missing branch specialization");
  Program generated("cold/boom", keys);
  for (const auto &key : keys)
    generated.classes[key].name = key;
  buildBranch(generated, tree, b, cfg.tiles.front().at("tileParams"));
  Program reference("cold/boom");
  for (const auto &key : keys) {
    const auto &actual = generated.classes.at(key);
    const auto &expected = reference.classes.at(key);
    require(actual.base == expected.base, key + " module name");
    require(actual.ports == expected.ports, key + " ports");
    for (size_t i = 0; i < std::min(actual.body.size(), expected.body.size());
         ++i)
      require(actual.body[i] == expected.body[i],
              key + " expected " + expected.body[i] + ", got " +
                  actual.body[i]);
    require(actual.body.size() == expected.body.size(), key + " body length");
  }
  mutations(tree, cfg.tiles.front().at("tileParams"), keys, reference);
}
} // namespace
int main(int argc, char **argv) try {
  if (argc != 2)
    throw std::runtime_error("expected Scala source tree");
  test(argv[1]);
  std::cout << "Native branch generators matched nine ported modules\n";
  return 0;
} catch (const std::exception &e) {
  std::cerr << e.what() << '\n';
  return 1;
}
