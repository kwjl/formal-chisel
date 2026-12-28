#include "execution.h"
#include "ready_valid.h"
#include <chrono>
#include <fstream>
#include <iostream>
#include <numeric>

namespace {
using namespace native;
using namespace native::upstream;

Boundary boundary(const Tree &tree) {
  diplomacy::Parameters params;
  params.tileIds.resize(64);
  std::iota(params.tileIds.begin(), params.tileIds.end(), 0);
  auto tile = readSource(tree.boom / "common/tile.scala");
  auto i = readSource(tree.boom / "ifu/icache.scala");
  auto d = readSource(tree.boom / "lsu/dcache.scala");
  params.tileScala = tile;
  params.icacheScala = i;
  params.dcacheScala = d;
  return diplomacy::negotiate(readSource("cold/src/main/scala/Elaborate.scala"),
                              params);
}

struct Sources {
  fs::path path;
  Sources() {
    auto stamp = std::chrono::steady_clock::now().time_since_epoch().count();
    path = fs::temp_directory_path() / ("fc-execution-" + to_string(stamp));
    require(fs::create_directory(path), "temporary directory already exists");
  }
  ~Sources() {
    std::error_code ignored;
    fs::remove_all(path, ignored);
  }
};

void copySources(const fs::path &source, const fs::path &destination,
                 std::initializer_list<fs::path> files) {
  for (const auto &file : files) {
    fs::create_directories((destination / file).parent_path());
    std::ofstream(destination / file) << readSource(source / file);
  }
}

void edit(const fs::path &file, const string &before, const string &after) {
  auto text = readSource(file);
  auto pos = text.find(before);
  require(pos != string::npos, "missing source expression " + before);
  text.replace(pos, before.size(), after);
  std::ofstream(file) << text;
}

void mutations(const Tree &source, const Boundary &b, Value tile,
               const Program &reference) {
  Sources tmp;
  Tree tree(tmp.path);
  tree.hardfloat = source.hardfloat;
  copySources(source.boom, tree.boom,
              {"exu/execution-units/execution-unit.scala",
               "exu/execution-units/functional-unit.scala",
               "exu/execution-units/fdiv.scala", "exu/fp-pipeline.scala",
               "exu/core.scala", "ifu/icache.scala", "ifu/frontend.scala",
               "common/consts.scala", "common/micro-op.scala",
               "common/parameters.scala", "common/tile.scala",
               "util/util.scala", "lsu/lsu.scala", "lsu/tlb.scala"});
  copySources(source.rocket, tree.rocket,
              {"tile/FPU.scala", "rocket/Consts.scala", "rocket/ALU.scala",
               "rocket/CSR.scala", "rocket/Multiplier.scala",
               "tile/L1Cache.scala", "tilelink/Edges.scala",
               "tilelink/Bundles.scala", "util/Misc.scala", "rocket/PTW.scala",
               "rocket/PMP.scala", "rocket/TLBPermissions.scala",
               "tile/CustomCSRs.scala", "util/Replacement.scala",
               "rocket/TLB.scala", "devices/debug/Debug.scala"});
  auto multiplier = tree.rocket / "rocket/Multiplier.scala";
  edit(multiplier, "-2).U && neg_out", "-2).U || neg_out");
  edit(tree.boom / "lsu/tlb.scala", "usingVM.B && io.ptw.resp.valid",
       "usingVM.B || io.ptw.resp.valid");
  edit(tree.rocket / "rocket/TLB.scala", "usingVM.B && io.ptw.resp.valid",
       "usingVM.B || io.ptw.resp.valid");
  edit(tree.boom / "ifu/icache.scala", "s2_valid && s2_hit",
       "s2_valid || s2_hit");
  edit(tree.rocket / "rocket/PTW.scala",
       "state === s_req || state === s_dummy1",
       "state === s_req && state === s_dummy1");
  edit(tree.boom / "exu/execution-units/execution-unit.scala",
       "io_fast_wakeup.bits.speculative_mask := (1 << id).U",
       "io_fast_wakeup.bits.speculative_mask := 0.U");
  auto &params = tile.fields.at("core").fields;
  params.at("enableSFBOpt") = Value::boolean(false);
  params.at("mulDiv").fields.at("divUnroll") = Value::integer(2);
  params.at("mulDiv").fields.at("divEarlyOut") = Value::boolean(false);
  tile.fields.at("icache").fields.at("nWays") = Value::integer(4);
  Program generated;
  generated.bundles = reference.bundles;
  for (const auto &[key, _] : reference.classes)
    generated.classes[key].name = key;
  buildExecution(generated, tree, b, tile);
  auto has = [&](const string &key, const string &value) {
    auto &body = generated.classes.at(key).body;
    return std::find(body.begin(), body.end(), value) != body.end();
  };
  require(has("ALUExeUnit_Variant3",
              "io_fast_wakeup.bits.speculative_mask := 0.U(1.W)") &&
              has("ALUUnit", "val _alu_out_T_2 = and(_alu_out_T_1, 0.U(1.W))"),
          "execution source or parameter change ignored");
  require(has("MulDiv", "remainder := unrolls_1") &&
              has("MulDiv",
                  "val nextMplierSign = or(_nextMplierSign_T, neg_out)") &&
              !has("MulDiv", "val divisorMSB_hi = bits(_divisorMSB_T, 63, 32)"),
          "multiply expression, scanLeft or early-out option ignored");
  require(has("ICache", "val tag_array = SyncReadMem(64, Vec(4, U20))") &&
              has("ICache", "val _io_resp_valid_T = or(s2_valid, s2_hit)"),
          "ICache control or number of ways ignored");
  require(has("PTW", "val _io_mem_req_valid_T_2 = and(_io_mem_req_valid_T, "
                     "_io_mem_req_valid_T_1)"),
          "walker control expression ignored");
  require(has("NBDTLB", "val do_refill = or(1.U(1.W), io.ptw.resp.valid)"),
          "NBDTLB refill expression ignored");
  require(has("ITLB", "val do_refill = or(1.U(1.W), io.ptw.resp.valid)"),
          "ITLB refill expression ignored");
  auto reject = [](auto action, const string &why) {
    try {
      action();
    } catch (const std::runtime_error &e) {
      require(string(e.what()).find(why) != string::npos,
              string("unexpected rejection: ") + e.what());
      return;
    }
    throw std::runtime_error("expected rejection for " + why);
  };
  auto restricted = b;
  restricted.regions.at(0).executable = false;
  reject([&] { buildITLB(generated, tree, restricted, tile); },
         "unsupported TLB manager permissions");
  tile.fields.at("dcache").fields.at("nTLBWays") = Value::integer(12);
  reject([&] { buildNBDTLB(generated, tree, b, tile); },
         "unsupported linked TLB geometry");
  tile.fields.at("icache").fields.at("nTLBWays") = Value::integer(12);
  reject([&] { buildITLB(generated, tree, b, tile); },
         "unsupported linked TLB geometry");
  tile.fields.at("icache").fields.at("nWays") = Value::integer(3);
  reject([&] { buildICache(generated, tree, b, tile); },
         "expected power of two");
  params.at("nL2TLBWays") = Value::integer(4);
  reject([&] { buildPTW(generated, tree, b, tile); },
         "unsupported linked PTW geometry");
  edit(multiplier, "FN_REMU   ->", "FN_REM    ->");
  try {
    generated.classes.at("MulDiv").body.clear();
    buildDivider(generated, tree, tile.at("core"));
  } catch (const std::runtime_error &e) {
    require(string(e.what()).find("duplicate MulDiv decode entry") !=
                string::npos,
            string("unexpected decoder rejection: ") + e.what());
    return;
  }
  throw std::runtime_error("accepted duplicate MulDiv decoder row");
}

void test(const fs::path &root) {
  Tree tree(root);
  auto cfg = meta::evaluate(root, "new WithNLargeBooms(64)");
  auto b = boundary(tree);
  std::set<string> keys;
  executionClasses(keys, b);
  require(keys.size() == 16, "missing execution specialization");
  Program generated("cold/boom", keys);
  for (const auto &key : keys)
    generated.classes[key].name = key;
  buildExecution(generated, tree, b, cfg.tiles.front().at("tileParams"));
  Program reference("cold/boom");
  for (const auto &key : keys) {
    const auto &actual = generated.classes.at(key);
    const auto &expected = reference.classes.at(key);
    require(actual.base == expected.base, key + " module name");
    require(actual.ports == expected.ports, key + " ports");
    auto body = referenceBody(reference, expected);
    for (size_t i = 0; i < std::min(actual.body.size(), body.size()); ++i)
      require(actual.body[i] == body[i],
              key + " expected " + body[i] + ", got " + actual.body[i]);
    require(actual.body.size() == body.size(), key + " body length");
  }
  mutations(tree, b, cfg.tiles.front().at("tileParams"), reference);
}
} // namespace
int main(int argc, char **argv) try {
  if (argc != 2)
    throw std::runtime_error("expected Scala source tree");
  test(argv[1]);
  std::cout << "Native execution generators matched sixteen ported modules\n";
  return 0;
} catch (const std::exception &e) {
  std::cerr << e.what() << '\n';
  return 1;
}
