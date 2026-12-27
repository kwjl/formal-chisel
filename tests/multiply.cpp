#include "multiply.h"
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
    dir = fs::temp_directory_path() / ("fc-multiplier-" + to_string(stamp));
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
  Scratch tmp;
  auto units = "exu/execution-units/functional-unit.scala";
  auto mult = "rocket/Multiplier.scala";
  auto decode = "exu/decode.scala";
  auto functional = readSource(tree.boom / units);
  auto multiplier = readSource(tree.rocket / mult);
  auto masks = readSource(tree.boom / decode);
  fs::create_directories(tmp.dir / "exu/execution-units");
  fs::create_directories(tmp.dir / "rocket");
  for (auto dir : {"common", "util"})
    fs::create_directory_symlink(fs::absolute(tree.boom / dir), tmp.dir / dir);
  for (auto file :
       {"exu/core.scala", "exu/execution-units/execution-unit.scala"})
    fs::create_symlink(fs::absolute(tree.boom / file), tmp.dir / file);
  for (auto file : {"rocket/Consts.scala", "rocket/ALU.scala"})
    fs::create_symlink(fs::absolute(tree.rocket / file), tmp.dir / file);
  tree.boom = tree.rocket = tmp.dir;
  edit(multiplier, "FN_MULHSU -> List(Y, Y, N)", "FN_MULHSU -> List(Y, N, N)");
  edit(multiplier, "Cat(lhsSigned &&", "Cat(rhsSigned &&");
  edit(functional, "div.io.req.ready && !req.valid",
       "div.io.req.ready || !req.valid");
  edit(masks, "Mux(io.will_fire(w), tag_masks(w)",
       "Mux(io.is_branch(w), tag_masks(w)");
  std::ofstream(tmp.dir / units) << functional;
  std::ofstream(tmp.dir / mult) << multiplier;
  std::ofstream(tmp.dir / decode) << masks;
  tile.fields.at("core").fields.at("imulLatency") = Value::integer(2);
  tile.fields.at("core").fields.at("decodeWidth") = Value::integer(1);
  auto generate = [&]() {
    Program p;
    p.bundles = reference.bundles;
    p.classes["MulDiv"].name = "MulDiv";
    for (const auto &key : keys)
      p.classes[key].name = key;
    buildMultiply(p, tree, {}, tile);
    return p;
  };
  auto changed = generate();
  auto has = [&](const string &key, const string &line) {
    auto &body = changed.classes.at(key).body;
    return std::find(body.begin(), body.end(), line) != body.end();
  };
  string mul = "PipelinedMultiplier";
  require(has(mul, "val _lhs_T_1 = and(rhsSigned, _lhs_T)") &&
              has(mul, "resp.valid := resp_pipe_v") &&
              has(mul, "val _decoded_orMatrixOutputs_T_1 = "
                       "orr(decoded_andMatrixOutputs_0_2)"),
          "multiplier decode, sign or latency edit failed");
  require(has("DivUnit",
              "val _io_req_ready_T_1 = or(div.io.req.ready, _io_req_ready_T)"),
          "divider operator edit failed");
  require(has("BranchMaskGenerationLogic",
              "val _T_35 = mux(io.is_branch[0], _T_34, branch_mask)"),
          "branch lane count or predicate edit failed");
  edit(multiplier, "FN_MULHSU -> List(Y, N, N)", "FN_MULH -> List(Y, N, N)");
  std::ofstream(tmp.dir / mult) << multiplier;
  try {
    generate();
  } catch (const std::runtime_error &e) {
    require(string(e.what()).find("invalid multiply instruction encoding") !=
                string::npos,
            string("unexpected rejection: ") + e.what());
    return;
  }
  throw std::runtime_error("accepted duplicate multiplier function");
}

void test(const fs::path &root) {
  Tree tree(root);
  auto cfg = meta::evaluate(root, "new WithNLargeBooms(64)");
  Boundary b;
  std::set<string> keys;
  multiplyClasses(keys, b);
  require(keys.size() == 3, "missing multiply specialization");
  Program generated("cold/boom", keys);
  for (const auto &key : keys)
    generated.classes[key].name = key;
  buildMultiply(generated, tree, b, cfg.tiles.front().at("tileParams"));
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
  std::cout << "Native multiply generators matched three ported modules\n";
  return 0;
} catch (const std::exception &e) {
  std::cerr << e.what() << '\n';
  return 1;
}
