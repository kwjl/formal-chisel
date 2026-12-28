#include "arrays.h"
#include <chrono>
#include <fstream>
#include <iostream>
#include <numeric>

using namespace native;
using namespace native::upstream;

namespace {
struct Scratch {
  fs::path path;
  Scratch() {
    auto id = std::chrono::steady_clock::now().time_since_epoch().count();
    path = fs::temp_directory_path() / ("fc-arrays-" + to_string(id));
    require(fs::create_directory(path), "scratch already exists");
  }
  ~Scratch() {
    std::error_code ignored;
    fs::remove_all(path, ignored);
  }
};

void check(const fs::path &root) {
  Tree tree(root);
  auto t = readSource(tree.boom / "common/tile.scala");
  auto i = readSource(tree.boom / "ifu/icache.scala");
  auto d = readSource(tree.boom / "lsu/dcache.scala");
  diplomacy::Parameters params;
  params.tileIds.resize(64);
  std::iota(params.tileIds.begin(), params.tileIds.end(), 0);
  params.tileScala = t;
  params.icacheScala = i;
  params.dcacheScala = d;
  auto b = diplomacy::negotiate(
      readSource("cold/src/main/scala/Elaborate.scala"), params);
  auto tile = meta::evaluate(root, "new WithNLargeBooms(64)")
                  .tiles.front()
                  .at("tileParams");
  std::set<string> keys;
  arraysClasses(keys, b);
  require(keys.size() == 3, "missing cache array classes");
  Program blank;
  program_detail::loadBundles(
      program_detail::lines(readSource("cold/boom/Bundles.nch")),
      blank.bundles);
  for (auto &name : keys)
    blank.classes[name].name = name;
  auto build = [&](const Value &v) {
    Program p = blank;
    buildArrays(p, tree, b, v);
    return p;
  };
  const string data = "BoomDuplicatedDataArray", meta = "L1MetadataArray",
               pma = "PMAChecker";
  auto reference = build(tile);
  auto count = [&](const Program &p, const string &key, const string &token) {
    const auto &body = p.classes.at(key).body;
    return std::count_if(body.begin(), body.end(), [&](auto &line) {
      return line.find(token) != string::npos;
    });
  };
  require(count(reference, data, "SyncReadMem(256, Vec(2, U64))") == 8,
          "expected eight data arrays");
  require(count(reference, meta, "SyncReadMem(64, Vec(8, U22))") == 1,
          "missing tag array");
  require(count(reference, pma, "(2147483648).S(33.W)") == 2 &&
              count(reference, pma, "(-2147483648).S(32.W)") == 2,
          "signed PMA masks");
  auto two = tile;
  two.fields.at("core").fields.at("lsuWidth") = Value::integer(2);
  two.fields.at("core").fields.at("dcacheSinglePorted") = Value::boolean(true);
  auto wider = build(two);
  require(count(wider, data, "SyncReadMem(") == 16 &&
              count(wider, data, "bits(io.read[1].bits.way_en,") == 8,
          "second single-ported lane missing");

  Scratch tmp;
  tree.boom = tmp.path;
  fs::create_directory(tmp.path / "lsu");
  auto patch = [&](string from, string to) {
    auto edited = d;
    edited.replace(edited.find(from), from.size(), to);
    std::ofstream(tree.boom / "lsu/dcache.scala") << edited;
    return build(tile);
  };
  auto nack = patch("io.s1_nacks(j) := false.B", "io.s1_nacks(j) := true.B");
  require(count(nack, data, "io.s1_nacks[0] := 1.U(1.W)") == 1,
          "nack edit lost");
  auto predicate = patch("io.write.bits.way_en(w) && io.write.valid",
                         "io.write.bits.way_en(w) || io.write.valid");
  require(count(predicate, data, "or(_T, io.write.valid)") == 1 &&
              predicate.classes.at(meta).body ==
                  reference.classes.at(meta).body,
          "write predicate edit failed to reach the data array");
  auto reset =
      patch("def onReset = L1Metadata(0.U", "def onReset = L1Metadata(7.U");
  require(count(reset, meta, "rstVal.tag := 7.U(3.W)") == 1,
          "reset tag edit lost");
  try {
    patch("io.write.bits.wmask.asBools", "0.U.asBools");
  } catch (const std::runtime_error &error) {
    require(string(error.what()).find("wmask") != string::npos, error.what());
    return;
  }
  throw std::runtime_error("unsupported masked write ignored");
}
} // namespace
int main(int argc, char **argv) try {
  check(argc > 1 ? argv[1] : ".tools/upstream");
  std::cout << "Verified BOOM cache arrays and PMA generation\n";
} catch (const std::exception &e) {
  std::cerr << e.what() << "\n";
  return 1;
}
