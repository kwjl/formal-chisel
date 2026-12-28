#include "csr.h"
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
    path = fs::temp_directory_path() / ("fc-predictors-" + to_string(id));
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
  csrClasses(keys, b);
  require(keys == std::set<string>{"CSRFile"}, "missing Rocket CSRFile");
  Program blank;
  program_detail::loadBundles(
      program_detail::lines(readSource("cold/boom/Bundles.nch")),
      blank.bundles);
  blank.classes["CSRFile"].name = "CSRFile";
  auto build = [&]() {
    auto program = blank;
    buildCsr(program, tree, b, tile);
    return program.classes.at("CSRFile");
  };
  auto original = build();
  require(!original.ports.empty() && !original.body.empty(), "empty CSRFile");
  Scratch scratch;
  auto source = readSource(tree.rocket / "rocket/CSR.scala");
  for (string file :
       {"rocket/Instructions.scala", "rocket/CustomInstructions.scala",
        "rocket/Events.scala", "rocket/PMP.scala", "rocket/Breakpoint.scala",
        "util/Counters.scala", "tile/CustomCSRs.scala"}) {
    auto target = scratch.path / file;
    fs::create_directories(target.parent_path());
    fs::create_symlink(fs::absolute(tree.rocket / file), target);
  }
  tree.rocket = scratch.path;
  auto patch = [&](string from, string to) {
    auto edited = source;
    edited.replace(edited.find(from), from.size(), to);
    std::ofstream(scratch.path / "rocket/CSR.scala") << edited;
    return build();
  };
  auto changed = patch("sup.msip := true.B", "sup.msip := false.B");
  require(original.ports == changed.ports &&
              original.body.size() == changed.body.size(),
          "unexpected interrupt shape");
  unsigned count = 0;
  for (size_t j = 0; j < original.body.size(); ++j)
    if (original.body[j] != changed.body[j]) {
      require(changed.body[j] == "sup.msip := 0.U(1.W)",
              "wrong interrupt source binding");
      ++count;
    }
  require(count == 1, "ignored interrupt mutation");
  auto priority = patch("Seq(11, 3, 7, 9", "Seq(3, 11, 7, 9");
  require(original.ports == priority.ports && original.body != priority.body,
          "ignored priority mutation");
  try {
    patch("val cause = Input(UInt(xLen.W))",
          "val cause = Output(UInt(xLen.W))");
  } catch (const std::runtime_error &e) {
    require(string(e.what()).find("CSRFileIO") != string::npos, e.what());
    return;
  }
  throw std::runtime_error("accepted incoherent CSR port");
}
} // namespace
int main(int argc, char **argv) try {
  check(argc > 1 ? argv[1] : ".tools/upstream");
  std::cout
      << "Verified native CSRFile interrupt generation and interface checks\n";
} catch (const std::exception &e) {
  std::cerr << e.what() << '\n';
  return 1;
}
