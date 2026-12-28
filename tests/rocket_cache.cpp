#include "rocket_cache.h"
#include "records.h"
#include "rocket_tile.h"
#include <chrono>
#include <fstream>
#include <iostream>
#include <numeric>

using namespace native;
using namespace native::upstream;

namespace {
// Only edited Scala files are copied. The pinned tree remains read-only.
struct Sources {
  fs::path path;
  explicit Sources(const Tree &tree) {
    auto id = std::chrono::steady_clock::now().time_since_epoch().count();
    path = fs::temp_directory_path() / ("fc-rocket-cache-" + to_string(id));
    require(fs::create_directory(path), "scratch already exists");
    for (const auto &e : fs::directory_iterator(tree.rocket)) {
      auto file = e.path().filename();
      if (file != "rocket") {
        fs::create_directory_symlink(fs::absolute(e.path()), path / file);
        continue;
      }
      fs::create_directory(path / file);
      for (const auto &unit : fs::directory_iterator(e.path())) {
        if (unit.path().filename() == "DCache.scala")
          continue;
        fs::create_symlink(fs::absolute(unit.path()),
                           path / file / unit.path().filename());
      }
    }
  }
  ~Sources() {
    std::error_code ignored;
    fs::remove_all(path, ignored);
  }
};

void test(const fs::path &root) {
  Tree tree(root);
  diplomacy::Parameters args;
  args.rocket = true;
  args.tileIds.resize(64);
  std::iota(args.tileIds.begin(), args.tileIds.end(), 0);
  auto source = [&](string name) { return readSource(tree.rocket / name); };
  auto rt = source("tile/RocketTile.scala"),
       dc = source("rocket/HellaCache.scala"),
       ic = source("rocket/ICache.scala"),
       frontend = source("rocket/Frontend.scala"),
       base = source("subsystem/HierarchicalElement.scala");
  args.tileScala = rt;
  args.dcacheScala = dc;
  args.icacheScala = ic;
  args.frontendScala = frontend;
  args.hierarchyScala = base;
  auto tile = meta::evaluate(root, "new WithNBigCores(64)")
                  .tiles.front()
                  .at("tileParams");
  args.nMSHRs = tile.at("dcache").at("nMSHRs").asInt();
  args.fetchBytes = tile.at("icache").at("fetchBytes").asInt();
  auto b =
      diplomacy::negotiate(readSource("examples/RocketBoundary.scala"), args);
  auto original = source("rocket/DCache.scala");
  Program blank;
  elaborateTypes(blank, tree, b, tile);
  auto arbiter = "Arbiter4_DCacheDataReq",
       metadata = "Arbiter8_DCacheMetadataReq";
  for (auto name : {"DCache", "DCacheDataArray", arbiter, metadata, "AMOALU",
                    "MaxPeriodFibonacciLFSR", "DTLB", "DTLB_Variant2"})
    blank.classes[name].name = name;
  auto buffer = "TLBuffer_" + b.shortName();
  blank.classes[buffer].name = buffer;
  buildRocketBuffers(blank, tree, b);
  Sources scratch(tree);
  tree.rocket = scratch.path;
  auto compile = [&](string text) {
    std::ofstream(tree.rocket / "rocket/DCache.scala") << text;
    auto program = blank;
    buildRocketCache(program, tree, b, tile);
    return program;
  };
  auto baseline = compile(original);
  auto changed = [&](string from, string to) {
    return string(original).replace(original.find(from), from.size(), to);
  };
  auto mutation = compile(
      changed("s1_valid && !io.cpu.s1_kill", "s1_valid || !io.cpu.s1_kill"));
  for (auto name : {"DCache", "DCacheDataArray", arbiter, metadata}) {
    auto &rtl = baseline.classes.at(name);
    auto &modified = mutation.classes.at(name);
    require(!rtl.ports.empty() && !rtl.body.empty() &&
                rtl.ports == modified.ports &&
                (rtl.body != modified.body) == (string(name) == "DCache"),
            "unexpected source dependence " + string(name));
  }
  auto &commands = mutation.classes.at("DCache").body;
  require(std::find(commands.begin(), commands.end(),
                    "val s1_valid_masked = or(s1_valid, _s1_valid_masked_T)") !=
              commands.end(),
          "changed predicate did not reach DCache");
  auto reject = [&](const string &text, const string &message) {
    try {
      compile(text);
    } catch (const std::runtime_error &e) {
      require(string(e.what()).find(message) != string::npos, e.what());
      return;
    }
    throw std::runtime_error("accepted invalid cache, expected " + message);
  };
  reject(changed("Enum(10)", "Enum(9)"), "release state count");
  auto sameWord = compile(changed("wordMask(i)", "wordMask(0)"));
  auto &array = sameWord.classes.at("DCacheDataArray").body;
  require(std::count_if(array.begin(), array.end(),
                        [](const string &line) {
                          return line.find(
                                     "bits(io.req.bits.wordMask, 0, 0)") !=
                                 string::npos;
                        }) == 2 &&
              array != baseline.classes.at("DCacheDataArray").body &&
              sameWord.classes.at("DCache").body ==
                  baseline.classes.at("DCache").body,
          "wordMask edit failed to readdress both SRAMs");
  reject(changed("wordMask(i)", "wordMask(3)"), "invalid slice");
  reject(changed("s2_grow_param, s2_new_hit_state", "s2_grow_param"),
         "tuple arity");
  reject(changed("new DCacheDataReq, 4", "new DCacheDataReq, 3"),
         "DCache arbiter");
  reject(changed("Queue(tl_out_a, a_queue_depth", "Queue(tl_out_a, 2"),
         "a_queue_depth");
  auto valid = b;
  b.regions.pop_back();
  reject(original, "manager incompatible");
  b = valid;
  tile.fields.at("dcache").fields.at("nWays") = Value::integer(2);
  reject(original, "unsupported Rocket DCache parameters");
}
} // namespace
int main(int argc, char **argv) {
  try {
    require(argc == 2, "usage: test-rocket_cache .tools/upstream");
    test(argv[1]);
    std::cout << "PASS: Rocket DCache native SRAM, arbitration and controller "
                 "source dependencies\n";
  } catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
  }
}
