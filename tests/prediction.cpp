#include "prediction.h"
#include "cache_units.h"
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

// Keep cache controllers independent of the linked .nch class bodies.
// Edit copies, including Rocket's permission table, never the pinned tree.
void checkCache(Tree tree, const Boundary &b, const Value &tile,
                Program blank) {
  std::set<string> keys;
  cacheUnitClasses(keys, b);
  require(keys.size() == 5, "missing BOOM cache controllers");
  for (auto &key : keys)
    blank.classes[key].name = key;
  for (auto name :
       {"NullPrefetcher", "Arbiter4_L1MetaWriteReq", "Arbiter4_L1MetaReadReq",
        "Arbiter4_WritebackReq", "Arbiter4_BoomDCacheReqInternal",
        "Arbiter5_BoomDCacheResp", "Arbiter4_L1DataWriteReq", "BoomMSHR",
        "Arbiter1_Bool", "BranchKillableQueue_Variant2",
        "BranchKillableQueue_Variant3"})
    blank.classes[name].name = name;
  auto build = [&]() {
    Program p = blank;
    buildCacheUnits(p, tree, b, tile);
    return p;
  };
  const string writeback = "BoomWritebackUnit", probe = "BoomProbeUnit";
  auto original = build();
  Scratch scratch;
  auto dcache = readSource(tree.boom / "lsu/dcache.scala");
  auto metadata = readSource(tree.rocket / "tilelink/Metadata.scala");
  auto mshrs = readSource(tree.boom / "lsu/mshrs.scala");
  fs::create_directories(scratch.path / "lsu");
  fs::create_directories(scratch.path / "tilelink");
  std::ofstream(scratch.path / "lsu/mshrs.scala") << mshrs;
  for (auto file :
       {"rocket/AMOALU.scala", "rocket/Consts.scala", "tilelink/Bundles.scala",
        "tilelink/Edges.scala", "tilelink/Parameters.scala", "util/Misc.scala",
        "tilelink/Arbiter.scala", "util/package.scala"}) {
    auto target = scratch.path / file;
    fs::create_directories(target.parent_path());
    fs::create_symlink(fs::absolute(tree.rocket / file), target);
  }
  fs::create_symlink(fs::absolute(tree.boom / "util/util.scala"),
                     scratch.path / "util/util.scala");
  tree.boom = tree.rocket = scratch.path;
  auto compile = [&](const string &d, const string &meta) {
    std::ofstream(scratch.path / "lsu/dcache.scala") << d;
    std::ofstream(scratch.path / "tilelink/Metadata.scala") << meta;
    return build();
  };
  auto replace = [](string text, string from, string to) {
    return text.replace(text.find(from), from.size(), to);
  };
  auto changed = [&](const Program &p, string which, string other = "") {
    for (auto &key : keys) {
      auto &before = original.classes.at(key);
      auto &after = p.classes.at(key);
      require(before.ports == after.ports && !before.body.empty() &&
                  (before.body != after.body) == (key == which || key == other),
              "wrong source dependency " + key);
    }
  };
  changed(compile(replace(dcache, "state := s_fill_buffer", "state := s_grant"),
                  metadata),
          writeback);
  changed(compile(replace(dcache, "io.mshr_rdy && io.wb_rdy",
                          "io.mshr_rdy || io.wb_rdy"),
                  metadata),
          probe);
  changed(compile(dcache, replace(metadata, "Cat(toN, Dirty)   -> (true.B",
                                  "Cat(toN, Dirty)   -> (false.B")),
          probe, "BoomMSHR");
  std::ofstream(scratch.path / "lsu/mshrs.scala")
      << replace(mshrs, "when (!send_resp || io.resp.fire)",
                 "when (!send_resp && io.resp.fire)");
  changed(compile(dcache, metadata), "BoomIOMSHR");
  std::ofstream(scratch.path / "lsu/mshrs.scala")
      << replace(mshrs, "io.fence_rdy := true.B", "io.fence_rdy := false.B");
  changed(compile(dcache, metadata), "BoomMSHRFile");
  std::ofstream(scratch.path / "lsu/mshrs.scala")
      << replace(mshrs, "state := s_meta_resp_1", "state := s_meta_resp_2");
  changed(compile(dcache, metadata), "BoomMSHR");
  std::ofstream(scratch.path / "lsu/mshrs.scala") << mshrs;
  try {
    compile(replace(dcache, "Enum(11)", "Enum(10)"), metadata);
  } catch (const std::runtime_error &e) {
    require(string(e.what()).find("cache state count") != string::npos,
            e.what());
    return;
  }
  throw std::runtime_error("invalid controller enum accepted");
}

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
  predictionClasses(keys, b);
  require(keys.size() == 13, "missing predictors");
  Program blank;
  program_detail::loadBundles(
      program_detail::lines(readSource("cold/boom/Bundles.nch")),
      blank.bundles);
  checkCache(tree, b, tile, blank);
  for (auto &name : keys)
    blank.classes[name].name = name;
  for (auto name :
       {"MaxPeriodFibonacciLFSR", "MaxPeriodFibonacciLFSR_Variant2",
        "NullLocalBranchPredictorBank", "ComposedBranchPredictorBank"})
    blank.classes[name].name = name;
  auto build = [&]() {
    Program p = blank;
    buildPrediction(p, tree, b, tile);
    buildPredictor(p, tree, tile.at("core"), 40);
    return p;
  };
  auto reference = build();
  for (auto &key : keys) {
    auto &c = reference.classes.at(key);
    require(!c.body.empty() && !c.ports.empty(),
            "empty implementation for " + key);
  }
  auto count = [&](const Program &p, const string &key, const string &text) {
    const auto &body = p.classes.at(key).body;
    return std::count_if(body.begin(), body.end(), [&](auto &line) {
      return line.find(text) != string::npos;
    });
  };
  require(count(reference, "TageBranchPredictorBank", "Module(TageTable") == 6,
          "TAGE provider count");
  require(count(reference, "BranchPredictor",
                "Module(ComposedBranchPredictorBank)") == 2,
          "two-bank predictor");
  require(count(reference, "BIMBranchPredictorBank", "SyncReadMem(") == 8,
          "BIM columns");

  Scratch temp;
  fs::create_directories(temp.path / "ifu/bpd");
  fs::create_directory_symlink(fs::absolute(tree.boom / "lsu"),
                               temp.path / "lsu");
  fs::create_symlink(fs::absolute(tree.boom / "ifu/frontend.scala"),
                     temp.path / "ifu/frontend.scala");
  auto bpd = tree.boom / "ifu/bpd";
  tree.boom = temp.path;
  for (auto name :
       {"predictor", "loop", "composer", "tage", "bim", "btb", "faubtb2"}) {
    auto file = string(name) + ".scala";
    fs::copy_file(bpd / file, temp.path / "ifu/bpd" / file);
  }
  auto patch = [&](string file, string from, string to) {
    auto src = readSource(bpd / file);
    src.replace(src.find(from), from.size(), to);
    std::ofstream(temp.path / "ifu/bpd" / file) << src;
  };
  patch("tage.scala", "uBitPeriod: Int = 2048", "uBitPeriod: Int = 1024");
  patch("bim.scala", "nCols: Int = 8", "nCols: Int = 4");
  patch("loop.scala", "wentry.conf  := entry.conf - 1.U",
        "wentry.conf  := entry.conf - 2.U");
  auto changed = build();
  for (auto key :
       {"TageTable", "TageTable_Variant6", "LoopBranchPredictorColumn"})
    require(reference.classes.at(key).body != changed.classes.at(key).body,
            "ignored predictor change");
  require(count(changed, "BIMBranchPredictorBank", "SyncReadMem(") == 4,
          "edited column count");
  // The local bimWrite method is called once per fetch slot.
  patch("bim.scala", "v === 3.U", "v === 2.U");
  auto threshold = build();
  auto twos = [&](const Program &p) {
    return count(p, "BIMBranchPredictorBank", "2.U(2.W)");
  };
  require(twos(threshold) == twos(reference) + 4,
          "ignored saturation threshold in bimWrite");
  patch("tage.scala", "uBitPeriod: Int = 2048", "uBitPeriod: Int = 513");
  try {
    build();
  } catch (const std::runtime_error &e) {
    require(string(e.what()).find("uBitPeriod") != string::npos, e.what());
    return;
  }
  throw std::runtime_error("accepted non-power-of-two TAGE period");
}
} // namespace
int main(int argc, char **argv) try {
  check(argc > 1 ? argv[1] : ".tools/upstream");
  std::cout << "Verified native BOOM predictors and cache controllers with "
               "source mutations\n";
} catch (const std::exception &e) {
  std::cerr << e.what() << "\n";
  return 1;
}
