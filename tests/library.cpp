#include "library.h"
#include "queue.h"
#include <bit>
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

void rejected(auto action, const string &why) {
  try {
    action();
  } catch (const std::runtime_error &e) {
    require(string(e.what()).find(why) != string::npos,
            "unexpected diagnostic " + string(e.what()));
    return;
  }
  throw std::runtime_error("missed diagnostic " + why);
}

struct Scratch {
  fs::path root;
  Scratch() {
    auto stamp = std::chrono::steady_clock::now().time_since_epoch().count();
    root = fs::temp_directory_path() / ("fc-library-" + to_string(stamp));
    require(fs::create_directory(root), "temporary directory already exists");
  }
  ~Scratch() {
    std::error_code ignored;
    fs::remove_all(root, ignored);
  }
};

// Export only generated statements. The Lean test shares proofs between
// payload specializations after checking the bodies are identical.
void arbiters(const Program &p, const std::set<string> &keys,
              unsigned minSize) {
  for (const auto &key : keys) {
    if (!key.starts_with("Arbiter"))
      continue;
    const auto n = unsigned(std::stoul(key.substr(7)));
    if (n < minSize)
      continue;
    const auto &cls = p.classes.at(key);
    const auto chosen = program_detail::field("chosen", false) + char(1) +
                        program_detail::word(std::bit_width(n - 1));
    require(n && cls.ports.ends_with(chosen), key + " chosen width");
    std::cout << key << '\n';
    for (const auto &statement : cls.body)
      std::cout << '\t' << statement << '\n';
  }
}

// Edit an actual source constructor. The two queue variants only differ by
// flow, so changing it should give exactly the body of the other variant.
void mutation(Tree tree, const Boundary &b, const Value &tile,
              const Program &reference, bool dump) {
  Scratch scratch;
  auto source = readSource(tree.boom / "ifu/frontend.scala");
  for (auto dir : {"common", "lsu", "exu", "ifu/bpd"}) {
    auto link = scratch.root / dir;
    fs::create_directories(link.parent_path());
    fs::create_directory_symlink(fs::absolute(tree.boom / dir), link);
  }
  fs::create_symlink(fs::absolute(tree.boom / "ifu/icache.scala"),
                     scratch.root / "ifu/icache.scala");
  tree.boom = scratch.root;
  const string needle =
      "Queue(new BranchPredictionBundle, 1, pipe=true, flow=true)";
  source.replace(source.find(needle), needle.size(),
                 "Queue(new BranchPredictionBundle, 1, pipe=true, flow=false)");
  std::ofstream(tree.boom / "ifu/frontend.scala") << source;
  auto generate = [&](const Value &params) {
    Program p;
    p.bundles = reference.bundles;
    Library library(tree, b, params);
    for (const auto &key : library.keys)
      p.classes[key].name = key;
    library.build(p, tree, params);
    return p;
  };
  auto changed = generate(tile);
  auto &body = changed.classes.at("Queue1_BranchPredictionBundle").body;
  require(body == reference.classes.at("Queue1_BranchPredictionBundle_Variant2")
                      .body &&
              body !=
                  reference.classes.at("Queue1_BranchPredictionBundle").body,
          "changing flow failed to change Queue behavior");
  // Mutating the library definitions must affect all instantiations even
  // when parent expressions, payload layouts, and link symbols stay fixed.
  require(!changed.classes.contains("Queue1_BranchPredictionBundle_Variant2"),
          "identical Queue arguments should share a specialization");
  const auto original = tree.chisel;
  tree.chisel = scratch.root / "chisel";
  fs::copy(original, tree.chisel, fs::copy_options::recursive);
  auto replace = [&](const string &file, const string &from, const string &to) {
    const auto path = tree.chisel / "util" / file;
    auto text = readSource(path);
    auto offset = text.rfind(from);
    require(offset != string::npos, "missing edit in " + file);
    text.replace(offset, from.size(), to);
    std::ofstream(path) << text;
  };
  replace("Arbiter.scala", "g && io.out.ready", "g || io.out.ready");
  replace("Decoupled.scala", "val full = ptr_match && maybe_full",
          "val full = ptr_match || maybe_full");
  replace("random/LFSR.scala", "16 -> Seq(Set(16, 14, 13, 11))",
          "16 -> Seq(Set(16, 14, 13, 10))");
  auto modified = generate(tile);
  for (auto key :
       {"Arbiter3_UInt5", "Queue4_STQEntry", "MaxPeriodFibonacciLFSR"})
    require(modified.classes.at(key).body != changed.classes.at(key).body,
            string("library mutation did not affect ") + key);
  replace("Counter.scala", "value := value + delta.U",
          "value := value - delta.U");
  require(generate(tile).classes.at("Queue4_STQEntry").body !=
              modified.classes.at("Queue4_STQEntry").body,
          "Counter mutation did not affect Queue");
  replace("random/PRNG.scala", "when(io.increment)", "when(!io.increment)");
  require(generate(tile).classes.at("MaxPeriodFibonacciLFSR").body !=
              modified.classes.at("MaxPeriodFibonacciLFSR").body,
          "PRNG base class mutation did not affect the LFSR");
  tree.chisel = original;

  auto edited = tile;
  edited.fields.at("dcache").fields.at("nMSHRs") = Value::integer(8);
  // Eight ordinary MSHRs and one MMIO responder. Discover the new
  // specializations directly from the wider cache parameters.
  auto wider = generate(edited);
  if (dump)
    arbiters(wider, Library(tree, b, edited).keys, 8);
  const auto &response = wider.classes.at("Arbiter9_BoomDCacheResp");
  require(response.body.at(0) == "io.chosen := 8.U(4.W)" &&
              response.body.at(1) == "io.out.bits := io.in[8].bits" &&
              std::find(response.body.begin(), response.body.end(),
                        "io.in[8].ready := _io_in_8_ready_T") !=
                  response.body.end(),
          "response arbitration did not expand with the MSHR count");
  edited = tile;
  edited.fields.at("core").fields.at("numIntPhysRegisters") =
      Value::integer(256);
  const auto expanded = generate(edited);
  const auto &feedback =
      expanded.classes.at("MaxPeriodFibonacciLFSR_Variant3").body;
  require(std::find(feedback.begin(), feedback.end(),
                    "val _T = xor(state[3], state[4])") != feedback.end(),
          "expected 8-bit LFSR from Chisel tap table");
}

void test(const fs::path &root, string_view mode) {
  Tree tree(root);
  auto cfg = meta::evaluate(root, "new WithNLargeBooms(64)");
  auto b = boundary(tree);
  Library library(tree, b, cfg.tiles.front().at("tileParams"));
  const auto &keys = library.keys;
  require(keys.size() == 27, "missing library specialization");
  Program generated("cold/boom", keys);
  for (const auto &key : keys)
    generated.classes[key].name = key;
  library.build(generated, tree, cfg.tiles.front().at("tileParams"));
  if (mode == "--feedback") {
    for (auto &[key, cls] : generated.classes) {
      if (cls.base != "MaxPeriodFibonacciLFSR")
        continue;
      std::cout << key << '\n';
      for (const auto &line : cls.body)
        std::cout << '\t' << line << '\n';
    }
    return;
  }
  const bool dump = mode == "--arbiters";
  if (dump)
    arbiters(generated, keys, 1);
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
  QueueSites queues;
  auto checkQueue = [&](unsigned depth, bool pipe) {
    queues.add(generated, "Queue1_FetchBundle", "FetchBundle",
               "DecoupledIO_FetchBundle", depth, pipe, false);
  };
  checkQueue(1, true);
  rejected([&] { checkQueue(1, false); }, "inconsistent Queue specialization");
  rejected([&] { checkQueue(0, true); }, "requires a depth");
  mutation(tree, b, cfg.tiles.front().at("tileParams"), reference, dump);
}
} // namespace
int main(int argc, char **argv) try {
  string_view mode = argc == 3 ? argv[2] : "";
  if (argc != 2 &&
      !(argc == 3 && (mode == "--arbiters" || mode == "--feedback")))
    throw std::runtime_error(
        "expected Scala source tree [--arbiters|--feedback]");
  test(argv[1], mode);
  if (mode.empty())
    std::cout << "Native library generators matched 27 ported modules\n";
  return 0;
} catch (const std::exception &e) {
  std::cerr << e.what() << '\n';
  return 1;
}
