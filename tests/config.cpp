// Exercise native CDE against the same Scala files used by the Chisel oracle.
// Does not require Scala, JVM, native port sources or precompiled classes.
#include "config.h"
#include <chrono>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>

namespace fs = std::filesystem;
using meta::Config;
using meta::evaluate;
using meta::Value;
using std::string;

namespace {
void check(bool condition, const string &why) {
  if (!condition)
    throw std::runtime_error(why);
}

void serialization() {
  Value nested("Seq");
  nested.items = {Value("Seq"), Value::integer(-7), Value::boolean(true),
                  Value::string("x\"\\y")};
  Value product("Tile");
  product.fields["z"] = Value::boolean(false);
  product.fields["a"] = nested;
  check(product.json() ==
            R"({"type":"Tile","a":[[],-7,true,"x\"\\y"],"z":false})",
        "ordered CDE products, nested sequences and escaped strings");
  try {
    Value::string("invalid\nname").json();
  } catch (const std::runtime_error &) {
    return;
  }
  throw std::runtime_error("control character accepted in CDE JSON");
}

const Value &tile(const Config &cfg, size_t i = 0) {
  return cfg.tiles.at(i).at("tileParams");
}

void rejection(const fs::path &root, const string &expr, const string &why) {
  try {
    evaluate(root, expr);
  } catch (const std::runtime_error &e) {
    check(string(e.what()).find(why) != string::npos,
          string("unexpected error: ") + e.what());
    return;
  }
  throw std::runtime_error("accepted invalid Config " + expr);
}

void benchmark(const fs::path &root) {
  auto cfg = evaluate(root, R"(
    new Config((site, here, up) => {
      case MaxHartIdBits => 10
      case SystemBusKey => up(SystemBusKey, site).copy(beatBytes = 16)
    }) ++ new WithNLargeBooms(64) ++ new WithoutTLMonitors ++ new BaseSubsystemConfig
  )",
                      1, 64, 1);
  check(cfg.numTiles == 64 && cfg.tiles.size() == 64 && !cfg.monitorsEnabled,
        "benchmark composition");
  check(cfg.beatBytes == 16 && cfg.cacheBlockBytes == 64 && cfg.hartBits == 10,
        "benchmark site");
  for (int i = 0; i < 64; ++i) {
    const auto &tp = tile(cfg, i);
    const auto &core = tp.at("core");
    check(tp.at("tileId").asInt() == i, "BOOM hart indices");
    check(core.at("fetchWidth").asInt() == 8 &&
              core.at("decodeWidth").asInt() == 3 &&
              core.at("numRobEntries").asInt() == 96 &&
              core.at("numRasEntries").asInt() == 32,
          "Large BOOM defaults and overrides");
    auto &queues = core.at("issueParams").items;
    check(queues.size() == 4 && queues[2].at("issueWidth").asInt() == 3 &&
              queues[3].at("numEntries").asInt() == 24 &&
              queues[2].at("iqType").asInt() == 2,
          "Queue constructors and constants");
    check(tp.at("icache").at("fetchBytes").asInt() == 16,
          "BOOM Scala multiplication");
    const auto &bpd = core.at("branchPredictor");
    check(bpd.at("banks").items.size() == 5 &&
              bpd.at("banks").items.at(3).type == "BIMBranchPredictorBank" &&
              bpd.at("order").items.at(3).asString() == "ubtb" &&
              bpd.at("connections").items.at(1).at("src").asString() ==
                  "ubtb" &&
              bpd.at("output").asString() == "loop" &&
              bpd.at("invalidate").asBool(),
          "TAGE-L bank constructors and wiring");
  }
}

void compose(const fs::path &root) {
  auto cfg = evaluate(root, R"(
    new Config((s, h, parent) => {
      case SystemBusKey => parent(SystemBusKey, s).copy(beatBytes = h(CacheBlockBytes) / 4)
    }) ++ new WithCacheBlockBytes(128) ++ new WithL1ICacheSets(256)
       ++ new WithoutFPU ++ new WithNBoomPerfCounters(11)
       ++ new WithNLargeBooms(2) ++ new WithNBigCores(3)
       ++ new BaseSubsystemConfig
  )");
  check(cfg.numTiles == 5 && cfg.beatBytes == 32 && cfg.hartBits == 3,
        "CDE site/here/up");
  check(tile(cfg, 0).at("tileId").asInt() == 3 &&
            tile(cfg, 4).at("tileId").asInt() == 2,
        "composed offset and immutable append");
  check(tile(cfg).at("core").at("nPerfCounters").asInt() == 11 &&
            tile(cfg, 2).at("core").at("nPerfCounters").asInt() == 0,
        "BOOM type guard");
  check(tile(cfg, 2).at("icache").at("nSets").asInt() == 256 &&
            tile(cfg, 2).at("icache").at("rowBits").asInt() == 256 &&
            tile(cfg, 2).at("dcache").at("blockBytes").asInt() == 128,
        "Rocket site override");
  check(tile(cfg).at("icache").at("nSets").asInt() == 64 &&
            tile(cfg).at("core").at("fpu").type == "FPUParams" &&
            tile(cfg, 3).at("core").at("fpu").type == "None",
        "Rocket modifier type guard");
  for (auto size : {"Big", "Small", "Med", "Huge"}) {
    auto rocket = evaluate(root, "new WithN" + string(size) + "Cores(7)");
    check(rocket.numTiles == 7 && tile(rocket, 6).at("tileId").asInt() == 6,
          "Rocket tabulation");
  }
  auto rv32 = evaluate(root, "new WithRV32 ++ new WithNBigCores(1)");
  check(tile(rv32).at("core").at("xLen").asInt() == 32 &&
            tile(rv32).at("core").at("fpu").at("fLen").asInt() == 32,
        "nested option closure");
  for (auto size : {"Small", "Medium", "Large", "Mega", "MegaTapeout", "Giga",
                    "CS152Baseline", "CS152Default"}) {
    auto boom = evaluate(root, "new WithN" + string(size) + "Booms()");
    check(boom.numTiles == 1 && tile(boom).at("core").type == "BoomCoreParams",
          "BOOM default constructor");
  }
  auto fast =
      evaluate(root, "new WithNMegaTapeoutBooms(1, singlePorted=false)");
  auto &tage =
      tile(fast).at("core").at("branchPredictor").at("banks").items.at(0);
  check(!tage.at("args").items.at(0).at("singlePorted").asBool(),
        "closure capture");
}

void adapters(const fs::path &root) {
  auto cfg = evaluate(root, R"(
    new Config((s,h,u) => {
      case SystemBusKey => u(SystemBusKey, s).copy(beatBytes = 16)
    }) ++ new WithNAdapterCores("Local_CPU", 2) ++ new WithNBigCores(1)
       ++ new WithNAdapterCores(name = "Local_CPU", n = 1)
       ++ new WithNLargeBooms(1) ++ new WithNAdapterCores("Other32", 1)
       ++ new BaseSubsystemConfig
  )");
  check(cfg.numTiles == 6 && cfg.hartBits == 3 && cfg.beatBytes == 16,
        "adapter site parameter propagation");
  check(cfg.memoryTransactions == 8, "default fabric credits");
  auto wt = evaluate(root, R"(
    new Config((s,h,u) => { case NativeMemoryTransactions => 16 })
      ++ new WithNAdapterCores("Snooped", 2, "axi4wt", 4, 0, 5)
  )");
  check(wt.memoryTransactions == 16 && wt.numTiles == 2 &&
            tile(wt).at("protocol").asString() == "axi4wt",
        "CDE write-through client with independent fabric depth");
  rejection(root, R"(new Config((s,h,u) => { case NativeMemoryTransactions => 3 })
                  ++ new WithNBigCores(1))", "NativeMemoryTransactions");
  int expected[] = {4, 5, 3, 2, 1, 0};
  for (size_t i = 0; i < cfg.tiles.size(); ++i) {
    const auto &p = tile(cfg, i);
    check(p.at("tileId").asInt() == expected[i], "mixed adapter IDs");
    if (i == 2 || i == 4) {
      check(cfg.tiles[i].type == (i == 2 ? "RocketTileAttachParams"
                                         : "BoomTileAttachParams"),
            "upstream tile projection");
      continue;
    }
    check(cfg.tiles[i].type == "AdapterTileAttachParams" &&
              p.at("name").asString() == (i == 5 ? "Other32" : "Local_CPU") &&
              p.at("beatBytes").asInt() == 16 &&
              p.at("wordBytes").asInt() == 4 &&
              p.at("endSourceId").asInt() == 1 && p.fields.size() == 5,
          "adapter attachment parameters");
  }
  auto mixed = evaluate(root, R"(
    new WithNAdapterCores("Cached", 2, "tlc", 3, 2, 0)
      ++ new WithNAdapterCores("AXI", 1, protocol="axi4", endSourceId=8,
                               idBits=6, probeSource=0)
      ++ new WithNAdapterCores("Legacy", 1)
  )");
  const auto &tlc = tile(mixed, 1);
  const auto &axi = tile(mixed, 2);
  check(mixed.numTiles == 4 && tlc.at("tileId").asInt() == 3 &&
            tlc.at("protocol").asString() == "tlc" &&
            tlc.at("endSourceId").asInt() == 3 &&
            tlc.at("probeSource").asInt() == 2 &&
            tlc.at("idBits").asInt() == 0 && tlc.at("wordBytes").asInt() == 0 &&
            axi.at("tileId").asInt() == 1 && axi.at("beatBytes").asInt() == 16 &&
            axi.at("protocol").asString() == "axi4" &&
            axi.at("endSourceId").asInt() == 8 &&
            axi.at("probeSource").asInt() == 0 &&
            axi.at("idBits").asInt() == 6 && axi.at("wordBytes").asInt() == 8 &&
            tile(mixed, 3).fields.size() == 5,
        "protocol-specific CDE adapter parameters");
  for (auto args : {"0,0,0", "17,0,0", "3,3,0", "1,0,1"})
    rejection(root, string(R"(new WithNAdapterCores("C",1,"tlc",)") + args + ")",
              "invalid TL-C");
  for (auto args : {"1,0,1", "3,0,2", "32,0,2", "8,1,2", "8,0,0", "8,0,9"})
    rejection(root, string(R"(new WithNAdapterCores("A",1,"axi4",)") + args + ")",
              "invalid AXI4");
  rejection(root, R"(new WithNAdapterCores("C",1,"tlc",2,0))", "missing required");
  rejection(root, R"(new WithNAdapterCores("A",1,"axi",2,0,2))", "unknown CPU");
  rejection(root, R"(new Config((s,h,u) => {case CacheBlockBytes => 32})
                  ++ new WithNAdapterCores("C",1,"tlc",1,0,0))", "invalid TL-C");
  rejection(root, R"(new Config((s,h,u) => {
                    case SystemBusKey => u(SystemBusKey, s).copy(beatBytes = 8)
                  }) ++ new WithNAdapterCores("A",1,"axi4",2,0,1))", "invalid AXI4");
  rejection(root, R"(new WithNAdapterCores("0CPU", 2))", "invalid adapter");
  rejection(root, R"(new WithNAdapterCores("X.Y", 2))", "invalid adapter");
  rejection(root, R"(new WithNAdapterCores("CPU", 0))", "adapter count");
  rejection(root, R"(new WithNAdapterCores("CPU", 65))", "adapter count");
  rejection(root, "new WithNAdapterCores(2, 2)", "expected String");
}

// A temporary copy of the source under test leaves the reference inputs intact.
struct Scratch {
  fs::path root;
  explicit Scratch(const fs::path &sources) {
    auto stamp = std::chrono::steady_clock::now().time_since_epoch().count();
    root = fs::temp_directory_path() / ("fc-test-cde-" + std::to_string(stamp));
    if (!fs::create_directory(root))
      throw std::runtime_error("temporary directory exists");
    for (auto part : {"rocket-chip/src/main/scala", "boom/src/main/scala/v4"}) {
      fs::create_directories(root / part);
      for (auto &entry : fs::recursive_directory_iterator(sources / part)) {
        if (!entry.is_regular_file() || entry.path().extension() != ".scala")
          continue;
        auto path = root / entry.path().lexically_relative(sources);
        fs::create_directories(path.parent_path());
        fs::create_symlink(fs::absolute(entry.path()), path);
      }
    }
  }
  ~Scratch() {
    std::error_code ignored;
    fs::remove_all(root, ignored);
  }
};

void mutation(const fs::path &sources) {
  Scratch scratch(sources);
  auto path =
      scratch.root / "boom/src/main/scala/v4/common/config-mixins.scala";
  std::ifstream stream(path);
  string text((std::istreambuf_iterator<char>(stream)),
              std::istreambuf_iterator<char>());
  string before = "numRobEntries = 96";
  text.replace(text.find(before), before.size(),
               "numRobEntries = (5 + 2) * 16");
  string edge = "bim.io.resp_in(0)   := ubtb.io.resp";
  text.replace(text.find(edge), edge.size(), "bim.io.resp_in(0)   := resp_in");
  check(fs::is_symlink(path), "expected isolated test source");
  fs::remove(path);
  std::ofstream(path) << text;
  auto changed = evaluate(scratch.root, "new WithNLargeBooms(2)");
  const auto &core = tile(changed).at("core");
  check(core.at("numRobEntries").asInt() == 112, "arithmetic source edit");
  check(core.at("branchPredictor")
                .at("connections")
                .items.at(1)
                .at("src")
                .asString() == "resp_in",
        "predictor edge edit");
  text.replace(text.find("(5 + 2) * 16"), string("(5 + 2) * 16").size(),
               "unknownDSL(96)");
  std::ofstream(path) << text;
  rejection(scratch.root, "new WithNLargeBooms(2)", "unsupported constructor");
}
} // namespace

int main(int argc, char **argv) {
  try {
    if (argc != 2)
      throw std::runtime_error("usage: test-config SOURCE_ROOT");
    auto sources = fs::canonical(argv[1]);
    serialization();
    benchmark(sources);
    compose(sources);
    adapters(sources);
    mutation(sources);
    rejection(sources, "new WithNLargeBooms(badArg = 2)",
              "unknown named argument");
    rejection(sources, "new WithNBigCores()", "missing required");
    rejection(sources, "new WithNLargeBooms(3 / 0)", "division by zero");
    rejection(sources, "new WithNLargeBooms(4097)", "range is too large");
    rejection(sources,
              "new Config((s,h,u) => { case NumTiles => s(NumTiles) })",
              "cyclic");
    rejection(sources, "new Config((s,h,u) => { case NumTiles => 2 })",
              "disagrees");
    rejection(sources, "new WithNLargeBooms(1) ++ new Unsupported",
              "unsupported Config");
    std::cout << "PASS: native CDE, mixed Rocket/BOOM, default and copied "
                 "parameters, lambdas, source edits and errors\n";
  } catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
  }
}
