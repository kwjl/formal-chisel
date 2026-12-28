// These tests construct interface types from generated Scala syntax and
// upstream sources only. In particular no port or type schema is loaded.
#include "records.h"
#include "width_eval.h"
#include <chrono>
#include <fstream>
#include <iostream>
#include <numeric>

namespace {
using namespace native::upstream;
using namespace native::upstream::elab;
namespace tl = native::diplomacy;

struct Temp {
  fs::path dir;
  Temp() {
    auto id = std::chrono::steady_clock::now().time_since_epoch().count();
    dir = fs::temp_directory_path() / ("fc-interface-" + to_string(id));
    require(fs::create_directory(dir), "scratch path already exists");
  }
  ~Temp() {
    std::error_code ignored;
    fs::remove_all(dir, ignored);
  }
  fs::path write(const string &name, const string &text) const {
    auto file = dir / name;
    std::ofstream out(file);
    out.exceptions(std::ios::badbit | std::ios::failbit);
    out << text;
    out.close();
    return file;
  }
};

void replace(string &s, const string &match, const string &with) {
  auto i = s.find(match);
  require(i != string::npos, "missing mutation site: " + match);
  s.replace(i, match.size(), with);
}
template <typename F> void rejects(F fn, const string &why) {
  try {
    fn();
  } catch (const std::runtime_error &e) {
    require(string(e.what()).find(why) != string::npos, e.what());
    return;
  }
  throw std::runtime_error("accepted invalid input, expected " + why);
}

void arithmetic(const Temp &tmp) {
  auto value = [&](const string &rhs) {
    Source s(tmp.write("width.scala", rhs));
    return evalWidth(s.root,
                     {{"edge.bundle.dataBits", 128}, {"Payload.getWidth", 17}});
  };
  require(value("width = ((edge.bundle.dataBits/8) + 1).W") == 17,
          "parameter selection");
  require(value("if (false) unknown else (log2Up(1) + log2Ceil(1))") == 1,
          "lazy width");
  require(value("Seq(8, new Payload().getWidth, 4).max.W") == 17,
          "width collection");
  require(value("true || (1 / 0 > 4)") == 1, "short circuit");
  require(value("((3 + 2 * 4) << 2) min 50") == 44,
          "Scala operator precedence");
  require(value("math.max(new Payload.getWidth, 5).min(12)") == 12,
          "selection and member call");
  Source tuple(tmp.write("tuple.scala",
                         "(64, true) match { case (_, false) => (0, 0); "
                         "case (64, true) => (4, 16) }"));
  require(widthMatch(tuple.root, {}) == vector<int>{4, 16}, "tuple widths");
  rejects([&] { value("1 / 0"); }, "division by zero");
  rejects([&] { value("2 << 31"); }, "overflow");
  rejects([&] { value("(1 + missing).W"); }, "unbound width");
  rejects([&] { value("f(8)"); }, "unknown width function");
}

void check(const Records &records, const string &name, const string &field) {
  auto &fields = records.at(name);
  require(std::find(fields.begin(), fields.end(), field) != fields.end(),
          "missing " + field + " on " + name);
}

void test(const fs::path &root, const Temp &tmp) {
  Tree tree(root);
  auto tile = ::meta::evaluate(root, "new WithNLargeBooms(64)")
                  .tiles.front()
                  .at("tileParams");
  string design = readSource("cold/src/main/scala/Elaborate.scala");
  string tileSrc = readSource(tree.boom / "common/tile.scala");
  string icache = readSource(tree.boom / "ifu/icache.scala");
  string dcache = readSource(tree.boom / "lsu/dcache.scala");
  string hierarchy =
      readSource(tree.rocket / "subsystem/HierarchicalElement.scala");
  tl::Parameters params;
  params.hierarchyScala = hierarchy;
  params.tileIds.resize(64);
  std::iota(params.tileIds.begin(), params.tileIds.end(), 0);
  params.tileScala = tileSrc;
  params.icacheScala = icache;
  params.dcacheScala = dcache;
  auto generate = [&]() {
    Records result;
    interfaceTypes(result, tree, tl::negotiate(design, params), tile);
    return result;
  };
  auto original = generate();
  check(original, "AutoBundle_10", "out: TLBundle");
  check(original, "AutoBundle_11", "master_out: TLBundle_2");
  check(original, "TLBundleD", "sink: U4");
  check(original, "TLBundleA", "mask: U16");
  check(original, "TLBundleA_3", "data: U128");
  check(original, "TLBEntry", "data: Vec(4, U42)");
  check(original, "BPControl", "action: U1");
  check(original, "BoomDCacheReqInternal", "way_en: U8");
  check(original, "Bundle_103", "customCSRs: Vec(4, CustomCSRIO)");

  replace(design, "endSinkId = 16", "endSinkId = 32");
  params.fetchBytes = 8;
  params.dcacheRowBits = 64;
  tile.fields.at("dcache").fields.at("rowBits") = Value::integer(64);
  tile.fields.at("dcache").fields.at("nWays") = Value::integer(2);
  tile.fields.at("core").fields.at("useBPWatch") = Value::boolean(true);
  auto changed = generate();
  check(changed, "TLBundleD", "sink: U5");
  check(changed, "TLBundleD_2", "sink: U5");
  check(changed, "TLBundleA", "mask: U8");
  check(changed, "TLBundleA_3", "data: U128");
  check(changed, "BPControl", "action: U3");
  check(changed, "BPControl", "reserved: U38");
  check(changed, "BoomDCacheReqInternal", "way_en: U2");
  check(changed, "L1DataWriteReq", "data: U64");

  // A private source tree links unmodified inputs read-only. Mutate an
  // inherited class and a packed record, including direction and width.
  for (auto &file : fs::directory_iterator(tree.rocket)) {
    auto name = file.path().filename();
    if (name != "rocket") {
      fs::create_directory_symlink(fs::absolute(file.path()), tmp.dir / name);
      continue;
    }
    fs::create_directory(tmp.dir / name);
    for (auto &unit : fs::directory_iterator(file.path())) {
      auto leaf = unit.path().filename();
      if (leaf != "TLB.scala" && leaf != "HellaCache.scala")
        fs::create_symlink(fs::absolute(unit.path()), tmp.dir / name / leaf);
    }
  }
  auto tlb = readSource(tree.rocket / "rocket/TLB.scala");
  auto hc = readSource(tree.rocket / "rocket/HellaCache.scala");
  string cls =
      "class TLBEntryData(implicit p: Parameters) extends CoreBundle()(p) {";
  replace(tlb, cls,
          cls + "\n  val extras = Vec(2, UInt((log2Ceil(xLen / 8) + 1).W))");
  string mixin = "trait HasCoreData extends HasCoreParameters {";
  replace(hc, mixin, mixin + "\n  val check = Input(Bool())");
  tmp.write("rocket/TLB.scala", tlb);
  tmp.write("rocket/HellaCache.scala", hc);
  tree.rocket = tmp.dir;
  auto edited = generate();
  check(edited, "TLBEntry", "data: Vec(4, U50)");
  check(edited, "TLBEntry_2", "data: Vec(1, U50)");
  check(edited, "HellaCacheResp", "flip check: U1");
  check(edited, "HellaCacheReq", "flip check: U1");
  check(edited, "HellaCacheWriteData", "flip check: U1");
  replace(tlb, "log2Ceil(xLen / 8)", "unknownWidth(xLen)");
  tmp.write("rocket/TLB.scala", tlb);
  rejects(generate, "unknown width function");
}
void rocket(const fs::path &root) {
  Tree tree(root);
  tree.boom.clear();
  tl::Parameters params;
  params.rocket = true;
  params.tileIds.resize(64);
  std::iota(params.tileIds.begin(), params.tileIds.end(), 0);
  auto src = [&](string name) { return readSource(tree.rocket / name); };
  auto rt = src("tile/RocketTile.scala"), dc = src("rocket/HellaCache.scala"),
       ic = src("rocket/ICache.scala"), front = src("rocket/Frontend.scala"),
       base = src("subsystem/HierarchicalElement.scala");
  params.tileScala = rt;
  params.dcacheScala = dc;
  params.icacheScala = ic;
  params.frontendScala = front;
  params.hierarchyScala = base;
  auto tile = ::meta::evaluate(root, "new WithNBigCores(64)")
                  .tiles.front()
                  .at("tileParams");
  params.nMSHRs = tile.at("dcache").at("nMSHRs").asInt();
  params.fetchBytes = tile.at("icache").at("fetchBytes").asInt();
  auto boundary =
      tl::negotiate(readSource("examples/RocketBoundary.scala"), params);
  auto generate = [&]() {
    Records r;
    interfaceTypes(r, tree, boundary, tile);
    return r;
  };
  auto original = generate();
  check(original, "RocketTLBPort", "flip req: DecoupledIO_TLBReq_2");
  check(original, "RocketHellaPorts", "flip requestor: Vec(2, HellaCacheIO)");
  check(original, "RocketICacheErrors", "bus: Valid_U32");
  require(original.at("RocketICacheErrors").size() == 1,
          "unexpected disabled ECC fields");
  auto &cache = tile.fields.at("icache").fields;
  auto &core = tile.fields.at("core").fields;
  cache.at("dataECC") = Value::string("parity");
  core.at("nBreakpoints") = Value::integer(3);
  core.at("branchPredictionModeCSR") = Value::boolean(true);
  auto changed = generate();
  check(changed, "RocketICacheErrors", "correctable: Valid_U32");
  require(changed.at("RocketICacheErrors").size() == 2,
          "unexpected ITIM fields");
  check(changed, "RocketBreakpointIO", "flip bp: Vec(3, Passive(BP))");
  check(changed, "BoomCustomCSRs", "csrs: Vec(5, CustomCSRIO)");
  cache.at("itimAddr") = Value::integer(64);
  check(generate(), "RocketICacheErrors", "uncorrectable: Valid_U32");
  cache.at("dataECC") = Value::string("bad");
  rejects(generate, "unrecognized ECC");
}
} // namespace

int main(int argc, char **argv) {
  try {
    require(argc == 2, "expected upstream source path");
    Temp temp;
    arithmetic(temp);
    test(argv[1], temp);
    rocket(argv[1]);
    std::cout << "PASS: source-derived interfaces, packed widths and "
                 "negotiated TileLink parameters\n";
  } catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 1;
  }
}
