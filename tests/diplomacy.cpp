#include "diplomacy.h"

#include <filesystem>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>

namespace {
using namespace native::diplomacy;
using std::string;
using std::filesystem::path;

void check(bool ok, const string &msg) {
  if (!ok)
    throw std::runtime_error(msg);
}
string load(const path &name) {
  std::ifstream f(name);
  check(bool(f), "missing " + name.string());
  std::ostringstream s;
  s << f.rdbuf();
  return s.str();
}
string edit(string s, const string &src, const string &dest) {
  auto i = s.find(src);
  check(i != string::npos, "no match " + src);
  return s.replace(i, src.size(), dest);
}
void rejected(auto fn, const string &why) {
  try {
    fn();
  } catch (const std::runtime_error &e) {
    check(string(e.what()).find(why) != string::npos,
          "unexpected message: " + string(e.what()));
    return;
  }
  throw std::runtime_error("accepted invalid graph, expected " + why);
}
void graphs() {
  const Transfer ram{1, 64};
  const Region low{0, 0xfff, "UNCACHED", false, {}, {}, ram, ram, ram, 0};
  const Manager m{{low}, 16, 0, 1};
  Graph pass;
  pass.client("in", {{3}, {8}});
  pass.adapter("widget", 8);
  pass.manager("out", {m, m});
  // Connect before querying either endpoint. Two ports must travel through
  // the same adapter, with a different beat size on each side.
  pass.bind("out", ":*=", "widget");
  pass.bind("widget", ":=*", "in");
  auto edges = pass.resolve();
  check(edges.size() == 4 && edges[0].dataBits == 128 &&
            edges[2].dataBits == 64 && edges[1].sourceBits == 3 &&
            edges[0].sourceBits == 2 && edges[1].sinkPort == 1 &&
            edges[3].sourcePort == 1,
        "adapter port expansion");
  Graph x;
  x.client("a", {{3}});
  x.client("b", {{5}});
  x.crossbar("x");
  x.manager("m", {m});
  x.bind("x", ":=", "a");
  x.bind("x", ":=", "b");
  x.bind("m", ":=", "x");
  auto merged = x.resolve();
  check(merged[0].sourceOffset == 8 && merged[1].sourceOffset == 0 &&
            merged[2].endSourceId == 11 && merged[2].sourceBits == 4,
        "source remapping");
  Graph cycle;
  cycle.adapter("a");
  cycle.adapter("b");
  cycle.bind("a", ":=", "b");
  cycle.bind("b", ":=", "a");
  rejected([&] { cycle.resolve(); }, "cycle");
  Graph stars;
  stars.adapter("p");
  stars.adapter("q");
  stars.bind("p", ":=*", "q");
  stars.bind("q", ":=*", "p");
  rejected([&] { stars.resolve(); }, "cyclic star");
  rejected([&] { pass.bind("in", ":=", "out"); }, "reversed node");
  rejected([&] { pass.bind("widget", ":=", "missing"); }, "unknown node");
  rejected([&] { pass.adapter("bad", 3); }, "invalid adapter width");
  Graph mismatched;
  mismatched.client("src", {{1}, {1}});
  mismatched.manager("dst", {m});
  mismatched.bind("dst", ":=", "src");
  rejected([&] { mismatched.resolve(); }, "port count mismatch");
  Graph bad;
  bad.client("src", {{1}, {1}});
  bad.manager("dst", {m, m});
  bad.bind("dst", ":=*", "src");
  bad.bind("dst", ":=*", "src");
  rejected([&] { bad.resolve(); }, "ambiguous star");
}

void adapterClients() {
  const Transfer words{1, 64}, line{64, 64};
  const Region ram{0x80000000, 0x3fff, "TRACKED", true, line, line,
                   words, words, words, -1};
  const Region rom{0x10000, 0x3fff, "UNCACHED", true, {}, {}, words,
                   {}, {}, 0};
  auto resolve = [&](const Region &memory, unsigned beat) {
    Graph g;
    g.client("tile0", {{1, 0, 0, 4}});
    g.client("tile1", {{3, 64}});
    g.client("tile2", {{1, 0, 0, 4}});
    g.manager("manager", {{{memory, rom}, beat, 16, 1}});
    elaborate(g, R"(
      val x = LazyModule(new TLXbar)
      Seq(tile2, tile1, tile0).foreach { port => x.node := port }
      manager := x.node
    )");
    return g.resolve();
  };
  auto edges = resolve(ram, 16);
  check(edges.size() == 4 && edges[0].wordBytes == 4 &&
            edges[0].source == "tile2" && edges[0].sourceOffset == 5 &&
            edges[2].source == "tile0" && edges[2].sourceOffset == 4 &&
            !edges[0].hasBCE && !edges[2].hasBCE && edges[1].hasBCE &&
            edges[1].sourceOffset == 0 && edges[1].wordBytes == 0 &&
            edges[2].sinkPort == 2 && edges[3].hasBCE &&
            edges[3].endSourceId == 6 && edges[3].dataBits == 128,
        "heterogeneous coherent and uncached adapter clients");
  auto changed = ram;
  changed.putPartial = {};
  rejected([&] { resolve(changed, 16); }, "PutPartial");
  changed = ram;
  changed.get = {8, 64};
  rejected([&] { resolve(changed, 16); }, "Get");
  rejected([&] { resolve(ram, 2); }, "word exceeds");

  const Client tlc{3, 64, 0, 0, Protocol::TLC, 2, 0};
  const Client axi{8, 0, 0, 8, Protocol::AXI4, 0, 6};
  Graph mixed;
  mixed.client("axim", {axi});
  mixed.client("cache", {tlc});
  mixed.manager("mem", {{{ram, rom}, 16, 16, 1}});
  elaborate(mixed, R"(
    val x = LazyModule(new TLXbar)
    Seq(axim, cache).foreach { port => x.node := port }
    mem := x.node
  )");
  auto ports = mixed.resolve();
  check(ports.size() == 3 && ports[0].protocol == Protocol::AXI4 &&
            ports[0].wordBytes == 8 && ports[0].idBits == 6 &&
            !ports[0].hasBCE && ports[0].probeBytes == 0 &&
            ports[0].sourceOffset == 0 && ports[0].sourceBits == 3 &&
            ports[1].protocol == Protocol::TLC && ports[1].hasBCE &&
            ports[1].probeBytes == 64 && ports[1].probeSource == 2 &&
            ports[1].sourceOffset == 8 && ports[1].endSourceId == 3 &&
            ports[2].protocol == Protocol::Native && ports[2].hasBCE &&
            ports[2].endSourceId == 11 && !ports[2].idBits &&
            !ports[2].probeSource && !ports[2].wordBytes,
        "AXI4 and TL-C retain local capabilities across a shared nexus");
  auto connect = [](Client client, Region r, unsigned beat = 16) {
    Graph graph;
    graph.client("processor", {client});
    graph.manager("memory", {{{r}, beat, r.acquireB.max ? 16u : 0u, 1}});
    graph.bind("memory", ":=", "processor");
    return graph.resolve().at(0);
  };
  auto single = connect({1, 64, 0, 0, Protocol::TLC}, ram);
  check(single.hasBCE && single.endSourceId == 1, "single-source TL-C");
  const Client wt{4, 0, 0, 8, Protocol::AXI4WT, 0, 4};
  auto snooped = connect(wt, ram);
  check(snooped.protocol == Protocol::AXI4WT && !snooped.hasBCE &&
            snooped.endSourceId == 4, "snooped write-through AXI4");
  changed = ram;
  changed.get = {1, 8};
  rejected([&] { connect(wt, changed); }, "sector reads");
  changed = ram;
  changed.putPartial = {1, 4};
  rejected([&] { connect(wt, changed); }, "atomic writeback");
  auto uncached = ram;
  uncached.kind = "UNCACHED";
  uncached.acquireB = uncached.acquireT = {};
  auto multi = connect(axi, uncached);
  check(!multi.hasBCE && multi.endSourceId == 8 && multi.endSinkId == 0,
        "multi-source AXI4 without a coherent manager");
  rejected([&] { connect(tlc, uncached); }, "coherent manager");
  changed = ram;
  changed.acquireT = {};
  rejected([&] { connect(tlc, changed); }, "64-byte Acquire");
  changed = ram;
  changed.get = {2, 64};
  rejected([&] { connect(axi, changed); }, "Get");
  changed = ram;
  changed.putPartial = {2, 64};
  rejected([&] { connect(axi, changed); }, "PutPartial");
  rejected([&] { connect(axi, ram, 8); }, "16-byte TileLink beat");
  rejected([&] { connect(tlc, ram, 8); }, "16-byte TileLink beat");
  rejected([&] { connect({3, 64, 0, 0, Protocol::TLC, 3}, ram); },
           "invalid TL-C");
  rejected([&] { connect({3, 0, 0, 8, Protocol::AXI4, 0, 2}, ram); },
           "invalid AXI4");
  rejected([&] { connect({2, 64, 0, 8, Protocol::AXI4, 0, 2}, ram); },
           "invalid AXI4");
}

void expressions() {
  const Transfer ram{1, 64};
  const Region low{0, 0xfff, "UNCACHED", false, {}, {}, ram, ram, ram, 0};
  const Manager m{{low}, 16, 0, 1};
  Graph g;
  g.client("cpu.i", {{1}});
  g.client("cpu.d", {{5}});
  g.manager("out", {m});
  Environment env;
  env.aliases["dataPort"] = "cpu.d";
  env.parameters["rowBits"] = 64;
  env.conditions["adapt"] = true;
  elaborate(g, R"(
    class Path(bytes: Int)(implicit p: Parameters) extends LazyModule {
      lazy val node = if (adapt) TLWidthWidget(bytes) else TLIdentityNode()
      lazy val unreachable = TLWidthWidget(0)
      override lazy val module = new LazyModuleImp(this)
    }
    def connect(port: TLNode, mk: Int => TLNode) = {
      val resized = mk(rowBits / 8)
      resized := port
    }
    val fabric = LazyModule(new TLXbar)
    val make = (bytes: Int) => LazyModule(new Path(bytes)).node
    val ports = Seq(cpu.i, dataPort).map(p => connect(p, make))
    ports.foreach { p => fabric.node :=* p }
    val maybe = Some(fabric.node).map { n => TLBuffer() := n }
    out := maybe.getOrElse(TLWidthWidget(0))
  )",
            env);
  auto edges = g.resolve();
  check(edges.size() == 6 && edges.at(0).source == "cpu.i" &&
            edges.at(1).source == "cpu.d" && edges[0].dataBits == 64 &&
            edges[1].dataBits == 64 && edges[0].sink != edges[1].sink &&
            edges[2].sourceOffset == 8 && edges[3].sourceOffset == 0 &&
            edges.back().endSourceId == 9 && edges.back().dataBits == 128,
        "captured constructor and composed node handles");
  Graph star;
  star.client("source", {{1}, {3}});
  star.manager("target", {m, m});
  elaborate(star, R"(
    def pipeline(count: Int) = {
      val stages = Seq.fill(count)(TLBuffer())
      stages.foldRight(TLWidthWidget(4)) { (buffer, tail) => buffer :=* tail }
    }
    val path = pipeline(3)
    target :*= path :=* source
  )");
  auto multiple = star.resolve();
  check(multiple.size() == 10 && multiple.front().minLatency == 7 &&
            multiple[6].minLatency == 1 && multiple.back().dataBits == 32 &&
            multiple.back().sourceBits == 2,
        "curried by-name stages and star expansion");
  Graph clients;
  clients.manager("manager", {m, m});
  elaborate(clients, R"(
    def master(start: Int, end: Int) = TLMasterParameters.v1(
      name = "stream", sourceId = IdRange(start, end))
    val ports = Seq.tabulate(2) { i =>
      TLMasterPortParameters.v1(
          Seq(master(0, 1), master(1, 2 + i)),
          minLatency = i + 2)
    }
    val selected = (0 until 4).filterNot(_ == 3).flatMap { i =>
      Option.when(i < ports.size)(ports(i))
    }
    val source = TLClientNode(selected)
    manager :=* source
  )");
  auto generated = clients.resolve();
  check(generated.size() == 2 && generated[0].endSourceId == 2 &&
            generated[1].endSourceId == 3 && generated[0].clientLatency == 2 &&
            generated[1].clientLatency == 3,
        "dynamic TL master and port constructors");
  Graph invalid;
  invalid.manager("out", {m});
  rejected(
      [&] {
        elaborate(invalid, R"(
      val x = TLMasterParameters.v1("cpu", IdRange(0, 3))
      val y = TLMasterParameters.v1("dma", IdRange(2, 4))
      val input = TLClientNode(Seq(TLMasterPortParameters.v1(Seq(x,y))))
      out := input
    )");
      },
      "overlapping or noncontiguous");
  check(!invalid.contains("input"), "invalid client was registered");
  rejected(
      [&] {
        elaborate(invalid, R"(
       val x = TLMasterParameters.v1("cpu", requestFifo = true, requestFifo = false)
     )");
      },
      "duplicate client parameter");
  rejected(
      [&] {
        elaborate(invalid, R"(
       val x = TLMasterPortParameters.v1(Seq(), requestFields = Seq(1))
     )");
      },
      "unsupported nonempty TL client field");
  Graph atomic;
  atomic.client("a", {{2}});
  atomic.manager("b", {m});
  rejected(
      [&] {
        elaborate(atomic, "val bus = TLIdentityNode(); b := bus := missing");
      },
      "unknown TL");
  check(!atomic.contains("bus"), "failed elaboration leaked partial bindings");
  rejected([&] { elaborate(atomic, "lazy val cycle = cycle; b := cycle"); },
           "recursive lazy");
  rejected([&] { elaborate(atomic, "b := TLWidthWidget(3) := a"); },
           "invalid adapter width");
  rejected([&] { elaborate(atomic, "b := TLBuffer() := 5"); },
           "binding expects");
  elaborate(atomic, "val bus = TLIdentityNode(); b := bus := a");
  check(atomic.resolve().size() == 2, "recovery after failed elaboration");
}

void test(const path &root) {
  auto boom = root / "boom/src/main/scala/v4";
  string tile = load(boom / "common/tile.scala"),
         i = load(boom / "ifu/icache.scala"),
         d = load(boom / "lsu/dcache.scala");
  auto scala = load("cold/src/main/scala/Elaborate.scala");
  Parameters p;
  auto base = load(
      root / "rocket-chip/src/main/scala/subsystem/HierarchicalElement.scala");
  p.hierarchyScala = base;
  p.tileIds.resize(64);
  std::iota(p.tileIds.begin(), p.tileIds.end(), 0);
  p.tileScala = tile;
  p.icacheScala = i;
  p.dcacheScala = d;
  auto b = negotiate(scala, p);
  check(b.shortName() == "a32d128s4k4z4c",
        "wrong external width " + b.shortName());
  check(b.hartIdBits == 10 && b.resetVectorBits == 32 && b.interruptBits == 5 &&
            b.interrupts == std::vector<unsigned>{1, 2, 1, 1},
        "bridge ports");
  check(b.endSourceId == 9 && b.endSinkId == 16 && b.maxTransfer == 4096,
        "TL parameters");
  check(b.from("dcache.node").shortName() == "a32d128s3k4z4c", "dcache");
  check(b.from("frontend.masterNode").shortName() == "a32d128s1k4z4u",
        "icache");
  check(b.from("buffer").shortName() == b.shortName() &&
            b.from("buffer_3").shortName() == b.shortName(),
        "buffers");
  check(b.from("buffer_1").shortName() == b.from("dcache.node").shortName() &&
            b.from("buffer_2").shortName() ==
                b.from("frontend.masterNode").shortName(),
        "buffer wiring");
  check(b.from("buffer_2").sourceOffset == 8 &&
            b.from("dCacheTap").sourceOffset == 0,
        "TLXbar remap");
  check(b.from("widget").minLatency == 5 && b.minLatency == 1,
        "adapter latency");
  check(b.json().find("\"shortName\":\"a32d128s4k4z4c\"") != string::npos,
        "JSON");
  b.requireLargeBoom();
  // Move real tile subgraphs across function and LazyModule boundaries.
  auto adapted = edit(tile, "val dCacheTap = TLIdentityNode()", R"(
    def tap(n: TLNode) = n
    val renamedTap = tap(TLIdentityNode())
  )");
  adapted = edit(adapted, ":= dCacheTap :=", ":= renamedTap :=");
  adapted = edit(adapted, "TLWidthWidget(tileParams.icache.get.fetchBytes)",
                 "TLWidthWidget(tileParams.icache.get.fetchBytes / 2)");
  auto params = p;
  params.tileScala = adapted;
  auto widened = negotiate(scala, params);
  check(widened.from("frontend.masterNode").beatBytes == 8 &&
            widened.from("dcache.node").beatBytes == 16 &&
            widened.from("buffer_1").sink != "dCacheTap",
        "renamed graph dependencies");
  auto composed = edit(scala, "manager := boundary :=* tile.masterNode", R"(
    def wrap(edge: TLNode) = TLBuffer() := edge
    manager := wrap(boundary) :=* tile.masterNode
  )");
  auto wrapped = negotiate(composed, p);
  check(wrapped.edges.size() == b.edges.size() + 1 &&
            wrapped.from("masterNode").minLatency == 3,
        "inline boundary composition");
  auto changedBase = edit(base, "val tlOtherMastersNode = TLIdentityNode()",
                          "val tlOtherMastersNode = TLBuffer()");
  params = p;
  params.hierarchyScala = changedBase;
  check(negotiate(scala, params).from("dcache.node").minLatency == 7,
        "inherited base node declaration");
  auto variant = negotiate(edit(scala, "endSinkId = 16", "endSinkId = 32"), p);
  check(variant.sinkBits == 5 && variant.from("dcache.node").sinkBits == 5,
        "reverse sink propagation");
  auto latency = negotiate(edit(scala, "minLatency = 1", "minLatency = 2"), p);
  check(latency.shortName() == b.shortName(), "latency should preserve widths");
  rejected([&] { latency.requireLargeBoom(); }, "manager incompatible");
  auto irqs = negotiate(edit(scala, "num = 2", "num = 3"), p);
  check(irqs.interruptBits == 6, "interrupt width propagation");
  rejected([&] { irqs.requireLargeBoom(); }, "interrupt or bundle");
  auto bridge = negotiate(edit(scala, "UInt(32.W)", "UInt(40.W)"), p);
  check(bridge.resetVectorBits == 40, "BundleBridge width propagation");
  auto narrow = edit(scala, "1, 4096", "1, 64");
  check(negotiate(narrow, p).sizeBits == 3, "TL size width");
  rejected([&] { negotiate(edit(scala, "0x80000000L", "0L"), p); },
           "overlapping manager");
  rejected([&] { negotiate(edit(scala, "1, 4096", "1, 4095"), p); },
           "invalid TransferSizes");
  rejected(
      [&] { negotiate(edit(scala, "endSinkId = 16", "endSinkId = 0"), p); },
      "sink IDs");
  rejected(
      [&] { negotiate(edit(scala, "tile.intInwardNode := debug", ""), p); },
      "interrupt");
  rejected(
      [&] {
        negotiate(edit(scala, "manager := boundary", "manager := absent"), p);
      },
      "unknown TL");
  rejected(
      [&] {
        negotiate(edit(scala, "override lazy",
                       "val surprise = unknown() override lazy"),
                  p);
      },
      "unsupported boundary");
  auto mutation = p;
  mutation.tileIds.back() = 0;
  rejected([&] { negotiate(scala, mutation); }, "tile ID order");
  mutation = p;
  mutation.hartIdBits = 5;
  rejected([&] { negotiate(scala, mutation); }, "hart ID truncation");
  mutation = p;
  mutation.fetchBytes = 8;
  rejected([&] { negotiate(scala, mutation); }, "rowBits");
  mutation.dcacheRowBits = 64;
  auto halved = negotiate(scala, mutation);
  check(halved.dataBits == 128 && halved.from("dcache.node").dataBits == 64 &&
            halved.from("frontend.masterNode").dataBits == 64,
        "width adaptation");
  string changed = edit(i, "1 + icacheParams.prefetch.toInt",
                        "3 + icacheParams.prefetch.toInt");
  mutation = p;
  mutation.icacheScala = changed;
  auto ic = negotiate(scala, mutation);
  check(ic.endSourceId == 11 && ic.from("frontend.masterNode").sourceBits == 2,
        "mutated ICache IdRange");
  mutation = p;
  mutation.nMSHRs = 8;
  check(negotiate(scala, mutation).sourceBits == 5, "DCache client count");
  // A port may be assembled in ordinary user code. Its ID ranges and
  // latency have to follow the chosen sequence and its helper definitions.
  auto viaMethod = edit(d, "protected def cacheClientParameters", R"(
    private def advertised = Seq(2, 3).max
    def clients = cacheClientParameters ++ mmioClientParameters
    protected def cacheClientParameters)");
  viaMethod = edit(viaMethod, "cacheClientParameters ++ mmioClientParameters,",
                   "clients,");
  viaMethod = edit(viaMethod, "minLatency = 1", "minLatency = advertised");
  params = p;
  params.dcacheScala = viaMethod;
  auto custom = negotiate(scala, params);
  check(custom.from("dcache.node").clientLatency == 3,
        "source-defined client sequence and port latency");
  rejected([&] { custom.requireLargeBoom(); }, "crossbar or cache ports");
  auto helper = edit(
      viaMethod, "def clients = cacheClientParameters ++ mmioClientParameters",
      "def clients = Seq(cacheClientParameters, "
      "mmioClientParameters).flatMap(xs => xs).filter(_.sourceId.end > 0)");
  params.dcacheScala = helper;
  check(negotiate(scala, params).json() == custom.json(),
        "higher-order client selection");
  auto key = edit(d, "private val tileParams = p(TileKey)",
                  "private val tileParams = p(UnknownKey)");
  params.dcacheScala = key;
  rejected([&] { negotiate(scala, params); }, "UnknownKey");
  auto fifo = edit(d, "requestFifo   = true", "requestFifo   = false");
  params.dcacheScala = fifo;
  rejected([&] { negotiate(scala, params); }, "unsupported DCache clients");
  auto rocket = root / "rocket-chip/src/main/scala";
  string rt = load(rocket / "tile/RocketTile.scala"),
         ri = load(rocket / "rocket/ICache.scala"),
         rd = load(rocket / "rocket/HellaCache.scala"),
         rf = load(rocket / "rocket/Frontend.scala");
  p.nMSHRs = 0;
  p.tileScala = rt;
  p.icacheScala = ri;
  p.dcacheScala = rd;
  p.frontendScala = rf;
  p.rocket = true;
  const auto entry =
      edit(scala, "BoomTileAttachParams => b", "RocketTileAttachParams => b");
  auto rb = negotiate(edit(entry, "first.lookup",
                           "PriorityMuxHartIdFromSeq(Seq(first.tileParams))"),
                      p);
  check(rb.json() == negotiate(load("examples/RocketBoundary.scala"), p).json(),
        "standalone RocketBoundary.scala");
  check(rb.endSourceId == 3 && rb.shortName() == "a32d128s2k4z4c",
        "Rocket widths");
  auto entryPoint = load("examples/RocketBoundary.scala");
  // firstMMIO must be evaluated from the current HellaCache definition.
  auto gap = edit(rd, "sourceId.end) :+ 0).max", "sourceId.end) :+ 0).max + 1");
  auto badParams = p;
  badParams.dcacheScala = gap;
  rejected([&] { negotiate(entryPoint, badParams); },
           "overlapping or noncontiguous");
  auto reordered =
      edit(rd, "clients = cacheClientParameters ++ mmioClientParameters,",
           "clients = cacheClientParameters :+ mmioClientParameters.head,");
  auto derived = p;
  derived.dcacheScala = reordered;
  check(negotiate(entryPoint, derived).json() == rb.json(),
        "equivalent client selection changed negotiation");
  derived.nMSHRs = 5;
  check(negotiate(entryPoint, derived).from("dcache.node").endSourceId == 6,
        "computed firstMMIO source range");
  derived.useVM = false;
  rejected([&] { negotiate(entryPoint, derived); }, "AMBAProtField");
  derived.scratch = true;
  rejected([&] { negotiate(entryPoint, derived); }, "scratchpad");
}
} // namespace
int main(int argc, char **argv) {
  try {
    check(argc == 2, "usage: test-diplomacy .tools/cold/sources/<revision>");
    graphs();
    adapterClients();
    expressions();
    test(argv[1]);
    std::cout << "PASS: native Diplomacy and upstream BOOM and Rocket TileLink "
                 "bindings\n";
  } catch (const std::exception &e) {
    std::cerr << e.what() << '\n';
    return 1;
  }
}
