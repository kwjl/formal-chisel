#include "network.h"
#include "queue.h"
#include "rocket_tile.h"

// Execute the TileLink bundle and buffer generators on the negotiated edges.
// Only the pinned, single-port Queue and bypass policies are supported here.
namespace native::upstream {
namespace {
using diplomacy::Edge;

unsigned literal(const string &s) {
  require(!s.empty() && s.size() < 6 &&
              s.find_first_not_of("0123456789") == string::npos,
          "expected unsigned Scala Int");
  return std::stoul(s);
}

struct Channel {
  string payload, decoupled;
  bool flip = false, present = false;
};

using Channels = std::map<string, Channel>;

Channels types(Program &p, const string &source, const Edge &edge,
               const string &bus, bool checkLinked) {
  Scala s(source);
  const auto variable = [&](const string &name) {
    s.seek("val " + name + " =");
    return literal(s.next());
  };
  s.seek("object TLPermissions");
  std::map<string, unsigned> widths = {
      {"params.addressBits", edge.addressBits},
      {"params.dataBits", edge.dataBits},
      {"params.sizeBits", edge.sizeBits},
      {"params.sourceBits", edge.sourceBits},
      {"params.sinkBits", edge.sinkBits},
      {"TLPermissions.aWidth", variable("aWidth")},
      {"TLPermissions.bdWidth", variable("bdWidth")},
      {"TLPermissions.cWidth", variable("cWidth")}};
  s.seek("object TLAtomics");
  widths["TLAtomics.width"] = variable("width");
  s.seek("object TLHints");
  widths["TLHints.width"] = variable("width");
  Channels channels;
  for (char letter = 'A'; letter <= 'E'; ++letter) {
    const string type = string("TLBundle") + letter;
    auto &ch = channels[string(1, letter - 'A' + 'a')];
    ch.payload = type + "_" + edge.shortName();
    ch.decoupled = "Decoupled_" + ch.payload;
    s.seek("class " + type + "(params: TLBundleParameters)");
    s.seek("override def typeName = s");
    require(s.next() == "\"" + type + "_${params.shortName}\"",
            "unexpected channel typeName");
    s.expect("val channelName =");
    s.next();
    vector<string> fields;
    while (s.take("val")) {
      string key = s.id();
      s.expect("=");
      if (s.take("BundleMap(params.")) {
        auto set = s.id();
        require(set == "requestFields" || set == "responseFields" ||
                    set == "echoFields",
                "invalid TileLink metadata");
        s.expect(")");
        fields.push_back(key + ": BundleMap");
        continue;
      }
      unsigned width = 1;
      if (!s.take("Bool()")) {
        s.expect("UInt(");
        auto lookup = [&] {
          auto object = s.next();
          if (!object.empty() && object.front() >= '0' && object.front() <= '9')
            return literal(object);
          s.expect(".");
          auto name = object + "." + s.id();
          require(widths.contains(name), "unknown field width " + name);
          return widths.at(name);
        };
        if (s.take("List(")) {
          width = lookup();
          while (s.take(","))
            width = std::max(width, lookup());
          s.expect(").max");
        } else if (s.take("(")) {
          width = lookup();
          s.expect("/");
          auto div = literal(s.next());
          require(div && width % div == 0, "invalid channel width");
          width /= div;
          s.expect(")");
        } else
          width = lookup();
        s.expect(".W)");
      }
      require(width > 0, "zero-width channel field");
      fields.push_back(key + ": " + bits(width));
    }
    s.expect("}");
    record(p, ch.payload, fields);
    record(p, ch.decoupled,
           {"flip ready: U1", "valid: U1", "bits: " + ch.payload});
  }

  s.seek("class TLBundle(val params: TLBundleParameters) extends Record {");
  vector<string> fields;
  for (auto &[name, ch] : channels) {
    string letter(1, name.front() - 'a' + 'A');
    s.expect("private val opt" + letter + " =");
    bool optional = s.take("params.hasBCE.option");
    if (!optional)
      s.expect("Some");
    s.expect("(");
    ch.flip = s.take("Flipped(");
    s.expect("Decoupled(new TLBundle" + letter + "(params))");
    if (ch.flip)
      s.expect(")");
    s.expect(")");
    ch.present = !optional || edge.hasBCE;
    if (ch.present)
      fields.push_back((ch.flip ? "flip " : "") + name + ": " + ch.decoupled);
  }
  for (auto &[name, ch] : channels) {
    string letter(1, name.front() - 'a' + 'A'), type = "TLBundle" + letter;
    s.expect("def " + name + ": DecoupledIO[" + type + "] = opt" + letter +
             ".getOrElse(WireDefault(0.U.asTypeOf(Decoupled(new " + type +
             "(params)))))");
  }
  record(p, bus, fields);
  // Both sides of an attachment must describe the same packed payload,
  // including empty BundleMaps and flips. Reject silent port truncation.
  const auto linked = edge.hasBCE
                          ? (edge.sourceBits == 4 ? "TLBundle_3" : "TLBundle")
                          : "TLBundle_2";
  if (checkLinked)
    require(p.bundles.at(bus).encoded == p.bundles.at(linked).encoded,
            "negotiated TLBundle is incompatible with the linked tile");
  return channels;
}

struct Adapter {
  const Edge &in;
  const Edge &out;
  bool bypass;
  string name() const { return "TLBuffer_" + out.shortName(); }
  string key() const { return name() + (bypass ? "_Variant2" : ""); }
};

vector<Adapter> adapters(const Boundary &b) {
  vector<Adapter> result;
  for (auto &out : b.edges) {
    if (!out.source.starts_with("buffer"))
      continue;
    auto in = std::find_if(b.edges.begin(), b.edges.end(),
                           [&](const Edge &e) { return e.sink == out.source; });
    require(in != b.edges.end() && in->shortName() == out.shortName() &&
                out.clientLatency >= in->clientLatency &&
                in->minLatency >= out.minLatency,
            "unbound or incompatible TLBuffer");
    unsigned delay = out.clientLatency - in->clientLatency;
    require((delay == 0 || delay == 2) &&
                delay == in->minLatency - out.minLatency,
            "unsupported buffer latency");
    result.push_back({*in, out, delay == 0});
  }
  return result;
}
} // namespace

void bufferClasses(std::set<string> &generated, const Boundary &b) {
  for (const auto &a : adapters(b)) {
    generated.insert(a.key());
    if (!a.bypass)
      for (char c : string(a.out.hasBCE ? "ABCDE" : "AD"))
        generated.insert(string("Queue2_TLBundle") + c + "_" +
                         a.out.shortName());
  }
}

namespace {
void emitBuffers(Program &p, const Tree &tree, const Boundary &b, bool rocket,
                 const std::map<string, string> &buses = {}) {
  QueueSites queues;
  const auto bundles = readSource(tree.rocket / "tilelink/Bundles.scala");
  Scala parameters(readSource(tree.rocket / "diplomacy/Parameters.scala"));
  parameters.seek("case class BufferParams(");
  parameters.seek(
      "object BufferParams { implicit def apply(depth:Int): BufferParams = "
      "BufferParams(depth,false,false) val default = BufferParams(");
  unsigned depth = literal(parameters.next());
  parameters.expect(") val none = BufferParams(0)");
  require(depth == 2, "linked TileLink queue requires BufferParams(2)");
  std::map<string, Channels> layouts;
  if (rocket) {
    // Rocket connects both cache ports directly through width widgets.
    // There is no intermediate TLBuffer to materialize their bundle types.
    for (auto &e : b.edges)
      if (e.source.starts_with("widget")) {
        auto bus = "Bus_" + e.shortName();
        if (!layouts.contains(bus))
          layouts[bus] = types(p, bundles, e, bus, false);
      }
  }
  // Width conversion may happen between the crossbar and the first
  // external buffer. Materialize both sides from the negotiated graph.
  if (!buses.empty()) {
    auto &e = b.from("tlMasterXbar.node");
    string bus = "Bus_" + e.shortName();
    layouts[bus] = types(p, bundles, e, bus, false);
    require(p.bundles.at(bus).encoded ==
                p.bundles.at(buses.at(e.shortName())).encoded,
            "negotiated crossbar disagrees with linked hardware");
  }
  const auto ports = adapters(b);
  for (const auto &a : ports) {
    string bus = "Bus_" + a.out.shortName();
    if (!layouts.contains(bus)) {
      layouts[bus] = types(p, bundles, a.out, bus, !rocket && buses.empty());
      if (!buses.empty())
        require(p.bundles.at(bus).encoded ==
                    p.bundles.at(buses.at(a.out.shortName())).encoded,
                "negotiated TLBuffer disagrees with linked hardware");
    }
    if (!p.bundles.contains(bus + "_IO"))
      record(p, bus + "_IO", {"flip in: " + bus, "out: " + bus});
    const auto &channels = layouts.at(bus);
    if (rocket)
      require(a.bypass, "Rocket boundary requires a bypass TLBuffer");
    if (!a.bypass) {
      for (auto &[channel, c] : channels) {
        if (!c.present)
          continue;
        queues.add(p, "Queue" + to_string(depth) + "_" + c.payload, c.payload,
                   c.decoupled, depth, false, false);
      }
    }
  }
  queues.elaborate(p, tree, false);
  for (const auto &a : ports) {
    string bus = "Bus_" + a.out.shortName();
    Module m(p, rocket ? a.name() : a.key(), a.name(), "auto", bus + "_IO");
    if (!rocket && a.bypass && buses.empty())
      p.directives[m.cls.name].inlineModule = true;
    m.wire(a.bypass ? "nodeOut" : "nodeIn", bus);
    m.wire(a.bypass ? "nodeIn" : "nodeOut", bus);
    m.assign("auto.out", "nodeOut");
    m.assign("nodeIn", "auto.in");
    DiplomacyContext context;
    auto node = adapterNode(b, a.in, a.out, "node", context);
    const auto &channels = layouts.at(bus);
    for (auto &[channel, c] : channels) {
      context.values[channel] = {"BufferParams",
                                 {a.bypass ? 0 : int(depth), 0, 0}};
      if (!a.bypass && c.present) {
        auto spec =
            queues.sites.at("Queue" + to_string(depth) + "_" + c.payload);
        // Queue.apply passes both defaults explicitly to the constructor.
        spec.arguments.emplace_back(0); // useSyncReadMem
        spec.arguments.emplace_back(0); // hasFlush
        context.modules["Queue"].push_back(spec);
      }
    }
    context.absent["Queue"] = {"io.flush"};
    context.sources = {tree.rocket / "diplomacy/Parameters.scala",
                       tree.chisel / "util/Decoupled.scala"};
    interpretDiplomacyBody(m, tree.rocket / "tilelink/Buffer.scala", "TLBuffer",
                           "Impl", {{"node", node}}, context);
  }
}
} // namespace

void buildLinkedBuffers(Program &p, const Tree &tree, const Boundary &b,
                        const std::map<string, string> &buses) {
  emitBuffers(p, tree, b, false, buses);
}
void buildBuffers(Program &p, const Tree &tree, const Boundary &b) {
  emitBuffers(p, tree, b, false);
}
void buildRocketBuffers(Program &p, const Tree &tree, const Boundary &b) {
  emitBuffers(p, tree, b, true);
}
} // namespace native::upstream
