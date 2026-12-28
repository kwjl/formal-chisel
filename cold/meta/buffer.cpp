#include "generator.h"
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
  vector<std::pair<string, unsigned>> widths;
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
      ch.widths.emplace_back(key, width);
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

// Accessing a missing optional channel creates a fresh WireDefault, including
// a separate zero-asTypeOf value. Preserve the direction of ready.
void tieOff(Module &m, const Channel &ch, unsigned &wires, const string &field,
            bool value) {
  require(!ch.present && (field == "valid" || field == "ready"),
          "invalid optional channel tie-off");
  string zero = numbered("_WIRE", wires++);
  string wire = numbered("_WIRE", wires++);
  m.def(zero, "Wire(" + ch.decoupled + ")");
  for (auto i = ch.widths.rbegin(); i != ch.widths.rend(); ++i)
    m.assign(zero + ".bits." + i->first, "0.U(" + to_string(i->second) + ".W)");
  m.assign(zero + ".valid", "0.U(1.W)");
  m.assign(zero + ".ready", "0.U(1.W)");
  m.def(wire, "Wire(" + ch.decoupled + ")");
  for (const auto &part : {".bits", ".valid", ".ready"})
    m.assign(wire + part, zero + part);
  m.assign(wire + "." + field, value ? "1.U(1.W)" : "0.U(1.W)");
}

struct Adapter {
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
    result.push_back({out, delay == 0});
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
void emitBuffers(Program &p, const Tree &tree, const Boundary &b, bool rocket) {
  QueueSites queues;
  const auto bundles = readSource(tree.rocket / "tilelink/Bundles.scala");
  Scala parameters(readSource(tree.rocket / "diplomacy/Parameters.scala"));
  parameters.seek("case class BufferParams(");
  parameters.seek("def apply[T <: Data](x: DecoupledIO[T]) = if (isDefined) "
                  "Queue(x, depth, flow=flow, pipe=pipe) else x");
  parameters.seek(
      "object BufferParams { implicit def apply(depth:Int): BufferParams = "
      "BufferParams(depth,false,false) val default = BufferParams(");
  unsigned depth = literal(parameters.next());
  parameters.expect(") val none = BufferParams(0)");
  require(depth == 2, "linked TileLink queue requires BufferParams(2)");
  Scala impl(readSource(tree.rocket / "tilelink/Buffer.scala"));
  impl.seek("class TLBuffer(");
  impl.seek("val node = new TLBufferNode(a,b,c,d,e)");
  impl.seek("override def desiredName = (Seq(\"TLBuffer\") ++ "
            "node.out.headOption.map(_._2.bundle.shortName)).mkString(\"_\")");
  impl.expect("(node.in zip node.out) foreach { case ((in, edgeIn), (out, "
              "edgeOut)) =>");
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
  for (auto &a : adapters(b)) {
    string bus = "Bus_" + a.out.shortName();
    if (!layouts.contains(bus)) {
      layouts[bus] = types(p, bundles, a.out, bus, !rocket);
    }
    if (!p.bundles.contains(bus + "_IO"))
      record(p, bus + "_IO", {"flip in: " + bus, "out: " + bus});
    const auto &channels = layouts.at(bus);
    if (rocket)
      require(a.bypass, "Rocket boundary requires a bypass TLBuffer");
    Module m(p, rocket ? a.name() : a.key(), a.name(), "auto", bus + "_IO");
    if (!rocket && a.bypass)
      p.directives[m.cls.name].inlineModule = true;
    m.wire(a.bypass ? "nodeOut" : "nodeIn", bus);
    m.wire(a.bypass ? "nodeIn" : "nodeOut", bus);
    m.assign("auto.out", "nodeOut");
    m.assign("nodeIn", "auto.in");
    Scala s = impl;
    std::set<string> connected;
    unsigned wires = 0;
    auto connection = [&](bool active) {
      string dst = s.id();
      s.expect(".");
      string ch = s.id();
      s.expect("<> " + ch + "(");
      string src = s.id();
      s.expect("." + ch + ")");
      const auto &c = channels.at(ch);
      require(dst == (c.flip ? "in" : "out") && src == (c.flip ? "out" : "in"),
              "invalid TLBuffer channel direction");
      if (!active)
        return;
      require(c.present && connected.insert(ch).second,
              "duplicate or absent TLBuffer channel");
      dst = c.flip ? "nodeIn" : "nodeOut";
      src = c.flip ? "nodeOut" : "nodeIn";
      if (a.bypass)
        m.assign(dst + "." + ch, src + "." + ch);
      else
        enqueue(queues, m, dst + "_" + ch + "_q",
                "Queue" + to_string(depth) + "_" + c.payload, c.payload,
                c.decoupled, src + "." + ch, dst + "." + ch, depth);
    };
    connection(true);
    connection(true);
    s.expect("if (edgeOut.manager.anySupportAcquireB && "
             "edgeOut.client.anySupportProbe) {");
    for (int i = 0; i < 3; i++)
      connection(a.out.hasBCE);
    s.expect("} else {");
    while (!s.take("}")) {
      auto side = s.id();
      require(side == "in" || side == "out", "invalid TLBuffer endpoint");
      s.expect(".");
      const auto &ch = channels.at(s.id());
      s.expect(".");
      auto field = s.id();
      s.expect(":=");
      bool value = s.take("true");
      if (!value)
        s.expect("false");
      s.expect(".B");
      if (!a.out.hasBCE)
        tieOff(m, ch, wires, field, value);
    }
    s.expect("} } }");
    require(connected.size() == (a.out.hasBCE ? 5 : 2),
            "incomplete TLBuffer binding");
  }
  queues.elaborate(p, tree, false);
}
} // namespace

void buildBuffers(Program &p, const Tree &tree, const Boundary &b) {
  emitBuffers(p, tree, b, false);
}
void buildRocketBuffers(Program &p, const Tree &tree, const Boundary &b) {
  emitBuffers(p, tree, b, true);
}
} // namespace native::upstream
