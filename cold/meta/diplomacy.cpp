// Native implementation of the pin's TL client, manager, adapter and nexus
// negotiation rules. See ../boom-licenses for the Rocket Chip notices.
#include "diplomacy.h"

#include <algorithm>
#include <bit>
#include <cctype>
#include <charconv>
#include <limits>
#include <numeric>
#include <optional>
#include <set>
#include <sstream>
#include <stdexcept>
#include <utility>

namespace native::diplomacy {
using std::string;
using std::string_view;
using std::vector;

namespace {
void require(bool ok, const string &message) {
  if (!ok)
    throw std::runtime_error("Diplomacy: " + message);
}
unsigned addChecked(unsigned a, unsigned b) {
  require(a <= std::numeric_limits<unsigned>::max() - b, "integer overflow");
  return a + b;
}
unsigned log2Up(unsigned count) {
  return count < 2 ? 1 : std::bit_width(count - 1);
}
unsigned largest(const Region &r) {
  return std::max({r.get.max, r.putFull.max, r.putPartial.max, r.acquireB.max,
                   r.acquireT.max});
}
void checkRegion(const Region &r) {
  require(!(r.base & r.mask), "AddressSet base intersects mask");
  for (auto sizes : {r.get, r.putFull, r.putPartial, r.acquireB, r.acquireT}) {
    require((!sizes.min && !sizes.max) ||
                (std::has_single_bit(sizes.min) &&
                 std::has_single_bit(sizes.max) && sizes.min <= sizes.max),
            "invalid TransferSizes");
  }
  require(r.putFull.contains(r.putPartial), "PutPartial exceeds PutFull");
  require(r.acquireB.contains(r.acquireT), "AcquireT exceeds AcquireB");
  require(largest(r) && (r.mask & (largest(r) - 1)) == largest(r) - 1,
          "AddressSet alignment too small for maximum transfer");
  if (r.kind == "TRACKED" || r.kind == "CACHED")
    require(r.acquireB.max, "tracked memory needs AcquireB");
  else
    require(r.kind == "UNCACHED" && r.get.max,
            "unsupported region or missing Get");
}
void checkManager(const Manager &m) {
  require(!m.regions.empty() && std::has_single_bit(m.beatBytes) &&
              m.beatBytes <= std::numeric_limits<unsigned>::max() / 8,
          "invalid TileLink manager port");
  bool acquire = false;
  for (size_t i = 0; i < m.regions.size(); ++i) {
    const auto &r = m.regions[i];
    checkRegion(r);
    acquire |= bool(r.acquireB.max);
    for (size_t j = 0; j < i; ++j) {
      const auto &s = m.regions[j];
      require((r.base ^ s.base) & ~(r.mask | s.mask),
              "overlapping manager addresses");
    }
  }
  require(bool(m.endSinkId) == acquire,
          "sink IDs and AcquireB support disagree");
}

// TLXbar.assignRanges reserves aligned, power-of-two intervals. Preserve
// input order for ties in the ascending sort, then allocate in reverse order.
vector<unsigned> offsets(const vector<unsigned> &counts) {
  vector<unsigned> sizes, result(counts.size()), order(counts.size());
  for (unsigned count : counts) {
    require(count <= (1u << 30), "excessive crossbar ID range");
    sizes.push_back(count ? std::bit_ceil(count) : 0);
  }
  std::iota(order.begin(), order.end(), 0);
  std::stable_sort(order.begin(), order.end(),
                   [&](unsigned a, unsigned b) { return sizes[a] < sizes[b]; });
  unsigned base = 0;
  for (auto it = order.rbegin(); it != order.rend(); ++it) {
    if (sizes[*it])
      result[*it] = base;
    base = addChecked(base, sizes[*it]);
  }
  return result;
}

Bundle join(const Client &client, const Manager &manager) {
  checkManager(manager);
  uint64_t maxAddress = 0;
  Bundle b;
  b.beatBytes = manager.beatBytes;
  b.dataBits = b.beatBytes * 8;
  b.endSourceId = client.endSourceId;
  b.endSinkId = manager.endSinkId;
  b.sourceBits = log2Up(b.endSourceId);
  b.sinkBits = log2Up(b.endSinkId);
  b.minLatency = manager.minLatency;
  b.maxTransfer = client.probeBytes;
  for (const Region &r : manager.regions) {
    maxAddress = std::max(maxAddress, r.base | r.mask);
    b.maxTransfer = std::max(b.maxTransfer, largest(r));
    b.hasBCE |= client.probeBytes && r.acquireB.max;
  }
  require(b.maxTransfer >= b.beatBytes,
          "largest TL transfer smaller than beat");
  b.addressBits = std::max(1u, unsigned(std::bit_width(maxAddress)));
  b.sizeBits = log2Up(std::bit_width(b.maxTransfer - 1) + 1);
  return b;
}
} // namespace

bool Transfer::contains(Transfer other) const {
  return !other.max || (min && min <= other.min && max >= other.max);
}
string Bundle::shortName() const {
  std::ostringstream s;
  s << "a" << addressBits << "d" << dataBits << "s" << sourceBits << "k"
    << sinkBits << "z" << sizeBits << (hasBCE ? "c" : "u");
  return s.str();
}

void Graph::add(string name, Node node) {
  require(!name.empty() && nodes.emplace(name, std::move(node)).second,
          "duplicate or empty node " + name);
}
void Graph::client(string name, vector<Client> ports) {
  for (auto &p : ports)
    require(p.endSourceId &&
                (!p.probeBytes || std::has_single_bit(p.probeBytes)),
            "invalid client " + name);
  Node n(Kind::Client);
  n.clients = std::move(ports);
  add(std::move(name), std::move(n));
}
void Graph::manager(string name, vector<Manager> ports) {
  for (const auto &p : ports)
    checkManager(p);
  Node n(Kind::Manager);
  n.managers = std::move(ports);
  add(std::move(name), std::move(n));
}
void Graph::adapter(string name, unsigned width, unsigned latency) {
  require(!width || std::has_single_bit(width), "invalid adapter width");
  Node n(Kind::Adapter);
  n.width = width;
  n.latency = latency;
  add(std::move(name), std::move(n));
}
void Graph::crossbar(string name) {
  add(std::move(name), Node(Kind::Crossbar));
}
void Graph::bind(string sink, string_view op, string source) {
  require(nodes.contains(source) && nodes.contains(sink),
          "unknown node in " + sink + " " + string(op) + " " + source);
  require(op == ":=" || op == ":=*" || op == ":*=",
          "invalid bind operator " + string(op));
  auto &src = nodes.at(source);
  auto &dst = nodes.at(sink);
  require(src.kind != Kind::Manager && dst.kind != Kind::Client,
          "reversed node direction");
  dst.inputs.push_back(bindings.size());
  src.outputs.push_back(bindings.size());
  bindings.push_back({source, sink,
                      op == ":="    ? Binding::Once
                      : op == ":=*" ? Binding::SourceStar
                                    : Binding::SinkStar});
}

vector<Edge> Graph::resolve() const {
  // :=* asks the right node for its remaining ports, :*= asks the left.
  // A query on an adapter might depend on another, as yet unresolved, query.
  vector<std::optional<unsigned>> widths(bindings.size());
  size_t remaining = 0;
  for (size_t i = 0; i < bindings.size(); ++i) {
    if (bindings[i].mode == Binding::Once)
      widths[i] = 1;
    else
      ++remaining;
  }
  do {
    auto before = remaining;
    for (const auto &[name, node] : nodes) {
      unsigned count[2]{};
      std::optional<size_t> star;
      bool waiting = false;
      for (int side : {0, 1}) {
        for (auto i : side ? node.outputs : node.inputs) {
          auto owns = bindings[i].mode ==
                      (side ? Binding::SourceStar : Binding::SinkStar);
          if (owns) {
            require(!star, "ambiguous star bindings on " + name);
            star = i;
          } else if (!widths[i])
            waiting = true;
          else
            count[side] = addChecked(count[side], *widths[i]);
        }
      }
      if (waiting)
        continue;
      if (node.kind == Kind::Crossbar) {
        require(!node.inputs.empty() && !node.outputs.empty(),
                "unconnected crossbar " + name);
        if (star && !widths[*star]) {
          widths[*star] = 1;
          --remaining;
        }
        continue;
      }
      // An adapter conserves cardinality. A client or manager consumes
      // exactly the number of ports in its constructor's parameter list.
      if (node.kind == Kind::Client)
        count[0] = node.clients.size();
      if (node.kind == Kind::Manager)
        count[1] = node.managers.size();
      if (star) {
        unsigned side = bindings[*star].mode == Binding::SourceStar;
        require(count[side] <= count[1 - side], "too many bindings on " + name);
        if (!widths[*star]) {
          widths[*star] = count[1 - side] - count[side];
          --remaining;
        }
      } else
        require(count[0] == count[1], "port count mismatch on " + name);
    }
    require(!remaining || remaining < before, "cyclic star queries");
    // Validate nodes that were waiting on the final query.
    if (!before)
      break;
  } while (true);

  struct Ports {
    vector<unsigned> in, out;
  };
  std::map<string, Ports> ports;
  vector<Edge> result;
  for (const auto &[name, _] : nodes)
    ports[name] = {};
  for (size_t i = 0; i < bindings.size(); ++i) {
    const auto &b = bindings[i];
    auto &out = ports.at(b.source).out, &in = ports.at(b.sink).in;
    for (unsigned j = 0; j < *widths[i]; ++j) {
      Edge e{};
      e.source = b.source;
      e.sink = b.sink;
      e.sourcePort = out.size();
      e.sinkPort = in.size();
      out.push_back(result.size());
      in.push_back(result.size());
      result.push_back(e);
    }
  }
  // Topologically order the lazy nodes once. Client properties flow
  // downstream. Address, sink and beat parameters flow upstream.
  vector<string> order;
  std::map<string, size_t> pending;
  for (const auto &[name, p] : ports) {
    pending[name] = p.in.size();
    if (p.in.empty())
      order.push_back(name);
  }
  for (size_t i = 0; i < order.size(); ++i)
    for (auto link : ports.at(order[i]).out) {
      auto &sink = result[link].sink;
      if (!--pending.at(sink))
        order.push_back(sink);
    }
  require(order.size() == nodes.size(), "cycle in TileLink graph");

  vector<Client> down(result.size());
  vector<Manager> up(result.size());
  for (const auto &name : order) {
    const auto &n = nodes.at(name);
    const auto &[in, out] = ports.at(name);
    if (n.kind == Kind::Crossbar) {
      require(!in.empty() && !out.empty(), "empty crossbar " + name);
      vector<unsigned> sizes;
      for (auto j : in)
        sizes.push_back(down[j].endSourceId);
      auto base = offsets(sizes);
      Client merged = down[in.front()];
      for (size_t i = 0; i < in.size(); ++i) {
        auto j = in[i];
        result[j].sourceOffset = base[i];
        merged.endSourceId =
            std::max(merged.endSourceId, base[i] + down[j].endSourceId);
        merged.probeBytes = std::max(merged.probeBytes, down[j].probeBytes);
        merged.minLatency = std::min(merged.minLatency, down[j].minLatency);
      }
      for (auto j : out)
        down[j] = merged;
    } else
      for (size_t i = 0; i < out.size(); ++i) {
        auto &c = down[out[i]];
        c = n.kind == Kind::Client ? n.clients.at(i) : down.at(in.at(i));
        c.minLatency = addChecked(c.minLatency, n.latency);
      }
  }
  for (auto it = order.rbegin(); it != order.rend(); ++it) {
    const auto &n = nodes.at(*it);
    const auto &[in, out] = ports.at(*it);
    if (n.kind == Kind::Crossbar) {
      vector<unsigned> sizes;
      for (auto j : out)
        sizes.push_back(up[j].endSinkId);
      auto base = offsets(sizes);
      Manager merged{
          {}, up[out.front()].beatBytes, 0, up[out.front()].minLatency};
      for (size_t i = 0; i < out.size(); ++i) {
        auto &m = up[out[i]];
        require(m.beatBytes == merged.beatBytes,
                "incompatible manager beat widths");
        result[out[i]].sinkOffset = base[i];
        if (m.endSinkId)
          merged.endSinkId =
              std::max(merged.endSinkId, base[i] + std::bit_ceil(m.endSinkId));
        merged.minLatency = std::min(merged.minLatency, m.minLatency);
        merged.regions.insert(merged.regions.end(), m.regions.begin(),
                              m.regions.end());
      }
      for (auto j : in)
        up[j] = merged;
    } else
      for (size_t i = 0; i < in.size(); ++i) {
        auto &m = up[in[i]];
        m = n.kind == Kind::Manager ? n.managers.at(i) : up.at(out.at(i));
        if (n.width)
          m.beatBytes = n.width;
        m.minLatency = addChecked(m.minLatency, n.latency);
      }
  }
  for (size_t i = 0; i < result.size(); ++i) {
    static_cast<Bundle &>(result[i]) = join(down[i], up[i]);
    result[i].clientLatency = down[i].minLatency;
    result[i].probeBytes = down[i].probeBytes;
  }
  return result;
}

namespace {
// Small Scala parser for the boundary declarations and the TL expressions in
// the pinned cache and tile classes. Unsupported boundary statements are
// errors. We do not claim to evaluate unrelated Scala code from those classes.
struct Scala {
  vector<string_view> tokens;
  size_t pos = 0;
  std::map<string, uint64_t> env;
  explicit Scala(string_view s) {
    while (!s.empty()) {
      auto c = static_cast<unsigned char>(s.front());
      if (std::isspace(c)) {
        s.remove_prefix(1);
        continue;
      }
      if (s.starts_with("//")) {
        s = s.substr(std::min(s.size(), s.find('\n')));
        continue;
      }
      if (s.starts_with("/*")) {
        int level = 1;
        s.remove_prefix(2);
        while (!s.empty() && level) {
          if (s.starts_with("/*")) {
            ++level;
            s.remove_prefix(2);
          } else if (s.starts_with("*/")) {
            --level;
            s.remove_prefix(2);
          } else
            s.remove_prefix(1);
        }
        require(!level, "unterminated Scala comment");
        continue;
      }
      size_t n = 1;
      if (std::isalnum(c) || c == '_') {
        while (n < s.size() &&
               (std::isalnum(static_cast<unsigned char>(s[n])) || s[n] == '_'))
          ++n;
      } else if (c == '"') {
        string_view quote = s.starts_with("\"\"\"") ? "\"\"\"" : "\"";
        n = quote.size();
        while (n < s.size() && !s.substr(n).starts_with(quote))
          n += s[n] == '\\' && quote.size() == 1 ? 2 : 1;
        require(n < s.size(), "unterminated Scala string");
        n += quote.size();
      } else
        for (string_view op :
             {":=*=", ":=*", ":*=", ":=", "=>", "==", "&&", "++", "<<"})
          if (s.starts_with(op)) {
            n = op.size();
            break;
          }
      tokens.push_back(s.substr(0, n));
      s.remove_prefix(n);
    }
  }
  string_view peek(size_t k = 0) const {
    return pos + k < tokens.size() ? tokens[pos + k] : string_view{};
  }
  string next() {
    require(!peek().empty(), "unexpected end of Scala source");
    return string(tokens[pos++]);
  }
  bool eat(string_view x) {
    if (peek() != x)
      return false;
    ++pos;
    return true;
  }
  void need(string_view x) {
    if (!eat(x))
      require(false,
              "expected '" + string(x) + "' before '" + string(peek()) + "'");
  }
  void match(std::initializer_list<string_view> xs) {
    for (auto s : xs)
      need(s);
  }
  void seek(std::initializer_list<string_view> seq) {
    while (!peek().empty()) {
      size_t k = 0;
      while (k < seq.size() && peek(k) == *(seq.begin() + k))
        ++k;
      if (k == seq.size()) {
        pos += k;
        return;
      }
      ++pos;
    }
    require(false,
            "missing declaration beginning with " + string(*seq.begin()));
  }
  string id() {
    auto name = next();
    require(
        (std::isalpha(static_cast<unsigned char>(name[0])) || name[0] == '_') &&
            name.find_first_not_of("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQ"
                                   "RSTUVWXYZ_0123456789") == string::npos,
        "invalid identifier " + name);
    return name;
  }
  string path() {
    auto s = next();
    while (eat("."))
      s += "." + next();
    return s;
  }
  uint64_t expr(int level = 0) {
    uint64_t val;
    if (eat("(")) {
      val = expr();
      need(")");
    } else if (!peek().empty() &&
               std::isdigit(static_cast<unsigned char>(peek().front()))) {
      auto v = peek();
      ++pos;
      if (v.ends_with('L'))
        v.remove_suffix(1);
      int base = v.starts_with("0x") ? 16 : 10;
      if (base == 16)
        v.remove_prefix(2);
      const auto parsed =
          std::from_chars(v.data(), v.data() + v.size(), val, base);
      require(parsed.ec == std::errc() && parsed.ptr == v.data() + v.size(),
              "bad number");
    } else {
      const auto key = path();
      require(env.contains(key), "unresolved parameter " + key);
      val = env.at(key);
    }
    for (;;) {
      auto op = peek();
      int precedence = op == "max"              ? 1
                       : op == "<<"             ? 2
                       : op == "+" || op == "-" ? 3
                       : op == "*" || op == "/" ? 4
                                                : 0;
      if (precedence <= level)
        break;
      ++pos;
      auto rhs = expr(precedence);
      constexpr auto limit = std::numeric_limits<uint64_t>::max();
      if (op == "max")
        val = std::max(val, rhs);
      else if (op == "+") {
        require(val <= limit - rhs, "addition overflow");
        val += rhs;
      } else if (op == "-") {
        require(rhs <= val, "negative quantity");
        val -= rhs;
      } else if (op == "*") {
        require(!rhs || val <= limit / rhs, "multiplication overflow");
        val *= rhs;
      } else if (op == "/") {
        require(rhs, "division by zero");
        val /= rhs;
      } else {
        require(rhs < 64 && val <= (limit >> rhs), "invalid shift");
        val <<= rhs;
      }
    }
    return val;
  }
  unsigned number() {
    auto x = expr();
    require(x <= std::numeric_limits<unsigned>::max(), "out-of-range integer");
    return unsigned(x);
  }
  Transfer sizes() {
    match({"TransferSizes", "("});
    unsigned lo = number();
    need(",");
    unsigned hi = number();
    need(")");
    require(std::has_single_bit(lo) && std::has_single_bit(hi) && lo <= hi,
            "invalid TransferSizes");
    return {lo, hi};
  }
  std::pair<unsigned, unsigned> ids() {
    seek({"sourceId", "=", "IdRange", "("});
    unsigned lo = number();
    need(",");
    unsigned hi = number();
    need(")");
    require(lo < hi, "empty IdRange");
    return {lo, hi};
  }
};

void clients(Graph &g, const Parameters &p) {
  Scala i(p.icacheScala), d(p.dcacheScala);
  i.env["icacheParams.prefetch.toInt"] = p.prefetch;
  i.seek({"val", "masterNode", "=", "TLClientNode"});
  auto [iLo, iHi] = i.ids();
  require(!iLo, "ICache source IDs must start at zero");
  g.client("frontend.masterNode", {{iHi}});
  d.env = {{"cfg.nMSHRs", p.nMSHRs},
           {"cfg.nMMIOs", p.nMMIOs},
           {"cfg.blockBytes", p.blockBytes}};
  d.seek({"def", "cacheClientParameters", "="});
  auto [lo, hi] = d.ids();
  d.seek({"supportsProbe", "="});
  auto probes = d.sizes();
  require(!lo && probes.min == probes.max, "unsupported DCache client range");
  d.seek({"def", "mmioClientParameters", "="});
  d.env["firstMMIO"] = hi;
  auto [mmioLo, mmioHi] = d.ids();
  require(hi == mmioLo, "overlapping or noncontiguous DCache source IDs");
  d.seek({"val", "node", "=", "TLClientNode"});
  d.seek({"cacheClientParameters", "++", "mmioClientParameters", ",",
          "minLatency", "="});
  g.client("dcache.node", {{mmioHi, probes.max, d.number()}});
}

string fresh(const string &base, unsigned &count) {
  auto n = count++;
  return n ? base + "_" + std::to_string(n) : base;
}

// The supported configurations have no RoCC or tile master blocker. Evaluate
// the getOrElse arm and bind cache clients from the actual Scala chains.
struct Tile {
  Graph graph;
  unsigned buffers = 0, widgets = 0;
  string buffer(unsigned latency) {
    auto name = fresh("buffer", buffers);
    graph.adapter(name, 0, latency);
    return name;
  }
  void chain(Scala &s, string sink) {
    do {
      auto op = s.next();
      string next;
      if (s.eat("TLBuffer")) {
        s.need("(");
        bool none = s.eat("BufferParams");
        if (none)
          s.match({".", "none"});
        s.need(")");
        next = buffer(none ? 0 : 2);
      } else if (s.eat("TLWidthWidget")) {
        s.need("(");
        auto bytes = s.number();
        s.need(")");
        require(bytes, "zero width widget");
        next = fresh("widget", widgets);
        graph.adapter(next, bytes);
      } else if (s.eat("tile_master_blocker")) {
        s.match({".", "map", "{", "_", ".", "node", ":=", "tlMasterXbar", ".",
                 "node", "}", "getOrElse", "{"});
        next = s.path();
        s.need("}");
      } else
        next = s.path();
      graph.bind(sink, op, next);
      sink = next;
    } while (s.peek() == ":=" || s.peek() == ":=*" || s.peek() == ":*=");
  }
  explicit Tile(const Parameters &p, bool boom) {
    clients(graph, p);
    graph.crossbar("tlMasterXbar.node");
    graph.adapter("tlOtherMastersNode");
    graph.adapter("masterNode");
    Scala tile(p.tileScala);
    tile.seek({"class", boom ? "BoomTile" : "RocketTile"});
    tile.seek({"val", "masterNode", "="});
    if (boom)
      tile.match({"TLIdentityNode", "(", ")"});
    else
      tile.need("visibilityNode");
    tile.seek({"tlOtherMastersNode"});
    chain(tile, "tlOtherMastersNode");
    tile.need("masterNode");
    chain(tile, "masterNode");
    tile.seek({"def", "makeMasterBoundaryBuffers"});
    tile.seek(
        {"case", "_", "=>", "TLBuffer", "(", "BufferParams", ".", "none", ")"});
    // Both tile types put the DCache connection before the frontend.
    if (boom) {
      graph.adapter("visibilityNode");
      tile.seek({"val", "dCacheTap", "=", "TLIdentityNode", "(", ")"});
      graph.adapter("dCacheTap");
      tile.env = {{"tileParams.dcache.get.rowBits", p.dcacheRowBits},
                  {"tileParams.icache.get.fetchBytes", p.fetchBytes}};
      for (int i = 0; i < 2; ++i) {
        tile.seek({"tlMasterXbar", ".", "node"});
        chain(tile, "tlMasterXbar.node");
      }
      tile.match({"require", "("});
      auto rowBits = tile.number();
      tile.need("==");
      require(rowBits == tile.number(),
              "DCache rowBits and ICache fetchBytes disagree");
      tile.need(",");
    } else {
      Scala d(p.dcacheScala), f(p.frontendScala);
      d.env["tileParams.dcache.get.rowBits"] = p.dcacheRowBits;
      f.env["tileParams.icache.get.rowBits"] = p.icacheRowBits;
      for (Scala *c : {&d, &f}) {
        c->seek({"tlMasterXbar", ".", "node"});
        chain(*c, "tlMasterXbar.node");
      }
    }
  }
};

struct BoundaryParser {
  Scala s;
  const Parameters &params;
  Boundary b;
  std::optional<Tile> tile;
  std::map<string, Transfer> sizes;
  std::map<string, Region> regions;
  std::map<string, string> tlNodes;
  std::map<string, unsigned> bundles, interrupts;
  std::set<string> sinks, outputs, names, bridges, traces;
  string manager;

  BoundaryParser(string_view scala, const Parameters &p)
      : s(scala), params(p) {}
  Transfer transfer() {
    if (s.peek() == "TransferSizes")
      return s.sizes();
    auto id = s.next();
    require(sizes.contains(id), "unknown transfer " + id);
    return sizes.at(id);
  }
  template <class F> void arguments(F parse) {
    std::set<string> keys;
    s.need("(");
    while (!s.eat(")")) {
      auto key = s.next();
      require(keys.insert(key).second, "duplicate field " + key);
      s.need("=");
      parse(key);
      if (!s.eat(",")) {
        s.need(")");
        break;
      }
    }
  }
  Region slave() {
    Region r;
    bool address = false;
    s.match({".", "v1"});
    arguments([&](const string &key) {
      if (key == "address") {
        address = true;
        s.match({"Seq", "(", "AddressSet", "("});
        r.base = s.expr();
        s.need(",");
        r.mask = s.expr();
        s.match({")", ")"});
      } else if (key == "regionType") {
        s.match({"RegionType", "."});
        r.kind = s.next();
      } else if (key == "executable") {
        if (s.eat("true"))
          r.executable = true;
        else
          s.need("false");
      } else if (key == "fifoId") {
        s.match({"Some", "("});
        auto n = s.number();
        s.need(")");
        require(n <= unsigned(std::numeric_limits<int>::max()), "bad FIFO id");
        r.fifoId = int(n);
      } else if (key == "supportsAcquireT")
        r.acquireT = transfer();
      else if (key == "supportsAcquireB")
        r.acquireB = transfer();
      else if (key == "supportsGet")
        r.get = transfer();
      else if (key == "supportsPutFull")
        r.putFull = transfer();
      else if (key == "supportsPutPartial")
        r.putPartial = transfer();
      else
        require(false, "unsupported TL slave parameter " + key);
    });
    require(address, "missing AddressSet");
    checkRegion(r);
    return r;
  }
  void managerNode(const string &name) {
    require(manager.empty(), "multiple managers require a crossbar");
    manager = name;
    s.match(
        {"(", "Seq", "(", "TLSlavePortParameters", ".", "v1", "(", "Seq", "("});
    Manager port{};
    do {
      auto id = s.next();
      require(regions.contains(id), "unknown region " + id);
      port.regions.push_back(regions.at(id));
    } while (s.eat(","));
    s.need(")");
    std::set<string> supplied;
    while (s.eat(",")) {
      if (s.peek() == ")")
        break;
      auto key = s.next();
      require(supplied.insert(key).second,
              "duplicate manager parameter " + key);
      s.need("=");
      if (key == "beatBytes")
        port.beatBytes = s.number();
      else if (key == "endSinkId")
        port.endSinkId = s.number();
      else if (key == "minLatency")
        port.minLatency = s.number();
      else
        require(false, "unsupported TL manager parameter " + key);
    }
    s.match({")", ")", ")"});
    require(port.beatBytes == params.beatBytes,
            "manager and system bus beat widths disagree");
    b.regions = port.regions;
    tlNodes[name] = name;
    tile->graph.manager(name, {std::move(port)});
  }

  void declaration() {
    auto name = s.id();
    require(names.insert(name).second, "duplicate val " + name);
    s.need("=");
    if (s.peek() == "TransferSizes")
      sizes[name] = s.sizes();
    else if (s.eat("TLSlaveParameters"))
      regions[name] = slave();
    else if (s.eat("TLManagerNode"))
      managerNode(name);
    else if (s.peek() == "tile" && s.peek(1) == "{") {
      s.match({"tile", "{", "tile", ".", "makeMasterBoundaryBuffers", "(",
               "first", ".", "crossingParams", ".", "crossingType", ")", "}"});
      tlNodes[name] = tile->buffer(0);
    } else if (s.eat("TLBuffer")) {
      s.need("(");
      bool none = s.eat("BufferParams");
      if (none)
        s.match({".", "none"});
      s.need(")");
      tlNodes[name] = tile->buffer(none ? 0 : 2);
    } else if (s.eat("BundleBridgeSource")) {
      s.match({"(", "(", ")", "=>", "UInt", "("});
      unsigned width;
      if (s.eat("p")) {
        s.match({"(", "MaxHartIdBits", ")"});
        width = params.hartIdBits;
      } else
        width = s.number();
      s.match({".", "W", ")", ")"});
      require(width > 0, "invalid bundle width");
      bundles[name] = width;
    } else if (s.eat("IntSourceNode")) {
      s.match({"(", "IntSourcePortSimple", "("});
      unsigned count = 1;
      if (s.eat("num")) {
        s.need("=");
        count = s.number();
      }
      s.match({")", ")"});
      require(count, "empty interrupt source");
      interrupts[name] = count;
    } else if (s.eat("IntSinkNode")) {
      s.match({"(", "IntSinkPortSimple", "(", ")", ")"});
      sinks.insert(name);
    } else if (s.eat("tile")) {
      s.need(".");
      auto node = s.next();
      s.match({".", "makeSink", "(", ")"});
      require(traces.insert(node).second, "repeated trace sink " + node);
    } else {
      // Scala vals may refer to constants earlier in the same block.
      if (!s.peek().empty() &&
          (std::isdigit(static_cast<unsigned char>(s.peek().front())) ||
           s.env.contains(string(s.peek()))))
        s.env[name] = s.expr();
      else
        require(false, "unsupported boundary declaration " + name);
    }
  }

  void binding() {
    auto sink = s.path();
    if (tlNodes.contains(sink)) {
      do {
        auto op = s.next();
        auto source = s.path();
        require(tlNodes.contains(source), "unknown TL boundary node " + source);
        tile->graph.bind(tlNodes.at(sink), op, tlNodes.at(source));
        sink = source;
      } while (s.peek() == ":=" || s.peek() == ":=*" || s.peek() == ":*=");
      return;
    }
    s.need(":=");
    auto src = s.path();
    if (sink == "tile.hartIdNode" || sink == "tile.resetVectorNode") {
      require(bridges.insert(sink).second && bundles.contains(src),
              "unmatched bridge " + sink);
      (sink == "tile.hartIdNode" ? b.hartIdBits : b.resetVectorBits) =
          bundles.at(src);
      bundles.erase(src);
    } else if (sink == "tile.intInwardNode") {
      require(interrupts.contains(src), "unknown interrupt source " + src);
      auto count = interrupts.at(src);
      b.interruptBits = addChecked(b.interruptBits, count);
      b.interrupts.push_back(count);
      interrupts.erase(src);
    } else {
      require(sinks.erase(sink) && outputs.insert(src).second,
              "invalid interrupt sink " + sink);
    }
  }

  Boundary run() {
    s.seek({"class", "Boundary"});
    s.match({"(", "implicit", "p", ":", "Parameters", ")", "extends",
             "LazyModule", "with", "BindingScope", "{"});
    s.match({"val", "tiles", "=", "p", "(", "TilesLocated", "(", "InSubsystem",
             ")", ")", ".", "collect", "{", "case"});
    auto id = s.next();
    s.need(":");
    auto family = s.next();
    require(family == (params.rocket ? "RocketTileAttachParams"
                                     : "BoomTileAttachParams"),
            "boundary tile class disagrees with the resolved configuration");
    s.need("=>");
    s.need(id);
    s.need("}");
    s.match({"require", "(", "tiles", ".", "size", "=="});
    auto count = s.number();
    s.match({"&&", "tiles", ".", "map", "(", "_", ".", "tileParams", ".",
             "tileId", ")", "==", "("});
    unsigned start = s.number();
    s.need("until");
    unsigned stop = s.number();
    s.match({")", ")"});
    require(count && count == params.tileIds.size() && start <= stop &&
                count == stop - start,
            "tile count mismatch");
    for (unsigned i = 0; i < count; ++i) {
      require(params.tileIds[i] == i + start, "tile ID order mismatch");
      require(unsigned(std::bit_width(params.tileIds[i])) <= params.hartIdBits,
              "hart ID truncation");
    }
    s.match({"val", "first",          "=", "tiles",       ".", "head",
             "val", "tile",           "=", "LazyModule",  "(", "first",
             ".",   "tileParams",     ".", "instantiate", "(", "first",
             ".",   "crossingParams", ","});
    if (params.rocket)
      s.match({"PriorityMuxHartIdFromSeq", "(", "Seq", "(", "first", ".",
               "tileParams", ")", ")"});
    else
      s.match({"first", ".", "lookup"});
    s.match({")", ")"});
    tile.emplace(params, !params.rocket);
    tlNodes["tile.masterNode"] = "masterNode";
    while (s.peek() != "override") {
      if (s.eat("val"))
        declaration();
      else
        binding();
      s.eat(";");
    }
    s.match({"override", "lazy", "val", "module", "=", "new", "LazyModuleImp",
             "(", "this", ")", "}"});
    require(sinks.empty() &&
                outputs == std::set<string>{"tile.haltNode", "tile.ceaseNode",
                                            "tile.wfiNode"},
            "unbound interrupt sink or tile output");
    require(interrupts.empty() && !b.interrupts.empty(),
            "unbound interrupt source");
    require(traces ==
                std::set<string>{"traceSourceNode", "traceCoreSourceNode"},
            "unbound trace source");
    require(bundles.empty() && b.hartIdBits == params.hartIdBits &&
                b.resetVectorBits,
            "unbound or incompatible bridge");
    require(!manager.empty(), "missing TL manager");
    b.edges = tile->graph.resolve();
    auto edge = std::find_if(b.edges.begin(), b.edges.end(),
                             [&](auto &e) { return e.sink == manager; });
    require(edge != b.edges.end(), "unbound manager");
    static_cast<Bundle &>(b) = *edge;
    return std::move(b);
  }
};
} // namespace

Boundary negotiate(string_view scala, const Parameters &params) {
  return BoundaryParser(scala, params).run();
}
const Edge &Boundary::from(string_view source) const {
  const Edge *found = nullptr;
  for (const auto &e : edges)
    if (e.source == source) {
      require(!found, "ambiguous source " + string(source));
      found = &e;
    }
  require(found, "missing source " + string(source));
  return *found;
}
void Boundary::requireLargeBoom() const {
  // Width equality alone is insufficient. Address decoding, FIFO assumptions,
  // source remapping and buffer placement also affect the linked modules.
  Transfer block{64, 64}, ram{1, 64}, io{1, 4096};
  const vector<Region> expected{
      {0x80000000, 0x7fffffff, "TRACKED", true, block, block, ram, ram, ram,
       -1},
      {0, 0x7fffffff, "UNCACHED", true, {}, {}, io, io, io, 0}};
  require(regions == expected && endSinkId == 16 && minLatency == 1 &&
              shortName() == "a32d128s4k4z4c" && endSourceId == 9,
          "manager incompatible with linked Large BOOM port");
  require(
      hartIdBits == 10 && resetVectorBits == 32 &&
          interrupts == vector<unsigned>{1, 2, 1, 1},
      "interrupt or bundle bridge incompatible with linked Large BOOM port");
  auto check = [&](string_view name, string_view sink, unsigned ids,
                   unsigned latency) {
    auto &e = from(name);
    require(e.sink == sink && e.endSourceId == ids &&
                e.beatBytes == beatBytes && e.minLatency == latency &&
                e.probeBytes == (ids == 1 ? 0u : 64u),
            "incompatible Large BOOM edge at " + string(name));
  };
  require(edges.size() == 13 && from("dCacheTap").sourceOffset == 0 &&
              from("buffer_2").sourceOffset == 8 &&
              from("dcache.node").clientLatency == 1,
          "incompatible Large BOOM crossbar or cache ports");
  check("dcache.node", "visibilityNode", 6, 5);
  check("visibilityNode", "widget", 6, 5);
  check("widget", "buffer_1", 6, 5);
  check("buffer_1", "dCacheTap", 6, 3);
  check("dCacheTap", "tlMasterXbar.node", 6, 3);
  check("frontend.masterNode", "widget_1", 1, 5);
  check("widget_1", "buffer_2", 1, 5);
  check("buffer_2", "tlMasterXbar.node", 1, 3);
  check("tlMasterXbar.node", "buffer", 9, 3);
  check("buffer", "tlOtherMastersNode", 9, 1);
  check("tlOtherMastersNode", "masterNode", 9, 1);
  check("masterNode", "buffer_3", 9, 1);
  check("buffer_3", "manager", 9, 1);
}

string Boundary::json() const {
  std::ostringstream out;
  out << std::boolalpha;
  auto fields = [&](const Bundle &b) {
    out << "\"shortName\":\"" << b.shortName()
        << "\",\"beatBytes\":" << b.beatBytes
        << ",\"addressBits\":" << b.addressBits
        << ",\"dataBits\":" << b.dataBits << ",\"sourceBits\":" << b.sourceBits
        << ",\"sinkBits\":" << b.sinkBits << ",\"sizeBits\":" << b.sizeBits
        << ",\"endSourceId\":" << b.endSourceId
        << ",\"endSinkId\":" << b.endSinkId
        << ",\"maxTransfer\":" << b.maxTransfer
        << ",\"minLatency\":" << b.minLatency << ",\"hasBCE\":" << b.hasBCE;
  };
  out << "{";
  fields(*this);
  out << ",\"hartIdBits\":" << hartIdBits
      << ",\"resetVectorBits\":" << resetVectorBits
      << ",\"interruptBits\":" << interruptBits << ",\"interrupts\":[";
  for (size_t i = 0; i < interrupts.size(); ++i)
    out << (i ? "," : "") << interrupts[i];
  out << "],\"regions\":[";
  for (size_t i = 0; i < regions.size(); ++i) {
    const auto &r = regions[i];
    out << (i ? "," : "") << "{\"base\":" << r.base << ",\"mask\":" << r.mask
        << ",\"kind\":\"" << r.kind << "\",\"executable\":" << r.executable
        << ",\"maxTransfer\":" << largest(r) << "}";
  }
  out << "],\"edges\":[";
  for (size_t i = 0; i < edges.size(); ++i) {
    const auto &e = edges[i];
    out << (i ? "," : "") << "{\"source\":\"" << e.source << "\",\"sink\":\""
        << e.sink << "\",\"sourcePort\":" << e.sourcePort
        << ",\"sinkPort\":" << e.sinkPort
        << ",\"clientLatency\":" << e.clientLatency
        << ",\"probeBytes\":" << e.probeBytes
        << ",\"sourceOffset\":" << e.sourceOffset
        << ",\"sinkOffset\":" << e.sinkOffset << ",";
    fields(e);
    out << "}";
  }
  out << "]}";
  return out.str();
}
} // namespace native::diplomacy
