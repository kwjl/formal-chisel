// Native implementation of the pin's TL client, manager, adapter and nexus
// negotiation rules. See ../boom-licenses for the Rocket Chip notices.
#include "diplomacy.h"

#include <algorithm>
#include <bit>
#include <cctype>
#include <charconv>
#include <deque>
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
  require(client.wordBytes <= b.beatBytes, "CPU word exceeds TileLink beat");
  if (client.protocol != Protocol::Native)
    require(b.beatBytes == 16, "CPU adapter requires a 16-byte TileLink beat");
  for (const Region &r : manager.regions) {
    if (client.protocol == Protocol::TLC && r.acquireB.max)
      require(r.acquireB.contains({64, 64}) && r.acquireT.contains({64, 64}),
              "TL-C adapter requires 64-byte AcquireB and AcquireT");
    if (client.protocol == Protocol::AXI4WT && r.kind == "TRACKED")
      require(r.get.contains({16, 16}) && r.putPartial.contains({4, 8}),
              "write-through client requires sector reads and atomic writeback");
    if (client.wordBytes) {
      // AXI size encodes byte, halfword, word and doubleword requests.
      Transfer word{client.protocol == Protocol::Native ? client.wordBytes : 1u,
                    client.wordBytes};
      require(r.get.contains(word), "manager cannot service a CPU Get");
      if (r.putFull.max)
        require(r.putPartial.contains(word),
                "writable manager cannot service a CPU PutPartial");
    }
    maxAddress = std::max(maxAddress, r.base | r.mask);
    b.maxTransfer = std::max(b.maxTransfer, largest(r));
    b.hasBCE |= client.probeBytes && r.acquireB.max;
  }
  require(client.protocol != Protocol::TLC || b.hasBCE,
          "TL-C adapter requires a coherent manager");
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
  for (const auto &p : ports) {
    require(p.endSourceId &&
                (!p.probeBytes || std::has_single_bit(p.probeBytes)) &&
                (!p.wordBytes || std::has_single_bit(p.wordBytes)),
            "invalid client " + name);
    if (p.protocol == Protocol::TLC)
      require(validTLC(p.endSourceId, p.probeSource) && p.probeBytes == 64 &&
                  !p.wordBytes && !p.idBits,
              "invalid TL-C client " + name);
    else if (p.protocol == Protocol::AXI4 || p.protocol == Protocol::AXI4WT)
      require(validAXI4(p.endSourceId, p.idBits) && !p.probeBytes &&
                  !p.probeSource && p.wordBytes == 8,
              "invalid AXI4 client " + name);
    else
      require(!p.probeSource && !p.idBits, "invalid native client " + name);
  }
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
      // A nexus can combine clients with different transfer requirements.
      // Validate each input separately against the upstream manager view.
      Client merged{0, 0, down[in.front()].minLatency};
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
    result[i].wordBytes = down[i].wordBytes;
    result[i].protocol = down[i].protocol;
    result[i].probeSource = down[i].probeSource;
    result[i].idBits = down[i].idBits;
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
        for (string_view op : {":*=*", ":=*", ":*=", ":=", "=>",
                               "==", "!=", "||", "&&", "++", ":+", "<<"})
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
};

// Expressions are retained only while elaborating the lazy graph. In
// particular, a by-name argument, unselected branch or an unforced lazy val
// creates no node.
struct Term {
  string op;
  vector<Term> args;
  Term(string name, vector<Term> xs = {})
      : op(std::move(name)), args(std::move(xs)) {}
};

bool bindOp(string_view x) { return x == ":=" || x == ":=*" || x == ":*="; }

struct Syntax {
  Scala &s;
  void group(string_view end) {
    while (!s.eat(end)) {
      if (s.eat("("))
        group(")");
      else if (s.eat("["))
        group("]");
      else if (s.eat("{"))
        group("}");
      else {
        require(s.peek() != ")" && s.peek() != "}" && s.peek() != "]",
                "mismatched delimiter");
        s.next();
      }
    }
  }
  void type() {
    if (!s.eat(":"))
      return;
    if (s.eat("("))
      group(")");
    else {
      s.path();
      if (s.eat("["))
        group("]");
    }
    if (s.eat("=>")) {
      s.path();
      if (s.eat("["))
        group("]");
    }
  }
  vector<Term> parameters() {
    vector<Term> args;
    if (s.eat("(") && !s.eat(")")) {
      if (s.eat("implicit")) {
        group(")");
        return {};
      }
      do {
        s.eat("val");
        args.emplace_back(s.id());
        type();
      } while (s.eat(","));
      s.need(")");
    }
    return args;
  }
  Term statement() {
    s.eat("override");
    s.eat("protected");
    s.eat("private");
    s.eat("final");
    bool lazy = s.eat("lazy");
    if (s.eat("val")) {
      Term name(s.id());
      type();
      s.need("=");
      return {lazy ? "@lazy" : "@val", {name, expr()}};
    }
    require(!lazy, "expected lazy val");
    if (s.peek() == "def" || s.peek() == "class") {
      bool cls = s.next() == "class";
      auto name = s.id();
      bool nullary = !cls && s.peek() != "(";
      auto args = parameters();
      if (s.peek() == "(" && s.peek(1) == "implicit") {
        s.next();
        group(")");
      }
      if (cls) {
        s.match({"extends", "LazyModule"});
        if (s.eat("with"))
          s.need("BindingScope");
        s.need("{");
        args.push_back(block());
      } else {
        type();
        s.need("=");
        args.push_back(expr());
      }
      return {"@val",
              {Term(name), Term(cls       ? "@class"
                                : nullary ? "@def"
                                          : "@fn",
                                std::move(args))}};
    }
    return expr();
  }
  Term block() {
    Term body("@block");
    while (!s.eat("}")) {
      body.args.push_back(statement());
      s.eat(";");
    }
    return body;
  }
  Term atom() {
    if (s.eat("{"))
      return block();
    if (s.eat("!"))
      return {"!", {expr(9)}};
    if (s.eat("if")) {
      s.need("(");
      auto test = expr();
      s.need(")");
      auto yes = expr();
      return {"@if", {test, yes, s.eat("else") ? expr() : Term("@unit")}};
    }
    if (s.eat("(")) {
      auto first = expr();
      if (s.peek() == "," || s.peek() == ":") {
        type();
        vector<Term> args{first};
        while (s.eat(",")) {
          args.emplace_back(s.id());
          type();
        }
        s.match({")", "=>"});
        args.push_back(expr());
        return {"@fn", std::move(args)};
      }
      s.need(")");
      return first;
    }
    if (s.eat("new")) {
      Term name(s.id());
      return s.peek() == "(" ? call(std::move(name), "@new")
                             : Term("@new", {name});
    }
    auto token = s.next();
    if (token == "s" && s.peek().starts_with('"'))
      token = s.next();
    require(!token.empty() &&
                (token[0] == '"' || token[0] == '_' ||
                 std::isalnum(static_cast<unsigned char>(token[0]))),
            "expected graph expression, got " + token);
    return Term(token);
  }
  static unsigned placeholders(Term &x, unsigned n = 0) {
    if (x.op == "@fn")
      return n;
    if (x.op == "_")
      x.op = "@arg" + std::to_string(n++);
    for (auto &a : x.args)
      n = placeholders(a, n);
    return n;
  }
  static Term closure(Term arg) {
    if (arg.op == "_")
      return arg;
    if (arg.op == "@block" && arg.args.size() == 1 &&
        arg.args.front().op == "@fn")
      return arg.args.front();
    auto count = placeholders(arg);
    if (!count)
      return arg;
    Term fn("@fn");
    for (unsigned i = 0; i < count; ++i)
      fn.args.emplace_back("@arg" + std::to_string(i));
    fn.args.push_back(std::move(arg));
    return fn;
  }
  Term call(Term target, string op = "@call") {
    Term result(std::move(op), {std::move(target)});
    if (s.eat("{"))
      result.args.push_back(closure(block()));
    else {
      s.need("(");
      if (!s.eat(")")) {
        do {
          if (s.peek(1) == "=") {
            auto key = s.id();
            s.need("=");
            result.args.emplace_back("@named", vector<Term>{Term(key), expr()});
          } else
            result.args.push_back(closure(expr()));
        } while (s.eat(",") && s.peek() != ")");
        s.need(")");
      }
    }
    return result;
  }
  Term expr(unsigned level = 0) {
    Term x = atom();
    for (;;) {
      if (s.eat(".")) {
        x = Term("@select", {x, Term(s.id())});
        continue;
      }
      if (s.peek() == "(" || s.peek() == "{") {
        x = call(std::move(x));
        continue;
      }
      auto op = s.peek();
      unsigned precedence = bindOp(op) ? 1
                            : op == "getOrElse" || op == "until" || op == "max"
                                ? 2
                            : op == "||"                           ? 3
                            : op == "&&"                           ? 4
                            : op == "==" || op == "!="             ? 5
                            : op == "<" || op == ">" || op == "<<" ? 6
                            : op == ":+"                           ? 7
                            : op == "+" || op == "-" || op == "++" ? 8
                            : op == "*" || op == "/"               ? 9
                                                                   : 0;
      if (precedence <= level)
        break;
      s.next();
      x = Term(string(op), {x, expr(precedence)});
    }
    if (!level && s.eat("=>"))
      return {"@fn", {x, expr()}};
    return x;
  }
};
// A full NodeHandle preserves both free ends of the composed path. A handle
// returned by a function can therefore be bound from either side.
struct Val {
  enum Kind {
    Unit,
    Handle,
    Nat,
    Flag,
    Seq,
    Option,
    Fn,
    Lazy,
    Forcing,
    Module,
    Buffer,
    Text,
    IdRange,
    Sizes,
    Master,
    Port,
    Config
  } kind;
  string in, out;
  uint64_t n = 0;
  vector<Val> items;
  Term body{""};
  Val(Kind k = Unit, uint64_t x = 0) : kind(k), n(x) {}
  static Val node(string name) {
    Val v(Handle);
    v.in = v.out = std::move(name);
    return v;
  }
  unsigned number() const {
    require(kind == Nat && n <= std::numeric_limits<unsigned>::max(),
            "expected unsigned integer");
    return unsigned(n);
  }
  bool condition() const {
    require(kind == Flag, "expected Boolean");
    return n;
  }
};
struct Scope {
  size_t parent;
  string prefix;
  std::map<string, Val> vars;
};

struct Interpreter {
  Graph &graph;
  std::deque<Scope> scopes{{0, "", {}}};
  std::map<string, unsigned> counters;
  unsigned depth = 0;
  explicit Interpreter(Graph &g, const Environment &env = {}) : graph(g) {
    auto &root = scopes.front().vars;
    root["None"] = Val(Val::Option);
    root["Nil"] = Val(Val::Seq);
    root["BufferParams.none"] = Val(Val::Buffer, 0);
    root["BufferParams.flow"] = Val(Val::Buffer, 0);
    root["BufferParams.default"] = Val(Val::Buffer, 1);
    for (auto &[name, n] : env.parameters)
      root[name] = Val(Val::Nat, n);
    for (auto &[name, flag] : env.conditions)
      root[name] = Val(Val::Flag, flag);
    for (auto &[name, node] : env.aliases) {
      require(g.contains(node), "unknown TL alias " + node);
      root[name] = Val::node(node);
    }
  }
  size_t child(size_t scope, string prefix = {}) {
    scopes.push_back(
        {scope, prefix.empty() ? scopes[scope].prefix : prefix, {}});
    return scopes.size() - 1;
  }
  string fresh(string prefix) {
    auto &count = counters[prefix];
    string name;
    do {
      name = !count ? prefix : prefix + "_" + std::to_string(count);
      ++count;
    } while (graph.contains(name));
    return name;
  }
  Val lookup(size_t scope, const string &name, bool local = false) {
    for (;; scope = scopes[scope].parent) {
      auto &vars = scopes[scope].vars;
      if (auto it = vars.find(name); it != vars.end()) {
        auto &v = it->second;
        if (v.kind == Val::Lazy) {
          v.kind = Val::Forcing;
          v = eval(v.body, scope, name);
        }
        require(v.kind != Val::Forcing, "recursive lazy val " + name);
        if (v.kind == Val::Fn && v.body.op == "@def")
          return invoke(v, {}, name);
        return v;
      }
      if (!scope || local)
        break;
    }
    require(!local && graph.contains(name), "unknown TL node or value " + name);
    return Val::node(name);
  }
  static string path(const Term &x) {
    if (x.op == "@select") {
      auto left = path(x.args[0]);
      if (!left.empty())
        return left + "." + x.args[1].op;
    }
    return x.args.empty() ? x.op : "";
  }
  Val invoke(const Val &fn, const vector<Val> &args, const string &hint = {}) {
    require(fn.kind == Val::Fn && fn.body.args.size() == args.size() + 1,
            "graph function arity mismatch");
    bool cls = fn.body.op == "@class";
    auto scope = child(fn.n, cls ? fresh(scopes[fn.n].prefix +
                                         (hint.empty() ? "module" : hint)) +
                                       "."
                                 : "");
    auto &vars = scopes[scope].vars;
    for (size_t i = 0; i < args.size(); ++i)
      require(vars.emplace(fn.body.args[i].op, args[i]).second,
              "duplicate graph argument");
    const auto &body = fn.body.args.back();
    if (cls) {
      for (const auto &stmt : body.args)
        eval(stmt, scope);
      return Val(Val::Module, scope);
    }
    return eval(body, scope, hint);
  }
  // Parameter values live in ordinary member scopes. A helper method may
  // inspect a master's sourceId or transform a sequence before constructing
  // the port. Only TLClientNode commits the resulting port(s) to the graph.
  using Fields = std::map<string, Val>;
  Val value(Val::Kind kind, Fields fields) {
    auto scope = child(0);
    scopes[scope].vars = std::move(fields);
    return Val(kind, scope);
  }
  const Val &field(const Val &v, const string &name) const {
    const auto &fields = scopes.at(v.n).vars;
    require(fields.contains(name), "missing client field " + name);
    return fields.at(name);
  }
  Fields arguments(const Term &call, size_t scope,
                   std::initializer_list<string_view> names) {
    Fields result;
    bool named = false;
    for (size_t i = 1; i < call.args.size(); ++i) {
      const auto &arg = call.args[i];
      string key;
      if (arg.op == "@named") {
        named = true;
        key = arg.args[0].op;
        require(!key.empty() &&
                    std::find(names.begin(), names.end(), key) != names.end(),
                "unsupported client parameter " + key);
      } else {
        require(!named && i <= names.size() && !names.begin()[i - 1].empty(),
                "invalid positional client parameter");
        key = names.begin()[i - 1];
      }
      require(!result.contains(key), "duplicate client parameter " + key);
      result[key] = eval(named ? arg.args[1] : arg, scope);
    }
    return result;
  }
  Val range(unsigned lo, unsigned hi) {
    require(lo < hi, "empty IdRange");
    return value(Val::IdRange,
                 {{"start", Val(Val::Nat, lo)}, {"end", Val(Val::Nat, hi)}});
  }
  Client clientPort(const Val &port) const {
    require(port.kind == Val::Port, "expected TLMasterPortParameters");
    Client result{};
    result.minLatency = field(port, "minLatency").number();
    const auto &masters = field(port, "clients");
    require(masters.kind == Val::Seq && !masters.items.empty(),
            "empty or invalid TL master list");
    for (const auto &master : masters.items) {
      require(master.kind == Val::Master, "expected TLMasterParameters");
      auto &ids = field(master, "sourceId");
      require(field(ids, "start").number() == result.endSourceId,
              "overlapping or noncontiguous client source IDs");
      result.endSourceId = field(ids, "end").number();
      const auto &probe = field(master, "supportsProbe");
      auto bytes = field(probe, "max").number();
      // The current edge contract represents one probe block size per port.
      require(field(probe, "min").number() == bytes &&
                  (!bytes || !result.probeBytes || bytes == result.probeBytes),
              "unsupported client probe range");
      result.probeBytes = std::max(result.probeBytes, bytes);
    }
    return result;
  }
  Val call(const Term &x, size_t scope, const string &hint) {
    auto &fn = x.args.front();
    auto name = path(fn);
    size_t count = x.args.size() - 1;
    auto arity = [&](size_t n) {
      require(count == n, "wrong argument count for " + name);
    };
    auto arg = [&](size_t i) { return eval(x.args.at(1 + i), scope); };
    if (name == "IdRange" || name == "TransferSizes") {
      arity(2);
      unsigned lo = arg(0).number(), hi = arg(1).number();
      if (name == "IdRange")
        return range(lo, hi);
      require(std::has_single_bit(lo) && std::has_single_bit(hi) && lo <= hi,
              "invalid TransferSizes");
      return value(Val::Sizes,
                   {{"min", Val(Val::Nat, lo)}, {"max", Val(Val::Nat, hi)}});
    }
    if (name == "TLMasterParameters.v1") {
      // Empty slots preserve the v1 positional indices of unsupported fields.
      auto args = arguments(
          x, scope,
          {"name", "sourceId", "", "requestFifo", "", "supportsProbe"});
      require(args.contains("name") && args.at("name").kind == Val::Text,
              "missing or invalid TL master name");
      if (!args.contains("sourceId"))
        args["sourceId"] = range(0, 1);
      if (!args.contains("supportsProbe"))
        args["supportsProbe"] =
            value(Val::Sizes, {{"min", Val(Val::Nat)}, {"max", Val(Val::Nat)}});
      args.try_emplace("requestFifo", Val::Flag);
      require(args.at("sourceId").kind == Val::IdRange &&
                  args.at("supportsProbe").kind == Val::Sizes &&
                  args.at("requestFifo").kind == Val::Flag,
              "invalid TL master parameter");
      return value(Val::Master, std::move(args));
    }
    if (name == "TLMasterPortParameters.v1") {
      auto args = arguments(x, scope,
                            {"clients", "minLatency", "echoFields",
                             "requestFields", "responseKeys"});
      for (auto key : {"echoFields", "requestFields", "responseKeys"}) {
        args.try_emplace(key, Val::Seq);
        require(args.at(key).kind == Val::Seq && args.at(key).items.empty(),
                "unsupported nonempty TL client field " + string(key));
      }
      args.try_emplace("minLatency", Val::Nat);
      return value(Val::Port, std::move(args));
    }
    if (name == "TLClientNode") {
      arity(1);
      auto params = arg(0);
      require(params.kind == Val::Seq && !params.items.empty(),
              "expected a sequence of TL client ports");
      vector<Client> ports;
      for (const auto &param : params.items)
        ports.push_back(clientPort(param));
      auto node =
          fresh(scopes[scope].prefix + (hint.empty() ? "client" : hint));
      graph.client(node, std::move(ports));
      auto v = Val::node(node);
      v.items = std::move(params.items);
      return v;
    }
    if (name == "LazyModule") {
      arity(1);
      auto v = eval(x.args[1], scope, hint);
      require(v.kind == Val::Module, "expected a LazyModule");
      return v;
    }
    if (name == "TLIdentityNode" || name == "TLBuffer" ||
        name == "TLWidthWidget" || name == "TLXbar") {
      auto base = !hint.empty()             ? hint
                  : name == "TLBuffer"      ? "buffer"
                  : name == "TLWidthWidget" ? "widget"
                  : name == "TLXbar"        ? "xbar"
                                            : "identity";
      auto node = fresh(scopes[scope].prefix + base);
      bool module = x.op == "@new";
      if (module)
        node += ".node";
      if (name == "TLXbar") {
        if (count) {
          arity(1);
          auto &a = x.args[1];
          require(a.op == "@named" && a.args[0].op == "nameSuffix",
                  "unsupported TLXbar option");
        }
        graph.crossbar(node);
      } else {
        unsigned width = 0, latency = 0;
        if (name == "TLBuffer") {
          latency = 2;
          if (count) {
            arity(1);
            auto param = arg(0);
            require(param.kind == Val::Buffer, "expected BufferParams");
            latency = param.n * 2;
          }
        } else if (name == "TLWidthWidget") {
          arity(1);
          width = arg(0).number();
          require(width, "zero width widget");
        } else
          arity(0);
        graph.adapter(node, width, latency);
      }
      if (!module)
        return Val::node(node);
      auto id = child(scope);
      scopes[id].vars["node"] = Val::node(node);
      return Val(Val::Module, id);
    }
    if (name == "Seq" || name == "List" || name == "Vector" || name == "Some") {
      Val seq(name == "Some" ? Val::Option : Val::Seq);
      if (name == "Some")
        arity(1);
      for (size_t i = 0; i < count; ++i)
        seq.items.push_back(arg(i));
      return seq;
    }
    if (name == "BufferParams") {
      arity(1);
      return Val(Val::Buffer, arg(0).number() > 0);
    }
    if (fn.op == "@call" && fn.args.size() == 2) {
      auto &first = fn.args[0];
      auto method = path(first);
      if (method == "Option.when" || method == "Option.unless") {
        arity(1);
        Val option(Val::Option);
        if (eval(fn.args[1], scope).condition() == (method == "Option.when"))
          option.items.push_back(arg(0));
        return option;
      }
      if (method == "Seq.fill" || method == "Seq.tabulate") {
        arity(1);
        unsigned n = eval(fn.args[1], scope).number();
        require(n <= 65536, "excessive graph replication");
        Val seq(Val::Seq);
        if (method == "Seq.fill")
          for (unsigned i = 0; i < n; ++i)
            seq.items.push_back(arg(0));
        else {
          auto f = arg(0);
          for (unsigned i = 0; i < n; ++i)
            seq.items.push_back(invoke(f, {Val(Val::Nat, i)}));
        }
        return seq;
      }
      if (first.op == "@select" &&
          (first.args[1].op == "foldLeft" || first.args[1].op == "foldRight")) {
        arity(1);
        auto seq = eval(first.args[0], scope);
        require(seq.kind == Val::Seq, "expected sequence to fold");
        auto acc = eval(fn.args[1], scope);
        auto f = arg(0);
        if (first.args[1].op == "foldLeft")
          for (auto &e : seq.items)
            acc = invoke(f, {acc, e});
        else
          for (auto e = seq.items.rbegin(); e != seq.items.rend(); ++e)
            acc = invoke(f, {*e, acc});
        return acc;
      }
    }
    if (fn.op == "@select") {
      auto &method = fn.args[1].op;
      if (method == "option") {
        arity(1);
        Val option(Val::Option);
        if (eval(fn.args[0], scope).condition())
          option.items.push_back(arg(0));
        return option;
      }
      if (method == "map" || method == "foreach" || method == "getOrElse" ||
          method == "flatMap" || method == "filter" || method == "filterNot") {
        arity(1);
        auto seq = eval(fn.args[0], scope);
        require(seq.kind == Val::Seq || seq.kind == Val::Option,
                "expected Seq or Option");
        if (method == "getOrElse") {
          require(seq.kind == Val::Option, "expected Option");
          return seq.items.empty() ? arg(0) : seq.items[0];
        }
        auto f = arg(0);
        require(f.kind == Val::Fn, "expected graph lambda");
        Val result(seq.kind);
        for (auto &e : seq.items) {
          auto v = invoke(f, {e});
          if (method == "map")
            result.items.push_back(std::move(v));
          else if (method == "flatMap") {
            require(v.kind == Val::Option ||
                        (seq.kind == Val::Seq && v.kind == Val::Seq),
                    "incompatible graph flatMap result");
            require(v.items.size() <= 65536 - result.items.size(),
                    "excessive graph replication");
            result.items.insert(result.items.end(), v.items.begin(),
                                v.items.end());
          } else if (method != "foreach" &&
                     v.condition() == (method == "filter"))
            result.items.push_back(std::move(e));
        }
        return method == "foreach" ? Val() : result;
      }
    }
    auto f = eval(fn, scope);
    if (f.kind == Val::Config) {
      arity(1);
      auto key = path(x.args[1]);
      require(!key.empty(), "expected a parameter key");
      return lookup(f.n, key, true);
    }
    if (f.kind == Val::Module && count == 1 && x.args[1].op == "@block")
      return arg(0);
    if (f.kind == Val::Seq) {
      arity(1);
      auto idx = arg(0).number();
      require(idx < f.items.size(), "sequence index out of bounds");
      return f.items[idx];
    }
    vector<Val> args;
    for (size_t i = 0; i < count; ++i)
      args.push_back(arg(i));
    return invoke(f, args, hint);
  }
  Val eval(const Term &x, size_t scope = 0, const string &hint = {}) {
    struct Depth {
      unsigned &n;
      ~Depth() { --n; }
    } guard{depth};
    require(++depth <= 128, "recursive graph expression");
    auto &op = x.op;
    auto &args = x.args;
    if (op == "@unit")
      return {};
    if (op == "@block") {
      auto sub = child(scope);
      Val result;
      for (auto &stmt : args)
        result = eval(stmt, sub);
      return result;
    }
    if (op == "@fn" || op == "@class" || op == "@def") {
      Val v(Val::Fn, scope);
      v.body = x;
      return v;
    }
    if (op == "@val" || op == "@lazy") {
      auto &name = args[0].op;
      auto &vars = scopes[scope].vars;
      require(!vars.contains(name), "duplicate val " + name);
      if (op == "@lazy") {
        auto &v = vars[name];
        v.kind = Val::Lazy;
        v.body = args[1];
      } else
        vars[name] = eval(args[1], scope, name);
      return {};
    }
    if (op == "@if")
      return eval(args[eval(args[0], scope).condition() ? 1 : 2], scope, hint);
    if (op == "@new" || op == "@call")
      return call(x, scope, hint);
    if (op == "@select") {
      auto p = path(x);
      if (!p.empty() && (scopes[0].vars.contains(p) || graph.contains(p)))
        return lookup(scope, p);
      auto receiver = eval(args[0], scope);
      auto &member = args[1].op;
      if (receiver.kind == Val::Flag && member == "toInt")
        return Val(Val::Nat, receiver.n);
      if (receiver.kind == Val::Module || receiver.kind == Val::IdRange ||
          receiver.kind == Val::Sizes || receiver.kind == Val::Master ||
          receiver.kind == Val::Port)
        return lookup(receiver.n, member, true);
      if (receiver.kind == Val::Seq || receiver.kind == Val::Option) {
        if (member == "max" || member == "min") {
          require(receiver.kind == Val::Seq && !receiver.items.empty(),
                  "numeric reduction on empty sequence");
          unsigned n = receiver.items.front().number();
          for (const auto &item : receiver.items)
            n = member == "max" ? std::max(n, item.number())
                                : std::min(n, item.number());
          return Val(Val::Nat, n);
        }
        if (member == "toSeq") {
          receiver.kind = Val::Seq;
          return receiver;
        }
        if (member == "isEmpty")
          return Val(Val::Flag, receiver.items.empty());
        if (member == "size")
          return Val(Val::Nat, receiver.items.size());
        if (member == "nonEmpty" || member == "isDefined")
          return Val(Val::Flag, !receiver.items.empty());
        if (member == "head" || member == "get" || member == "last") {
          require(!receiver.items.empty(), "empty collection");
          return member == "last" ? receiver.items.back()
                                  : receiver.items.front();
        }
      }
      require(false, "unsupported graph selector " + member);
    }
    if (args.empty()) {
      if (op.starts_with('"'))
        return Val(Val::Text);
      if (op == "true" || op == "false")
        return Val(Val::Flag, op == "true");
      if (!op.empty() && std::isdigit(static_cast<unsigned char>(op[0])))
        return Val(Val::Nat, Scala(op).expr());
      return lookup(scope, op);
    }
    auto a = eval(args[0], scope);
    if (op == "!")
      return Val(Val::Flag, !a.condition());
    if (op == "getOrElse") {
      require(a.kind == Val::Option, "expected Option");
      return a.items.empty() ? eval(args[1], scope, hint) : a.items.front();
    }
    if ((op == "&&" && !a.condition()) || (op == "||" && a.condition()))
      return a;
    require(args.size() == 2, "invalid graph operator " + op);
    auto b = eval(args[1], scope);
    if (bindOp(op)) {
      require(a.kind == Val::Handle && b.kind == Val::Handle,
              "binding expects TL nodes");
      graph.bind(a.in, op, b.out);
      a.in = b.in;
      return a;
    }
    if (op == ":+") {
      require(a.kind == Val::Seq, "expected sequence to append");
      a.items.push_back(std::move(b));
      return a;
    }
    if (op == "++") {
      require(a.kind == Val::Seq && b.kind == Val::Seq,
              "expected two sequences");
      a.items.insert(a.items.end(), b.items.begin(), b.items.end());
      return a;
    }
    if (op == "&&" || op == "||")
      return Val(Val::Flag, b.condition());
    if (op == "==" || op == "!=") {
      require(a.kind == b.kind && (a.kind == Val::Nat || a.kind == Val::Flag),
              "incompatible comparison");
      return Val(Val::Flag, (a.n == b.n) == (op == "=="));
    }
    if (op == "until") {
      unsigned lo = a.number(), hi = b.number();
      require(hi <= lo || hi - lo <= 65536, "excessive graph range");
      Val seq(Val::Seq);
      for (unsigned i = lo; i < hi; ++i)
        seq.items.emplace_back(Val::Nat, i);
      return seq;
    }
    if (op == "<")
      return Val(Val::Flag, a.number() < b.number());
    if (op == ">")
      return Val(Val::Flag, a.number() > b.number());
    require(a.kind == Val::Nat && b.kind == Val::Nat,
            "expected numeric graph parameters");
    Scala arithmetic("");
    arithmetic.tokens = {"a", op, "b"};
    arithmetic.env = {{"a", a.n}, {"b", b.n}};
    auto n = arithmetic.expr();
    require(arithmetic.peek().empty(), "unsupported arithmetic " + op);
    return Val(Val::Nat, n);
  }
  void run(Scala &s, size_t scope = 0) {
    while (!s.peek().empty()) {
      eval(Syntax{s}.statement(), scope);
      s.eat(";");
    }
  }
};

// Select complete class-level Scala statements, preserving nested blocks,
// multiline argument lists, infix continuations and source order. Tile code
// also contains unrelated device, interrupt, debug and RawModule definitions.
vector<Scala> members(string_view source, string_view name) {
  Scala s(source);
  s.seek({name.starts_with("Has") ? "trait" : "class", name});
  s.seek({"{"});
  vector<Scala> result;
  while (!s.eat("}")) {
    auto start = s.pos;
    do {
      if (s.eat("("))
        Syntax{s}.group(")");
      else if (s.eat("{"))
        Syntax{s}.group("}");
      else if (s.eat("["))
        Syntax{s}.group("]");
      else
        s.next();
      auto before = s.tokens[s.pos - 1];
      auto after = s.peek();
      if (after == "}" || after == ";" || after.empty())
        break;
      if (after == "." || after == "{" || after == "else" || before == "." ||
          before == "=" || bindOp(before) || bindOp(after) || before == "+" ||
          before == "++")
        continue;
      auto end = before.data() + before.size();
      if (string_view(end, size_t(after.data() - end)).find('\n') !=
          string_view::npos)
        break;
    } while (true);
    auto &line = result.emplace_back("");
    line.tokens.assign(s.tokens.begin() + start, s.tokens.begin() + s.pos);
    s.eat(";");
  }
  return result;
}

using Definitions = std::map<string_view, size_t>;
string_view memberName(const Scala &s) {
  size_t k = 0;
  while (s.peek(k) == "protected" || s.peek(k) == "private" ||
         s.peek(k) == "override" || s.peek(k) == "lazy" || s.peek(k) == "final")
    ++k;
  if (s.peek(k) == "def" || s.peek(k) == "val" || s.peek(k) == "class")
    return s.peek(k + 1);
  return {};
}

// Demand transitive dependencies before executing in declaration order.
void dependencies(const vector<Scala> &lines, const Definitions &defs,
                  std::set<size_t> &selected) {
  vector<size_t> pending(selected.begin(), selected.end());
  while (!pending.empty()) {
    auto i = pending.back();
    pending.pop_back();
    const auto &tokens = lines[i].tokens;
    for (size_t j = 0; j < tokens.size(); ++j) {
      if (j && (tokens[j - 1] == "." ||
                (j + 1 < tokens.size() && tokens[j + 1] == "=" &&
                 (tokens[j - 1] == "(" || tokens[j - 1] == ","))))
        continue;
      auto it = defs.find(tokens[j]);
      if (it != defs.end() && selected.insert(it->second).second)
        pending.push_back(it->second);
    }
  }
}

void cacheClients(Interpreter &vm, const Parameters &p, string_view inst,
                  string_view dataClass) {
  // The parameter context is shared, but the caches have distinct lexical
  // scopes. A cache may select its configuration through p(TileKey) or
  // through the inherited tileParams member.
  auto params = vm.child(0);
  auto cache =
      vm.value(Val::Module, {{"prefetch", Val(Val::Flag, p.prefetch)},
                             {"fetchBytes", Val(Val::Nat, p.fetchBytes)},
                             {"rowBits", Val(Val::Nat, p.icacheRowBits)},
                             {"blockBytes", Val(Val::Nat, p.blockBytes)}});
  require(!p.scratch, "unsupported scratchpad DCache client");
  auto data =
      vm.value(Val::Module, {{"nMSHRs", Val(Val::Nat, p.nMSHRs)},
                             {"nMMIOs", Val(Val::Nat, p.nMMIOs)},
                             {"blockBytes", Val(Val::Nat, p.blockBytes)},
                             {"rowBits", Val(Val::Nat, p.dcacheRowBits)},
                             {"scratch", Val(Val::Option)}});
  auto some = [](Val v) {
    Val result(Val::Option);
    result.items.push_back(std::move(v));
    return result;
  };
  auto &env = vm.scopes[params].vars;
  env["tileParams"] = vm.value(
      Val::Module,
      {{"core", vm.value(Val::Module, {{"useVM", Val(Val::Flag, p.useVM)}})},
       {"icache", some(cache)},
       {"dcache", some(data)}});
  env["icacheParams"] = cache;
  env["p"] = vm.value(Val::Config, {{"TileKey", env.at("tileParams")}});
  auto client = [&](string_view source, string_view cls, string prefix,
                    const string &id) {
    auto lines = members(source, cls);
    Definitions defs;
    for (size_t i = 0; i < lines.size(); ++i) {
      auto key = memberName(lines[i]);
      if (!key.empty() && key != "(")
        defs[key] = i;
    }
    require(defs.contains(id), "missing client declaration " + id);
    std::set<size_t> selected{defs.at(id)};
    dependencies(lines, defs, selected);
    auto scope = vm.child(params, prefix);
    for (size_t i : selected)
      vm.run(lines[i], scope);
    auto v = vm.lookup(scope, id, true);
    require(v.kind == Val::Handle && v.in == prefix + id && v.items.size() == 1,
            "expected one client port for " + string(cls));
    return v.items.front();
  };
  auto i = client(p.icacheScala, inst, "frontend.", "masterNode");
  auto d = client(p.dcacheScala, dataClass, "dcache.", "node");
  // The linked caches have an uncached instruction stream, and a coherent
  // data master followed by an ordered uncached MMIO master on one port.
  auto &dataMasters = vm.field(d, "clients").items;
  auto probes = [&](const Val &v) {
    return vm.field(vm.field(v, "supportsProbe"), "max").number();
  };
  require(vm.field(i, "clients").items.size() == 1 &&
              !vm.clientPort(i).probeBytes,
          "unsupported ICache clients");
  require(dataMasters.size() == 2 && probes(dataMasters.front()) &&
              !probes(dataMasters.back()) &&
              vm.field(dataMasters.back(), "requestFifo").condition(),
          "unsupported DCache clients");
}

// Resolve the local definitions used by the TL statements. External client
// modules, the reset-vector bridge and the implementation body are elaborated
// separately. Definitions of arbitrary local names may feed a connection.
struct Tile {
  Graph graph;
  Interpreter vm{graph};
  Term boundaryBuffer{"@unit"};
  void bindings(string_view source, string_view name) {
    auto lines = members(source, name);
    Definitions defs;
    std::set<size_t> selected;
    for (size_t i = 0; i < lines.size(); ++i) {
      auto &s = lines[i];
      if (auto id = memberName(s); !id.empty()) {
        if (id == "makeMasterBoundaryBuffers" &&
            name != "BaseHierarchicalElement") {
          // The supported tiles use a synchronous crossing, without optional
          // Rocket boundary-buffer parameters. Evaluate the default case.
          s.seek({"case", "_", "=>"});
          boundaryBuffer = Syntax{s}.expr();
          s.need("}");
        } else if (id != "(" && id != "frontend" && id != "dcache" &&
                   id != "roccs" && id != "vector_unit")
          defs[id] = i;
        continue;
      }
      if (s.peek() == "require" && s.peek(2) == "tileParams") {
        s.match({"require", "("});
        require(vm.eval(Syntax{s}.expr()).condition(),
                "DCache rowBits and ICache fetchBytes disagree");
        // Scala require accepts a single condition or a second message.
        if (!s.eat(")"))
          s.need(",");
        continue;
      }
      if (s.peek() == "frontend" || s.peek() == "dcache" ||
          s.peek() == "DisableMonitors" || s.peek() == "InModuleBody" ||
          s.peek() == "ResourceBinding")
        continue;
      if (s.peek() == "tile_master_blocker" ||
          std::any_of(s.tokens.begin(), s.tokens.end(), bindOp))
        selected.insert(i);
    }
    if (name == "BaseHierarchicalElement") {
      for (auto id : {"tlMasterXbar", "tlOtherMastersNode"}) {
        require(defs.contains(id), "missing base node " + string(id));
        selected.insert(defs.at(id));
      }
    }
    dependencies(lines, defs, selected);
    for (auto i : selected) {
      auto &s = lines[i];
      try {
        vm.run(s);
      } catch (const std::runtime_error &e) {
        string near;
        for (size_t j = 0; j < std::min(s.tokens.size(), s.pos + 5); ++j)
          near += " " + string(s.tokens[j]);
        require(false, string(name) + " near" + near + ": " + e.what());
      }
    }
  }
  explicit Tile(const Parameters &p, bool boom) {
    cacheClients(vm, p, "ICache",
                 p.rocket ? "HellaCache" : "BoomNonBlockingDCache");
    auto &env = vm.scopes[0].vars;
    env["tileParams.dcache.get.rowBits"] = Val(Val::Nat, p.dcacheRowBits);
    env["tileParams.icache.get.rowBits"] = Val(Val::Nat, p.icacheRowBits);
    env["tileParams.icache.get.fetchBytes"] = Val(Val::Nat, p.fetchBytes);
    env["tileParams.blockerCtrlAddr"] = Val(Val::Option);
    env["roccs"] = Val(Val::Seq);
    env["vector_unit"] = Val(Val::Option);
    if (p.hierarchyScala.empty()) {
      graph.crossbar("tlMasterXbar.node");
      graph.adapter("tlOtherMastersNode");
    } else
      bindings(p.hierarchyScala, "BaseHierarchicalElement");
    graph.adapter(boom ? "visibilityNode" : "masterNode");
    if (!boom)
      env["visibilityNode"] = Val::node("masterNode");
    bindings(p.tileScala, boom ? "BoomTile" : "RocketTile");
    require(boundaryBuffer.op != "@unit", "missing master boundary buffers");
    if (!boom) {
      bindings(p.dcacheScala, "HasHellaCache");
      bindings(p.frontendScala, "HasICacheFrontend");
    }
    auto instance = vm.child(0);
    auto &ports = vm.scopes[instance].vars;
    ports["masterNode"] = vm.lookup(0, "masterNode");
    ports["makeMasterBoundaryBuffers"] =
        vm.eval(Term("@fn", {Term("crossing"), boundaryBuffer}));
    env["first.crossingParams.crossingType"] = Val();
    env["tile"] = Val(Val::Module, instance);
  }
};

struct BoundaryParser {
  Scala s;
  const Parameters &params;
  Boundary b;
  std::optional<Tile> tile;
  size_t scope = 0;
  std::map<string, Transfer> sizes;
  std::map<string, Region> regions;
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
    else if (s.eat("BundleBridgeSource")) {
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
    } else if (s.peek() == "tile" && s.peek(3) == "." &&
               s.peek(4) == "makeSink") {
      s.match({"tile", "."});
      auto node = s.next();
      s.match({".", "makeSink", "(", ")"});
      require(traces.insert(node).second, "repeated trace sink " + node);
    } else {
      s.pos -= 3;
      try {
        tile->vm.eval(Syntax{s}.statement(), scope);
        auto v = tile->vm.lookup(scope, name);
        if (v.kind == Val::Nat)
          s.env[name] = v.n;
      } catch (const std::runtime_error &e) {
        require(false,
                "unsupported boundary declaration " + name + ": " + e.what());
      }
    }
  }
  void binding() {
    auto start = s.pos;
    auto sink = s.path();
    if (!sinks.contains(sink) && sink != "tile.hartIdNode" &&
        sink != "tile.resetVectorNode" && sink != "tile.intInwardNode") {
      s.pos = start;
      tile->vm.eval(Syntax{s}.statement(), scope);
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
    bool parameterized = s.peek(1) == "hartCount";
    if (parameterized)
      s.match({"(", "hartCount", ":", "Int", ")"});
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
    auto tileCount = [&]() -> unsigned {
      if (!parameterized)
        return s.number();
      s.need("hartCount");
      return params.tileIds.size();
    };
    auto count = tileCount();
    s.match({"&&", "tiles", ".", "map", "(", "_", ".", "tileParams", ".",
             "tileId", ")", "==", "("});
    unsigned start = s.number();
    s.need("until");
    unsigned stop = tileCount();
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
    scope = tile->vm.child(0);
    while (s.peek() != "override") {
      if (s.peek() == "val" && s.peek(2) == "=") {
        s.need("val");
        declaration();
      } else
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

void elaborate(Graph &graph, string_view scala, const Environment &env) {
  Scala source(scala);
  Graph staged = graph;
  Interpreter(staged, env).run(source);
  graph = std::move(staged);
}

void addCacheClients(Graph &graph, const Parameters &params, string_view icache,
                     string_view dcache) {
  Graph staged = graph;
  Interpreter vm(staged);
  cacheClients(vm, params, icache, dcache);
  graph = std::move(staged);
}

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
void Boundary::requireManagers() const {
  // Width equality alone is insufficient. Address decoding, FIFO assumptions,
  // source remapping and buffer placement also affect the linked modules.
  Transfer block{64, 64}, ram{1, 64}, io{1, 4096};
  const vector<Region> expected{
      {0x80000000, 0x7fffffff, "TRACKED", true, block, block, ram, ram, ram,
       -1},
      {0, 0x7fffffff, "UNCACHED", true, {}, {}, io, io, io, 0}};
  require(regions == expected && endSinkId == 16 && minLatency == 1,
          "manager incompatible with supported address map or transfer "
          "capabilities");
}
void Boundary::requireLargeBoom(bool buffered) const {
  requireManagers();
  require(shortName() == "a32d128s4k4z4c" && endSourceId == 9,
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
  // The v3 tile has width widgets and an identity boundary, with no
  // queue stages at either cache port or after the master crossbar.
  if (!buffered) {
    require(edges.size() == 10 && from("dCacheTap").sourceOffset == 0 &&
                from("widget_1").sourceOffset == 8 &&
                from("dcache.node").clientLatency == 1,
            "incompatible unbuffered Large BOOM crossbar or cache ports");
    check("dcache.node", "visibilityNode", 6, 1);
    check("visibilityNode", "widget", 6, 1);
    check("widget", "dCacheTap", 6, 1);
    check("dCacheTap", "tlMasterXbar.node", 6, 1);
    check("frontend.masterNode", "widget_1", 1, 1);
    check("widget_1", "tlMasterXbar.node", 1, 1);
    check("tlMasterXbar.node", "tlOtherMastersNode", 9, 1);
    check("tlOtherMastersNode", "masterNode", 9, 1);
    check("masterNode", "buffer", 9, 1);
    check("buffer", "manager", 9, 1);
    return;
  }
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
    if (e.protocol != Protocol::Native)
      out << "\"protocol\":\"" << (e.protocol == Protocol::TLC ? "tlc" :
                                  e.protocol == Protocol::AXI4WT ? "axi4wt" : "axi4")
          << "\",\"probeSource\":" << e.probeSource << ",\"idBits\":" << e.idBits
          << ",";
    if (e.wordBytes || e.protocol != Protocol::Native)
      out << "\"wordBytes\":" << e.wordBytes << ",";
    fields(e);
    out << "}";
  }
  out << "]}";
  return out.str();
}
} // namespace native::diplomacy
