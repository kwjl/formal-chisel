// Native implementation of the combinational decoder used by Rocket's
// DecodeLogic. Cubes contain 32-bit instruction patterns. Output bit zero is
// the rightmost BitPat in a row. Chisel 6.7 uses Quine-McCluskey per bit,
// shares equal products and iterates a Scala immutable map for signal names.
#include "rename.h"
#include <bit>
#include <bitset>

namespace native::upstream::rename_decode {
uint32_t improveHash(uint32_t h) {
  h += ~(h << 9);
  h ^= h >> 14;
  h += h << 4;
  return h ^ (h >> 10);
}
using Coverage = std::bitset<256>;
namespace {
struct Cube {
  uint32_t value = 0, mask = 0;
  Cube() = default;
  Cube(uint32_t v, uint32_t m) : value(v), mask(m) {}
  explicit Cube(const string &text) {
    require(text.size() == 32, "expected 32 instruction bits");
    for (char c : text) {
      require(c == '?' || c == '0' || c == '1', "invalid BitPat");
      mask = (mask << 1) | (c != '?');
      value = (value << 1) | (c == '1');
    }
  }
  string text() const {
    string out;
    for (int i = 31; i >= 0; --i)
      out += !(mask >> i & 1) ? '?' : (value >> i & 1) ? '1' : '0';
    return out;
  }
  bool intersects(Cube b) const { return !((value ^ b.value) & mask & b.mask); }
  bool contains(Cube b) const {
    return (mask & b.mask) == mask && intersects(b);
  }
  auto operator<=>(const Cube &) const = default;
};
bool priority(Cube a, Cube b) {
  return a.value == b.value ? a.mask > b.mask : a.value < b.value;
}

// Generate all prime implicants. With an unspecified default we can expand
// a product across the current bit if its other half misses the entire off-set.
vector<Cube> primes(const vector<Cube> &on, const vector<Cube> &off, bool dc) {
  std::set<Cube> layers[33], result;
  for (auto c : on)
    layers[std::popcount(c.mask)].insert(c);
  for (int k = 32; k >= 0; --k) {
    for (auto c : layers[k]) {
      bool merged = false;
      for (uint32_t m = c.mask; m; m &= m - 1) {
        auto bit = m & -m;
        if (layers[k].contains(Cube(c.value ^ bit, c.mask))) {
          layers[k - 1].emplace(c.value & ~bit, c.mask & ~bit);
          merged = true;
        }
      }
      if (!merged && dc && k) {
        uint32_t bit = 1u << (32 - k);
        Cube enlarged(c.value & ~bit, c.mask & ~bit);
        if ((c.mask & bit) && std::none_of(off.begin(), off.end(), [&](auto z) {
              return z.intersects(enlarged);
            })) {
          layers[k - 1].insert(enlarged);
          merged = true;
        }
      }
      if (!merged)
        result.insert(c);
    }
  }
  vector<Cube> out(result.begin(), result.end());
  std::sort(out.begin(), out.end(), priority);
  return out;
}

// Record covered rows as a bitmap. Extract forced terms before searching
// for a minimum literal cost cover of any remaining overlapping groups.
vector<Cube> select(const vector<Cube> &on, const vector<Cube> &off, bool dc) {
  if (on.empty())
    return {};
  require(on.size() <= 256, "decoder truth table too large");
  auto choices = primes(on, off, dc);
  vector<Coverage> coverage;
  for (auto cube : choices) {
    Coverage subset = 0;
    for (size_t i = 0; i < on.size(); ++i)
      if (cube.contains(on[i]))
        subset.set(i);
    coverage.push_back(subset);
  }
  Coverage remaining;
  for (size_t i = 0; i < on.size(); ++i)
    remaining.set(i);
  vector<Cube> result;
  while (remaining.any()) {
    Coverage unique = 0, repeated = 0;
    for (size_t i = 0; i < choices.size(); ++i) {
      auto a = coverage[i] & remaining;
      if (a.none())
        continue;
      for (size_t j = i + 1; j < choices.size(); ++j) {
        auto b = coverage[j] & remaining;
        if (b != a && (b & ~a).none())
          coverage[j] = 0;
      }
      repeated |= unique & a;
      unique |= a;
    }
    require(unique == remaining, "uncovered instruction in decoder");
    unique &= ~repeated;
    if (unique.none())
      break;
    for (size_t i = 0; i < choices.size(); ++i)
      if ((coverage[i] & unique).any()) {
        result.push_back(choices[i]);
        remaining &= ~coverage[i];
      }
  }
  if (remaining.none())
    return result;
  vector<size_t> chosen, best;
  int limit = INT32_MAX;
  size_t budget = 100000;
  auto search = [&](auto &self, Coverage todo, int cost) -> void {
    require(budget-- != 0, "decoder cover too complex");
    if (cost > limit)
      return;
    if (todo.none()) {
      auto ordered = chosen;
      std::sort(ordered.begin(), ordered.end());
      if (cost < limit || ordered < best) {
        best = ordered;
        limit = cost;
      }
      return;
    }
    size_t row = 0;
    while (!todo[row])
      ++row;
    for (size_t i = 0; i < choices.size(); ++i)
      if (coverage[i][row]) {
        chosen.push_back(i);
        self(self, todo & ~coverage[i], cost + std::popcount(choices[i].mask));
        chosen.pop_back();
      }
  };
  search(search, remaining, 0);
  for (auto i : best)
    result.push_back(choices[i]);
  return result;
}

// Scala 2.13 immutable HashMap visits the direct entries of each CHAMP
// node first, then recursively visits children in increasing bucket order.
uint32_t bucketHash(const string &pattern) {
  uint32_t h = 0;
  for (char ch : "BitPat(" + pattern + ")")
    h = h * 31 + ch;
  return improveHash(h);
}
void nameTerms(vector<WideTerm *> &terms, unsigned shift, int &next) {
  if (shift == 0 && terms.size() <= 4) {
    for (auto t : terms)
      t->index = next++;
    return;
  }
  require(shift < 32, "colliding instruction pattern names");
  vector<WideTerm *> buckets[32];
  for (auto t : terms)
    buckets[(bucketHash(t->pattern) >> shift) & 31].push_back(t);
  for (auto &b : buckets)
    if (b.size() == 1)
      b[0]->index = next++;
  for (auto &b : buckets)
    if (b.size() > 1)
      nameTerms(b, shift + 5, next);
}
} // namespace

vector<WideTerm> minimizeWide(const std::map<string, string> &rows,
                              const string &defaults, unsigned width) {
  require(!rows.empty() && rows.size() <= 256 && defaults.size() >= 1 &&
              defaults.size() <= 256 && width >= 1 && width <= 32 &&
              defaults.find_first_not_of("01?") == string::npos,
          "unsupported decoder dimensions");
  vector<std::pair<Cube, string>> decode;
  for (auto &[pattern, flags] : rows) {
    require(pattern.size() == width &&
                flags.find_first_not_of("01?") == string::npos,
            "invalid decoder row");
    Cube c(string(32 - width, '0') + pattern);
    require(flags.size() == defaults.size(), "decoder output width mismatch");
    for (auto &[other, _] : decode)
      require(!c.intersects(other), "overlapping instruction patterns");
    decode.emplace_back(c, flags);
  }
  std::map<Cube, string> combined;
  for (size_t i = 0; i < defaults.size(); ++i) {
    vector<Cube> on, off;
    char fallback = defaults[i];
    for (auto &[cube, flags] : decode) {
      if (fallback == flags[i])
        continue;
      if (fallback == '?' && flags[i] == '0')
        off.push_back(cube);
      else
        on.push_back(cube);
    }
    for (auto c : select(on, off, fallback == '?'))
      combined.try_emplace(c, defaults.size(), '0').first->second[i] = '1';
  }
  vector<WideTerm> out;
  for (auto &[cube, flags] : combined)
    out.push_back({cube.text().substr(32 - width), flags, 0});
  vector<WideTerm *> entries;
  for (auto &t : out)
    entries.push_back(&t);
  int index = 0;
  nameTerms(entries, 0, index);
  return out;
}
Table minimize(const std::map<string, string> &rows, const string &defaults) {
  require(defaults.size() <= 64, "decoder output does not fit word");
  Table table{{}, defaults};
  for (auto &term : minimizeWide(
           rows, defaults, rows.empty() ? 0u : rows.begin()->first.size())) {
    uint64_t outputs = 0;
    for (char c : term.outputs)
      outputs = (outputs << 1) | (c == '1');
    table.terms.push_back({std::move(term.pattern), outputs, term.index});
  }
  return table;
}
} // namespace native::upstream::rename_decode
