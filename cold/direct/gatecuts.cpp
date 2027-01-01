// Untrusted search for local Boolean equalities. No proof is accepted here.
// Lean checks each suggested replacement on an abstract gate window.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <random>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

namespace {
using Bits = std::uint64_t;
using Wide = std::array<Bits, 8>;

enum Op { Input, Zero, One, And, Or, Xor, Mux };

struct Gate {
  Op op = Input;
  std::array<int, 3> args{};
  int count = 0;
  int rep = -1;
  std::uint64_t seen = 0;
  Wide value{}, random{}, signature{};
  bool entered = false;
  bool open = false;
  unsigned possible = 3;
};

// The first representative and the last three alternatives are the only
// candidates tried by the bounded search. Keep exact structural matches
// separately so a large simulation class never needs a linear scan.
struct Candidates {
  int first;
  std::array<int, 3> recent{-1, -1, -1};

  void remember(int i) { recent = {i, recent[0], recent[1]}; }
};

struct Key {
  Op op;
  std::array<int, 3> args;
  bool operator==(const Key &) const = default;
};

struct KeyHash {
  std::size_t operator()(const Key &key) const {
    std::size_t h = key.op;
    for (int a : key.args)
      h = h * 1000003 + a;
    return h;
  }
};

class Search {
  std::vector<Gate> g;
  std::vector<int> order, active, inputs;
  std::unordered_map<Bits, Candidates> classes;
  std::unordered_map<Key, int, KeyHash> alternatives;
  std::uint64_t epoch = 0;
  std::size_t steps = 0;
  int x = 0, y = 0;

  // Use fixed-size arrays so this works without target-specific vector ABIs.
  Wide eval(const Gate &v) const {
    Wide out{};
    auto [a, b, c] = v.args;
    switch (v.op) {
    case And:
      for (std::size_t j = 0; j < out.size(); ++j)
        out[j] = g[a].value[j] & g[b].value[j];
      break;
    case Or:
      for (std::size_t j = 0; j < out.size(); ++j)
        out[j] = g[a].value[j] | g[b].value[j];
      break;
    case Xor:
      for (std::size_t j = 0; j < out.size(); ++j)
        out[j] = g[a].value[j] ^ g[b].value[j];
      break;
    case Mux:
      for (std::size_t j = 0; j < out.size(); ++j)
        out[j] = g[c].value[j] ^ (g[a].value[j] & (g[b].value[j] ^ g[c].value[j]));
      break;
    case One: out.fill(~Bits{0}); break;
    case Zero: out.fill(0); break;
    case Input: return v.random;
    }
    return out;
  }

  Bits sample(Gate &v) const {
    v.signature = eval(v);
    Bits hash = 0;
    for (Bits word : v.signature)
      hash = hash * 31 + word;
    return hash;
  }

  bool window(int i, int depth) {
    auto &v = g[i];
    if (v.seen == epoch)
      return true;
    if (order.size() >= 320)
      return false;
    v.seen = epoch;
    v.open = depth && v.count;
    if (v.open)
      for (int j = 0; j < v.count; ++j)
        if (!window(v.args[j], depth - 1))
          return false;
    order.push_back(i);
    return true;
  }

  bool agrees(std::size_t start) {
    for (std::size_t j = start; j < order.size(); ++j) {
      auto &v = g[order[j]];
      v.value = v.open || !v.count ? eval(v) : v.random;
    }
    return g[x].value == g[y].value;
  }

  void collect(int i) {
    auto &v = g[i];
    if (v.seen == epoch)
      return;
    v.seen = epoch;
    if (v.open) {
      for (int j = 0; j < v.count; ++j)
        collect(v.args[j]);
      active.push_back(i);
    } else if (v.op != Zero && v.op != One) {
      inputs.push_back(i);
      v.possible = 3;
    }
  }

  // Prune simulation collisions by bounded ternary case analysis. Bits 0
  // and 1 denote possible false and true results. A timeout omits the cut.
  bool equal(std::size_t depth) {
    if (++steps > 5000)
      return false;
    for (int i : active) {
      auto &v = g[i];
      auto [a, b, c] = v.args;
      unsigned l = g[a].possible, r = g[b].possible;
      switch (v.op) {
      case And: v.possible = ((l | r) & 1) | ((l & r) & 2); break;
      case Or: v.possible = ((l | r) & 2) | ((l & r) & 1); break;
      case Xor: v.possible = l == 3 || r == 3 ? 3 : (l == r ? 1 : 2); break;
      case Mux: v.possible = (l & 2 ? r : 0) | (l & 1 ? g[c].possible : 0); break;
      default: return false;
      }
    }
    if (g[x].possible != 3 && g[y].possible != 3)
      return g[x].possible == g[y].possible;
    if (depth >= inputs.size())
      return false;
    auto &a = g[inputs[depth]];
    a.possible = 1;
    bool ok = equal(depth + 1);
    a.possible = 2;
    ok = ok && equal(depth + 1);
    a.possible = 3;
    return ok;
  }

  bool match(int i, int t) {
    x = i;
    y = t;
    for (int d : {1, 2, 3, 5, 8, 12, 20, 32, 64, 128}) {
      ++epoch;
      order.clear();
      if (!window(i, d) || !window(t, d))
        return false;
      if (!agrees(0))
        continue;
      // Prefer the strongest generalization. Try replacing each internal
      // wire by a fresh independent input, starting nearest the roots.
      // The order is topological. Closing a gate cannot affect earlier
      // entries. Any rollback from the preceding trial is in the suffix.
      for (std::size_t j = order.size(); j-- > 0;) {
        auto &v = g[order[j]];
        if (!v.open)
          continue;
        v.open = false;
        if (!agrees(j))
          v.open = true;
      }
      ++epoch;
      inputs.clear();
      active.clear();
      collect(i);
      collect(t);
      steps = 0;
      if (!equal(0))
        continue;
      std::cout << i << ' ' << t;
      for (int a : inputs)
        std::cout << ' ' << a;
      std::cout << '\n';
      return true;
    }
    return false;
  }

  int representative(int i) {
    auto &v = g[i];
    auto [it, inserted] = classes.try_emplace(sample(v), Candidates{i});
    if (inserted)
      return i;
    auto &bucket = it->second;
    if (v.count) {
      // Identical op and canonical operands imply an identical simulation
      // signature. Try this exact match before any cut, even on a hash tie.
      const auto &first = g[bucket.first];
      Key key{v.op, v.args};
      int exact = -1;
      if (first.op == v.op && first.args == v.args)
        exact = bucket.first;
      else if (auto found = alternatives.find(key); found != alternatives.end())
        exact = found->second;
      if (exact >= 0) {
        std::cout << i << ' ' << exact << '\n';
        return exact;
      }
      if (match(i, bucket.first))
        return bucket.first;
      for (int t : bucket.recent)
        if (t >= 0 && match(i, t))
          return t;
      alternatives.emplace(key, i);
    }
    bucket.remember(i);
    return i;
  }

  bool load(std::istream &input) {
    std::mt19937_64 rng{461};
    std::string line;
    while (std::getline(input, line)) {
      // Reserve an index for the synthetic true constant.
      if (g.size() >= std::numeric_limits<int>::max() - 1)
        return false;
      std::istringstream row(line);
      std::string op;
      row >> op;
      Gate v;
      if (op == "Bool.and") v.op = And;
      else if (op == "Bool.or") v.op = Or;
      else if (op == "Bool.xor") v.op = Xor;
      else if (op == "m") v.op = Mux;
      else if (op == "Bool.true") v.op = One;
      else if (op == "Bool.false") v.op = Zero;
      else if (op != "b") return false;

      for (auto &word : v.random)
        word = rng();
      v.count = v.op == Mux ? 3 : v.op >= And ? 2 : 0;
      for (int j = 0; j < v.count; ++j)
        if (!(row >> v.args[j]) || v.args[j] <= 0)
          return false;
      // Diagnostic DAGs may include an origin tag after a primary input.
      if (row >> op && (v.op != Input || (row >> op)))
        return false;
      g.push_back(v);
    }
    // GateProof reserves index 0 for false and places the root at 1.
    if (!input.eof() || input.bad() || g.size() < 2 || g[0].op != Zero)
      return false;
    const int end = static_cast<int>(g.size());
    for (const auto &v : g)
      for (int j = 0; j < v.count; ++j)
        if (v.args[j] >= end)
          return false;

    g.emplace_back().op = One;
    for (int i : {0, end}) {
      auto &v = g[i];
      v.possible = i == 0 ? 1 : 2;
      v.rep = i;
      classes.emplace(sample(v), Candidates{i});
    }
    return true;
  }

public:
  int run(std::istream &input) {
    if (!load(input))
      return 1;
    const int one = static_cast<int>(g.size()) - 1;
    std::vector<int> stack{1};
    while (!stack.empty()) {
      int i = stack.back();
      stack.pop_back();
      auto &v = g[i];
      if (v.rep >= 0)
        continue;
      if (!v.entered) {
        v.entered = true;
        stack.push_back(i);
        for (int j = v.count; j > 0; --j)
          stack.push_back(v.args[j - 1]);
        continue;
      }
      for (int j = 0; j < v.count; ++j) {
        int &a = v.args[j];
        a = g[a].rep;
        if (a < 0)
          return 1; // A cycle has reached an unfinished operand.
        g[a].value = g[a].signature;
      }
      if (v.count == 2 && v.args[0] > v.args[1])
        std::swap(v.args[0], v.args[1]);
      if (v.op == Zero || v.op == One)
        v.rep = v.op == One ? one : 0;
      else
        v.rep = representative(i);
    }
    return std::cout.flush() ? 0 : 1;
  }
};
} // namespace

int main(int argc, char **argv) {
  std::ios::sync_with_stdio(false);
  std::cin.tie(nullptr);
  if (argc == 1)
    return Search().run(std::cin);
  if (argc != 2)
    return 1;
  std::ifstream input(argv[1]);
  return input ? Search().run(input) : 1;
}
