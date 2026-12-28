#pragma once
#include "generator.h"
#include <bit>
namespace native::upstream {
inline void checkPLRU(const Tree &tree) {
  Scala plru(readSource(tree.rocket / "util/Replacement.scala"));
  plru.seek("class PseudoLRU(n_ways:Int)");
  plru.seek("private val state_reg=if(nBits==0) Reg(UInt(0.W)) else "
            "RegInit(0.U(nBits.W))");
  plru.seek("val set_left_older= !touch_way(log2Ceil(tree_nways)-1)"
            "val left_subtree_state=state.extract(tree_nways-3,right_nways-1)"
            "val right_subtree_state=state(right_nways-2,0)");
  plru.seek("else if(tree_nways==2){!touch_way(0)}");
  plru.seek("val left_subtree_older=state(tree_nways-2)");
}
template <class E> struct PseudoLRU {
  E &m;
  static unsigned lg(unsigned n) {
    require(n >= 2 && std::has_single_bit(n), "expected power of two PLRU");
    return std::bit_width(n) - 1;
  }
  // Rocket's binary pseudo-LRU. Each internal node identifies its older
  // subtree. Accesses update the selected path down to the touched leaf.
  string nextState(const string &state, const string &touch, unsigned n) {
    if (n == 2)
      return m.negate(m.slice(touch, 0));
    auto outer = m.target;
    m.target = m.prefix("set_left_older");
    auto left = m.named(m.target, m.negate(m.slice(touch, lg(n) - 1)));
    m.target = outer;
    auto a = m.named(m.prefix("left_subtree_state"),
                     m.slice(state, n - 3, n / 2 - 1));
    auto b =
        m.named(m.prefix("right_subtree_state"), m.slice(state, n / 2 - 2, 0));
    auto hi = m.op("mux", left, a,
                   nextState(a, m.slice(touch, lg(n / 2) - 1, 0), n / 2));
    auto lo = m.op("mux", left,
                   nextState(b, m.slice(touch, lg(n / 2) - 1, 0), n / 2), b);
    return m.op("cat", m.named(m.prefix("hi"), m.op("cat", left, hi)), lo);
  }
  string olderWay(const string &state, unsigned n) {
    if (n == 2)
      return m.slice(state, 0);
    auto older = m.named(m.prefix("left_subtree_older"), m.slice(state, n - 2));
    auto a = m.named(m.prefix("left_subtree_state"),
                     m.slice(state, n - 3, n / 2 - 1));
    auto b =
        m.named(m.prefix("right_subtree_state"), m.slice(state, n / 2 - 2, 0));
    auto left = olderWay(a, n / 2);
    auto right = olderWay(b, n / 2);
    return m.op("cat", older, m.op("mux", older, left, right));
  }
  string oneHot(const string &v, unsigned n) {
    if (n == 2)
      return m.slice(v, 1);
    auto hi = m.named(m.prefix("hi"), m.slice(v, n - 1, n / 2));
    auto lo = m.named(m.prefix("lo"), m.slice(v, n / 2 - 1, 0));
    auto top = m.op("orr", hi);
    return m.op("cat", top, oneHot(m.op("or", hi, lo), n / 2));
  }
};
} // namespace native::upstream
