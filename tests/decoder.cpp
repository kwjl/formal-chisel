// Export both sides of minimization from one run of the native generator.
#include "csr.h"
#include <iostream>
#include <numeric>

int main(int argc, char **argv) {
  using namespace native;
  using namespace native::upstream;
  if (argc != 2)
    return 2;
  Tree tree(argv[1]);
  auto cfg = meta::evaluate(argv[1], "new WithNLargeBooms(64)");
  auto t = readSource(tree.boom / "common/tile.scala");
  auto i = readSource(tree.boom / "ifu/icache.scala");
  auto d = readSource(tree.boom / "lsu/dcache.scala");
  diplomacy::Parameters params;
  params.tileIds.resize(cfg.tiles.size());
  std::iota(params.tileIds.begin(), params.tileIds.end(), 0);
  params.tileScala = t;
  params.icacheScala = i;
  params.dcacheScala = d;
  auto boundary = diplomacy::negotiate(
      readSource("cold/src/main/scala/Elaborate.scala"), params);
  std::set<string> skip;
  csrClasses(skip, boundary);
  renameClasses(skip, {});
  Program p("cold/boom", skip);
  for (auto &id : skip)
    p.classes[id].name = id;
  vector<rename_decode::Case> proofs;
  vector<CsrProof> csr;
  buildCsr(p, tree, boundary, cfg.tiles.front().at("tileParams"), &csr);
  buildRename(p, tree, boundary, cfg.tiles.front().at("tileParams"), &proofs);
  for (auto &[rows, table] : proofs) {
    std::cout << "table " << table.defaults << "\n";
    for (auto &[pat, flags] : rows)
      std::cout << "row " << pat << " " << flags << "\n";
    for (auto &term : table.terms)
      std::cout << "term " << term.pattern << " " << term.outputs << "\n";
  }
  for (auto &[rows, terms] : csr) {
    std::cout << "table " << string(rows.begin()->second.size(), '?') << "\n";
    for (auto &[pattern, flags] : rows)
      std::cout << "row " << pattern << " " << flags << "\n";
    for (auto &t : terms)
      std::cout << "term " << t.pattern << " 0b" << t.outputs << "\n";
  }
}
