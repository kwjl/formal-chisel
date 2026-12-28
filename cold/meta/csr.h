#pragma once
#include "rename.h"

namespace native::upstream {
struct CsrProof {
  std::map<string, string> rows;
  vector<rename_decode::WideTerm> terms;
  string defaults;
};
string emitPLA(Module &, std::map<string, unsigned> &names, const string &scope,
               const string &input, const std::map<string, string> &rows,
               const string &defaults, vector<CsrProof> *proofs = nullptr);
std::map<string, string> instructionPatterns(const Tree &);
void csrDecode(Module &, std::map<string, unsigned> &names, const Tree &,
               const vector<unsigned> &orderedAddresses,
               std::map<unsigned, string> &decoded,
               vector<CsrProof> *proofs = nullptr);
vector<string> csrInstructions(Module &, std::map<string, unsigned> &names,
                               const Tree &, const string &insn, bool system,
                               vector<CsrProof> *proofs = nullptr);
string csrFast(Module &, std::map<string, unsigned> &names, const Tree &,
               const string &scope, const string &addr,
               const vector<unsigned> &matches,
               const vector<unsigned> &orderedAddresses);
void csrClasses(std::set<string> &, const Boundary &);
void buildCsr(Program &, const Tree &, const Boundary &, const Value &tile,
              vector<CsrProof> *proofs = nullptr);
} // namespace native::upstream
