#pragma once
#include "generator.h"

namespace native::upstream {
struct CsrProof;
void rocketDecodeTypes(Program &, const Tree &, const Value &tile);
void rocketDecode(Module &, const Tree &, const Value &tile, const string &inst,
                  const string &ctrl, vector<CsrProof> *proofs = nullptr);
void rocketTileClasses(std::set<string> &, const Boundary &);
void buildRocketTile(Program &, const Tree &, const Boundary &,
                     const Value &tile);
void buildBreakpointUnit(Program &, const Tree &, const Boundary &,
                         const Value &);
void buildRocketICache(Program &, const Tree &, const Boundary &,
                       const Value &);
void rocketTLBTypes(Program &, const Tree &, const Boundary &, const Value &);
void rocketTranslationClasses(std::set<string> &, const Boundary &);
void buildRocketTranslation(Program &, const Tree &, const Boundary &,
                            const Value &tile);

// Diplomacy constructors shared with BoomTile.
void buildRocketBuffers(Program &, const Tree &, const Boundary &);
void rocketNetworkClasses(std::set<string> &, const Boundary &);
void buildRocketNetwork(Program &, const Tree &, const Boundary &,
                        const Value &tile);
Module buildRocketBoundary(Program &, const Tree &, const Boundary &,
                           const Value &tile);
void rocketInterrupts(Module &, const Tree &, const Boundary &,
                      const string &port);
} // namespace native::upstream
