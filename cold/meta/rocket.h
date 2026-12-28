#pragma once
#include "generator.h"
namespace native::upstream {
struct CsrProof;
void fpuDecode(Program &, const Tree &, const Value &core,
               vector<CsrProof> *proofs = nullptr);
void rocketCoreTypes(Program &, const Tree &, const Boundary &,
                     const Value &tile);
void rocketFPUTypes(Program &, const Tree &, const Boundary &,
                    const Value &core);
void buildRocketShared(Program &, const Tree &, const Value &core);
} // namespace native::upstream
