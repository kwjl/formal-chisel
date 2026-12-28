#pragma once
#include "generator.h"

namespace native::upstream {
void buildITLB(Program &, const Tree &, const Boundary &, const Value &tile);
void buildShuttleDTLB(Program &, const Tree &, const Boundary &,
                      const Value &tile);
void buildNBDTLB(Program &, const Tree &, const Boundary &, const Value &tile);
void buildPTW(Program &, const Tree &, const Boundary &, const Value &tile);
void buildICache(Program &, const Tree &, const Boundary &, const Value &tile);
void buildDivider(Program &, const Tree &, const Value &core);
void buildDivider(Program &, const Tree &, const Value &core,
                  const fs::path &cpu);
void buildFloatUnits(Program &, const Tree &, const Value &core);
void executionClasses(std::set<string> &, const Boundary &);
string emitCoreFloat(Module &, const Tree &, const Value &,
                     std::map<string, unsigned> &, const string &scope,
                     const string &op, const string &data, const string &tag,
                     const string &format);
string emitCoreIeee(Module &, const Tree &, const Value &core,
                    const string &scope, const string &x);
void buildExecution(Program &, const Tree &, const Boundary &,
                    const Value &tile);
} // namespace native::upstream
