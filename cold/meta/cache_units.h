#pragma once
#include "interpreter.h"

namespace native::upstream {
struct CacheContext {
  const Tree &tree;
  const Boundary &boundary;
  const Value &tile;
};
void buildLinkedCache(Program &, const fs::path &, const string &,
                      const std::map<string, int> &, const LinkContext &,
                      const std::map<string, vector<LinkedClass>> &,
                      const CacheContext *);
string linkedCacheCall(Program &, Class &, const CacheContext &,
                       std::map<string, unsigned> &, const string &,
                       const string &, const vector<string> &);
// Emit Rocket helper expressions in the caller's Chisel naming scope.
string cacheIntrinsic(Module &m, const Tree &tree, const Boundary &b,
                      const Value &tile, std::map<string, unsigned> &names,
                      const string &fn, const string &sc,
                      const vector<string> &args, const string &bind = "");
Module buildShuttleBoundary(Program &, const Tree &, const Boundary &,
                            const Value &);
void buildShuttleFrontend(Program &, const Tree &, const Boundary &,
                          const Value &);
void buildShuttleTile(Program &, const Tree &, const Boundary &, const Value &);
void buildShuttleICache(Program &, const Tree &, const Boundary &,
                        const Value &, int);
void buildShuttleCacheUnits(Program &, const Tree &, const Boundary &,
                            const Value &);
void cacheUnitClasses(std::set<string> &, const Boundary &);
void buildCacheUnits(Program &, const Tree &, const Boundary &,
                     const Value &tile);
} // namespace native::upstream
