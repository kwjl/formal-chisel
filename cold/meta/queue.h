#pragma once
#include "interpreter.h"

namespace native::upstream {
// Collect sites while the parent is elaborated. Shared queues must have
// the same payload and Scala constructor arguments at every use.
struct QueueSites {
  std::map<string, LinkedClass> sites;
  void add(Program &, const string &key, const string &payload,
           const string &decoupled, unsigned depth, bool pipe, bool flow);
  void elaborate(Program &, const Tree &, bool splitWrites) const;
};
// Chisel Queue.apply with combinational reads, no flow/pipe and no flush.
void enqueue(QueueSites &sites, Module &m, const string &instance,
             const string &className, const string &payloadType,
             const string &decoupledType, const string &src, const string &dst,
             unsigned depth = 2);
} // namespace native::upstream
