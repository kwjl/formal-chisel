#pragma once
#include "generator.h"

namespace native::upstream {
// Generate the combinational-read Queue specialization for a new Queue site.
void buildQueue(Program &p, const string &key, const string &payload,
                const string &decoupled, unsigned depth, bool pipe, bool flow,
                bool splitWrites);
// Chisel Queue.apply with combinational reads, no flow/pipe and no flush.
void enqueue(Module &m, const string &instance, const string &className,
             const string &payloadType, const string &decoupledType,
             const string &src, const string &dst, unsigned depth = 2);
} // namespace native::upstream
