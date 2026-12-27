#pragma once
#include "generator.h"

namespace native::upstream {
// Chisel Queue.apply with combinational reads, no flow/pipe and no flush.
void enqueue(Module &m, const string &instance, const string &className,
             const string &payloadType, const string &decoupledType,
             const string &src, const string &dst, unsigned depth = 2);
} // namespace native::upstream
