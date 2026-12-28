#pragma once
#include "program.h"

namespace native {
// Compile a polymorphic anonymous Module with a single Data input and an
// output of the same type. Instantiate the type parameter at the call site.
Class compileGenericModule(const Program &program, std::string_view source,
                           std::string_view method, std::string_view parameter);
std::vector<Class> compileBarriers(const Program &program,
                                   std::string_view source);

// Evaluate the PlusArg invocation and specialize its resource-backed BlackBox.
Class compilePlusArg(const Program &program, std::string_view plusArgSource,
                     std::string_view coreSource, std::string_view resource,
                     int *timeoutWidth = nullptr);
void appendBlackBoxResource(Program &, std::string_view name,
                            std::string_view resource);
} // namespace native
