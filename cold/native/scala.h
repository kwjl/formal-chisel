#pragma once

#include <map>
#include <memory>
#include <string>
#include <string_view>
#include <vector>

namespace native {
// Return source tokens without comments, whitespace or the end sentinel.
std::vector<std::string> scalaTokens(std::string_view source);

// Reuse the syntax of a compiled library unit across constructor calls.
std::shared_ptr<const std::vector<std::string>>
sharedScalaTokens(std::string_view source);

// Elaborate one Scala Chisel class into an FCB1 module record. The caller
// supplies constructor arguments and integer members inherited from BoomModule.
// Throws std::runtime_error on unsupported syntax or invalid parameters.
std::string compileScala(std::string_view source, std::string_view moduleName,
                         const std::map<std::string, int> &params);
} // namespace native
