#pragma once

#include "../native/program.h"

namespace native::upstream {
namespace fs = std::filesystem;

// No Java dependencies. Evaluate CDE alone, or elaborate the negotiated tile
// boundary and the pinned Large BOOM or RocketTile module inventory.
std::string configure(const fs::path &sources, std::string_view expression);
std::string inspect(const fs::path &sources, const fs::path &design);
Program hybrid(const fs::path &sources, const fs::path &design,
               const fs::path &schema, const fs::path &spec,
               const fs::path &report);
} // namespace native::upstream
