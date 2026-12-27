#pragma once

#include <algorithm>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace native {

// Chisel pla.scala numbers bits from the right of the BitPat and concatenates
// the selected literals with a balanced Cat before reducing them with andR.
inline void expandPLA(std::vector<std::string> &body) {
  using std::string;
  constexpr char marker[] = " = product(";
  if (std::none_of(body.begin(), body.end(), [&](const string &s) {
        return s.find(marker) != string::npos;
      }))
    return;

  std::vector<string> out;
  std::map<string, unsigned> counts;
  auto fresh = [&](string id) {
    auto n = counts[id]++;
    return n ? id + "_" + std::to_string(n) : id;
  };

  for (auto &line : body) {
    auto eq = line.find(marker);
    if (eq == string::npos) {
      out.push_back(std::move(line));
      continue;
    }
    auto start = eq + sizeof(marker) - 1;
    auto comma = line.find(", ", start);
    auto quote = line.find(", \"", start);
    if (!line.starts_with("val ") || eq <= 4 || !line.ends_with("\")") ||
        comma == string::npos || comma == start || quote == string::npos ||
        quote <= comma + 2 || quote + 5 >= line.size())
      throw std::runtime_error("Invalid PLA product: " + line);

    auto target = line.substr(4, eq - 4);
    auto pos = line.substr(start, comma - start);
    auto inv = line.substr(comma + 2, quote - comma - 2);
    auto pattern = line.substr(quote + 3, line.size() - quote - 5);
    if (pattern.size() > 65536 ||
        pattern.find_first_not_of("01?") != string::npos)
      throw std::runtime_error("Invalid PLA pattern: " + line);

    // Preserve the Chisel naming scope shared by the matrix's terms.
    const string suffix = "_andMatrixOutputs";
    auto scope = target.rfind(suffix);
    auto base = scope == string::npos ? target
                                      : target.substr(0, scope + suffix.size());
    std::vector<string> bits;
    for (size_t i = 0; i < pattern.size(); ++i) {
      char c = pattern[pattern.size() - 1 - i];
      if (c == '?')
        continue;
      auto name =
          fresh(base + "_andMatrixInput_" + std::to_string(bits.size()));
      auto index = std::to_string(i);
      out.push_back("val " + name + " = bits(" + (c == '1' ? pos : inv) + ", " +
                    index + ", " + index + ")");
      bits.push_back(name);
    }
    if (bits.empty())
      throw std::runtime_error("Empty PLA product: " + line);
    auto cat = [&](auto &self, size_t first, size_t n, string path) -> string {
      if (n == 1)
        return bits[first];
      auto highCount = n - n / 2;
      auto lo = self(self, first + highCount, n / 2, path + "_lo");
      auto hi = self(self, first, highCount, path + "_hi");
      auto id = fresh(path.empty() ? "_" + base + "_T" : base + path);
      out.push_back("val " + id + " = cat(" + hi + ", " + lo + ")");
      return id;
    };
    auto root = cat(cat, 0, bits.size(), "");
    out.push_back("val " + target + " = andr(" + root + ")");
  }
  body.swap(out);
}

} // namespace native
