// Compile once, mount read-only in any fresh elaboration process.
#include "library_ir.h"
#include <algorithm>
#include <atomic>
#include <future>
#include <thread>

namespace native {
void compileUpstreamLibrary(
    const std::filesystem::path &root, const std::filesystem::path &out,
    const std::map<std::string, std::filesystem::path> &extra) {
  using namespace library_ir;
  namespace fs = std::filesystem;
  std::map<string, path> files = extra;
  for (auto dir :
       {"boom/src/main/scala/v4", "rocket-chip/src/main/scala",
        "hardfloat/hardfloat/src/main/scala", "chisel/src/chisel3"}) {
    path source = root / dir;
    // Chipyard checkouts can use a published Chisel dependency. Accept the
    // corresponding source-jar extraction as a separate, explicit input.
    if (string_view(dir) == "chisel/src/chisel3" && files.contains(dir))
      source = files.extract(dir).mapped();
    if (!fs::is_directory(source))
      fail("missing source directory " + source.string());
    const auto before = files.size();
    for (const auto &entry : fs::recursive_directory_iterator(source)) {
      const auto &file = entry.path();
      if (file.extension() == ".scala" && entry.is_regular_file()) {
        auto name = (dir / file.lexically_relative(source)).generic_string();
        if (!files.emplace(name, file).second)
          fail("duplicate unit " + name);
      }
    }
    if (files.size() == before)
      fail("no Scala sources under " + source.string());
  }
  constexpr auto plus = "rocket-chip/src/main/resources/vsrc/plusarg_reader.v";
  if (!files.emplace(plus, root / plus).second || files.size() > maxFiles)
    fail("invalid library file set");
  // Each source is independent. A small bounded group parses the units
  // concurrently. Their output slots stay in canonical path order.
  struct Item {
    const string &key;
    const path &file;
    string bytes;
  };
  vector<Item> items;
  items.reserve(files.size());
  for (const auto &[key, file] : files) {
    checkPath(key);
    items.push_back({key, file, {}});
  }
  std::atomic<size_t> next{0}, total{magic.size() + 5};
  auto worker = [&] {
    for (size_t i; (i = next++) < items.size();) {
      auto &[key, file, data] = items[i];
      auto text = readFile(file, maxSource);
      data.reserve(text.size() * 2);
      put(data, key);
      put(data, text);
      try {
        if (key.ends_with(".scala")) {
          put(data, compileSyntax(text));
          put(data, compileConfig(key, text));
        } else {
          put(data, 0);
          put(data, 0);
        }
      } catch (const std::exception &e) {
        fail(key + ": " + e.what());
      }
      if ((total += data.size()) > maxBytes)
        fail("library too large");
    }
  };
  vector<std::future<void>> jobs;
  auto threads = std::min(6u, std::thread::hardware_concurrency());
  for (unsigned i = 1; i < threads; ++i)
    jobs.push_back(std::async(std::launch::async, worker));
  worker();
  for (auto &job : jobs)
    job.get();
  string data(magic);
  data.reserve(total);
  put(data, items.size());
  for (auto &item : items)
    data += item.bytes;
  std::ofstream output(out, std::ios::binary);
  output.exceptions(std::ios::badbit | std::ios::failbit);
  output.write(data.data(), data.size());
  output.close();
}

void loadUpstreamLibrary(const std::filesystem::path &artifact,
                         const std::filesystem::path &virtualRoot) {
  using namespace library_ir;
  if (active || !virtualRoot.is_absolute() ||
      virtualRoot.lexically_normal() == virtualRoot.root_path())
    fail("expected a fresh absolute virtual root");
  auto lib = std::make_unique<Library>();
  lib->root = virtualRoot.lexically_normal().string();
  if (!lib->root.ends_with('/'))
    lib->root += '/';
  lib->data = readFile(artifact, maxBytes);
  Reader r{lib->data};
  if (r.take(magic.size()) != magic)
    fail("unsupported format");
  auto count = r.number();
  if (!count || count > maxFiles)
    fail("invalid unit count");
  for (unsigned i = 0; i < count; ++i) {
    auto key = r.bytes();
    checkPath(key);
    auto [it, fresh] = lib->units.try_emplace(string(key));
    if (!fresh)
      fail("duplicate unit " + string(key));
    auto &unit = it->second;
    unit.text = r.bytes();
    unit.syntax = r.bytes();
    unit.config = r.bytes();
    if (unit.text.size() > maxSource ||
        key.ends_with(".scala") != !unit.syntax.empty())
      fail("invalid unit " + string(key));
    if (!unit.syntax.empty())
      lib->byText.emplace(unit.text, &unit);
  }
  r.finish();
  active = std::move(lib);
}
} // namespace native
