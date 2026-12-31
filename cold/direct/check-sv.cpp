// Import and verify a linked SystemVerilog design without printing MLIR.
#include "circt/Conversion/ImportVerilog.h"
#include "circt/Dialect/Moore/MooreOps.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/Support/FileSystem.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/SourceMgr.h"
#include "mlir/IR/BuiltinOps.h"
#include "mlir/IR/Diagnostics.h"
#include "mlir/Support/Timing.h"
#include <cstdlib>

// Slang's file loader also accepts options and patterns. Only use it for
// plain, distinct .sv files in the product directory. Leave aliases,
// symlinks and arbitrary filenames to the literal SourceMgr path.
static bool plainSources(int argc, char **argv) {
  llvm::SmallDenseSet<llvm::sys::fs::UniqueID> seen;
  for (int i = 2; i < argc; ++i) {
    llvm::StringRef stem(argv[i]);
    llvm::sys::fs::file_status file;
    if (!stem.consume_back(".sv") || stem.empty() ||
        !llvm::all_of(stem, [](char c) { return llvm::isAlnum(c) || c == '_'; }) ||
        llvm::sys::fs::status(argv[i], file, /*follow=*/false) ||
        !llvm::sys::fs::is_regular_file(file) || !seen.insert(file.getUniqueID()).second)
      return false;
  }
  return true;
}

int main(int argc, char **argv) {
  llvm::StringSet<> interfaces;
  if (argc > 1 && llvm::StringRef(argv[1]) == "--ports-of") {
    if (argc < 5)
      return 2;
    llvm::SmallVector<llvm::StringRef> names;
    llvm::StringRef(argv[2]).split(names, ',');
    for (auto name : names)
      interfaces.insert(name);
    argv += 2;
    argc -= 2;
  }
  if (argc < 3 || !argv[1][0]) {
    llvm::errs() << "usage: check-sv [--ports-of name,...] top file.sv [file.sv ...]\n";
    return 2;
  }
  llvm::SourceMgr sources;
  circt::ImportVerilogOptions opts;
  if (plainSources(argc, argv)) {
    // The importer copies each SourceMgr buffer into Slang. Have Slang
    // read the original files directly to avoid keeping both copies
    // resident during elaboration, Moore construction and verification.
    opts.slangArgs.assign(argv + 2, argv + argc);
  } else {
    for (int i = 2; i < argc; ++i) {
      auto buffer = llvm::MemoryBuffer::getFile(argv[i]);
      if (!buffer) {
        llvm::errs() << argv[i] << ": " << buffer.getError().message() << "\n";
        return 1;
      }
      sources.AddNewSourceBuffer(std::move(*buffer), llvm::SMLoc());
    }
  }

  // Single-unit Slang import builds the Moore graph on one thread.
  // Avoid synchronized MLIR uniquing and a competing verifier thread
  // pool while the Lean workers are checking the same linked design.
  mlir::MLIRContext ctx(mlir::MLIRContext::Threading::DISABLED);
  mlir::SourceMgrDiagnosticHandler diagnostics(sources, &ctx);
  mlir::DefaultTimingManager tm;
  tm.setEnabled(false);
  auto scope = tm.getRootScope();
  auto module = mlir::ModuleOp::create(mlir::UnknownLoc::get(&ctx));
  opts.mode = circt::ImportVerilogOptions::Mode::OnlyImport;
  opts.singleUnit = true;
  opts.defines = {"SYNTHESIS"};
  opts.topModules = {argv[1]};
  opts.allowUseBeforeDeclare = false;
  opts.ignoreUnknownModules = false;
  opts.librariesInheritMacros = false;

  // The pinned CIRCT importer loads the dialects, elaborates with Slang,
  // converts to Moore, then returns mlir::verify(module). Keep the complete
  // import and verifier. No IR serialization or context teardown is needed.
  auto result = circt::importVerilog(sources, &ctx, scope, module, &opts);
  if (mlir::succeeded(result) && !interfaces.empty()) {
    // Sample the actual elaborated types, before implicit port connections
    // can hide a narrowed signal from a check of just the wrapper text.
    llvm::json::Object report;
    for (auto unit : module.getOps<circt::moore::SVModuleOp>()) {
      auto name = unit.getSymName();
      if (!interfaces.erase(name))
        continue;
      llvm::json::Object pins;
      for (auto port : unit.getModuleType().getPorts()) {
        auto bits = llvm::dyn_cast<circt::moore::IntType>(port.type);
        if (!bits || !port.name) {
          llvm::errs() << "expected flat integer ports on " << name << "\n";
          return 1;
        }
        pins[port.name.getValue()] = llvm::json::Object{
            {"width", bits.getWidth()},
            {"direction", port.dir == circt::hw::ModulePort::Input ? "input" : "output"}};
      }
      report[name] = std::move(pins);
    }
    if (!interfaces.empty()) {
      llvm::errs() << "missing CPU interface in linked design\n";
      return 1;
    }
    llvm::outs() << llvm::json::Value(std::move(report)) << "\n";
    llvm::outs().flush();
  }
  std::exit(mlir::failed(result) ? 1 : 0);
}
