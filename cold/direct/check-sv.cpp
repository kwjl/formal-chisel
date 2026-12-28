// Import and verify a linked SystemVerilog design without printing MLIR.
#include "circt/Conversion/ImportVerilog.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/SourceMgr.h"
#include "mlir/IR/BuiltinOps.h"
#include "mlir/IR/Diagnostics.h"
#include "mlir/Support/Timing.h"
#include <cstdlib>

int main(int argc, char **argv) {
  if (argc < 3 || !argv[1][0]) {
    llvm::errs() << "usage: check-sv top file.sv [file.sv ...]\n";
    return 2;
  }
  llvm::SourceMgr sources;
  for (int i = 2; i < argc; ++i) {
    auto buffer = llvm::MemoryBuffer::getFile(argv[i]);
    if (!buffer) {
      llvm::errs() << argv[i] << ": " << buffer.getError().message() << "\n";
      return 1;
    }
    sources.AddNewSourceBuffer(std::move(*buffer), llvm::SMLoc());
  }

  mlir::MLIRContext ctx;
  mlir::SourceMgrDiagnosticHandler diagnostics(sources, &ctx);
  mlir::DefaultTimingManager tm;
  tm.setEnabled(false);
  auto scope = tm.getRootScope();
  auto module = mlir::ModuleOp::create(mlir::UnknownLoc::get(&ctx));
  circt::ImportVerilogOptions opts;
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
  std::exit(mlir::failed(result) ? 1 : 0);
}
