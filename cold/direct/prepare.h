// Prepare direct FIRRTL for structural deduplication and parallel scalarization.
#pragma once

#include "circt/Dialect/FIRRTL/AnnotationDetails.h"
#include "circt/Dialect/FIRRTL/FIRRTLAnnotations.h"
#include "circt/Dialect/FIRRTL/FIRRTLOps.h"
#include "circt/Dialect/FIRRTL/Passes.h"
#include "llvm/ADT/DenseSet.h"
#include "mlir/Pass/PassManager.h"

namespace direct {
namespace preparation {
using namespace circt;
using namespace circt::firrtl;

// LowerFIRRTLTypes splits a bundle/vector one level at a time. Thousands of
// new scalar names in each worker contend for the same StringAttr uniquer.
// Intern the prefixes and leaves in one walk of the declarations, before the
// workers need them. CIRCT still computes every name, type, flip, annotation
// and connection itself. A missed name is an ordinary interning cache miss.
class AggregateNames {
  llvm::DenseSet<std::pair<StringAttr, Type>> seen;
  MLIRContext *ctx;
  SmallString<128> name;

  void visit(Type type) {
    size_t prefix = name.size();
    if (auto bundle = dyn_cast<BundleType>(type)) {
      for (auto field : bundle.getElements()) {
        name.push_back('_');
        name += field.name.getValue();
        visit(field.type);
        name.resize(prefix);
      }
    } else if (auto vec = dyn_cast<FVectorType>(type)) {
      for (unsigned i = 0, e = vec.getNumElements(); i < e; ++i) {
        name.push_back('_');
        llvm::Twine(i).toVector(name);
        visit(vec.getElementType());
        name.resize(prefix);
      }
    }
    (void)StringAttr::get(ctx, name);
  }

public:
  explicit AggregateNames(MLIRContext *ctx) : ctx(ctx) {}

  void collect(Operation &op) {
    if (op.getNumResults() != 1)
      return;
    auto type = op.getResult(0).getType();
    if (!isa<BundleType, FVectorType>(type) ||
        !isa<WireOp, RegOp, RegResetOp, NodeOp>(op))
      return;
    auto root = op.getAttrOfType<StringAttr>("name");
    if (!root || root.getValue().empty() || !seen.insert({root, type}).second)
      return;
    name = root.getValue();
    visit(type);
  }
};
} // namespace preparation

class PrepareDedup final
    : public mlir::PassWrapper<PrepareDedup,
                               mlir::OperationPass<circt::firrtl::CircuitOp>> {
public:
  MLIR_DEFINE_EXPLICIT_INTERNAL_INLINE_TYPE_ID(PrepareDedup)

  void runOnOperation() override {
    using namespace circt;
    using namespace circt::firrtl;
    auto circuit = getOperation();
    auto *ctx = circuit.getContext();
    preparation::AggregateNames names(ctx);
    // Equal module bodies necessarily have the same argument count and
    // number of top-level operations. Only rule out singletons. Every
    // possible match still goes through CIRCT's full structural dedup.
    llvm::DenseMap<std::pair<unsigned, size_t>, FModuleOp> groups;
    for (auto mod : circuit.getOps<FModuleOp>()) {
      auto *body = mod.getBodyBlock();
      size_t count = 0;
      for (auto &op : *body) {
        names.collect(op);
        ++count;
      }
      auto [it, unique] =
          groups.try_emplace(std::make_pair(body->getNumArguments(), count), mod);
      if (!unique)
        it->second = {};
    }

    mlir::Builder b(ctx);
    auto skip = b.getStringAttr(noDedupAnnoClass);
    auto marker = b.getDictionaryAttr({b.getNamedAttr("class", skip)});
    SmallVector<FModuleOp> marked;
    for (auto &entry : groups) {
      auto mod = entry.second;
      if (!mod || AnnotationSet::hasAnnotation(mod, skip))
        continue;
      auto annotations = AnnotationSet(mod);
      annotations.addAnnotations(ArrayRef<Attribute>(marker));
      annotations.applyToOperation(mod);
      marked.push_back(mod);
    }
    mlir::OpPassManager pipeline(CircuitOp::getOperationName());
    pipeline.addPass(createDedup());
    if (failed(runPipeline(pipeline, circuit)))
      return signalPassFailure();
    // Marked singletons cannot be merged. Remove only our temporary
    // markers, preserving any existing user-supplied NoDedup annotations.
    for (auto mod : marked)
      AnnotationSet::removeAnnotations(mod, noDedupAnnoClass);
  }
};
} // namespace direct
