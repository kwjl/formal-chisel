// Prepare direct FIRRTL for structural deduplication and parallel scalarization.
#pragma once

#include "width_slice.h"
#include "circt/Dialect/FIRRTL/AnnotationDetails.h"
#include "circt/Dialect/FIRRTL/FIRRTLAnnotations.h"
#include "circt/Dialect/FIRRTL/FIRRTLOps.h"
#include "circt/Dialect/FIRRTL/Passes.h"
#include "llvm/ADT/DenseSet.h"
#include "llvm/Support/ThreadPool.h"
#include "mlir/IR/Threading.h"
#include "mlir/Pass/PassManager.h"
#include <future>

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
  StringAttr nameKey;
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
  explicit AggregateNames(MLIRContext *ctx)
      : ctx(ctx), nameKey(StringAttr::get(ctx, "name")) {}

  struct Declaration {
    StringAttr root;
    Type type;
    bool node;
  };

  static void collect(Operation &op, SmallVectorImpl<Declaration> &snapshot) {
    if (op.getNumResults() != 1)
      return;
    auto type = op.getResult(0).getType();
    bool node = isa<NodeOp>(op);
    if (!node && (!isa<BundleType, FVectorType>(type) ||
                  !isa<WireOp, RegOp, RegResetOp>(op)))
      return;
    auto root = op.getAttrOfType<StringAttr>("name");
    if (root && !root.getValue().empty())
      snapshot.push_back({root, type, node});
  }

  void internNode(Declaration decl) {
    // FoldNodeName frequently moves a node name onto a primitive that
    // has no other discardable attributes. Intern that common dictionary
    // here while inference runs. CIRCT still decides every actual rename.
    if (decl.node)
      (void)DictionaryAttr::get(ctx, {NamedAttribute(nameKey, decl.root)});
  }

  void internName(Declaration decl) {
    if (!isa<BundleType, FVectorType>(decl.type) ||
        !seen.insert({decl.root, decl.type}).second)
      return;
    name = decl.root.getValue();
    visit(decl.type);
  }
};
} // namespace preparation

inline void prepareTypes(mlir::OpPassManager &pipeline) {
  using namespace circt::firrtl;
  pipeline.addPass(createInferWidths());
  pipeline.addPass(createInferResets());
  pipeline.addPass(createDropConst());
}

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
    // Width and reset inference replace types on SSA values but leave
    // aggregate field names intact. Give the worker only immutable,
    // context-owned attributes and types. It must never touch mutable IR.
    struct Work {
      FModuleOp mod;
      SmallVector<preparation::AggregateNames::Declaration> snapshot;
    };
    SmallVector<Work, 0> work;
    std::shared_future<void> pending, nodes;
    if (ctx->isMultithreadingEnabled()) {
      for (auto mod : circuit.getOps<FModuleOp>())
        work.push_back({mod, {}});
      mlir::parallelForEach(ctx, work, [](Work &w) {
        w.mod.walk([&](Operation *op) {
          preparation::AggregateNames::collect(*op, w.snapshot);
        });
      });
      // Dictionary and string uniquing have independent storage. Build
      // them concurrently while CIRCT solves the reduced constraint graph.
      nodes = ctx->getThreadPool().async([&] {
        preparation::AggregateNames names(ctx);
        for (const auto &w : work)
          for (auto decl : w.snapshot)
            names.internNode(decl);
      });
      pending = ctx->getThreadPool().async([&] {
        preparation::AggregateNames names(ctx);
        for (const auto &w : work)
          for (auto decl : w.snapshot)
            names.internName(decl);
      });
    }
    mlir::OpPassManager infer(CircuitOp::getOperationName());
    infer.addPass(std::make_unique<WidthSlice>());
    infer.addPass(createInferResets());
    infer.addPass(createDropConst());
    auto result = runPipeline(infer, circuit);
    if (nodes.valid())
      nodes.get();
    if (pending.valid())
      pending.get();
    if (failed(result))
      return signalPassFailure();

    // Equal module bodies necessarily have the same argument count and
    // number of top-level operations. Only rule out singletons. Every
    // possible match still goes through CIRCT's full structural dedup.
    struct Size {
      FModuleOp mod;
      size_t count;
    };
    SmallVector<Size> sizes;
    for (auto mod : circuit.getOps<FModuleOp>())
      sizes.push_back({mod, 0});
    mlir::parallelForEach(ctx, sizes, [](Size &s) {
      s.count = s.mod.getBodyBlock()->getOperations().size();
    });
    llvm::DenseMap<std::pair<unsigned, size_t>, FModuleOp> groups;
    for (auto [mod, count] : sizes) {
      auto [it, unique] = groups.try_emplace(
          std::make_pair(mod.getBodyBlock()->getNumArguments(), count), mod);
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
