// Lossless, location-independent serialization of two typed Moore regions.
// Use a shared dictionary of pages. Equality compares exact token vectors,
// never hashes. Keeping process regions, control-flow and SSA use numbers
// catches changes to drivers, dynamic indices, slices, and register enables
// before optimization or cone selection can discard them.
class Topology {
  using Word = uintptr_t;
  std::map<std::vector<Word>, unsigned> dictionary;
  std::vector<Word> page;
  llvm::DenseMap<Value, unsigned> values;
  llvm::DenseMap<Block *, unsigned> blocks;
  string rows;
  unsigned count = 0;

  void flush() {
    if (page.empty())
      return;
    auto index = dictionary.try_emplace(page, dictionary.size()+1).first->second;
    if (count % 16 == 0)
      rows += count ? ",\n  0x" : "\n  0x";
    auto hex = llvm::utohexstr(index);
    rows.append(8 - hex.size(), '0');
    rows += hex;
    ++count;
    page.clear();
  }

  void put(Word token) {
    page.push_back(token);
    if (page.size() == 1024)
      flush();
  }
  void symbol(const void *key) { put(reinterpret_cast<Word>(key)); }

  void record(Operation *op, bool root = false) {
    symbol(op->getName().getAsOpaquePointer());
    auto attrs = op->getAttrDictionary();
    if (root) {
      NamedAttrList properties(attrs);
      properties.erase("sym_name");
      attrs = properties.getDictionary(op->getContext());
    }
    symbol(attrs.getAsOpaquePointer());
    put(op->getNumOperands());
    for (auto v : op->getOperands()) {
      if (!values.count(v))
        fail("external reference in module graph");
      put(values.lookup(v));
    }
    put(op->getNumResults());
    for (auto t : op->getResultTypes())
      symbol(t.getAsOpaquePointer());
    put(op->getNumSuccessors());
    for (auto *b : op->getSuccessors()) {
      if (!blocks.count(b))
        fail("external successor in module graph");
      put(blocks.lookup(b));
    }
    put(op->getNumRegions());
    for (auto &r : op->getRegions()) {
      put(std::distance(r.begin(), r.end()));
      for (auto &b : r) {
        put(b.getNumArguments());
        for (auto a : b.getArguments())
          symbol(a.getType().getAsOpaquePointer());
        put(std::distance(b.begin(), b.end()));
        for (auto &nested : b)
          record(&nested);
      }
    }
  }

  string encode(ModuleOp design, StringRef name) {
    auto *mod = design.lookupSymbol(name);
    if (!mod || mod->getName().getStringRef() != "moore.module" ||
        mod->getNumRegions() != 1 || mod->getRegion(0).empty())
      fail("missing Moore wiring module " + name);
    // Number definitions before recording uses, including forward uses.
    values.clear();
    blocks.clear();
    mod->walk<WalkOrder::PreOrder>([&](Operation *op) {
      for (auto result : op->getResults())
        values.try_emplace(result, values.size());
      for (auto &r : op->getRegions())
        for (auto &b : r) {
          blocks.try_emplace(&b, blocks.size());
          for (auto arg : b.getArguments())
            values.try_emplace(arg, values.size());
        }
    });
    rows.clear();
    count = 0;
    record(mod, true);
    flush();
    return rows;
  }

public:
  string emit(ModuleOp design, StringRef top, StringRef reference, StringRef name) {
    auto expected = encode(design, reference);
    auto actual = encode(design, top);
    auto n = name.str();
    return "def " + n + "Actual : List Nat := [" + actual + "]\n" +
           "def " + n + "Expected : List Nat := [" + expected + "]\n" +
           "theorem " + n + " : " + n + "Actual = " + n + "Expected := rfl\n";
  }
};
