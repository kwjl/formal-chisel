// FCMODI01 is a data-only container for the standalone evaluator, independent
// of the compiler's address space and the input directory. Declaration order
// is canonical. Parameter spans refer to the declaration's own constructor.
// Method and initializer expressions are grouped syntax trees, not source
// text. Each invocation binds closures and constructs hardware from scratch.
//
// Included within interpreter.cpp's private namespace.
constexpr string_view moduleMagic = "FCMODI01";
constexpr size_t moduleMaxBytes = 64U << 20;
constexpr unsigned moduleMaxNodes = 1000000;
constexpr unsigned moduleMaxEntries = 65536;

struct ModuleWriter {
  Interpreter &interpreter;
  string data{moduleMagic};
  unsigned remaining = moduleMaxNodes;

  void count(size_t n) {
    require(n <= moduleMaxEntries, "too many generator entries");
    library_ir::put(data, n);
  }
  void code(Code c, unsigned depth = 0) {
    require(depth <= 256 && c.size() <= remaining,
            "generator syntax too large");
    remaining -= c.size();
    library_ir::put(data, c.size());
    for (const auto &n : c) {
      library_ir::put(data, n.text);
      library_ir::put(data, n.line);
      if (library_ir::closeOf(n.text))
        code(n.args, depth + 1);
    }
  }
  void declaration(const Decl &d, unsigned depth = 0) {
    using library_ir::put;
    require(depth <= 64, "too many nested generator declarations");
    put(data, d.kind);
    put(data, d.name);
    put(data, fs::path(d.path).filename().string());
    put(data, d.product);
    code(d.constructor);
    code(d.context);
    code(d.parents);
    auto formals =
        implicitConstructor(d) ? vector<Code>{} : split(d.constructor);
    count(formals.size());
    set<string> keys;
    for (auto arg : formals) {
      auto f = formal(arg);
      require(keys.insert(f.name).second, "duplicate parameter " + f.name);
      put(data, f.name);
      put(data, f.mut);
      for (auto part : {f.type, f.fallback}) {
        put(data, part.empty() ? 0 : part.data() - d.constructor.data());
        put(data, part.size());
      }
    }
    put(data, find(d.body, "apply") < d.body.size());
    auto plan = interpreter.prepareBlock(initializerBody(d), &d);
    count(plan.locals.size());
    for (const auto &nested : plan.locals)
      declaration(nested, depth + 1);
    count(plan.methods.size());
    for (const auto &method : plan.methods) {
      put(data, method.name);
      put(data, method.lazy);
      put(data, method.overrides);
      count(method.groups.size());
      for (auto group : method.groups)
        code(group);
      code(method.expr);
    }
    count(plan.work.size());
    for (auto stmt : plan.work)
      code(stmt);
    require(data.size() <= moduleMaxBytes, "generator artifact too large");
  }
};

struct ModuleReader {
  const string data;
  library_ir::Reader input;
  // Spans in declarations and lexical closures are valid through elaboration.
  std::deque<vector<Node>> syntax;
  std::deque<ConstructorPlan> plans;
  unsigned remaining = moduleMaxNodes;
  explicit ModuleReader(const fs::path &artifact)
      : data(library_ir::readFile(artifact, moduleMaxBytes)), input{data} {
    require(input.take(moduleMagic.size()) == moduleMagic,
            "incompatible module generator format");
  }
  bool flag() {
    unsigned n = input.number();
    require(n <= 1, "invalid generator flag");
    return n != 0;
  }
  unsigned count() {
    unsigned n = input.number();
    require(n <= moduleMaxEntries && n <= input.rest.size(),
            "invalid generator entry count");
    return n;
  }
  vector<Node> group(unsigned depth) {
    unsigned size = input.number();
    require(depth <= 256 && size <= remaining && size <= input.rest.size() / 3,
            "invalid generator syntax group");
    remaining -= size;
    vector<Node> nodes;
    nodes.reserve(size);
    for (unsigned j = 0; j < size; ++j) {
      auto text = input.bytes();
      auto line = input.number();
      require(line && !text.empty() && text.find('\0') == string_view::npos &&
                  text != "}" && text != ")" && text != "]",
              "invalid generator token");
      nodes.push_back({string(text), line, {}});
      if (library_ir::closeOf(text))
        nodes.back().args = group(depth + 1);
    }
    return nodes;
  }
  Code code() { return syntax.emplace_back(group(0)); }
  Code span(Code args) {
    auto start = input.number(), length = input.number();
    require(start <= args.size() && length <= args.size() - start,
            "invalid generator argument span");
    return args.subspan(start, length);
  }
  string name() { return ident(string(input.bytes())); }
  Decl declaration(unsigned depth = 0) {
    require(depth <= 64 && plans.size() < moduleMaxEntries,
            "too many generator declarations");
    auto &plan = plans.emplace_back();
    Decl d;
    d.plan = &plan;
    d.kind = name();
    require(d.kind == "class" || d.kind == "trait" || d.kind == "object" ||
                d.kind == "package",
            "invalid generator declaration");
    d.name = name();
    d.path = input.bytes();
    library_ir::checkPath(d.path);
    d.product = flag();
    d.constructor = code();
    d.context = code();
    d.parents = code();
    set<string> keys;
    for (unsigned n = count(); n; --n) {
      Formal f{name(), flag(), span(d.constructor), span(d.constructor)};
      require(!f.type.empty() && keys.insert(f.name).second,
              "invalid generator parameter " + f.name);
      plan.formals.push_back(std::move(f));
    }
    require(d.constructor.empty() || implicitConstructor(d) ||
                !plan.formals.empty(),
            "missing generator signature");
    plan.hasApply = flag();
    for (unsigned n = count(); n; --n)
      plan.block.locals.push_back(declaration(depth + 1));
    for (unsigned n = count(); n; --n) {
      Method method{name(), flag(), flag(), {}, {}};
      for (unsigned g = count(); g; --g)
        method.groups.push_back(code());
      method.expr = code();
      require(!method.expr.empty(), "empty method in generator");
      plan.block.methods.push_back(std::move(method));
    }
    for (unsigned n = count(); n; --n) {
      auto stmt = code();
      require(!stmt.empty(), "empty initializer in generator");
      plan.block.work.push_back(stmt);
    }
    return d;
  }
  void load(Interpreter &i) {
    i.program.top = name();
    i.program.annotations = "[]";
    for (unsigned n = count(); n; --n) {
      auto d = declaration();
      auto &table =
          (d.kind == "object" || d.kind == "package") ? i.objects : i.classes;
      require(table.emplace(d.name, d).second, "duplicate module declaration");
    }
    input.finish();
    auto &top = i.program.top;
    require(i.classes.contains(top) && i.classes.at(top).kind == "class",
            "missing top module " + top);
  }
};

// Inspection presents the original argument types and default expressions.
// Spacing is normalized because the IR has no source spelling between tokens.
string formatExpression(Code expression) {
  string text;
  for (const auto &node : expression) {
    auto close = library_ir::closeOf(node.text);
    if (!text.empty() && text.back() != '.' && node.text != "." &&
        node.text != "," && !close)
      text += ' ';
    text += node.text;
    if (close) {
      text += formatExpression(node.args);
      text += close;
    }
  }
  return text;
}
string displayExpression(Code expression) {
  return Value::string(formatExpression(expression)).json();
}
