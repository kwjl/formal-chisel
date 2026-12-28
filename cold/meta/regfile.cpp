// Bind the enclosing BOOM parameter expressions and pass the original
// Scala construction sites to the shared Chisel interpreter.
#include "regfile.h"
namespace native::upstream {
namespace elab {
Val Eval::binary(const string &o, const Val &a, const Val &b,
                 const string &scope, const string &bind) {
  if (o == "++" && a.kind == Val::List && b.kind == Val::List) {
    auto z = a;
    z.seq.insert(z.seq.end(), b.seq.begin(), b.seq.end());
    return z;
  }
  if (o == "+" && a.kind == Val::Label && b.kind == Val::Label)
    return Val(Val::Label, a.name + b.name);
  if (o == "==")
    return int(a.key() == b.key());
  if (o == "!=")
    return int(a.key() != b.key());
  if (a.kind == Val::Int && b.kind == Val::Int) {
    int64_t x = a.n, y = b.n;
    if (o == "until") {
      Val z(Val::List);
      for (int i = a.count(); i < b.count(); ++i)
        z.seq.emplace_back(i);
      return z;
    }
    if (o == "<<" && y >= 0 && y < 31)
      return int(unsigned(x) << y);
    if (o == ">=")
      return int(x >= y);
    if (o == ">")
      return int(x > y);
    if (o == "<")
      return int(x < y);
    if (o == "&&")
      return int(x && y);
    if (o == "+")
      return int(x + y);
    if (o == "-")
      return int(x - y);
    if (o == "*")
      return int(x * y);
    if (o == "/" && y)
      return int(x / y);
    if (o == "%" && y)
      return int(x % y);
    reject("invalid operation " + o);
  }
  if ((o == "+" || o == "-") && a.kind == Val::Sig && b.kind == Val::Sig) {
    bool sign = a.fields.contains("signed");
    auto full = op(scope, string(o == "+" ? "add(" : "sub(") + a.signal() +
                              "," + b.signal() + ")");
    auto result = op(scope, "tail(" + full.signal() + ",1)", sign ? "" : bind);
    if (sign) {
      result = op(scope, "asSInt(" + result.signal() + ")", bind);
      result.fields["signed"] = 1;
    }
    return result;
  }
  static const std::map<string, string> ops = {
      {"||", "or"}, {"|", "or"},   {"&&", "and"}, {"===", "eq"}, {"=/=", "neq"},
      {"<", "lt"},  {">>", "shr"}, {"<<", "shl"}, {"&", "and"}};
  if (!ops.contains(o))
    reject("unsupported binary " + o);
  return op(scope,
            ops.at(o) + "(" + a.signal() + ", " +
                (o == ">>" || o == "<<" ? to_string(b.count()) : b.signal()) +
                ")",
            bind);
}
Val Eval::cat(const string &scope, std::span<const Val> data,
              const string &suffix) {
  if (data.empty())
    reject("empty asUInt");
  if (data.size() == 1)
    return data[0];
  size_t k = data.size() / 2;
  auto hi = cat(scope, data.subspan(k), suffix + "_hi");
  auto lo = cat(scope, data.first(k), suffix + "_lo");
  return op(scope, "cat(" + hi.signal() + ", " + lo.signal() + ")",
            suffix.empty() ? "" : flat(scope) + suffix);
}
void Eval::generators(Code generators, Code body) {
  if (generators.empty()) {
    block(body);
    return;
  }
  Reader gen{statement(generators)};
  auto id = gen.next().text;
  gen.need("<-");
  auto range = expr(gen.code);
  if (range.kind != Val::List)
    reject("for expects range");
  auto old = env.extract(id);
  for (auto &v : range.seq) {
    env[id] = v;
    this->generators(generators, body);
  }
  env.erase(id);
  env.insert(std::move(old));
}
Val Eval::valueBlock(Code code, const string &scope, const string &bind) {
  if (code.empty())
    reject("empty block");
  auto line = statement(code);
  if (code.empty())
    return expr(line, scope, bind);
  auto old = env;
  auto oldName = std::exchange(lambdaName, bind);
  auto oldScope = std::exchange(lambdaScope, scope);
  while (!code.empty()) {
    stmt(line);
    line = statement(code);
  }
  auto value = expr(line, scope, bind);
  lambdaName = oldName;
  lambdaScope = oldScope;
  env = std::move(old);
  return value;
}
Val Eval::each(const Val &seq, Code fn, const string &scope,
               const string &bind) {
  if (seq.kind != Val::List)
    reject("map without collection");
  const auto &v = seq.seq;
  string arg = "_";
  if (fn.size() > 1 && fn[1].text == "=>") {
    arg = fn[0].text;
    fn = fn.subspan(2);
  }
  if (fn.empty())
    reject("empty lambda");
  auto old = env.extract(arg);
  Val out(Val::List);
  for (auto &x : v) {
    env[arg] = x;
    auto name = bind.empty() ? bind : bind + "_" + to_string(out.seq.size());
    if (fn[0].text == "val")
      out.seq.push_back(valueBlock(fn, scope, name));
    else if (fn[0].text == "when" || fn[0].text == "require" ||
             find(fn, ":=") < fn.size())
      stmt(fn);
    else
      out.seq.push_back(expr(fn, scope, name));
  }
  env.erase(arg);
  env.insert(std::move(old));
  return out;
}
Val Eval::expr(Code s, const string &scope, const string &bind) {
  Reader r{s};
  if (r.take("if")) {
    int cond = expr(r.need("(")).integer();
    size_t i = find(r.code, "else");
    if (i == r.code.size())
      reject("incomplete conditional");
    return expr(cond ? r.code.first(i) : r.code.subspan(i + 1), scope, bind);
  }
  static const std::map<string, int> prec = {
      {">=", 6},  {"<<", 6},  {"&", 4},  {"until", 1}, {"++", 2},
      {"||", 3},  {"|", 3},   {"&&", 4}, {"==", 5},    {"!=", 5},
      {"===", 5}, {"=/=", 5}, {"<", 6},  {">", 6},     {">>", 6},
      {"+", 7},   {"-", 7},   {"*", 8},  {"/", 8},     {"%", 8}};
  size_t splitAt = 0;
  int min = 100;
  for (size_t i = 1; i < s.size(); ++i) {
    auto it = prec.find(s[i].text);
    if (it != prec.end() && it->second <= min) {
      splitAt = i;
      min = it->second;
    }
  }
  if (splitAt) {
    auto a = expr(s.first(splitAt), scope);
    auto b = expr(s.subspan(splitAt + 1), scope);
    return binary(s[splitAt].text, a, b, scope, bind);
  }
  if (r.take("!")) {
    auto a = expr(r.code, scope);
    if (a.kind == Val::Int)
      return int(!a.n);
    return op(scope, "eq(" + a.signal() + ", " + literal(0) + ")", bind);
  }
  Val v;
  const auto &first = r.next();
  const auto &id = first.text;
  if (id == "{")
    v = valueBlock(first.args, scope, bind);
  else if (id == "(")
    v = expr(first.args, scope, r.code.empty()?bind:"");
  else if (id == "true" || id == "false")
    v = int(id == "true");
  else if (id == "None")
    v = Val(Val::None);
  else if (id == "DontCare")
    v = sig(id);
  else if (id == "s" || id.starts_with('"')) {
    auto text = id == "s" ? r.next().text : id;
    if (!text.starts_with('"'))
      reject("bad interpolation");
    if (id == "s") {
      for (auto i = text.find("${"); i != string::npos; i = text.find("${")) {
        auto end = text.find("}", i + 2);
        if (end == string::npos)
          reject("bad interpolation");
        text.replace(i, end + 1 - i,
                     to_string(get(text.substr(i + 2, end - i - 2))));
      }
    }
    v = Val(Val::Label, text.substr(1, text.size() - 2));
  } else if (isdigit(id.front()))
    v = number(id);
  else if (id == "new") {
    auto name = r.next().text;
    if (name != "BrInfoBundle" && name != "MicroOp" && name != "Wakeup" &&
        name != "BrUpdateInfo")
      reject("unknown bundle " + name);
    if (r.is("("))
      Reader{r.need("(")}.done();
    v = type(name);
  } else if (id == "Array" || id == "Seq") {
    r.need(".");
    r.need("fill");
    int n = expr(r.need("(")).count();
    auto body = r.is("{") ? r.need("{") : r.need("(");
    v = Val(Val::List);
    for (int i = 0; i < n; ++i)
      v.seq.push_back(expr(body, scope));
  } else if (id == "Module") {
    Reader call{r.need("(")};
    call.need("new");
    auto family = call.next().text;
    auto args = call.need("(");
    call.done();
    string key, name = bind;
    if (link) {
      vector<Val> vals;
      for (auto part : split(args))
        vals.push_back(expr(part));
      key = link(family, vals);
      if (r.take(".")) {
        r.need("suggestName");
        auto label = expr(r.need("("));
        if (label.kind != Val::Label)
          reject("suggestName expects string");
        name = label.name;
      }
    } else
      reject("unlinked child module " + family);
    if (module)
      m().instantiate(name, key);
    v = Val(Val::Inst, name);
  } else if (env.contains(id))
    v = var(id);
  else {
    auto args = split(r.need("("));
    vector<Val> vals;
    for (auto &a : args)
      vals.push_back(expr(a, scope));
    auto arg = [&](int n) -> const Val & {
      if (vals.size() != size_t(n))
        reject("bad arity for " + id);
      return vals.front();
    };
    if (id == "VecInit") {
      auto &seq = arg(1);
      if (seq.kind != Val::List)
        reject("VecInit requires sequence");
      auto key = fresh("_" + flat(scope) + "_WIRE");
      m().def(key, "Wire(" + vec(seq.seq.size()) + ")");
      v = Val(Val::List);
      for (auto &x : seq.seq) {
        auto dst = index(key, v.seq.size());
        m().assign(dst, x.signal());
        v.seq.push_back(sig(dst));
      }
    } else if (id == "RegInit") {
      auto &init = arg(1);
      auto key = fresh(lambdaName.empty() ? bind : lambdaName);
      m().def(key, "RegInit(" + bits(init.n) + ", clock, reset, " +
                       init.signal() + ")");
      packed.insert(key);
      if (!lambdaName.empty())
        operationScope[key] = lambdaScope + "_" + bind;
      v = sig(key, init.n);
    } else if (id == "DecoupledIO" || id == "Decoupled" || id == "Valid") {
      auto &item = arg(1);
      if (item.kind != Val::Type)
        reject("expected Chisel type");
      auto key =
          string(id == "Valid" ? "IssueValid_" : "IssueDecoupled_") + item.name;
      if (!factory.p.bundles.contains(key)) {
        vector<string> fields;
        if (id != "Valid")
          fields.push_back("flip ready: U1");
        fields.push_back("valid: U1");
        fields.push_back("bits: " + item.name);
        record(factory.p, key, fields);
      }
      v = type(key);
    } else if (id == "log2Ceil")
      v = width(arg(1).integer());
    else if (id == "isPow2")
      v = int(std::has_single_bit(unsigned(arg(1).count())));
    else if (id == "Some" || id == "Output")
      v = arg(1);
    else if (id == "Bool" && args.empty())
      v = type("U1");
    else if (id == "UInt")
      v = type(bits(arg(1).count()));
    else if (id == "Vec") {
      int n = arg(2).count();
      v = type("Vec(" + to_string(n) + ", " + vals[1].name + ")");
      v.n = n;
    } else if (id == "Wire" || id == "WireInit") {
      auto &a = arg(1);
      auto key = fresh(bind);
      auto t = id == "Wire" ? a.name : bits(a.n);
      m().def(key, "Wire(" + t + ")");
      if (id == "WireInit")
        m().assign(key, a.signal());
      if (t.starts_with("Vec("))
        vectors[key] = t;
      v = sig(key, a.n);
    } else if (id == "Mem") {
      int n = arg(2).count();
      auto key = fresh(bind);
      m().def(key, "Mem(" + to_string(n) + ", " + vals[1].name + ")");
      v = Val(Val::Mem, key, n);
    } else if (id == "RegNext") {
      auto key = fresh(bind.empty() ? flat(scope) + "_REG" : bind);
      auto src = arg(1).signal();
      auto t = vectors.contains(src) ? vectors.at(src) : "U";
      m().def(key, "Reg(" + t + ", clock)");
      if (!connect || !connect(key, src))
        m().assign(key, src);
      v = sig(key);
    } else if (id == "PopCount")
      v = popcount(scope, arg(1).seq);
    else if (id == "UIntToOH")
      v = op(scope, "dshl(" + literal(1) + ", " + arg(1).signal() + ")", bind);
    else if (id == "Mux") {
      arg(3);
      v = op(scope,
             "mux(" + vals[0].signal() + ", " + vals[1].signal() + ", " +
                 vals[2].signal() + ")",
             bind);
    } else
      reject("unknown function " + id);
  }
  while (!r.code.empty()) {
    if (r.is("(")) {
      auto a = split(r.need("("));
      if (a.empty() || a.size() > 2)
        reject("bad subscript");
      auto idx = expr(a[0], scope);
      if (a.size() == 2)
        v = bitsAt(scope, v, idx.count(), expr(a[1]).count(), bind);
      else if (v.kind == Val::Sig && packed.contains(v.name))
        v = bitsAt(scope, v, idx.count(), idx.count(), bind);
      else if (v.kind == Val::List) {
        if (size_t(idx.count()) >= v.seq.size())
          reject("host array index out of range");
        auto item = v.seq.at(idx.count());
        v = std::move(item);
      } else if (v.kind == Val::Mem)
        v = access(v, idx, scope);
      else if (idx.kind == Val::Sig)
        v = sig(v.signal() + "[" + idx.signal() + "]");
      else
        v = sig(index(v.signal(), idx.count()));
      continue;
    }
    if (!r.is("map"))
      r.need(".");
    auto member = r.next().text;
    if (member == "asUInt" && v.kind == Val::List)
      v = cat(scope, v.seq);
    else if (v.kind == Val::Product) {
      if (member == "copy") {
        for (auto arg : split(r.need("("))) {
          Reader field{arg};
          auto name = field.next().text;
          field.need("=");
          if (!v.fields.contains(name))
            reject("unknown copy field " + name);
          v.fields[name] = expr(field.code);
        }
      } else {
        if (!v.fields.contains(member))
          reject("unknown parameter " + member);
        auto field = v.fields.at(member);
        v = std::move(field);
      }
    } else if (member == "map" || member == "forall") {
      auto fn = r.is("{") ? r.need("{") : r.need("(");
      v = each(v, fn, scope, bind);
      if (member == "forall")
        v = int(std::all_of(v.seq.begin(), v.seq.end(),
                            [](auto &x) { return x.integer() != 0; }));
    } else if (member == "take") {
      int n = expr(r.need("(")).count();
      auto name = v.signal();
      v = Val(Val::List);
      for (int i = 0; i < n; ++i)
        v.seq.push_back(sig(index(name, i)));
    } else if ((member == "length" || member == "size") && v.kind == Val::List)
      v = int(v.seq.size());
    else if (member == "flatten" && v.kind == Val::List)
      std::erase_if(v.seq, [](auto &x) { return x.kind == Val::None; });
    else if (member == "W" || member == "get")
      v.integer();
    else if (member == "S") {
      int n = v.count();
      v = sig("(" + to_string(n) + ").S(" +
              to_string(1 + std::bit_width(unsigned(n))) + ".W)");
      v.fields["signed"] = 1;
    } else if ((member == "asUInt" || member == "asSInt") &&
               v.kind == Val::Sig) {
      v = op(scope, member + "(" + v.signal() + ")",
             r.code.empty() ? bind : "");
      if (member == "asSInt")
        v.fields["signed"] = 1;
    } else if (member == "B" || member == "U") {
      int w = r.is("(")
                  ? expr(r.need("(")).count()
                  : std::max(1, int(std::bit_width(unsigned(v.integer()))));
      v = sig(literal(v.integer(), w), w);
    } else if (member == "fire")
      v = op(scope, "and(" + v.signal() + ".ready, " + v.signal() + ".valid)",
             bind);
    else if (member == "io" && v.kind == Val::Inst)
      v = sig(v.name + ".io");
    else if (member == "nReaders" && v.kind == Val::Int)
      continue;
    else if (member == "reduce") {
      Reader op{r.need("(")};
      op.need("_");
      auto operation = op.next().text;
      op.need("_");
      op.done();
      if (v.kind != Val::List || v.seq.empty())
        reject("reduce requires non-empty List");
      auto result = v.seq[0];
      for (size_t i = 1; i < v.seq.size(); ++i)
        result = binary(operation, result, v.seq[i], scope,
                        i + 1 == v.seq.size() ? bind : "");
      v = std::move(result);
      if (v.kind == Val::Sig)
        packed.insert(v.name);
    } else {
      static const std::set<string> ports = {"addr", "data", "bits", "valid",
                                             "ready"};
      if (!ports.contains(member) && !this->ports.contains(member))
        reject("unknown member " + member);
      v = sig(v.signal() + "." + member);
      if (env.contains(v.name))
        v = var(v.name);
    }
  }
  return v;
}
void Eval::block(Code s) {
  while (!s.empty())
    stmt(statement(s));
}
void Eval::stmt(Code s) {
  Reader r{s};
  auto line = s.front().line;
  if (r.take("val") || r.take("var")) {
    auto name = r.next().text;
    r.need("=");
    env[name] = expr(r.code, name, name);
    return;
  }
  if (r.take("override")) {
    // Diagnostic rendering is not involved in hardware elaboration.
    r.need("def");
    r.need("toString");
    r.need(":");
    r.need("String");
    r.need("=");
    return;
  }
  if (r.take("for")) {
    auto gen = r.is("{") ? r.need("{") : r.need("(");
    generators(gen, r.need("{"));
  } else if (r.take("if")) {
    bool cond = expr(r.need("(")).integer();
    auto body = r.need("{");
    if (cond)
      block(body);
    if (r.take("else")) {
      auto other = r.need("{");
      if (!cond)
        block(other);
    }
  } else if (r.take("when")) {
    auto cond = expr(r.need("("));
    m().emit("when (" + cond.signal() + ") {");
    block(r.need("{"));
    m().emit("}");
  } else if (r.take("require")) {
    auto parts = split(r.need("("));
    if (parts.empty() || parts.size() > 2 || !expr(parts[0]).integer())
      reject("failed require at line " + to_string(line));
  } else if (r.take("assert"))
    assertion(r.need("("), line);
  else if (auto n = find(s, ":="); n < s.size()) {
    auto dest = expr(s.first(n)).signal();
    auto src =
        expr(s.subspan(n + 1),
             operationScope.contains(dest) ? operationScope.at(dest) : dest)
            .signal();
    if (connect && connect(dest, src))
      return;
    if (src == "DontCare" && vectors.contains(dest)) {
      for (int i = 0; i < var(dest).n; ++i)
        m().assign(index(dest, i), src);
    } else
      m().assign(dest, src);
    return;
  } else if (auto n = find(s, "="); n < s.size()) {
    auto id = r.next().text;
    auto idx = r.is("(") ? expr(r.need("(")).count() : -1;
    r.need("=");
    auto value = expr(r.code);
    if (!env.contains(id))
      reject("assignment to unbound " + id);
    auto &dest = env.at(id);
    (idx < 0 ? dest : dest.seq.at(idx)) = std::move(value);
    return;
  } else {
    if (find(s, "map") == s.size())
      reject("unsupported statement at line " + to_string(line));
    expr(s);
    return;
  }
  r.done();
}
Env Eval::arguments(Code args, Code params) {
  Env vars;
  auto fields = split(params);
  auto actual = split(args);
  if (actual.size() != fields.size())
    reject("wrong constructor arity");
  for (size_t i = 0; i < fields.size(); ++i) {
    auto name = fields[i].front().text;
    auto arg = actual[i];
    if (arg.size() > 2 && arg[1].text == "=") {
      name = arg[0].text;
      arg = arg.subspan(2);
    }
    if (!vars.emplace(name, expr(arg)).second)
      reject("duplicate argument " + name);
  }
  for (auto param : fields)
    if (!vars.contains(param[0].text))
      reject("missing argument " + param[0].text);
  return vars;
}
} // namespace elab
using namespace elab;
void regfileClasses(std::set<string> &out, const Boundary &) {
  for (auto &[name, n] : families)
    for (int i = 1; i <= n; ++i)
      out.insert(variant(name, i));
}
void buildRegfile(Program &p, const Tree &tree, const Boundary &,
                  const Value &tileParams) {
  Factory f(p);
  Eval e(f, {});
  auto &core = tileParams.at("core");
  Source fp(tree.boom / "exu/fp-pipeline.scala"),
      cpu(tree.boom / "exu/core.scala");
  auto fpBody = classBody(fp.root, "FpPipeline");
  vector<Application> sites;
  auto collect = [&](Code body, const vector<string> &keys) {
    for (const auto &key : keys) {
      auto expr = definition(body, key);
      Reader r{expr};
      if (!r.take("Module")) {
        e.env[key] = e.expr(expr, "", key);
        continue;
      }
      Reader ctor{r.need("(")};
      r.done();
      ctor.need("new");
      auto family = ctor.next().text;
      sites.push_back({family, ctor.need("(")});
      ctor.done();
    }
  };
  if (tree.boom.filename() == "v3") {
    // The v3 execution-unit collection provides the dimensions and bypass
    // predicate vector to the three original register-file applications.
    // Memory units read the integer RF, but their writes use the shared
    // long-latency ports added at the enclosing call sites.
    auto issueWidth = [&](string tag) {
      Scala tags(readSource(tree.boom / "common/consts.scala"));
      tags.seek("val IQT_" + tag + "=");
      int number = program_detail::integer(tags.next());
      for (auto &q : core.at("issueParams").items)
        if (q.at("iqType").asInt() == number)
          return q.at("issueWidth").asInt();
      reject("missing execution units " + tag);
    };
    int alu = issueWidth("INT"), fp = issueWidth("FP"),
        mem = core.at("memWidth").asInt();
    auto dir = tree.boom / "exu/execution-units";
    Scala units(readSource(dir / "execution-units.scala"));
    units.seek("val int_width = issueParams.find(_.iqType == "
               "IQT_INT.litValue).get.issueWidth");
    units.seek("for (w <- 0 until memWidth) { val memExeUnit = Module(new "
               "ALUExeUnit(hasAlu=false,hasMem=true))");
    units.seek("for (w <- 0 until int_width)");
    units.seek("val alu_exe_unit = Module(new ALUExeUnit(");
    units.seek("val fp_width = issueParams.find(_.iqType == "
               "IQT_FP.litValue).get.issueWidth");
    units.seek("for (w <- 0 until fp_width) { val fpu_exe_unit = Module(new "
               "FPUExeUnit(hasFpu=true,");
    Scala unit(readSource(dir / "execution-unit.scala"));
    unit.seek("class ALUExeUnit");
    unit.seek("hasAlu : Boolean = true");
    unit.seek("extends ExecutionUnit(readsIrf=true,writesIrf=hasAlu || hasMul "
              "|| hasDiv,");
    unit.seek("bypassable=");
    bool bypassable = unit.take("hasAlu") || unit.take("true");
    if (!bypassable)
      unit.expect("false");
    unit.expect(",");
    unit.seek("class FPUExeUnit");
    unit.seek("extends ExecutionUnit(readsFrf=true,writesFrf=true,");
    Val exe(Val::Product, "ExecutionUnits");
    auto &fields = exe.fields;
    units.seek("val numIrfReaders = exe_units.count(_.readsIrf)");
    fields["numIrfReaders"] = mem + alu;
    units.seek("val numIrfReadPorts = exe_units.count(_.readsIrf) *");
    fields["numIrfReadPorts"] =
        (mem + alu) * program_detail::integer(units.next());
    units.seek("val numIrfWritePorts = exe_units.count(_.writesIrf)");
    fields["numIrfWritePorts"] = alu;
    units.seek("val numFrfReadPorts = exe_units.count(_.readsFrf) *");
    fields["numFrfReadPorts"] = fp * program_detail::integer(units.next());
    units.seek("val numFrfWritePorts = exe_units.count(_.writesFrf)");
    fields["numFrfWritePorts"] = fp;
    units.seek("val "
               "bypassable_write_port_mask=exe_units.withFilter(x=>x.writesIrf)"
               ".map(u=>u.bypassable)");
    Val mask(Val::List);
    mask.seq.resize(Val(alu).count(), Val(int(bypassable)));
    fields["bypassable_write_port_mask"] = mask;
    e.env["exe_units"] = exe;
    e.env["memWidth"] = mem;
    e.env["xLen"] = core.at("xLen").asInt();
    e.env["numIntPhysRegs"] = core.at("numIntPhysRegisters").asInt();
    e.env["numFpPhysRegs"] = core.at("numFpPhysRegisters").asInt();
    e.env["maxPregSz"] =
        std::max(width(e.get("numIntPhysRegs")), width(e.get("numFpPhysRegs")));
    e.env["ftqSz"] = core.at("ftq").at("nEntries").asInt();
    e.env["fLen"] = core.at("fpu").at("fLen").asInt();
    collect(fpBody, {"fregfile"});
    collect(classBody(cpu.root, "BoomCore"),
            {"numIrfReadPorts", "numIrfWritePorts", "iregfile", "pregfile"});
    elaborateApplications(p, tree.boom / "exu/register-read/regfile.scala",
                          e.env, sites, {});
    return;
  }
  for (auto key : {"xLen", "lsuWidth", "numFrfBanks", "numIrfBanks",
                   "numFrfReadPorts", "numIrfReadPorts", "maxBrCount"})
    e.env[key] = core.at(key).asInt();
  for (string id : {"Int", "Imm", "Fp"})
    e.env["num" + id + "PhysRegs"] =
        core.at("num" + id + "PhysRegisters").asInt();
  e.env["coreWidth"] = core.at("decodeWidth").asInt();
  e.env["ftqSz"] = core.at("ftq").at("nEntries").asInt();
  e.env["fLen"] = core.at("fpu").at("fLen").asInt();
  int addr =
      std::max(width(e.get("numIntPhysRegs")), width(e.get("numFpPhysRegs")));
  // Bind enclosing execution units as host values. Only nReaders is
  // demanded by the register file construction site.
  Source ex(tree.boom / "exu/execution-units/execution-unit.scala");
  Val units(Val::List);
  for (auto &param : core.at("issueParams").items) {
    auto kind = param.at("iqType").asInt();
    auto n = param.at("issueWidth").asInt();
    string w = vector<string>{"mem", "unq", "alu", "fp"}.at(kind);
    e.env[w + "Width"] = n;
    if (kind != 3) {
      string name = vector<string>{"Mem", "Unique", "ALU"}.at(kind) + "ExeUnit";
      auto readers =
          e.expr(definition(classBody(ex.root, name), "nReaders", "def"));
      for (int i = 0; i < Val(n).count(); ++i)
        units.seq.push_back(readers);
    }
  }
  e.env["all_exe_units"] = units;
  int alu = e.get("aluWidth");
  e.env["enableColumnALUWrites"] =
      int(core.at("enableColumnALUIssue").asBool() && alu > 1 &&
          std::has_single_bit(unsigned(alu)));
  Source consts(tree.boom / "common/consts.scala");
  e.env["LONGEST_IMM_SZ"] = e.expr(
      definition(classBody(consts.root, "RISCVConstants"), "LONGEST_IMM_SZ"));
  for (size_t i = 0; i + 1 < fpBody.size(); ++i) {
    if (fpBody[i].text == "require" && fpBody[i + 1].text == "(" &&
        find(fpBody[i + 1].args, "numFrfReadPorts") < fpBody[i + 1].args.size())
      e.stmt(fpBody.subspan(i, 2));
  }
  collect(fpBody, {"numFrfLogicalReadPorts", "numFrfWritePorts",
                   "fregfileBankedWriteArray", "fregfile"});
  collect(classBody(cpu.root, "BoomCore"),
          {"numIrfLogicalReadPorts", "numIrfWritePorts", "numImmReaders",
           "iregfileBankedWriteArray", "iregfile", "pregfile", "immregfile",
           "bregfile"});
  e.env["maxPregSz"] = addr;
  elaborateApplications(p, tree.boom / "exu/register-read/regfile.scala", e.env,
                        sites, {"BrInfoBundle"});
}
} // namespace native::upstream
