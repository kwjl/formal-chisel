// Scala control flow and collection operations shared by IssueSlot and the
// age-ordered issue queues. Host updates happen during generator execution.
#include "collapsing.h"
#include "regfile.h"
namespace native::upstream {
namespace {
using namespace elab;
Val seq(const string &name, int n) {
  Val out(Val::List);
  for (int i = 0; i < n; ++i)
    out.seq.push_back(sig(index(name, i)));
  return out;
}
struct Unit : Eval {

  string file, slotIO, context;
  Code counter, micro;
  Unit(Factory &f, Env vars, bool isSlot, Code micro)
      : Eval(f, std::move(vars)),
        file(isSlot ? "issue-slot.scala" : "issue-unit-age-ordered.scala"),
        micro(micro) {
    ports = {"request",
             "grant",
             "iss_uop",
             "out_uop",
             "in_uop",
             "will_be_valid",
             "kill",
             "clear",
             "wakeup_ports",
             "pred_wakeup_port",
             "child_rebusys",
             "brupdate",
             "squash_grant",
             "uop",
             "pdst",
             "prs1",
             "prs2",
             "prs3",
             "prs1_busy",
             "prs2_busy",
             "prs3_busy",
             "ppred",
             "ppred_busy",
             "lrs1_rtype",
             "lrs2_rtype",
             "iw_issued",
             "iw_issued_partial_agen",
             "iw_issued_partial_dgen",
             "fu_code",
             "imm_sel",
             "iw_p1_bypass_hint",
             "iw_p2_bypass_hint",
             "iw_p3_bypass_hint",
             "iw_p1_speculative_child",
             "iw_p2_speculative_child",
             "speculative_mask",
             "bypassable",
             "rebusy",
             "dis_uops",
             "iss_uops",
             "uses_stq",
             "is_sfence",
             "pimm",
             "mem_size",
             "fp_rm",
             "fp_typ",
             "exception",
             "is_fence",
             "is_fencei",
             "flush_pipeline",
             "rob_head",
             "rob_pnr_idx",
             "rob_idx",
             "fu_types",
             "br_type"};
    env["io"] = sig("io");
  }
  string data(Code code, bool &flip) {
    Reader r{code};
    if (r.take("Input") || r.take("Flipped") || r.take("Output")) {
      flip = code[0].text != "Output";
      auto t = data(r.need("("), flip);
      r.done();
      return t;
    }
    if (r.take("Vec")) {
      auto parts = split(r.need("("));
      r.done();
      if (parts.size() != 2)
        reject("bad Vec");
      auto count = expr(parts[0]).count();
      return "Vec(" + to_string(count) + ", " + data(parts[1], flip) + ")";
    }
    auto t = expr(code);
    if (t.kind != Val::Type)
      reject("expected Data");
    return t.name;
  }
  void interface(Code s, const string &key) {
    vector<string> fields;
    while (!s.empty()) {
      Reader field{statement(s)};
      field.need("val");
      auto id = field.next().text;
      field.need("=");
      bool flip = false;
      auto t = data(field.code, flip);
      fields.push_back((flip ? "flip " : "") + id + ": " + t);
    }
    record(factory.p, key, fields);
  }
  Val eval(Code c, string sc = "", string bind = "");
  void run(Code c);
  void exec(Code c);
  void conditional(Reader &r) {
    auto cond = expr(r.need("("), context);
    m().emit("when (" + cond.signal() + ") {");
    run(r.need("{"));
    if (r.take(".")) {
      m().emit("} else {");
      if (r.take("elsewhen"))
        conditional(r);
      else {
        r.need("otherwise");
        run(r.need("{"));
      }
    }
    m().emit("}");
  }
  Val collection(const Val &v) {
    if (v.kind == Val::List)
      return v;
    auto name = v.signal();
    int n = name == "io.wakeup_ports" ? get("numWakeupPorts")
            : name == "io.dis_uops"   ? get("dispatchWidth")
            : name == "io.iss_uops"   ? get("issueWidth")
            : name == "issue_slots"   ? get("numIssueSlots")
            : name == "is_available"  ? get("nFastSlots")
            : name.ends_with(".fu_code") || name.starts_with("io.fu_types[")
                ? get("FC_SZ")
                : -1;
    if (n < 0)
      reject("unknown vector " + name);
    return seq(name, n);
  }
  Val mapped(Code c, string sc, string bind, int offset = 0) {
    auto n = find(c, "map");
    if (n == c.size())
      reject("missing map");
    auto base = c.first(n);
    if (!base.empty() && base.back().text == ".")
      base = base.first(base.size() - 1);
    Reader suffix{c.subspan(n + 1)};
    auto fn = suffix.is("{") ? suffix.need("{") : suffix.need("(");
    bool reduce = suffix.take(".");
    string op;
    if (reduce) {
      suffix.need("reduce");
      Reader r{suffix.need("(")};
      r.need("_");
      op = r.next().text;
      r.need("_");
      r.done();
    }
    suffix.done();
    Val a, b;
    string x = "_", y;
    if (fn.size() && fn[0].text == "case") {
      Reader r{fn};
      r.need("case");
      Reader pair{r.need("(")};
      x = pair.next().text;
      pair.need(",");
      y = pair.next().text;
      pair.done();
      r.need("=>");
      fn = r.code;
      Reader zipped{base};
      auto parts = zipped.need("(");
      zipped.done();
      auto zip = find(parts, "zip");
      if (zip >= parts.size())
        reject("expected zip");
      a = collection(expr(parts.first(zip)));
      b = collection(expr(parts.subspan(zip + 1)));
      if (a.seq.size() != b.seq.size())
        reject("mismatched zip");
    } else {
      a = collection(expr(base));
      if (fn.size() > 1 && fn[1].text == "=>") {
        x = fn[0].text;
        fn = fn.subspan(2);
      }
    }
    vector<Node> renamed(fn.begin(), fn.end());
    if (x == "s") {
      x = "mappedValue";
      auto rename = [&](auto &self, vector<Node> &nodes) -> void {
        for (auto &node : nodes) {
          if (node.text == "s")
            node.text = x;
          self(self, node.args);
        }
      };
      rename(rename, renamed);
      fn = renamed;
    }
    Val out(Val::List);
    auto oldX = env.extract(x), oldY = env.extract(y);
    for (size_t i = 0; i < a.seq.size(); ++i) {
      env[x] = a.seq[i];
      if (!y.empty())
        env[y] = b.seq[i];
      string id =
          bind.empty() || reduce ? "" : bind + "_" + to_string(offset + i);
      if (find(fn, ":=") < fn.size())
        exec(fn);
      else
        out.seq.push_back(expr(fn, sc, id));
    }
    env.erase(x);
    env.erase(y);
    env.insert(std::move(oldX));
    env.insert(std::move(oldY));
    if (!reduce)
      return out;
    auto result = out.seq.at(0);
    for (size_t i = 1; i < out.seq.size(); ++i)
      result = binary(op, result, out.seq[i], sc,
                      i + 1 == out.seq.size() ? bind : "");
    return result;
  }
};
Val Unit::eval(Code c, string sc, string bind) {
  Reader r{c};
  if (auto idx = find(c, "++"); idx < c.size()) {
    auto a = eval(c.first(idx), sc, bind);
    auto right = c.subspan(idx + 1);
    if (find(right, "map") >= right.size())
      reject("expected sequence");
    Val b;
    if (auto n = find(right, "map");
        n + 3 < right.size() && right[n + 2].text == ".") {
      auto prev = mapped(right.first(n + 2), sc, "");
      Reader tail{right.subspan(n + 2)};
      tail.need(".");
      tail.need("map");
      Reader func{tail.need("(")};
      tail.done();
      bool inv = func.take("!");
      func.need("_");
      func.need(".");
      func.need("asBool");
      func.done();
      b = Val(Val::List);
      for (auto &x : prev.seq)
        b.seq.push_back(
            inv ? op(sc, "eq(" + x.name + ", " + literal(0) + ")",
                     bind + "_" + to_string(a.seq.size() + b.seq.size()))
                : x);
    } else
      b = mapped(right, sc, bind, a.seq.size());
    return binary("++", a, b, sc, bind);
  }
  if (r.take("VecInit")) {
    auto values = eval(r.need("("), sc);
    r.done();
    auto id = bind.empty() ? fresh("_WIRE") : bind;
    auto element = values.seq.at(0).name.ends_with(".io") ? slotIO : "U1";
    m().def(id,
            "Wire(Vec(" + to_string(values.seq.size()) + ", " + element + "))");
    for (size_t i = 0; i < values.seq.size(); ++i) {
      auto src = values.seq[i].signal();
      if (element == "U1")
        m().assign(index(id, i), src);
      else
        m().connect(element, index(id, i), src);
    }
    return sig(id);
  }
  if (r.take("PopCount")) {
    auto vals = collection(eval(r.need("("), sc));
    r.done();
    return popcount(sc, vals.seq);
  }
  if (r.take("RegNext")) {
    auto code = r.need("(");
    r.done();
    auto gt = find(code, ">"), add = find(code, "+");
    if (gt >= add || add >= code.size())
      reject("unsupported availability comparison");
    auto a = eval(code.first(gt), sc);
    auto b = expr(code.subspan(gt + 1, add - gt - 1), sc);
    auto d = eval(code.subspan(add + 1), sc);
    auto sum = op(sc, "add(" + b.name + ", " + d.name + ")");
    auto tail = op(sc, "tail(" + sum.name + ", 1)");
    auto cond = op(sc, "gt(" + a.name + ", " + tail.name + ")");
    auto name = fresh(flat(sc) + "_REG");
    m().def(name, "Reg(U1, clock)");
    m().assign(name, cond.name);
    return sig(name);
  }
  if (r.take("SaturatingCounterOH")) {
    auto a = split(r.need("("));
    r.done();
    env["count_oh"] = expr(a.at(0));
    env["inc"] = expr(a.at(1));
    env["max"] = expr(a.at(2));
    packed.insert(var("count_oh").name);
    auto fn = counter;
    if (fn.empty())
      reject("missing counter");
    context = sc;
    run(fn.first(fn.size() - 1));
    context.clear();
    return expr(fn.last(1));
  }
  if (r.take("count_oh") && r.take("<<")) {
    auto left = var("count_oh"), right = expr(r.code);
    return op(sc, "dshl(" + left.name + ", " + right.signal() + ")", bind);
  }
  if (c.size() == 1 && c[0].text == "(" &&
      find(c[0].args, "<<") < c[0].args.size())
    return eval(c[0].args, sc, bind);
  r = {c};
  if (r.take("vacants")) {
    r.need(".");
    r.need("take");
    auto n = expr(r.need("(")).count();
    r.need(".");
    r.need("reduce");
    Reader op{r.need("(")};
    r.done();
    op.need("_");
    auto name = op.next().text;
    op.need("_");
    op.done();
    auto &xs = var("vacants").seq;
    auto a = xs.at(0);
    for (int i = 1; i < n; ++i)
      a = binary(name, a, xs.at(i), sc, "");
    return a;
  }
  if (bind == "shift") {
    r.need("if");
    auto pred = r.need("(");
    auto splitAt = find(pred, "||");
    bool cond =
        expr(pred.first(splitAt)).integer() ||
        (splitAt < pred.size() && expr(pred.subspan(splitAt + 1)).integer());
    auto arm = r.need("(");
    r.need("else");
    if (!cond)
      return expr(r.code);
    auto n = find(arm, "min");
    if (n == arm.size())
      reject("missing shift limit");
    Reader rhs{arm.subspan(n + 1)};
    int start = expr(rhs.code.first(1)).count();
    rhs.next();
    rhs.need("+");
    int dist = expr(rhs.need("(")).count();
    rhs.need(".");
    rhs.need("toInt");
    rhs.done();
    return std::min(expr(arm.first(n)).count(), start + dist);
  }
  if (bind == "iss_select_mask") {
    r.need("Array");
    r.need(".");
    r.need("ofDim");
    Reader element{r.need("[")};
    element.need("Boolean");
    element.done();
    auto args = split(r.need("("));
    r.done();
    Val matrix(Val::List), row(Val::List);
    row.seq.resize(expr(args.at(1)).count());
    matrix.seq.resize(expr(args.at(0)).count(), row);
    return matrix;
  }
  if (r.take("IsOlder")) {
    auto args = split(r.need("("));
    r.need("|");
    auto a = expr(args.at(0)), b = expr(args.at(1)), head = expr(args.at(2));
    auto less = [&](Val lhs, Val rhs) { return binary("<", lhs, rhs, sc, ""); };
    auto xor2 = [&](Val lhs, Val rhs) {
      return op(sc, "xor(" + lhs.signal() + ", " + rhs.signal() + ")");
    };
    auto lt = less(a, b);
    auto first = xor2(lt, less(a, head));
    auto old = xor2(first, less(b, head));
    auto eq = expr(r.code, sc);
    return binary("|", old, eq, sc, bind);
  }
  if (r.take("MuxCase")) {
    auto args = split(r.need("("));
    r.done();
    auto result = expr(args.at(0));
    Reader arr{args.at(1)};
    arr.need("Array");
    auto pairs = split(arr.need("("));
    arr.done();
    vector<std::pair<Val, Val>> cases;
    for (auto pair : pairs) {
      auto arrow = find(pair, "->");
      if (arrow == pair.size())
        reject("malformed MuxCase");
      auto cond = pair.first(arrow);
      Val test;
      auto member = cond.back().text;
      if (member == "is_br" || member == "is_jal" || member == "is_jalr") {
        auto item = expr(cond.first(cond.size() - 2)).signal();
        env["br_type"] = sig(item + ".br_type");
        auto body = definition(micro, member, "def");
        if (member == "is_br") {
          Reader is{body};
          is.need("br_type");
          is.need(".");
          is.need("isOneOf");
          auto matches = split(is.need("("));
          is.done();
          vector<Val> terms;
          for (auto match : matches)
            terms.push_back(binary("===", var("br_type"), expr(match), sc, ""));
          test = terms.at(0);
          for (size_t j = 1; j < terms.size(); ++j)
            test = binary("||", test, terms[j], sc, "");
        } else
          test = expr(body, sc);
      } else
        test = expr(cond, sc);
      cases.emplace_back(test, expr(pair.subspan(arrow + 1), sc));
    }
    while (!cases.empty()) {
      auto [cond, value] = cases.back();
      cases.pop_back();
      result = op(sc,
                  "mux(" + cond.signal() + ", " + value.signal() + ", " +
                      result.signal() + ")",
                  cases.empty() ? bind : "");
    }
    return result;
  }
  if (r.take("Wire") && bind == "shamts_oh") {
    Reader vec{r.need("(")};
    r.done();
    vec.need("Vec");
    auto args = split(vec.need("("));
    vec.done();
    int count = expr(args.at(0)).count();
    Reader element{args.at(1)};
    element.need("UInt");
    Reader arg{element.need("(")};
    element.done();
    arg.need("width");
    arg.need("=");
    m().def(bind, "Wire(Vec(" + to_string(count) + ", " +
                      bits(expr(arg.code).count()) + "))");
    return sig(bind);
  }
  if (!context.empty() && c[0].text == "Wire") {
    Reader data{r.need("(")};
    r.done();
    data.need("UInt");
    Reader arg{data.need("(")};
    data.done();
    arg.need("width");
    arg.need("=");
    m().def(bind, "Wire(" + bits(expr(arg.code).count()) + ")");
    return sig(bind);
  }
  r = {c};

  if (r.take("WireInit")) {
    auto arg = r.need("(");
    r.done();
    Reader init{arg};
    if (init.take("UpdateBrMask")) {
      auto args = split(init.need("("));
      init.done();
      auto br = expr(args.at(0)).signal(), uop = expr(args.at(1)).signal();
      auto temp = fresh(bind + "_out");
      m().def(temp, "Wire(MicroOp)");
      m().assign(temp, uop);
      auto dst = temp + ".br_mask";
      auto a = op(dst, "not(" + br + ".b1.resolve_mask)");
      auto b = op(dst, "and(" + uop + ".br_mask, " + a.name + ")");
      m().assign(dst, b.name);
      m().def(bind, "Wire(MicroOp)");
      m().assign(bind, temp);
      return sig(bind);
    }
    return expr(c, sc, bind);
  }
  if (r.take("IsKilledByBranch")) {
    auto args = split(r.need("("));
    r.done();
    auto br = expr(args.at(0)).signal(), flush = expr(args.at(1)).signal(),
         uop = expr(args.at(2)).signal();
    auto a = op(sc, "and(" + br + ".b1.mispredict_mask, " + uop + ".br_mask)");
    auto b = op(sc, "neq(" + a.name + ", " + literal(0) + ")");
    return op(sc, "or(" + b.name + ", " + flush + ")", bind);
  }
  if (r.take("Reg")) {
    auto t = expr(r.need("("));
    r.done();
    if (t.kind != Val::Type)
      reject("expected Reg type");
    m().def(bind, "Reg(" + t.name + ", clock)");
    return sig(bind);
  }
  if (r.take("Mux1H")) {
    auto args = split(r.need("("));
    r.done();
    auto sel = expr(args.at(0)), values = expr(args.at(1));
    env["dType"] = type(bits(
        values.seq.at(0).name.ends_with(".speculative_mask") ? get("aluWidth")
                                                             : 1));
    if (sc.empty()) {
      auto result = mux1h("", sel, values);
      auto id = fresh("_WIRE");
      auto &lines = m().cls.body;
      for (size_t i = lines.size() - 2; i < lines.size(); ++i)
        lines[i].replace(lines[i].find(result.name), result.name.size(), id);
      return sig(id);
    }
    return mux1h(sc, sel, values);
  }
  if (r.take("Array") && r.take(".") && r.take("fill") && bind == "dis_uops") {
    int count = expr(r.need("(")).count();
    Reader body{r.need("{")};
    r.done();
    body.need("Wire");
    auto data = expr(body.need("("));
    body.done();
    Val v(Val::List);
    for (int i = 0; i < count; ++i) {
      auto wire = fresh("_WIRE");
      m().def(wire, "Wire(" + data.name + ")");
      v.seq.push_back(sig(wire));
    }
    return v;
  }
  r = {c};
  if (r.take("Cat")) {
    auto a = split(r.need("("));
    r.done();
    return op(sc,
              "cat(" + expr(a.at(0)).signal() + ", " + expr(a.at(1)).signal() +
                  ")",
              bind);
  }
  if (find(c, "map") < c.size())
    return mapped(c, sc, bind);
  return expr(c, sc, bind);
}
void Unit::run(Code c) {
  while (!c.empty()) {
    auto s = statement(c);
    // Continue a multiline chained when, map or host collection concat.
    while (!c.empty() && (c[0].text == "{" || c[0].text == "." ||
                          s.back().text == "++" || s.back().text == "if")) {
      auto more = statement(c);
      s = Code(s.data(), s.size() + more.size());
    }
    try {
      exec(s);
    } catch (const std::exception &err) {
      reject("line " + to_string(s[0].line) + ": " + err.what());
    }
  }
}
void Unit::exec(Code c) {
  Reader r{c};
  auto line = c[0].line;
  if (r.take("when")) {
    conditional(r);
    r.done();
    return;
  }
  if (r.take("if")) {
    auto pred = r.need("(");
    auto splitAt = find(pred, "||");
    bool cond =
        expr(pred.first(splitAt)).integer() ||
        (splitAt < pred.size() && expr(pred.subspan(splitAt + 1)).integer());
    auto yes = r.need("{");
    if (cond)
      run(yes);
    if (r.take("else")) {
      if (r.is("if")) {
        if (!cond)
          exec(r.code);
        return;
      }
      auto no = r.need("{");
      if (!cond)
        run(no);
    }
    r.done();
    return;
  }
  if (r.take("for")) {
    Reader g{r.need("(")};
    auto key = g.next().text;
    g.need("<-");
    Val vals(Val::List);
    auto i = find(g.code, "to");
    if (i != g.code.size()) {
      int start = expr(g.code.first(i)).count();
      auto end = g.code.subspan(i + 1);
      int stop = expr(end.first(find(end, "by"))).count();
      Reader step{end.subspan(find(end, "by"))};
      step.need("by");
      step.need("1");
      step.done();
      for (int n = start; n <= stop; ++n)
        vals.seq.emplace_back(n);
    } else
      vals = expr(g.code);
    auto body = r.need("{");
    r.done();
    auto old = env.extract(key);
    for (auto &v : vals.seq) {
      env[key] = v;
      run(body);
    }
    env.erase(key);
    env.insert(std::move(old));
    return;
  }
  if (r.take("assert")) {
    auto args = r.need("(");
    r.done();
    auto parts = split(args);
    auto pos = find(parts[0], "<=");
    vector<Node> pred;
    if (pos < parts[0].size()) {
      auto a = eval(parts[0].first(pos)), b = expr(parts[0].subspan(pos + 1));
      env["predicate"] = op("", "leq(" + a.signal() + ", " + b.signal() + ")");
      pred.push_back({"predicate", line, {}});
      pred.insert(pred.end(), args.begin() + parts[0].size(), args.end());
      args = pred;
    }
    auto start = m().cls.body.size();
    assertion(args, line);
    for (; start < m().cls.body.size(); ++start) {
      auto &s = m().cls.body[start];
      auto p = s.find("regfile.scala");
      if (p == string::npos)
        continue;
      s.replace(p, 13, file);
      for (auto i = s.find('"', p); i < s.size() - 2; i = s.find('"', i + 2))
        s.insert(i, "\\");
    }
    return;
  }
  if (r.take("require")) {
    auto args = r.need("(");
    r.done();
    auto pos = find(args, "<=");
    bool ok = pos == args.size() ? bool(expr(args).integer())
                                 : expr(args.first(pos)).integer() <=
                                       expr(args.subspan(pos + 1)).integer();
    if (!ok)
      reject("issue require failed");
    return;
  }
  if (r.take("def")) {
    r.need("SaturatingCounterOH");
    r.need("(");
    r.need(":");
    r.need("UInt");
    r.need("=");
    counter = r.need("{");
    r.done();
    return;
  }
  if (r.take("val") || r.take("var")) {
    auto key = r.next().text;
    r.need("=");
    env[key] =
        eval(r.code, key, context.empty() ? key : flat(context) + "_" + key);
    return;
  }
  auto pos = find(c, ":=");
  if (pos < c.size()) {
    auto dst = expr(c.first(pos)).signal();
    auto scope = dst.starts_with("_WIRE") || dst == "is_available" ? "" : dst;
    auto src = eval(c.subspan(pos + 1), scope).signal();
    if (dst.ends_with(".in_uop.bits"))
      m().connect("MicroOp", dst, src);
    else if (dst.ends_with(".wakeup_ports")) {
      for (int i = 0; i < get("numWakeupPorts"); ++i)
        m().connect("IssueValid_Wakeup", index(dst, i), index(src, i));
    } else if (dst.ends_with(".pred_wakeup_port")) {
      for (string field : {".bits", ".valid"})
        m().assign(dst + field, src + field);
    } else if (dst.ends_with(".brupdate"))
      m().connect("BrUpdateInfo", dst, src);
    else if (src == "DontCare" && dst.ends_with(".bits"))
      m().emit("invalidate(MicroOp, " + dst + ")");
    else
      m().assign(dst, src);
    return;
  }
  if (find(c, "=") < c.size()) {
    auto &dst = env.at(r.next().text);
    Val *value = &dst;
    while (r.is("("))
      value = &value->seq.at(expr(r.need("(")).count());
    r.need("=");
    *value = expr(r.code);
    return;
  }
  if (find(c, "map") < c.size()) {
    eval(c);
    return;
  }
  reject("unknown issue statement at " + to_string(line));
}
const string queueName = "IssueUnitCollapsing", slotName = "IssueSlot";
} // namespace
void collapsingClasses(std::set<string> &out, const Boundary &) {
  for (int i = 1; i <= 4; i++) {
    out.insert(elab::variant(queueName, i));
    if (i <= 3)
      out.insert(elab::variant(slotName, i));
  }
}
void buildCollapsing(Program &p, const Tree &t, const Boundary &,
                     const Value &tile) {
  using namespace elab;
  // The mask and age helpers below are intrinsics. Guard their definitions
  // before lowering uses so edits cannot silently change their meaning.
  Scala util(readSource(t.boom / "util/util.scala"));
  util.seek("object IsKilledByBranch { def apply(brupdate: BrUpdateInfo, "
            "flush: Bool, uop: MicroOp): Bool = { return apply(brupdate, "
            "flush, uop.br_mask) }");
  util.expect(
      "def apply(brupdate: BrUpdateInfo, flush: Bool, uop_mask: UInt): Bool = "
      "{ return maskMatch(brupdate.b1.mispredict_mask, uop_mask) || flush }");
  util.seek(
      "object GetNewBrMask { def apply(brupdate: BrUpdateInfo, uop: MicroOp): "
      "UInt = { return uop.br_mask & ~brupdate.b1.resolve_mask }");
  util.seek("object UpdateBrMask { def apply(brupdate: BrUpdateInfo, uop: "
            "MicroOp): MicroOp = { val out = WireInit(uop) out.br_mask := "
            "GetNewBrMask(brupdate, uop) out }");
  util.seek("object maskMatch { def apply(msk1: UInt, msk2: UInt): Bool = "
            "(msk1 & msk2) =/= 0.U }");
  util.seek("object IsOlder { def apply(i0: UInt, i1: UInt, head: UInt) = ((i0 "
            "< i1) ^ (i0 < head) ^ (i1 < head)) }");
  auto dir = t.boom / "exu/issue-units";
  Scala fpSelect(readSource(t.boom / "exu/fp-pipeline.scala"));
  fpSelect.seek(
      "val issue_unit = IssueUnit(fpIssueParams,numWakeupPorts,false,false)");
  Scala intSelect(readSource(t.boom / "exu/core.scala"));
  intSelect.seek(
      "val mem_iss_unit = IssueUnit(memIssueParam,numIntWakeups,false,false)");
  intSelect.seek(
      "val unq_iss_unit = IssueUnit(unqIssueParam,numIntWakeups,false,false)");
  Factory slots(p, dir / "issue-slot.scala"),
      queues(p, dir / "issue-unit-age-ordered.scala");
  Source base(dir / "issue-unit.scala"),
      constants(t.boom / "common/consts.scala"),
      uop(t.boom / "common/micro-op.scala");
  auto &core = tile.at("core");
  Env vars;
  for (string name : {"enableConservativeSNI", "enableSFBOpt"})
    vars[name] = int(core.at(name).asBool());
  vars["coreWidth"] = core.at("decodeWidth").asInt();
  vars["lsuWidth"] = core.at("lsuWidth").asInt();
  vars["ftqSz"] = core.at("ftq").at("nEntries").asInt();
  vars["xLen"] = core.at("xLen").asInt();
  int w = vars.at("coreWidth").count();
  if (!w)
    reject("zero core width");
  vars["robAddrSz"] = width(core.at("numRobEntries").asInt() / w) + width(w);
  auto constBody = classBody(constants.root, "ScalarOpConstants");
  Eval eval(slots, vars);
  for (string k : {"IS_N",   "RT_FIX", "RT_FLT", "RT_X",    "IQ_ALU",  "IQ_MEM",
                   "IQ_FP",  "IQ_UNQ", "FC_SZ",  "FC_AGEN", "FC_DGEN", "FC_MUL",
                   "FC_DIV", "FC_I2F", "B_NE",   "B_EQ",    "B_GE",    "B_GEU",
                   "B_LT",   "B_LTU",  "B_J",    "B_JR"})
    vars[k] = eval.expr(definition(constBody, k));
  std::map<int, Val> params;
  for (auto &q : core.at("issueParams").items) {
    Val item(Val::Product, "IssueParams");
    for (string field : {"numEntries", "numSlowEntries", "dispatchWidth",
                         "issueWidth", "iqType"})
      item.fields[field] = q.at(field).asInt();
    if (q.at("useMatrixIssue").asBool())
      reject("matrix issue queue not supported");
    item.fields["useFullIssueSel"] = int(q.at("useFullIssueSel").asBool());
    params[q.at("iqType").asInt()] = item;
  }
  vars["aluWidth"] =
      params.at(vars.at("IQ_ALU").integer()).fields.at("issueWidth");
  vars["fpIssueParams"] = params.at(vars.at("IQ_FP").integer());
  Source cpu(t.boom / "exu/core.scala"), fp(t.boom / "exu/fp-pipeline.scala");
  Eval outer(slots, vars);
  auto fpBody = classBody(fp.root, "FpPipeline");
  outer.env["numLlPorts"] = outer.expr(definition(fpBody, "numLlPorts"));
  auto fpWake = outer.expr(definition(fpBody, "numWakeupPorts"));
  auto intWake =
      outer.expr(definition(classBody(cpu.root, "BoomCore"), "numIntWakeups"));
  auto micro = classBody(uop.root, "MicroOp");
  for (int i = 1; i <= 4; ++i) {
    auto iq =
        vars.at(vector<string>{"IQ_FP", "IQ_MEM", "IQ_UNQ", "IQ_ALU"}.at(i - 1))
            .integer();
    auto arg = params.at(iq);
    // The banked ALU dispatches one lane to each collapsing queue.
    if (i == 4)
      arg.fields.at("issueWidth") = 1;
    vars["params"] = arg;
    vars["numWakeupPorts"] = i == 1 ? fpWake : intWake;
    vars["isMem"] = int(i == 2);
    vars["isFp"] = int(i == 1);
    auto slotId = variant(slotName, std::min(i, 3));
    if (i <= 3) {
      Unit e(slots, vars, true, micro);
      e.interface(classBody(slots.source.root, "IssueSlotIO"),
                  slotId + "_Ports");
      Module module(p, slotId, slotName, "io", slotId + "_Ports");
      e.module = &module;
      auto body = classBody(slots.source.root, slotName);
      Reader decl{statement(body)};
      decl.need("val");
      decl.need("io");
      decl.need("=");
      decl.need("IO");
      Reader io{decl.need("(")};
      decl.done();
      io.need("new");
      io.need("IssueSlotIO");
      auto n = e.expr(io.need("(")).count();
      io.done();
      if (n != e.get("numWakeupPorts"))
        reject("mismatched slot wakeup interface");
      e.run(body);
    }
    {
      auto id = variant(queueName, i);
      Unit e(queues, vars, false, micro);
      auto parent = classBody(base.root, "IssueUnit");
      for (string name :
           {"numIssueSlots", "dispatchWidth", "issueWidth", "iqType"})
        e.env[name] = e.expr(definition(parent, name));
      Reader io{definition(parent, "io")};
      io.need("IO");
      Reader decl{io.need("(")};
      decl.need("new");
      decl.need("Bundle");
      e.interface(decl.need("{"), id + "_Ports");
      Module module(p, id, queueName, "io", id + "_Ports");
      e.module = &module;
      e.slotIO = slotId + "_Ports";
      e.link = [&](const string &name, const vector<Val> &args) {
        if (name != "IssueSlot" || args.size() != 3 ||
            args[0].integer() != e.get("numWakeupPorts") ||
            args[1].integer() != e.get("isMem") ||
            args[2].integer() != e.get("isFp"))
          reject("incompatible IssueSlot");
        return slotId;
      };
      e.run(classBody(queues.source.root, queueName));
    }
  }
}
} // namespace native::upstream
