#include "generic.h"
#include "../meta/scala.h"

namespace native {
namespace {
using program_detail::field;
using program_detail::word;
using std::string;
using std::string_view;
using std::vector;
using upstream::Scala;

// The module inside a generic Scala def may refer back to its argument via
// chiselTypeOf and string interpolation. Check both sides of the wrapper too,
// to avoid accepting a generator with a different calling convention.
struct ModuleFactory {
  string prefix, suffix, input, output;
  vector<std::pair<string, bool>> fields;
  explicit ModuleFactory(Scala &s, string_view method) {
    s.seek("def " + string(method) + "[");
    auto t = s.id();
    s.expect("<: Data](");
    auto arg = s.id();
    s.expect(": " + t + "): " + t + " = { val");
    auto local = s.id();
    s.expect("= Module(new Module { val io = IO(new Bundle {");
    while (s.take("val")) {
      auto name = s.id();
      s.expect("=");
      bool flip = s.take("Input");
      if (!flip)
        s.expect("Output");
      s.expect("(chiselTypeOf(" + arg + "))");
      auto &id = flip ? input : output;
      if (!id.empty())
        s.fail("expected one input and one output");
      id = name;
      fields.emplace_back(name, flip);
    }
    if (input.empty() || output.empty() || input == output)
      s.fail("invalid generic module interface");
    s.expect("}) io." + output + " := io." + input +
             " override def desiredName = s");
    string interpolation = s.next();
    string tag = "${" + arg + ".typeName}";
    auto at = interpolation.find(tag);
    if (at == string::npos || !interpolation.starts_with('"') ||
        !interpolation.ends_with('"'))
      s.fail("expected a module name using the type parameter");
    prefix = interpolation.substr(1, at - 1);
    suffix = interpolation.substr(at + tag.size(),
                                  interpolation.size() - at - tag.size() - 1);
    s.expect("}) " + local + ".io." + input + " := " + arg + " " + local +
             ".io." + output + " }");
  }

  Class apply(const Program &program, string_view parameter) const {
    auto type = parseType(parameter, program.bundles);
    auto id = parameter == "U"   ? "UInt"
              : parameter == "S" ? "SInt"
                                 : string(parameter);
    Class c;
    c.base = c.name = program_detail::name(prefix + id + suffix);
    c.ports = word(3) + field("clock", false) + char(3) +
              field("reset", false) + char(4) + field("io", true) + char(6) +
              word(fields.size());
    for (const auto &[name, flip] : fields)
      c.ports += field(name, flip) + type.encoded;
    c.body.push_back("io." + output + " := io." + input);
    return c;
  }
};

string unquote(Scala &s, const string &v) {
  if (v.size() < 2 || !v.starts_with('"') || !v.ends_with('"') ||
      v.find('\\') != string::npos)
    s.fail("expected simple string literal");
  return v.substr(1, v.size() - 2);
}

string quote(string_view text) {
  string result = "\"";
  for (char c : text) {
    if (c == '\n')
      result += "\\n";
    else if (c == '\r')
      result += "\\r";
    else if (c == '\t')
      result += "\\t";
    else {
      if (c == '\\' || c == '"')
        result += '\\';
      result += c;
    }
  }
  return result + '"';
}
} // namespace

void appendBlackBoxResource(Program &p, string_view name,
                            string_view resource) {
  if (p.annotations.empty() || p.annotations.back() != ']')
    throw std::runtime_error("expected annotations array");
  p.annotations.pop_back();
  if (p.annotations != "[")
    p.annotations += ",";
  p.annotations +=
      R"({"class":"firrtl.transforms.BlackBoxInlineAnno","target":)" +
      quote(p.top + "." + string(name)) + R"(,"name":)" +
      quote(string(name) + ".v") + R"(,"text":)" + quote(resource) + "}]";
}
Class compileGenericModule(const Program &program, string_view source,
                           string_view method, string_view parameter) {
  Scala s(source);
  return ModuleFactory(s, method).apply(program, parameter);
}

vector<Class> compileBarriers(const Program &program, string_view source) {
  Scala s(source);
  ModuleFactory factory(s, "OptimizationBarrier");
  // The existing generator call sites supply instantiated type names. Gather
  // these from the callers, never from a pre-existing barrier definition.
  std::set<string> keys;
  const string marker = " = Module(OptimizationBarrier_";
  for (const auto &[_, cls] : program.classes) {
    for (const auto &line : cls.body) {
      auto at = line.find(marker);
      if (at == string::npos || !line.ends_with(')'))
        continue;
      auto begin = at + marker.size();
      keys.insert(line.substr(begin, line.size() - 1 - begin));
    }
  }
  vector<Class> modules;
  for (const auto &key : keys) {
    auto cls = factory.apply(program, key == "UInt" ? "U" : key);
    if (cls.name != "OptimizationBarrier_" + key)
      s.fail("barrier name no longer matches caller");
    modules.push_back(std::move(cls));
  }
  return modules;
}

Class compilePlusArg(const Program &program, string_view plusArgSource,
                     string_view coreSource, string_view resource,
                     int *timeoutWidth) {
  bool timeout = timeoutWidth != nullptr;
  // Resolve positional and named call arguments against the defaults in
  // Scala's apply method. Preserve strings with quotes while lowering them.
  Scala wrapper(plusArgSource), caller(coreSource), box(plusArgSource);
  wrapper.seek(timeout ? "def timeout(" : "object PlusArg { def apply(");
  std::map<string, string> values;
  vector<string> formals;
  do {
    auto key = wrapper.id();
    wrapper.expect(":");
    auto type = wrapper.id();
    if (type != "String" && type != "BigInt" && type != "Int")
      wrapper.fail("unsupported PlusArg parameter");
    formals.push_back(key);
    if (wrapper.take("="))
      values[key] = wrapper.next();
  } while (wrapper.take(","));
  wrapper.expect(timeout ? ")(count: UInt): Unit" : "): UInt");
  wrapper.expect("= { PlusArgArtefacts.append(name, Some(default), "
                 "docstring) Module(new");
  auto name = wrapper.id();
  wrapper.expect("(name +");
  auto suffix = unquote(wrapper, wrapper.next());
  if (timeout) {
    wrapper.expect(",default,docstring,width)).io.count := count }");
    wrapper = Scala(plusArgSource);
    wrapper.seek("class " + name + "(");
    wrapper.seek("val max = Module(new");
    name = wrapper.id();
    wrapper.expect("(format,default,docstring,width)).io.out");
  } else
    wrapper.expect(", default, docstring, width)).io.out }");
  caller.seek(timeout ? "PlusArg.timeout(" : "PlusArg(");
  size_t index = 0;
  bool named = false;
  std::set<string> bound;
  do {
    auto arg = caller.next();
    string key;
    if (caller.take("=")) {
      named = true;
      key = arg;
      arg = caller.next();
      if (std::find(formals.begin(), formals.end(), key) == formals.end())
        caller.fail("unknown PlusArg argument");
    } else {
      if (named || index >= formals.size())
        caller.fail("invalid positional argument");
      key = formals[index++];
    }
    if (!bound.insert(key).second)
      caller.fail("duplicate PlusArg argument");
    values[key] = arg;
  } while (caller.take(","));
  caller.expect(")");
  if (!values.contains("name"))
    caller.fail("missing PlusArg name");
  values["format"] = quote(unquote(caller, values.at("name")) + suffix);

  box.seek("class " + name +
           "(val format: String, val default: BigInt, val docstring: String, "
           "val width: Int) extends BlackBox(Map(");
  std::map<string, string> params;
  do {
    auto key = program_detail::name(unquote(box, box.next()));
    box.expect("->");
    auto convert = box.id();
    box.expect("(");
    auto expr = box.id();
    box.expect(")");
    if (!values.contains(expr))
      box.fail("unknown BlackBox expression");
    auto value = values.at(expr);
    if (convert == "StringParam")
      unquote(box, value);
    else if (convert == "IntParam")
      program_detail::integer(value);
    else
      box.fail("unsupported BlackBox parameter");
    if (!params.emplace(key, value).second)
      box.fail("duplicate BlackBox parameter");
  } while (box.take(","));
  box.expect(")) with HasBlackBoxResource { val io = IO(new Bundle { val");
  auto output = box.id();
  box.expect("= Output(UInt(width.W)) }) addResource(");
  auto path = unquote(box, box.next());
  box.expect(") }");
  if (!path.starts_with("/vsrc/") || resource.empty() ||
      program.annotations.find("\"name\":" + quote(path.substr(6)) +
                               ",\"text\":" + quote(resource)) == string::npos)
    box.fail("BlackBox resource does not match the inline annotation");
  int width = program_detail::integer(values.at("width"));
  if (width < 1 || width > 65536)
    box.fail("invalid PlusArg width");
  if (timeout)
    *timeoutWidth = width;
  Class c;
  c.name = c.base = name;
  c.ports = word(1) + field(output, true) + char(1) + word(width);
  string def = "blackbox " + name + "(";
  for (const auto &[key, value] : params) {
    if (def.back() != '(')
      def += ", ";
    def += key + "=" + value;
  }
  c.body.push_back(def + ")");
  return c;
}
} // namespace native
