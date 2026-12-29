// Native Chisel compiler. Parse a class once, then instantiate its children
// in declaration order. Only the resulting per-build events cross into CIRCT.
#include "../meta/api.h"
#include "../meta/diplomacy.h"
#include "../meta/interpreter.h"
#ifdef FC_PRIVATE_SHUTTLE
#include "shuttle.h"
#endif
#include "library_ir.h"
#include "program.h"
#include "scala.h"
#include <algorithm>
#include <atomic>
#include <cctype>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <string_view>
#include <thread>
#include <vector>

namespace {
using namespace std;
using native::Class;
using native::Program;

[[noreturn]] void error(string s) { throw runtime_error(s); }

// FCB1 is also the output interface of the independent Scala implementation
// in DirectEvents.scala. Lengths and block sizes are big-endian.
struct Encoder {
  string data;
  void tag(int n) { data.push_back(static_cast<char>(n)); }
  void set(size_t at, size_t n) {
    if (n > UINT32_MAX)
      error("event stream exceeds 32-bit length");
    for (int i = 0; i < 4; ++i)
      data[at + i] = char(n >> (24 - 8 * i));
  }
  size_t count(size_t n = 0) {
    size_t at = data.size();
    data.resize(at + 4);
    set(at, n);
    return at;
  }
  void text(string_view s) {
    count(s.size());
    data += s;
  }
  void uintLiteral(string_view decimal, int width) {
    tag(5);
    count(width);
    text(decimal);
  }
};

struct Cursor {
  string_view s;
  void space() {
    while (s.starts_with(' '))
      s.remove_prefix(1);
  }
  bool take(string_view token) {
    space();
    if (!s.starts_with(token))
      return false;
    s.remove_prefix(token.size());
    space();
    return true;
  }
  void need(string_view token) {
    if (!take(token))
      error("expected " + string(token) + " before " + string(s));
  }
  void done() {
    space();
    if (!s.empty())
      error("unexpected trailing input " + string(s));
  }
  string_view word() {
    space();
    size_t n = 0;
    for (char c : s) {
      if (!isalnum(static_cast<unsigned char>(c)) && c != '_')
        break;
      ++n;
    }
    if (!n)
      error("expected name before " + string(s));
    auto w = s.substr(0, n);
    s.remove_prefix(n);
    return w;
  }
  int integer() {
    int val = 0;
    auto part = word();
    auto end = part.data() + part.size();
    auto result = from_chars(part.data(), end, val);
    if (result.ec != errc() || result.ptr != end)
      error("invalid integer " + string(part));
    return val;
  }
  string quoted() {
    space();
    if (!s.starts_with('"'))
      error("expected quoted text");
    s.remove_prefix(1);
    string str;
    while (!s.empty()) {
      char c = s.front();
      s.remove_prefix(1);
      if (c == '"')
        return str;
      if (c == '\\') {
        if (s.empty())
          break;
        c = s.front();
        s.remove_prefix(1);
        if (c == 'n')
          c = '\n';
        else if (c == 't')
          c = '\t';
        else if (c != '"' && c != '\\')
          error("unknown escape");
      }
      str += c;
    }
    error("unterminated text");
  }
  string_view argument() {
    int depth = 0;
    size_t n = 0;
    for (char c : s) {
      if (!depth && (c == ',' || c == ')'))
        break;
      depth += (c == '(') - (c == ')');
      ++n;
    }
    auto arg = s.substr(0, n);
    s.remove_prefix(n);
    return arg;
  }
  bool numeric() const {
    return !s.empty() && s.front() >= '0' && s.front() <= '9';
  }
};

// Chisel represents SInt literals by casting a bit pattern. This design
// includes signed 65-bit values. Never truncate them to machine integers.
string bits(string_view digits, bool neg, int width) {
  if (width < 1 || width > 127)
    error("unsupported SInt width");
  using Wide = unsigned __int128;
  Wide limit = Wide(1) << (width - 1);
  Wide n = 0;
  for (char c : digits) {
    if (c < '0' || c > '9' || n > limit / 10)
      error("invalid SInt");
    n = n * 10 + (c - '0');
  }
  if (n > limit || (!neg && n == limit))
    error("SInt overflow");
  if (neg && n)
    n = (limit << 1) - n;
  string str;
  do {
    str.push_back(char('0' + n % 10));
    n /= 10;
  } while (n);
  reverse(str.begin(), str.end());
  return str;
}

struct Definition : Encoder {
  // Each reference to a class becomes a new, uniquely named child on
  // instantiation. The offset points to the missing target name.
  vector<pair<size_t, string>> children;
  bool external = false;
};

struct Compiler {
  const Program &program;
  const Class &cls;
  Definition &out;
  size_t line = 0;

  void expression(Cursor &in, int depth = 0) {
    if (depth > 64)
      error("excessive expression nesting");
    if (in.take("(")) {
      bool neg = in.take("-");
      auto val = in.word();
      in.need(").S(");
      int width = in.integer();
      in.need(".W)");
      out.tag(8);
      out.text("asSInt");
      out.count(1);
      out.uintLiteral(bits(val, neg, width), width);
      out.count(0);
    } else if (in.numeric()) {
      auto val = in.word();
      in.need(".U(");
      int width = in.integer();
      in.need(".W)");
      out.uintLiteral(val, width);
    } else {
      // Subaccess events use prefix order. Write the base and successive
      // operands first, then prepend their tags once in reverse order.
      auto name = in.word();
      if (in.take("(")) {
        primitive(in, name, depth + 1);
        in.need(")");
        return;
      }
      auto start = out.data.size();
      out.tag(1);
      out.text(name);
      string tags;
      for (;;) {
        if (in.take(".")) {
          tags += char(2);
          out.text(in.word());
        } else if (in.take("[")) {
          if (in.numeric() &&
              in.s.find_first_not_of("0123456789") == in.s.find(']')) {
            tags += char(3);
            out.count(in.integer());
          } else {
            tags += char(4);
            expression(in, depth + 1);
          }
          in.need("]");
        } else
          break;
      }
      reverse(tags.begin(), tags.end());
      out.data.insert(start, tags);
    }
  }

  void primitive(Cursor &in, string_view op, int depth = 0) {
    if (op == "mux") {
      out.tag(7);
      expression(in, depth);
      in.need(",");
      expression(in, depth);
      in.need(",");
      expression(in, depth);
      return;
    }
    out.tag(8);
    out.text(op);
    size_t arity = out.count();
    int n = 0;
    bool constants = false;
    do {
      if (in.numeric() &&
          in.s.find_first_not_of("0123456789") != in.s.find('.')) {
        if (!constants) {
          out.set(arity, n);
          arity = out.count();
          n = 0;
          constants = true;
        }
        out.count(in.integer());
      } else {
        if (constants)
          error("operands must precede primitive parameters");
        expression(in, depth);
      }
      ++n;
    } while (in.take(","));
    out.set(arity, n);
    if (!constants)
      out.count(0);
  }

  void value(Cursor &in) {
    auto id = in.word();
    in.need("=");
    auto op = in.word();
    in.need("(");
    auto begin = [&](int kind) {
      out.tag(kind);
      out.text(id);
    };
    auto type = [&] {
      out.data += native::parseType(in.argument(), program.bundles).encoded;
    };
    auto operand = [&] {
      in.need(",");
      expression(in);
    };
    if (op == "Wire" || op == "Reg" || op == "RegInit") {
      begin(op == "Wire" ? 1 : op == "Reg" ? 2 : 3);
      type();
      if (op != "Wire")
        operand();
      if (op == "RegInit") {
        operand();
        operand();
      }
    } else if (op == "Module") {
      begin(4);
      out.children.emplace_back(out.data.size(), string(in.word()));
    } else if (op == "Mem" || op == "SyncReadMem") {
      begin(9);
      int size = in.integer();
      in.need(",");
      type();
      out.count(size);
      out.tag(op == "SyncReadMem");
      out.tag(0);
    } else if (op == "memPort") {
      begin(10);
      out.text(in.word());
      in.need(",");
      auto dir = in.word();
      if (dir == "infer")
        out.tag(0);
      else if (dir == "read")
        out.tag(1);
      else if (dir == "write")
        out.tag(2);
      else if (dir == "rdwr")
        out.tag(3);
      else
        error("unknown memory direction");
      operand();
      operand();
    } else if (op == "assert") {
      begin(13);
      out.text(op);
      expression(in);
      operand();
      out.uintLiteral("1", 1);
      in.need(",");
      out.text(in.quoted());
    } else if (op == "printf") {
      begin(11);
      expression(in);
      out.uintLiteral("1", 1);
      in.need(",");
      out.text(in.quoted());
      size_t arity = out.count();
      int n = 0;
      while (in.take(",")) {
        expression(in);
        ++n;
      }
      out.set(arity, n);
    } else {
      begin(5);
      primitive(in, op);
    }
    in.need(")");
  }

  int aggregate(Cursor &in, bool invalid) {
    const auto &fields = program.bundles.at(string(in.word())).leaves;
    in.need(",");
    string dst(in.argument()), src;
    if (!invalid) {
      in.need(",");
      src = in.argument();
    }
    in.need(")");
    for (const auto &[path, flip] : fields) {
      auto ref = [&](const string &base) {
        string name = base + path;
        Cursor c{name};
        expression(c);
        c.done();
      };
      out.tag(invalid ? 7 : 6);
      ref(flip && !invalid ? src : dst);
      if (!invalid)
        ref(flip ? dst : src);
    }
    if (fields.empty())
      error("empty bulk connect");
    return int(fields.size());
  }

  void statements(int depth = 0) {
    if (depth > 128)
      error("excessive when nesting");
    auto at = depth ? out.count() : 0;
    int count = 0;
    for (; line < cls.body.size(); ++line) {
      Cursor in{cls.body[line]};
      if (in.s.starts_with("}"))
        break;
      ++count;
      if (in.take("val "))
        value(in);
      else if (in.take("when (")) {
        out.tag(8);
        expression(in);
        in.need(") {");
        ++line;
        statements(depth + 1);
        if (cls.body.at(line) == "} else {") {
          ++line;
          statements(depth + 1);
        } else
          out.count(0);
        if (cls.body.at(line) != "}")
          error("unclosed when");
      } else if (in.s.starts_with("connect(") ||
                 in.s.starts_with("invalidate(")) {
        bool invalid = in.word() == "invalidate";
        in.need("(");
        // Branch sizes count Chisel statements, including every leaf connect.
        count += aggregate(in, invalid) - 1;
      } else {
        bool invalid = in.s.ends_with(" := DontCare");
        out.tag(invalid ? 7 : 6);
        expression(in);
        in.need(":=");
        if (invalid)
          in.need("DontCare");
        else
          expression(in);
      }
      in.done();
    }
    if (depth)
      out.set(at, count);
    else if (line != cls.body.size())
      error("unexpected end of block");
  }

  void compile() {
    try {
      if (!cls.scala.empty()) {
        auto record = native::compileScala(cls.scala, cls.name, cls.params);
        // The Scala subset produces a complete module. Strip its header so
        // another instance can be assigned a fresh name by the same allocator.
        out.data = record.substr(5 + cls.name.size());
        if (cls.name == program.top) {
          // A standalone Chisel top must have a concrete synchronous reset.
          using namespace native::program_detail;
          auto header =
              word(3) + field("clock", false) + char(3) + field("reset", false);
          if (!out.data.starts_with(header + char(4)))
            error("expected abstract module reset");
          out.data.replace(header.size(), 1, string(1, char(1)) + word(1));
        }
      } else if (cls.body.size() == 1 && cls.body[0].starts_with("blackbox ")) {
        Cursor in{cls.body[0]};
        out.external = true;
        in.need("blackbox ");
        out.text(in.word());
        in.need("(");
        auto at = out.count();
        int n = 0;
        do {
          ++n;
          out.text(in.word());
          in.need("=");
          if (in.numeric()) {
            out.tag(1);
            out.text(in.word());
          } else {
            out.tag(2);
            out.text(in.quoted());
          }
        } while (in.take(","));
        out.set(at, n);
        in.need(")");
        in.done();
      } else
        statements();
    } catch (const exception &e) {
      error(cls.name + " at " +
            (line < cls.body.size() ? cls.body[line] : "end") + ": " +
            e.what());
    }
  }
};

struct Design {
  const Program &program;
  map<string, Definition> defs;
  map<string, unsigned> counts;
  set<string> stack;
  Encoder stream;

  explicit Design(const Program &p) : program(p) {}
  void compile() {
    // Parallelize independent class compilation. Never share symbol tables
    // or allocate instance names on worker threads.
    vector<pair<const Class *, Definition *>> work;
    for (const auto &[key, cls] : program.classes)
      work.emplace_back(&cls, &defs[key]);
    sort(work.begin(), work.end(), [](auto a, auto b) {
      return a.first->body.size() > b.first->body.size();
    });
    atomic<size_t> next(0);
    vector<exception_ptr> errors(work.size());
    vector<thread> threads;
    for (unsigned j = 0; j < 8; ++j)
      threads.emplace_back([&] {
        for (size_t i; (i = next++) < work.size();) {
          try {
            Compiler{program, *work[i].first, *work[i].second}.compile();
          } catch (...) {
            errors[i] = current_exception();
          }
        }
      });
    for (auto &t : threads)
      t.join();
    for (auto &e : errors)
      if (e)
        rethrow_exception(e);
    stream.data.reserve(64 << 20);
    stream.data += "FCB1";
    stream.text(program.top);
    stream.text(annotations());
    auto at = stream.count();
    if (instantiate(program.top) != program.top)
      error("top name mismatch");
    stream.set(at, instances);
  }
  string annotations() const {
    if (program.directives.empty())
      return program.annotations;
    if (program.annotations != "[]")
      error("conflicting annotation sources");
    string out = "[";
    auto add = [&](const string &s) {
      if (out.size() > 1)
        out += ',';
      out += s;
    };
    // Annotation order follows elaboration rather than module-definition
    // order. Reserve the target's name on entry and resolve its suffix with
    // the same postorder traversal as instantiate().
    map<string, unsigned> counts;
    vector<pair<const Program::Directives *, string>> ordered;
    set<string> stack;
    unsigned visited = 0;
    auto visit = [&](auto &self, const string &key) -> void {
      if (stack.size() >= 256 || ++visited > 100000 ||
          !stack.insert(key).second)
        error("recursive or excessive module expansion");
      const auto &cls = program.classes.at(key);
      auto entry = program.directives.find(key);
      size_t slot = ordered.size();
      if (entry != program.directives.end())
        ordered.emplace_back(&entry->second, cls.base);
      for (auto &[_, child] : defs.at(key).children)
        self(self, child);
      unsigned idx = counts[cls.base]++;
      if (idx && entry != program.directives.end())
        ordered[slot].second += "_" + to_string(idx);
      stack.erase(key);
    };
    visit(visit, program.top);
    for (auto &[d, name] : ordered) {
      if (d->inlineModule)
        add(R"({"class":"firrtl.passes.InlineAnnotation","target":")" +
            program.top + "." + name + R"("})");
      for (auto &field : d->preserve) {
        if (field.find_first_not_of("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOP"
                                    "QRSTUVWXYZ0123456789_$[].") !=
            string::npos)
          error("invalid dontTouch target");
        add(R"({"class":"firrtl.transforms.DontTouchAnnotation","target":"~)" +
            program.top + "|" + name + ">" + field + R"("})");
      }
      if (!d->resource.empty())
        add(d->resource);
    }
    return out + "]";
  }
  size_t instances = 0;
  string instantiate(const string &key) {
    if (stack.size() >= 256 || instances >= 100000)
      error("excessive module expansion");
    if (!stack.insert(key).second)
      error("recursive module " + key);
    if (!defs.contains(key))
      error("undeclared module " + key);
    const auto &def = defs.at(key);
    const auto &cls = program.classes.at(key);
    vector<string> names;
    for (const auto &[_, name] : def.children)
      names.push_back(instantiate(name));
    stack.erase(key);
    unsigned idx = counts[cls.base]++;
    string name = cls.base;
    if (idx)
      name += "_" + to_string(idx);
    stream.tag(def.external ? 2 : 1);
    stream.text(name);
    ++instances;
    if (!cls.scala.empty())
      stream.data += def.data;
    else {
      stream.data += cls.ports;
      if (def.external)
        stream.data += def.data;
      else {
        auto at = stream.count();
        size_t start = 0;
        for (size_t i = 0; i < names.size(); ++i) {
          size_t pos = def.children[i].first;
          stream.data.append(def.data, start, pos - start);
          stream.text(names[i]);
          start = pos;
        }
        stream.data.append(def.data, start);
        stream.set(at, stream.data.size() - at - 4);
      }
    }
    return name;
  }
};
} // namespace

int main(int argc, char **argv) {
  try {
    if (argc < 2)
      error("missing source directory or command");
    if (string_view(argv[1]) == "--library") {
      if (argc < 5)
        error("usage: chisel --library artifact virtual-root command ...");
      native::loadUpstreamLibrary(argv[2], argv[3]);
      argc -= 3;
      argv += 3;
    }
    string_view mode = argv[1];
    Program program;
    string output;
    if (mode == "--compile-library") {
      if (argc < 4 || argc % 2)
        error("usage: chisel --compile-library root output [key path]...");
      map<string, filesystem::path> extra;
      for (int i = 4; i < argc; i += 2)
        if (!extra.emplace(argv[i], argv[i + 1]).second)
          error("duplicate library input");
      native::compileUpstreamLibrary(argv[2], argv[3], extra);
      return 0;
    } else if (mode == "--compile-module") {
      if (argc < 5)
        error("usage: chisel --compile-module output top source.scala...");
      vector<filesystem::path> files(argv + 4, argv + argc);
      native::upstream::compileModuleGenerator(files, argv[3], argv[2]);
      return 0;
    } else if (mode == "--inspect-module") {
      if (argc != 3)
        error("usage: chisel --inspect-module artifact");
      cout << native::upstream::moduleGeneratorSignature(argv[2]) << "\n";
      return 0;
#ifdef FC_PRIVATE_SHUTTLE
    } else if (mode == "--shuttle") {
      if (argc != 7)
        error("usage: chisel --shuttle sources nch-directory retireWidth "
              "report.json output.fcb");
      program = native::shuttle::build(
          argv[2], argv[3], native::program_detail::integer(argv[4]), argv[5]);
      output = argv[6];
#endif
    } else if (mode == "--config" || mode == "--inspect") {
      if (argc != 4)
        error("usage: chisel --config sources expression | --inspect sources "
              "design.scala");
      cout << (mode == "--config"
                   ? native::upstream::configure(argv[2], argv[3])
                   : native::upstream::inspect(argv[2], argv[3]))
           << "\n";
      return 0;
    } else if (mode == "--fabric" || mode == "--fabric-mmio") {
      int peripheral = 0;
      if (mode == "--fabric-mmio") {
        if (argc < 6)
          error("expected a 4 KiB peripheral base address");
        peripheral = native::program_detail::integer(argv[2]);
        if (peripheral < 0x10000000 || (peripheral & 4095))
          error("peripheral must be page-aligned in [0x10000000, 0x80000000)");
        ++argv;
        --argc;
      }
      if (argc < 5 || argc > 68)
        error("usage: chisel --fabric fabric.scala memoryBytes sources...");
      auto number = [](const char *s) {
        return native::program_detail::integer(s);
      };
      using namespace native::diplomacy;
      auto bytes = number(argv[3]);
      if (bytes < 64 || bytes > (1 << 30) || (bytes & (bytes - 1)))
        error("memory size must be a power of two in [64, 1GiB]");
      Graph graph;
      string scala = "val clients = Seq(";
      bool coherent = false;
      for (int i = 4; i < argc; ++i) {
        // A hart's identity is independent of the crossbar binding order.
        string_view arg = argv[i];
        int id = i - 4;
        if (size_t colon = arg.find(':'); colon != string_view::npos) {
          id = native::program_detail::integer(arg.substr(0, colon));
          if (id < 0 || id >= argc - 4)
            error("invalid fabric hart ID");
          arg.remove_prefix(colon + 1);
        }
        auto name = "tile" + to_string(id);
        size_t colon = arg.find(':');
        int count = native::program_detail::integer(arg.substr(0, colon));
        if (count < 1 || count > 16)
          error("invalid tile source limit");
        Client client{unsigned(count)};
        if (colon == string_view::npos) {
          // Unqualified upstream ports retain the legacy inference rule.
          client.probeBytes = count > 1 ? 64 : 0;
        } else {
          arg.remove_prefix(colon + 1);
          if (arg == "ul") {
            if (count != 1)
              error("uncached CPU adapter requires one source ID");
            client.wordBytes = 4;
          } else if (arg.starts_with("tlc:")) {
            client.protocol = Protocol::TLC;
            client.probeBytes = 64;
            client.probeSource = native::program_detail::integer(arg.substr(4));
          } else if (arg.starts_with("axi4:") || arg.starts_with("axi4wt:")) {
            bool wt = arg.starts_with("axi4wt:");
            client.protocol = wt ? Protocol::AXI4WT : Protocol::AXI4;
            client.wordBytes = 8;
            client.idBits = native::program_detail::integer(arg.substr(wt ? 7 : 5));
          } else
            error("unknown fabric adapter protocol");
        }
        coherent |= client.probeBytes != 0 || client.protocol == Protocol::AXI4WT;
        graph.client(name, {client});
        if (i != 4)
          scala += ", ";
        scala += name;
      }
      Transfer block = coherent ? Transfer{64, 64} : Transfer{};
      Transfer access{1, 64}, mmio{1, 16};
      Boundary bus;
      bus.regions = {
          {0x80000000, unsigned(bytes - 1), coherent ? "TRACKED" : "UNCACHED",
           true, block, block, access, access, access, -1},
          {0x10000, 0xffff, "UNCACHED", true, {}, {}, access, {}, {}, 0},
          {0x2000000, 0xffff, "UNCACHED", false, {}, {}, mmio, mmio, mmio, 0},
          {0xc000000, 0x3ffffff, "UNCACHED", false, {}, {}, mmio, mmio, mmio, 0}};
      if (peripheral)
        bus.regions.push_back({unsigned(peripheral), 0xfff, "UNCACHED", false,
                               {}, {}, mmio, mmio, mmio, 0});
      graph.manager("manager", {{bus.regions, 16, coherent ? 16u : 0u, 1}});
      elaborate(graph, scala + ")\n" + native::program_detail::read(argv[2]));
      bus.edges = graph.resolve();
      if (bus.edges.size() != size_t(argc - 3) ||
          bus.edges.back().sink != "manager")
        error("unsupported platform graph shape");
      static_cast<Bundle &>(bus) = bus.edges.back();
      cout << bus.json() << "\n";
      return 0;
    } else if (mode == "--hybrid" || mode == "--system-tile" ||
               mode == "--product-tile") {
      bool product = mode == "--product-tile";
      bool system = mode != "--hybrid";
      if (argc != (product ? 9 : system ? 8 : 7))
        error("usage: chisel --hybrid sources design.scala spec report "
              "output.fcb | --system-tile ... count | --product-tile ... count config");
      int tiles = system ? native::program_detail::integer(argv[7]) : 64;
      if (product && !*argv[8])
        error("empty CDE configuration");
      program = native::upstream::hybrid(argv[2], argv[3], argv[4], argv[5],
                                        tiles, product ? argv[8] : "");
      output = argv[6];
    } else if (mode == "--module" || mode == "--generate" || mode == "--run-module") {
      bool compiled = mode == "--run-module";
      if (argc < (compiled ? 4 : 5))
        error("usage: chisel --generate output.fcb class file.scala... "
              "[param=integer ...] | --run-module output.fcb artifact [param=integer ...]");
      output = argv[2];
      vector<filesystem::path> files;
      map<string, int> params;
      map<string, vector<int64_t>> sequences;
      for (int i = 4; i < argc; ++i) {
        string_view arg = argv[i];
        if (mode != "--module" && arg.starts_with("--sequence=")) {
          auto [field, path] = native::program_detail::split(arg.substr(11), "=");
          string key = native::program_detail::name(field);
          auto data = native::program_detail::read(path);
          if (data.size() % 4 || data.size() > 65536 * 4 ||
              sequences.contains(key) || params.contains(key))
            error("invalid or duplicate little-endian word sequence " + key);
          auto &words = sequences[key];
          for (size_t i = 0; i < data.size(); i += 4) {
            int64_t value = 0;
            for (unsigned j = 0; j < 4; ++j)
              value |= int64_t(uint8_t(data[i+j])) << (8*j);
            words.push_back(value);
          }
          continue;
        }
        if (!compiled && arg.ends_with(".scala")) {
          files.emplace_back(arg);
          continue;
        }
        auto [key, value] = native::program_detail::split(arg, "=");
        if (key.empty() || sequences.contains(string(key)) ||
            !params.emplace(string(key), native::program_detail::integer(value))
                 .second)
          error("empty or duplicate parameter " + string(key));
      }
      if (!compiled && files.empty())
        error("expected at least one .scala file");
      if (compiled) {
        program = native::upstream::runModuleGenerator(argv[3], params, sequences);
      } else if (mode == "--generate") {
        program = native::upstream::interpret(files, argv[3], params, sequences);
      } else {
        auto top = native::program_detail::name(argv[3]);
        program.top = top;
        program.annotations = "[]";
        auto &cls = program.classes[top];
        cls.base = cls.name = top;
        for (auto &[key, value] : params)
          cls.params[native::program_detail::name(key)] = value;
        for (auto &path : files)
          cls.scala += native::program_detail::read(path) + "\n";
      }
    } else {
      if (argc != 3)
        error("usage: chisel source-directory output.fcb");
      program = Program(argv[1]);
      output = argv[2];
    }
    Design design(program);
    design.compile();
    ofstream f(output, ios::binary);
    f.exceptions(ios::badbit | ios::failbit);
    f.write(design.stream.data.data(), design.stream.data.size());
    f.close();
    cout << program.classes.size() << " generator classes, " << design.instances
         << " module instances\n";
    return 0;
  } catch (const exception &e) {
    cerr << "native Chisel: " << e.what() << '\n';
    return 1;
  }
}
