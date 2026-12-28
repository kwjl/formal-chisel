#include "library.h"
#include "queue.h"
#include "width_eval.h"
#include <bit>

// Collect Chisel library applications. The enclosing BOOM/Rocket classes have
// linked bodies, so the generated names must satisfy their module references.
namespace native::upstream {
namespace {
unsigned decimal(Scala &s) {
  auto token = s.next();
  require(token.size() <= 5 &&
              token.find_first_not_of("0123456789") == string::npos,
          "expected a small nonnegative Int, got " + token);
  return std::stoul(token);
}

bool flag(Scala &s) {
  if (s.take("true"))
    return true;
  s.expect("false");
  return false;
}

unsigned logWidth(int count) {
  require(count > 0, "nonpositive generator cardinality");
  return std::bit_width(unsigned(count - 1));
}

} // namespace

// The Chisel library source defines both arbitration policy and IO shape.
void arbiters(Program &p, const Tree &tree, const vector<LinkedClass> &sites) {
  buildTemplates(p, tree.chisel / "util/Arbiter.scala", "Arbiter", sites);
}

void fibonacci(Program &p, const Tree &tree, const vector<LinkedClass> &sites) {
  const auto dir = tree.chisel / "util/random";
  const string name = "MaxPeriodFibonacciLFSR";
  buildTemplates(p, dir / "FibonacciLFSR.scala", name, sites,
                 {dir / "PRNG.scala", dir / "LFSR.scala"});
  for (const auto &site : sites)
    p.classes.at(site.key).base = name;
}

namespace {
unsigned tageTables(Scala &tage) {
  tage.seek(
      "case class BoomTageParams(tableInfo: Seq[Tuple3[Int,Int,Int]] = Seq(");
  unsigned count = 0;
  do {
    tage.expect("(");
    decimal(tage);
    tage.expect(",");
    decimal(tage);
    tage.expect(",");
    decimal(tage);
    tage.expect(")");
    ++count;
  } while (tage.take(","));
  tage.expect(")");
  tage.seek("val tageNTables = params.tableInfo.size");
  tage.seek("val alloc_lfsr = random.LFSR(tageNTables max");
  unsigned minimum = decimal(tage);
  tage.expect(")");
  return std::max(count, minimum);
}
} // namespace

namespace {
using namespace elab;

// Visit nested Module(...) expressions, including those in withReset and
// Seq.fill closures. One specialization can serve multiple instance sites.
void modules(Code code, const std::function<void(bool, vector<Code>)> &visit) {
  for (size_t i = 0; i < code.size(); ++i) {
    if (code[i].args.empty())
      continue;
    Reader call{code[i].args};
    if (i && code[i - 1].text == "Module" && call.take("new") &&
        (call.is("Arbiter") || call.is("Queue"))) {
      bool queue = call.next().text == "Queue";
      auto args = split(call.need("("));
      call.done();
      visit(queue, args);
    } else {
      modules(code[i].args, visit);
    }
  }
}

std::pair<string, string> data(Code arg, const Widths &env, const Boundary &b) {
  Reader r{arg};
  string name, payload;
  if (r.take("new")) {
    name = payload = r.next().text;
    if (r.is("(")) {
      auto args = r.next().args;
      if (name == "ExeUnitResp") {
        int w = evalWidth(args, env);
        if (w == env.at("xLen"))
          payload += "_2";
        else
          require(w == env.at("fLen") + 1,
                  "unlinked ExeUnitResp width " + to_string(w));
      } else if (!args.empty()) {
        Reader edge{args};
        edge.need("edge");
        edge.need(".");
        edge.need("bundle");
        edge.done();
        if (name == "TLBundleC")
          name += "_" + b.from("dcache.node").shortName();
        else
          require(name == "WritebackReq",
                  "unlinked edge-dependent type " + name);
      }
    }
  } else if (r.take("Bool")) {
    Reader{r.need("(")}.done();
    name = "Bool";
    payload = "U1";
  } else if (r.take("Valid")) {
    auto [type, key] = data(r.need("("), env, b);
    name = "Valid_" + type;
    payload = "Valid_" + key;
  } else {
    r.need("UInt");
    int width = evalWidth(r.need("("), env);
    require(width >= 0 && width <= 65536, "unsupported UInt width");
    name = "UInt" + to_string(width);
    payload = bits(width);
  }
  r.done();
  return {name, payload};
}
} // namespace

Library::Library(const Tree &tree, const Boundary &b, const Value &tile) {
  const auto &cfg = tile.at("dcache"), &core = tile.at("core");
  Scala tileSource(readSource(tree.boom / "common/tile.scala"));
  tileSource.seek("val ptwPorts = ListBuffer(");
  int ports = 0;
  do {
    tileSource.ref();
    ++ports;
  } while (tileSource.take(","));
  tileSource.expect(")");
  tileSource.seek("new PTW(ptwPorts.length)");
  bool v3 = tree.boom.filename() == "v3";
  Widths env{{"usingRoCC", false},
             {"usingFPU", core.at("fpu").type == "FPUParams"},
             {"n", ports},
             {"ftqSz", core.at("ftq").at("nEntries").asInt()},
             {"xLen", core.at("xLen").asInt()},
             {"fLen", core.at("fpu").at("fLen").asInt()},
             {"cfg.nMSHRs", cfg.at("nMSHRs").asInt()},
             {"nIOMSHRs", cfg.at("nMMIOs").asInt()}};
  if (!v3) {
    Scala exu(readSource(tree.boom / "exu/core.scala"));
    exu.seek("new UniqueExeUnit(hasCSR =");
    env["unq_exe_unit.hasCSR"] = flag(exu);
    exu.expect(",hasRocc = usingRoCC, hasMul = true, hasDiv =");
    env["unq_exe_unit.hasDiv"] = flag(exu);
    env["unq_exe_unit.hasRocc"] = false;
  }

  auto scan = [&](const fs::path &file, const string &parent) {
    Source source(file);
    modules(classBody(source.root, parent), [&](bool queue, vector<Code> args) {
      require(args.size() >= 2 && args.size() <= (queue ? 4 : 2),
              "unsupported library constructor in " + parent);
      auto [name, payload] = data(args[0], env, b);
      int n = evalWidth(args[1], env);
      require(n > 0 && n <= 65536, "unsupported library cardinality");
      auto base =
          string(queue ? "Queue" : "Arbiter") + to_string(n) + "_" + name;
      LinkedClass site{base, {payload, n}};
      if (queue) {
        std::map<string, int> flags;
        for (size_t i = 2; i < args.size(); ++i) {
          Reader option{args[i]};
          string param = i == 2 ? "pipe" : "flow";
          if (option.code.size() > 1 && option.code[1].text == "=") {
            param = option.next().text;
            option.need("=");
          }
          require((param == "pipe" || param == "flow") &&
                      !flags.contains(param),
                  "unsupported or duplicate Queue argument " + param);
          auto value = evalWidth(option.code, env);
          require(value == 0 || value == 1, "non-Boolean Queue option");
          flags[param] = value;
        }
        site.arguments.push_back(flags["pipe"]);
        site.arguments.push_back(flags["flow"]);
      }
      auto &family = queue ? queues : arbiters;
      for (int variant = 2;; ++variant) {
        auto [it, added] = family.try_emplace(site.key, site);
        if (added) {
          keys.insert(site.key);
          break;
        }
        if (it->second.arguments == site.arguments)
          break;
        site.key = base + "_Variant" + to_string(variant);
      }
    });
  };
  scan(tree.boom / "lsu/dcache.scala", "BoomNonBlockingDCacheModule");
  scan(tree.boom / "lsu/mshrs.scala", "BoomMSHRFile");
  scan(tree.boom / "lsu/lsu.scala", "LSU");
  scan(tree.boom / "ifu/frontend.scala", "BoomFrontendModule");
  // The v3 FP pipeline is instantiated before the integer writeback
  // arbiter. Preserve that order when naming the two ExeUnitResp widths.
  if (!v3)
    scan(tree.boom / "exu/core.scala", "BoomCore");
  scan(tree.boom / "exu/fp-pipeline.scala", "FpPipeline");
  if (v3)
    scan(tree.boom / "exu/core.scala", "BoomCore");
  scan(tree.rocket / "rocket/PTW.scala", "PTW");
  keys.insert({"MaxPeriodFibonacciLFSR", "MaxPeriodFibonacciLFSR_Variant2"});
  if (!v3)
    keys.insert("MaxPeriodFibonacciLFSR_Variant3");
}

void Library::build(Program &p, const Tree &tree, const Value &tile) const {
  const auto &core = tile.at("core");
  Scala icache(readSource(tree.boom / "ifu/icache.scala"));
  Scala tage(readSource(tree.boom / "ifu/bpd/tage.scala"));
  icache.seek("else LFSR(");
  auto replacement = decimal(icache);
  icache.expect(",refill_fire)");
  vector<LinkedClass> random{
      {"MaxPeriodFibonacciLFSR", {int(replacement)}},
      {"MaxPeriodFibonacciLFSR_Variant2", {int(tageTables(tage))}}};
  if (tree.boom.filename() != "v3") {
    Scala faubtb(readSource(tree.boom / "ifu/bpd/faubtb2.scala"));
    faubtb.seek("LFSR(");
    require(decimal(faubtb) == replacement,
            "cache and BTB replacement LFSRs differ");
    faubtb.expect(")");
    Scala exu(readSource(tree.boom / "exu/core.scala"));
    exu.seek("random.LFSR(maxPregSz)");
    auto registers = std::max(core.at("numIntPhysRegisters").asInt(),
                              core.at("numFpPhysRegisters").asInt());
    random.push_back({"MaxPeriodFibonacciLFSR_Variant3",
                      {int(logWidth(registers))}});
  }
  fibonacci(p, tree, random);
  vector<LinkedClass> sites;
  for (const auto &[key, site] : arbiters) {
    aggregate(p, "DecoupledIO_" + std::get<string>(site.arguments[0]));
    sites.push_back(site);
  }
  upstream::arbiters(p, tree, sites);
  for (auto &site : sites)
    p.classes.at(site.key).base = site.key.substr(0, site.key.find("_Variant"));
  QueueSites instances, passive;
  for (const auto &[key, site] : queues) {
    const auto &a = site.arguments;
    const auto &payload = std::get<string>(a[0]);
    // FrontendResp is passive and can be written as one aggregate. The
    // predictor and fetch structures require Chisel's field-level writes.
    auto &target = payload == "FrontendResp" ? passive : instances;
    target.add(p, key, payload, "DecoupledIO_" + payload, std::get<int>(a[1]),
               std::get<int>(a[2]), std::get<int>(a[3]));
  }
  instances.elaborate(p, tree, true);
  if (!passive.sites.empty())
    passive.elaborate(p, tree, false);
}
} // namespace native::upstream
