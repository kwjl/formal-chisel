// Evaluate the Rocket and BOOM interface types in the source generators.
// Only the names used by the native linking environment are assigned here.
// Constructor field names/order, nested records, options and directions come
// from the upstream declarations, and bus widths from the resolved TL graph.
#include "bundle_eval.h"

namespace native::upstream {
namespace {
using namespace elab;

Code bodyOf(Code scope, string_view kind, const string &name) {
  for (size_t i = 0; i + 1 < scope.size(); ++i) {
    if (scope[i].text != kind || scope[i + 1].text != name)
      continue;
    for (size_t j = i + 2; j < scope.size(); ++j) {
      if (scope[j].text == "{")
        return scope[j].args;
      if (scope[j].text == "class" || scope[j].text == "trait" ||
          scope[j].text == "object")
        break;
    }
  }
  reject("missing " + string(kind) + " " + name + " body");
}

// Stable source storage lets declarations and selected anonymous IO blocks
// share a token tree without string slicing or a second parse.
class Interfaces {
  const Tree &tree;
  const Boundary &boundary;
  const Value &core, &dcache, &icache;
  const bool rocket;
  std::map<fs::path, Source> files;
  Layout base;

  Code read(const fs::path &path) {
    try {
      return files.try_emplace(path, path).first->second.root;
    } catch (const std::exception &error) {
      reject(path.string() + ": " + error.what());
    }
  }
  Code rc(const string &name) { return read(tree.rocket / (name + ".scala")); }
  Code r(const string &name) { return rc("rocket/" + name); }
  Code b(const string &name) { return read(tree.boom / (name + ".scala")); }

  static Code io(Code body) {
    Reader init{definition(body, "io")};
    init.need("IO");
    Reader data{init.need("(")};
    init.done();
    data.need("new");
    data.next();
    while (data.take("(")) {
    }
    auto fields = data.need("{");
    data.done();
    return fields;
  }

  using Parts = Layout::Parts;
  void simple(Code scope, std::initializer_list<string> names,
              const Parts &parents = {}) {
    for (auto &name : names) {
      auto layout = base;
      layout.publish(name, layout.members(scope, name, parents));
    }
  }
  void port(Code scope, const string &cls, const string &target) {
    auto layout = base;
    layout.publish(target, layout.fields(io(classBody(scope, cls))));
  }

  // Evaluate explicit companion constants with the same expression language
  // as field widths. The exported names remain fully qualified.
  void constants(Code scope, const string &obj,
                 std::initializer_list<string> keys, string_view kind = "val") {
    auto body = bodyOf(scope, "object", obj);
    for (auto &key : keys)
      base.env[obj + "." + key] =
          evalWidth(definition(body, key, kind), base.env);
  }

  void parameters() {
    auto &w = base.env;
    for (auto key : {"xLen", "pgLevels", "retireWidth", "decodeWidth",
                     "nBreakpoints", "nPMPs", "nPerfCounters", "mcontextWidth",
                     "scontextWidth", "nLocalInterrupts"}) {
      w[key] = w[string("coreParams.") + key] = core.at(key).asInt();
    }
    auto baseTile =
        classBody(rc("tile/BaseTile"), "HasNonDiplomaticTileParameters");
    auto tile = classBody(rc("tile/BaseTile"), "HasTileParameters");
    auto parameters = classBody(rc("tile/Core"), "CoreParams");
    auto hasCore = classBody(rc("tile/Core"), "HasCoreParameters");
    auto definitionOfCore =
        rocket ? classBody(r("RocketCore"), "RocketCoreParams")
               : classBody(b("common/parameters"), "BoomCoreParams");
    auto derive = [&](Code scope, std::initializer_list<string> keys,
                      string_view kind = "def") {
      for (auto &key : keys)
        w[key] = evalWidth(definition(scope, key, kind), w);
    };
    w["coreParams.dcacheReqTagBits"] =
        evalWidth(definition(parameters, "dcacheReqTagBits", "def"), w);
    w["M_SZ"] = evalWidth(
        definition(classBody(r("Consts"), "MemoryOpConstants"), "M_SZ"), w);
    w["useSupervisor"] = core.at("useSupervisor").asBool();
    w["useVM"] = w["tileParams.core.useVM"] = core.at("useVM").asBool();
    w["tileParams.core.hasSupervisorMode"] =
        evalWidth(definition(parameters, "hasSupervisorMode", "def"), w);
    w["tileParams.core.useHypervisor"] =
        rocket ? core.at("useHypervisor").asBool()
               : evalWidth(definition(definitionOfCore, "useHypervisor"), w);
    if (rocket) {
      w["debugROB.isDefined"] = core.at("debugROB").type != "None";
      w["vector.isDefined"] = core.at("vector").type != "None";
    } else {
      w["trace"] = core.at("trace").asBool();
    }
    w["coreParams.useVector"] = evalWidth(
        definition(rocket ? definitionOfCore : parameters, "useVector"), w);
    w["coreParams.traceHasWdata"] =
        evalWidth(definition(definitionOfCore, "traceHasWdata"), w);
    w["usingNMI"] = core.at("useNMI").asBool();
    w["nRoCCCSRs"] = 0;
    w["coreParams.useBPWatch"] = core.at("useBPWatch").asBool();
    w["hasBeu"] = 0;
    w["hartIdLen"] = boundary.hartIdBits;
    w["asIdBits"] = 0;
    w["tlBundleParams.addressBits"] = w["paddrBits"] = boundary.addressBits;
    derive(baseTile, {"usingVM", "usingSupervisor", "usingHypervisor", "iLen",
                      "pgIdxBits", "pgLevelBits", "maxSVAddrBits",
                      "maxHypervisorExtraAddrBits"});
    Reader hypervisor{definition(baseTile, "hypervisorExtraAddrBits", "def")};
    w["hypervisorExtraAddrBits"] = evalWidth(hypervisor.need("{"), w);
    hypervisor.done();
    derive(baseTile, {"maxHVAddrBits"});
    Reader physical{definition(baseTile, "maxPAddrBits")};
    Code maxPhysical = physical.need("{");
    physical.done();
    auto index = find(maxPhysical, "match");
    require(index > 0 && index < maxPhysical.size(),
            "missing physical address widths");
    w["maxPAddrBits"] = widthMatch(maxPhysical.subspan(index - 1), w).at(0);
    require(w["paddrBits"] <= w["maxPAddrBits"],
            "physical address range exceeds XLEN limit");
    w["vaddrBits"] = w["usingVM"] ? w["maxHVAddrBits"]
                                  : std::min(w["paddrBits"] + 1, w["xLen"]);
    derive(tile,
           {"vpnBits", "ppnBits", "vpnBitsExtended", "vaddrBitsExtended"});
    w["fLen"] = core.at("fpu").at("fLen").asInt();
    derive(hasCore, {"usingVector", "traceHasWdata"}, "val");
    derive(hasCore, {"vMemDataBits", "coreMaxAddrBits"});
    derive(hasCore, {"coreDataBits", "coreDataBytes"}, "val");
    // These tile boundaries contain no RoCC or vector coprocessors.
    w["dcacheArbPorts"] =
        1 + w["usingVM"] + (dcache.at("scratch").type != "None");
    for (auto key : {"nSets", "nWays", "rowBits"})
      w[string("cacheParams.") + key] = dcache.at(key).asInt();
    w["cacheBlockBytes"] = dcache.at("blockBytes").asInt();
    derive(baseTile, {"lgCacheBlockBytes"});
    derive(classBody(rc("tile/L1Cache"), "HasL1CacheParameters"),
           {"nWays", "rowBits", "blockOffBits", "idxBits", "untagBits",
            "pgUntagBits", "tagBits", "cacheDataBits", "cacheDataBeats"});
    w["tileParams.dcache.get.separateUncachedResp"] =
        dcache.at("separateUncachedResp").asBool();
    cacheCapabilities(base, dcache);
    constants(r("CSR"), "PRV", {"SZ"});
    constants(r("CSR"), "CSR", {"SZ", "ADDRSZ", "nCtr"});
    constants(r("PMP"), "PMP", {"lgAlign"}, "def");
    constants(rc("tile/FPU"), "FPConstants", {"RM_SZ", "FLAGS_SZ"});
  }

  // Evaluate TLBundle's Record.elements declaration. TLBundle exposes a
  // reversed ListMap of optional Decoupled channels, in contrast to Bundle
  // fields whose declarations already follow the required port order.
  void tileLinkRecord(Code scope, Layout layout, const string &target) {
    auto body = classBody(scope, "TLBundle");
    layout.skip.insert("elements");
    auto optional = layout.fields(body);
    size_t start = find(body, "elements");
    require(start < body.size(), "missing TLBundle elements");
    Reader r{body.subspan(start + 1)};
    r.need("=");
    r.need("if");
    bool full = evalWidth(r.need("("), layout.env);
    r.need("ListMap");
    auto always = r.need("(");
    r.need("else");
    r.need("ListMap");
    auto reduced = r.need("(");
    vector<string> fields;
    for (auto pair : split(full ? always : reduced)) {
      Reader p{pair};
      auto key = p.next().text;
      if (!p.take("->")) {
        p.need("-");
        p.need(">");
      }
      auto ref = p.next().text;
      p.done();
      require(key == "\"" + ref + "\"", "unexpected TileLink channel key");
      auto accessor = definition(body, ref, "def");
      require(!accessor.empty(), "missing TLBundle channel accessor");
      string opt = accessor.front().text;
      auto it = std::find_if(optional.begin(), optional.end(),
                             [&](const auto &entry) {
                               return entry.starts_with(opt + ": ") ||
                                      entry.starts_with("flip " + opt + ": ");
                             });
      require(it != optional.end(), "absent TLBundle channel " + ref);
      fields.push_back(string(*it).replace(it->find(opt), opt.size(), ref));
    }
    std::reverse(fields.begin(), fields.end());
    layout.publish(target, fields);
  }

  // Diplomacy exposes a client node's negotiated outputs on its LazyModule.
  // Remove the conventional Node suffix, then disambiguate repeated ports in
  // binding order. A node literally called "node" has no prefix.
  void clientPorts(const string &owner, const string &node,
                   const string &type) {
    auto stem = Layout::simple(node);
    if (stem == "node")
      stem.clear();
    else if (stem.ends_with("Node"))
      stem.resize(stem.size() - 4);
    auto port = stem.empty() ? "out" : stem + "_out";
    vector<string> fields;
    for (auto &edge : boundary.edges) {
      if (edge.source != node)
        continue;
      require(edge.sourcePort == fields.size(),
              "out-of-order client port " + node);
      fields.push_back(numbered(port, edge.sourcePort) + ": " + type);
    }
    require(!fields.empty(), "unbound client " + node);
    base.publish(owner, fields);
  }

  void tileLink() {
    auto bundles = rc("tilelink/Bundles");
    constants(bundles, "TLPermissions", {"aWidth", "bdWidth", "cWidth"});
    constants(bundles, "TLAtomics", {"width"});
    constants(bundles, "TLHints", {"width"});
    constants(rc("tilelink/Metadata"), "ClientStates", {"width"});
    base.publish("BundleMap", {});
    base.aliases["BundleMap"] = "BundleMap";
    auto bind = [&](const string &id, const diplomacy::Bundle &edge,
                    const string &ad, const string &bc) {
      auto layout = base;
      auto &w = layout.env;
      w["params.hasBCE"] = edge.hasBCE;
      w["params.sizeBits"] = edge.sizeBits;
      w["params.sourceBits"] = edge.sourceBits;
      w["params.sinkBits"] = edge.sinkBits;
      w["params.dataBits"] = edge.dataBits;
      w["params.addressBits"] = edge.addressBits;
      for (char c : string("ABCDE")) {
        if (!edge.hasBCE && c == 'E')
          continue;
        if ((c == 'B' || c == 'C') && bc.empty() && !edge.hasBCE)
          continue;
        string name = string("TLBundle") + c;
        string type = name + (c == 'E' ? "" : (c == 'A' || c == 'D' ? ad : bc));
        layout.aliases[name] = type;
        layout.publish(type, layout.fields(classBody(bundles, name)));
      }
      tileLinkRecord(bundles, layout, id);
    };
    // Link aliases identify edges in the current cluster. The channel types
    // are independently instantiated at each negotiated port width.
    if (!rocket) {
      bind("TLBundle", boundary.from("dcache.node"), "", "");
      clientPorts("AutoBundle_10", "dcache.node", "TLBundle");
      bind("TLBundle_3", boundary.from("tlMasterXbar.node"), "_3", "_2");
    } else {
      auto local = base;
      local.env["params.sinkBits"] = boundary.sinkBits;
      local.publish("TLBundleE", local.fields(classBody(bundles, "TLBundleE")));
    }
    bind("TLBundle_2", boundary.from("frontend.masterNode"), "_2", "_3");
    clientPorts(rocket ? "RocketICacheAuto" : "AutoBundle_11",
                "frontend.masterNode", "TLBundle_2");
    auto empty = definition(
        bodyOf(rc("tilelink/Parameters"), "object", "TLBundleParameters"),
        "emptyBundleParams");
    Reader init{empty};
    init.need("TLBundleParameters");
    Widths params;
    for (auto arg : split(init.need("("))) {
      Reader value{arg};
      auto key = value.next().text;
      value.need("=");
      if (!value.take("Nil"))
        params[key] = evalWidth(value.code, {});
    }
    diplomacy::Bundle tieoff;
    tieoff.sizeBits = params.at("sizeBits");
    tieoff.sinkBits = params.at("sinkBits");
    tieoff.sourceBits = params.at("sourceBits");
    tieoff.addressBits = params.at("addressBits");
    tieoff.hasBCE = params.at("hasBCE");
    tieoff.dataBits = params.at("dataBits");
    bind("TLBundle_4", tieoff, "_4", "");
    simple(rc("tilelink/Metadata"), {"ClientMetadata"});
  }
  // Evaluate the sequence of custom CSR declarations, including inherited
  // optional entries. Only its cardinality affects the tile's wire interface.
  int csrCount(Code parent, Code derived, bool inherited = false) {
    Reader terms{definition(inherited ? parent : derived, "decls", "def")};
    int count = 0;
    while (!terms.code.empty()) {
      auto id = terms.next().text;
      if (id == "super") {
        require(!inherited, "recursive CSR declaration");
        terms.need(".");
        terms.need("decls");
        count += csrCount(parent, derived, true);
      } else if (id == "Seq") {
        count += int(split(terms.need("(")).size());
      } else {
        auto owns = [&](Code scope) {
          for (size_t i = 0; i + 1 < scope.size(); ++i)
            if (scope[i].text == "def" && scope[i + 1].text == id)
              return true;
          return false;
        };
        auto rhs = definition(owns(derived) ? derived : parent, id, "def");
        if (rhs.size() == 1 && rhs.front().text == "{")
          rhs = rhs.front().args;
        if (find(rhs, "Some") < rhs.size() ||
            find(rhs, "constant") < rhs.size())
          ++count;
        else if (auto opt = find(rhs, "option"); opt < rhs.size() && opt >= 2)
          count += evalWidth(rhs.first(opt - 1), base.env);
        else
          require(rhs.size() == 1 && rhs.front().text == "None",
                  "unknown custom CSR presence for " + id);
        if (terms.take("."))
          terms.need("toSeq");
      }
      if (terms.code.empty())
        break;
      if (!terms.take("++") && !terms.take(":+")) {
        if (terms.take(":"))
          terms.need("+");
        else {
          terms.need("+");
          terms.need("+");
        }
      }
    }
    return count;
  }

  void control() {
    auto &w = base.env;
    auto csr = r("CSR");
    auto custom = rc("tile/CustomCSRs");
    auto bp = r("Breakpoint");
    auto cpu = r("RocketCore");
    if (rocket)
      w["rocketParams.branchPredictionModeCSR"] =
          core.at("branchPredictionModeCSR").asBool();
    auto prefix = rocket ? classBody(cpu, "RocketCustomCSRs")
                         : classBody(b("common/parameters"), "BoomCustomCSRs");
    w["decls.size"] = csrCount(classBody(custom, "CustomCSRs"), prefix);
    base.aliases["coreParams.customCSRs"] = "BoomCustomCSRs";
    simple(custom, {"CustomCSRIO"});
    base.publish("BoomCustomCSRs",
                 base.fields(classBody(custom, "CustomCSRs")));
    simple(cpu, {"CoreInterrupts"},
           {{"TileInterrupts", rc("tile/Interrupts")}});
    simple(rc("util/CoreMonitor"), {"CoreMonitorBundle"},
           {{"Clocked", rc("util/Misc")}});
    auto pmp = r("PMP");
    simple(pmp, {"PMPConfig", "PMPReg", "PMP"}, {{"PMPReg", pmp}});
    auto extra = classBody(bp, "TExtra");
    for (auto key : {"mvalueBits", "svalueBits", "mselectPos"})
      w[key] = evalWidth(definition(extra, key, "def"), w);
    simple(bp, {"BP", "TExtra", "BPControl"});
    auto watch = base;
    watch.env["n"] = 1;
    watch.publish("BPWatch_2", watch.fields(classBody(bp, "BPWatch")));
    if (!rocket) {
      watch.env["n"] = w.at("retireWidth");
      watch.publish("BPWatch", watch.fields(classBody(bp, "BPWatch")));
    }

    // PTBR computes both dimensions by matching the integer register width.
    Code ptbr = classBody(csr, "PTBR");
    ptbr = ptbr.subspan(find(ptbr, "val"));
    Reader tuple{ptbr};
    tuple.need("val");
    auto names = split(tuple.need("("));
    tuple.need("=");
    auto body = find(tuple.code, "{");
    require(body < tuple.code.size(), "missing PTBR width cases");
    auto statement = tuple.code.first(body + 1);
    auto values = widthMatch(statement, w);
    require(values.size() == names.size(), "PTBR parameter count");
    for (size_t i = 0; i < names.size(); i++)
      w[names[i].front().text] = values[i];
    simple(csr, {"MStatus", "MNStatus", "HStatus", "DCSR", "MIP", "Envcfg",
                 "PTBR", "TracedInstruction", "TraceAux", "CSRDecodeIO"});
    simple(rc("tile/LazyRoCC"),
           {"RoCCInstruction", "RoCCCommand", "RoCCResponse", "RoCCCoreIO"});

    auto trace = rc("trace/TraceCoreInterface");
    Reader traceParameters{classDecl(trace, "TraceCoreParams")};
    for (auto arg : split(traceParameters.need("("))) {
      auto pos = find(arg, "=");
      require(pos < arg.size(), "missing trace parameters");
      w["params." + arg.front().text] = evalWidth(arg.subspan(pos + 1), w);
    }
    auto itypes = bodyOf(trace, "object", "TraceItype");
    int code = 0;
    for (size_t i = 0; i + 1 < itypes.size(); ++i)
      if (itypes[i].text == "Value" && itypes[i + 1].text == "(")
        code = std::max(code, number(itypes[i + 1].args.at(0).text));
    require(code >= 1 && code < 65536,
            "invalid trace instruction type encoding");
    base.aliases["TraceItype"] = bits(width(code + 1));
    simple(trace, {"TraceCoreGroup", "TraceCoreInterface"});

    if (!rocket) {
      auto boom = b("common/parameters");
      simple(boom, {"BoomTraceBundle"});
      base.aliases["coreParams.traceCustom"] = "BoomTraceBundle";
      simple(rc("tile/Core"), {"TraceBundle"});
      simple(csr, {"PerfCounterIO"});
      auto layout = base;
      layout.env["coreParams.haveFSDirty"] = evalWidth(
          definition(classBody(boom, "BoomCoreParams"), "haveFSDirty"), w);
      layout.env["CSRFile.this.customCSRs.size"] = w["decls.size"];
      layout.env["CSRFile.this.roccCSRs.size"] = w["nRoCCCSRs"];
      layout.anonymous = {"Bundle_102"};
      auto decl = layout.fields(classBody(csr, "CSRFileIO"));
      auto extra = layout.fields(io(classBody(csr, "CSRFile")));
      decl.insert(decl.end(), extra.begin(), extra.end());
      layout.publish("Bundle_103", decl);
    }
  }

  void memory() {
    auto cache = r("HellaCache");
    simple(cache,
           {"L1Metadata", "HellaCacheReq", "HellaCacheWriteData",
            "HellaCacheResp", "HellaCacheExceptions", "AlignmentExceptions",
            "HellaCachePerfEvents", "HellaCacheIO"},
           {{"HasCoreData", cache},
            {"HasCoreMemOp", cache},
            {"HellaCacheReqInternal", cache}});
    simple(r("DCache"), {"DCacheErrors"});
    simple(r("ICache"), {"ICacheReq"});
    simple(r("RVC"), {"ExpandedInstruction"});
    auto ptw = r("PTW");
    simple(ptw, {"PTWReq", "PTWResp", "PTE", "TLBPTWIO", "DatapathPTWIO",
                 "PTWPerfEvents"});
    if (!rocket) {
      auto l2 = base;
      int ways = core.at("nL2TLBWays").asInt();
      require(ways > 0, "zero L2 TLB ways");
      l2.env["nSets"] = core.at("nL2TLBEntries").asInt() / ways;
      auto body = classBody(ptw, "L2TLBEntry");
      l2.env["idxBits"] = evalWidth(definition(body, "idxBits"), l2.env);
      l2.env["tagBits"] = evalWidth(definition(body, "tagBits"), l2.env);
      l2.skip = {"idxBits", "tagBits"};
      l2.publish("L2TLBEntry", l2.fields(body));
      auto ports = base;
      Reader list{definition(classBody(b("common/tile"), "BoomTileModuleImp"),
                             "ptwPorts")};
      list.need("ListBuffer");
      ports.env["n"] = int(split(list.need("(")).size());
      ports.publish("Bundle_113", ports.fields(io(classBody(ptw, "PTW"))));
    }
  }
  void translation() {
    auto tlb = r("TLB");
    simple(tlb, {"SFenceReq", "TLBExceptions"});
    auto entries = [&](Code scope, const string &name, int sectors) {
      auto layout = base;
      string inner = name + "Data";
      auto payload = layout.fields(classBody(scope, inner));
      layout.publish(inner, payload);
      // The TLB packs the data record to a UInt. Compute its getWidth from
      // every contributing field, even ones the consumer never selects.
      program_detail::RecordBuilder packed;
      for (const auto &field : payload)
        packed.append(field, {});
      auto width = std::move(packed).finish(inner).width;
      require(width >= 0 && width <= 65536, "invalid TLB payload width");
      layout.env[inner + ".getWidth"] = int(width);
      auto body = classBody(scope, name);
      layout.env["nSectors"] = sectors;
      layout.publish(name, layout.fields(body));
      layout.env["nSectors"] = 1;
      layout.publish(name + "_2", layout.fields(body));
    };
    entries(tlb, "TLBEntry", icache.at("nTLBBasePageSectors").asInt());
    auto ports = [&](int bytes, const string &suffix) {
      auto layout = base;
      layout.env["lgMaxSize"] = width(bytes);
      for (string name : {"TLBReq", "TLBResp"}) {
        layout.publish(name + suffix, layout.fields(classBody(tlb, name)));
        layout.aliases[name] = name + suffix;
      }
      return layout;
    };
    auto data = ports(base.env.at("coreDataBytes"), "_2");
    if (!rocket) {
      auto nonBlocking = classBody(b("lsu/tlb"), "NBDTLB");
      entries(nonBlocking, "Entry", dcache.at("nTLBBasePageSectors").asInt());
      data.publish("Bundle_108", data.fields(io(nonBlocking)));
      auto inst = ports(icache.at("fetchBytes").asInt(), "");
      inst.publish("Bundle_26", inst.fields(io(classBody(tlb, "TLB"))));
    }
  }

  // Code.fromString selects the cache tag/data codes; each codec declares
  // its detection and correction predicates. Evaluate those even when the
  // hardware compiler only accepts the identity-code variant.
  void cacheCapabilities(Layout &layout, const Value &cache) {
    auto ecc = rc("util/ECC");
    auto object = bodyOf(ecc, "object", "Code");
    size_t cases = find(object, "match");
    require(cases < object.size(), "missing ECC selector");
    Reader start{object.subspan(cases + 1)};
    auto choices = start.need("{");
    for (auto what : {"tag", "data"}) {
      const auto &option = cache.at(string(what) + "ECC");
      string choice = option.type == "None" ? "none" : option.asString();
      for (char &c : choice)
        c = char(std::tolower(static_cast<unsigned char>(c)));
      Reader options{choices};
      string selected;
      while (options.take("case")) {
        auto key = options.next().text;
        if (key == "_")
          break;
        options.need("=>");
        options.need("new");
        auto name = options.next().text;
        if (key == "\"" + choice + "\"") {
          selected = name;
          break;
        }
      }
      require(!selected.empty(), "unrecognized ECC selection");
      auto methods = classBody(ecc, selected);
      for (auto feature : {"canCorrect", "canDetect"})
        layout.env[string("cacheParams.") + what + "Code." + feature] =
            evalWidth(definition(methods, feature, "def"), layout.env);
    }
  }

  // Specialize the same Scala type graph for the Rocket frontend and
  // blocking DCache. Wrapper records are inferred from their actual payload.
  void rocketPorts() {
    auto ic = r("ICache");
    auto layout = base;
    cacheCapabilities(layout, icache);
    layout.env["cacheParams.itimAddr.nonEmpty"] =
        icache.at("itimAddr").type != "None";
    layout.env["outer.icacheParams.fetchBytes"] =
        icache.at("fetchBytes").asInt();
    for (string name :
         {"ICacheErrors", "ICacheResp", "ICachePerfEvents", "ICacheBundle"}) {
      auto alias = "Rocket" + name;
      layout.aliases[name] = alias;
      layout.publish(alias, layout.members(ic, name));
    }

    // The public port name follows the client node selected by Diplomacy.
    const auto &master = boundary.from("frontend.masterNode");
    auto node = Layout::simple(master.source);
    Reader client{definition(classBody(ic, "ICache"), node)};
    client.need("TLClientNode");
    require(node.ends_with("Node") && !master.hasBCE, "unexpected ICache edge");

    // The instruction and data ports share one source-defined record when
    // both lgMaxSize specializations elaborate to the same shape.
    auto tlb = r("TLB");
    auto data = base;
    for (string name : {"TLBReq", "TLBResp"}) {
      auto fetch = base;
      fetch.env["lgMaxSize"] = width(icache.at("fetchBytes").asInt());
      require(fetch.fields(classBody(tlb, name)) ==
                  base.records.at(name + "_2"),
              "Rocket instruction and data TLB sizes disagree");
      data.aliases[name] = name + "_2";
    }
    data.env["lgMaxSize"] = width(data.env.at("coreDataBytes"));
    data.publish("RocketTLBIO", data.fields(io(classBody(tlb, "TLB"))));
    data.publish("RocketTLBPort", data.members(r("DCache"), "DCacheTLBPort"));
    data.aliases["DCacheTLBPort"] = "RocketTLBPort";
    data.publish("RocketHellaCacheBundle",
                 data.members(r("HellaCache"), "HellaCacheBundle"));
    data.env["n"] = data.env.at("dcacheArbPorts");
    data.publish("RocketHellaPorts",
                 data.fields(io(
                     classBody(r("HellaCacheArbiter"), "HellaCacheArbiter"))));
    auto bp = base;
    bp.env["n"] = core.at("nBreakpoints").asInt();
    bp.aliases["BPWatch"] = "BPWatch_2";
    bp.publish("RocketBreakpointIO",
               bp.fields(io(classBody(r("Breakpoint"), "BreakpointUnit"))));

    // TraceBundle.custom is supplied by an optional core parameter. Evaluate
    // the default from CoreParams when Rocket provides no override.
    auto source = rc("tile/Core");
    auto trace = base;
    auto fields = classBody(source, "TraceBundle");
    auto custom = definition(fields, "custom");
    Reader path{custom};
    if (Layout::path(path) == "coreParams.traceCustom") {
      path.done();
      trace.overrides["custom"] = trace.data(
          definition(classBody(source, "CoreParams"), "traceCustom", "def"));
    }
    trace.publish("RocketTraceBundle", trace.fields(fields));
  }

  void boom() {
    auto &w = base.env;
    auto edge = boundary.from("dcache.node");
    w["params.sourceBits"] = edge.sourceBits;
    require(int(edge.dataBits) == w["cacheDataBits"],
            "mismatched DCache row width");
    auto cacheParams = classBody(r("HellaCache"), "HasL1HellaCacheParameters");
    // The identity ECC code leaves the data width unchanged.
    w["encDataBits"] = w.at("coreDataBits");
    for (auto key : {"wordBits", "rowWords", "encRowBits"})
      w[key] = evalWidth(definition(cacheParams, key, "def"), w);
    w["cfg.nSDQ"] = dcache.at("nSDQ").asInt();
    w["robAddrSz"] = width(core.at("numRobEntries").asInt());
    auto cache = r("HellaCache");
    simple(cache, {"L1MetaReadReq", "L1MetaWriteReq"},
           {{"L1MetaReadReq", cache}});
    auto data = r("NBDcache");
    simple(data, {"WritebackReq", "L1DataReadReq", "L1DataWriteReq"},
           {{"L1DataReadReq", data}});
    auto mshr = b("lsu/mshrs");
    auto lsu = b("lsu/lsu");
    auto dc = b("lsu/dcache");
    Parts inheritance = {{"HasBoomUOP", b("common/micro-op")},
                         {"BoomDCacheReq", lsu},
                         {"LineBufferReadReq", mshr}};
    simple(lsu, {"BoomDCacheReq", "BoomDCacheResp"}, inheritance);
    simple(mshr,
           {"BoomDCacheReqInternal", "LineBufferReadReq", "LineBufferWriteReq"},
           inheritance);
    simple(b("exu/execution-units/execution-unit"), {"MemGen"}, inheritance);
    simple(dc, {"BoomL1DataReadReq", "BoomL1MetaReadReq", "BoomDCacheBundle"});
    auto mem = base;
    mem.anonymous = {"Bundle_12"};
    mem.publish("LSUDMemIO", mem.fields(classBody(lsu, "LSUDMemIO")));
    port(dc, "BoomWritebackUnit", "Bundle");
    port(dc, "BoomProbeUnit", "Bundle_2");
    port(mshr, "BoomMSHR", "Bundle_5");
    port(mshr, "BoomIOMSHR", "Bundle_6");
    port(mshr, "BoomMSHRFile", "Bundle_8");

    auto ic = b("ifu/icache");
    w["outer.icacheParams.fetchBytes"] = icache.at("fetchBytes").asInt();
    simple(ic, {"ICacheResp"});
    auto imem = base;
    imem.anonymous = {"Bundle_13"};
    imem.publish("ICacheBundle", imem.fields(classBody(ic, "ICacheBundle")));

    auto frontend = classBody(b("ifu/frontend"), "HasBoomFrontendParameters");
    w["cacheParams.fetchBytes"] = w.at("outer.icacheParams.fetchBytes");
    w["fetchWidth"] = core.at("fetchWidth").asInt();
    w["nBanks"] = evalWidth(definition(frontend, "nBanks"), w);
    w["bankWidth"] = evalWidth(definition(frontend, "bankWidth"), w);
    w["globalHistoryLength"] = core.at("globalHistoryLength").asInt();
    port(classBody(b("ifu/bpd/loop"), "LoopBranchPredictorBank"),
         "LoopBranchPredictorColumn", "Bundle_14");
    port(b("ifu/bpd/tage"), "TageTable", "Bundle_16");
  }

public:
  Interfaces(Records &records, const Tree &t, const Boundary &b,
             const Value &tile)
      : tree(t), boundary(b), core(tile.at("core")), dcache(tile.at("dcache")),
        icache(tile.at("icache")), rocket(tile.type == "RocketTileParams"),
        base(records) {}
  void run() {
    parameters();
    tileLink();
    if (!rocket)
      base.env["lsuWidth"] = core.at("lsuWidth").asInt();
    control();
    memory();
    translation();
    if (rocket)
      rocketPorts();
    else
      boom();
  }
};
} // namespace

void interfaceTypes(Records &records, const Tree &t, const Boundary &b,
                    const Value &tile) {
  Interfaces(records, t, b, tile).run();
}

} // namespace native::upstream
