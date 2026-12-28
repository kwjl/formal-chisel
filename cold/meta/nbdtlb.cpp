#include "execution.h"
#include "interpreter.h"
#include "plru.h"
#include "rocket_tile.h"
#include <bit>

// Rocket's and Shuttle's TLBs and BOOM's non-blocking data TLB share
// Entry construction. Each Entry carries Scala-only flags for
// sector, superpage and special-page handling. Entry methods are elaborated
// once per receiver, with the same scopes as the calling Chisel expression.
namespace native::upstream {
namespace {
const string zero = "0.U(1.W)", one = "1.U(1.W)";
string lit(uint64_t value, unsigned width = 0) {
  if (!width)
    width = std::max<unsigned>(1, std::bit_width(value));
  return to_string(value) + ".U(" + to_string(width) + ".W)";
}
string flag(bool b) { return b ? one : zero; }
unsigned num(const string &s) {
  require(s.size() <= 8 && !s.empty() &&
              s.find_first_not_of("0123456789") == string::npos,
          "expected nonnegative TLB integer, got " + s);
  return std::stoul(s);
}
unsigned lg(unsigned n) {
  require(n > 0, "zero NBDTLB dimension");
  return std::bit_width(n - 1);
}
string flat(string x) {
  for (auto &c : x)
    if (c == '.' || c == '[')
      c = '_';
  std::erase(x, ']');
  return x;
}
string vectorType(unsigned n, const string &type) {
  return "Vec(" + to_string(n) + ", " + type + ")";
}
struct Entry {
  string path;
  unsigned sectors;
  bool superpage, superOnly;
};
struct TLB : Module {
  bool blocking, instruction, shuttleData;
  string dataType;
  std::map<string, vector<string>> sequences;
  string badVABody, levelIndex;
  uint64_t debugBase = 0, debugMask = 0;
  const Tree &tree;
  const Boundary &boundary;
  const Value &core;
  std::map<string, unsigned> serial;
  std::map<string, string> env, methods;
  std::set<string> vectors;
  vector<Entry> entries;
  vector<std::pair<string, unsigned>> fields;
  unsigned nsector, nsmall, nsuper, nall, nordinary, width, levels, ppn, vpn,
      paddr, vaddr, nPMP, nbytes;
  unsigned page = 12, levelBits = 9;
  string target, assertion;
  unsigned line = 0;
  string laneParameter;
  static string io(Program &p, const Tree &tree, const Boundary &boundary,
                   const Value &tile, const string &key) {
    if (tile.type == "RocketTileParams")
      return "RocketTLBIO";
    if (tree.boom.filename() != "v3" && tile.type != "ShuttleTileParams")
      return key == "ITLB" ? "Bundle_26" : "Bundle_108";
    string name = key + "IO";
    if (key == "ShuttleDTLB") {
      auto &core = tile.at("core");
      Scala mem(readSource(tree.rocket / "rocket/Consts.scala"));
      Scala priv(readSource(tree.rocket / "rocket/CSR.scala"));
      mem.seek("val M_SZ =");
      priv.seek("object PRV { val SZ =");
      return interpretIO(
          p, tree.shuttle() / "dmem/TLB.scala", key,
          {{"ports", 1},
           {"lgMaxSize", int(lg(8))},
           {"paddrBits", int(boundary.addressBits)},
           {"vaddrBitsExtended", 13 + core.at("pgLevels").asInt() * 9},
           {"M_SZ", int(num(mem.next()))},
           {"PRV.SZ", int(num(priv.next()))}},
          {"TLBExceptions", "SFenceReq", "TLBPTWIO"});
    }
    vector<string> fields;
    if (key == "ITLB")
      fields = {"flip req: DecoupledIO_TLBReq", "resp: TLBResp"};
    else {
      auto n = to_string(tile.at("core").at("memWidth").asInt());
      fields = {"flip req: Vec(" + n + ", DecoupledIO_TLBReq_2)",
                "miss_rdy: U1", "resp: Vec(" + n + ", TLBResp_2)"};
    }
    fields.insert(fields.end(), {"flip sfence: Valid_SFenceReq",
                                 "ptw: TLBPTWIO", "flip kill: U1"});
    record(p, name, fields);
    return name;
  }
  TLB(Program &p, const Tree &t, const Boundary &b, const Value &tile,
      const string &key)
      : Module(p, key, key.starts_with("DTLB") ? "DTLB" : key, "io",
               io(p, t, b, tile, key)),
        blocking(key != "NBDTLB"), instruction(key == "ITLB"),
        shuttleData(key == "ShuttleDTLB"),
        dataType(blocking ? "TLBEntryData" : "EntryData"), tree(t), boundary(b),
        core(tile.at("core")) {
    bool rocket = tile.type == "RocketTileParams";
    bool shuttle = tile.type == "ShuttleTileParams";
    if (blocking) {
      if (rocket) {
        if (instruction) {
          Scala front(readSource(t.rocket / "rocket/Frontend.scala"));
          front.seek(
              "val tlb=Module(new "
              "TLB(true,log2Ceil(fetchBytes),TLBConfig(nTLBSets,nTLBWays,"
              "outer.icacheParams.nTLBBasePageSectors,outer.icacheParams."
              "nTLBSuperpages)))");
        } else {
          Scala dc(readSource(t.rocket / "rocket/DCache.scala"));
          dc.seek(key == "DTLB" ? "val tlb=Module("
                                : "val pma_checker=Module(");
          dc.expect(
              "new "
              "TLB(false,log2Ceil(coreDataBytes),TLBConfig(nTLBSets,nTLBWays,"
              "cacheParams.nTLBBasePageSectors,cacheParams.nTLBSuperpages))");
          if (key != "DTLB")
            dc.expect("with InlineInstance");
          dc.expect(")");
        }
      } else if (shuttleData) {
        // Both scalar widths instantiate one port. The vector unit would
        // introduce a second requester and distinct replacement state.
        require(shuttle && core.at("vector").type == "None",
                "unsupported Shuttle translation ports");
        Scala cpu(readSource(t.shuttle() / "exu/Core.scala"));
        cpu.seek("val dtlb = Module(new ShuttleDTLB(if (usingVector) 2 else 1,"
                 "log2Ceil(8), TLBConfig(tileParams.dcache.get.nTLBSets,"
                 "tileParams.dcache.get.nTLBWays))(edge,p))");
      } else {
        Scala front(readSource(shuttle ? t.shuttle() / "ifu/Frontend.scala"
                                       : t.boom / "ifu/frontend.scala"));
        front.seek(
            "val tlb=Module(new "
            "TLB(true,log2Ceil(fetchBytes),TLBConfig(nTLBSets,nTLBWays)))");
      }
      Scala debug(readSource(t.rocket / "devices/debug/Debug.scala"));
      debug.seek("case class DebugModuleParams(baseAddress:BigInt=BigInt(");
      debugBase = num(debug.next());
      debug.expect(")");
      debug.seek("def address=AddressSet(baseAddress,");
      auto mask = debug.next();
      require(mask.starts_with("0x") && mask.size() <= 10,
              "invalid debug region mask");
      debugMask = std::stoull(mask, nullptr, 0);
    } else {
      Scala lsu(readSource(t.boom / "lsu/lsu.scala"));
      lsu.seek(
          "val dtlb=Module(new "
          "NBDTLB(instruction=false,lgMaxSize=log2Ceil(coreDataBytes),"
          "rocket.TLBConfig(dcacheParams.nTLBSets,dcacheParams.nTLBWays)))");
    }
    Scala tlb(readSource(t.rocket / "rocket/TLB.scala"));
    tlb.seek("case class TLBConfig(nSets:Int,nWays:Int,nSectors:Int=");
    nsector = num(tlb.next());
    tlb.expect(",nSuperpageEntries:Int=");
    nsuper = num(tlb.next());
    tlb.expect(")");
    auto &dcache = tile.at("dcache");
    auto &cache = tile.at(instruction ? "icache" : "dcache");
    if (rocket) {
      nsector = cache.at("nTLBBasePageSectors").asInt();
      nsuper = cache.at("nTLBSuperpages").asInt();
    }
    auto sets = cache.at("nTLBSets").asInt(),
         ways = cache.at("nTLBWays").asInt();
    require(sets > 0 && sets <= 1024 && ways > 0 && ways <= 1024 && nsector > 0,
            "invalid TLB geometry");
    nsmall = sets * ways / nsector;
    nordinary = nsmall + nsuper;
    levels = core.at("pgLevels").asInt();
    laneParameter = t.boom.filename() == "v3" ? "memWidth" : "lsuWidth";
    width = (rocket || shuttle) ? 1 : core.at(laneParameter).asInt();
    nbytes = instruction ? cache.at("fetchBytes").asInt()
                         : core.at("xLen").asInt() / 8;
    nPMP = core.at("nPMPs").asInt();
    paddr = boundary.addressBits;
    ppn = paddr - page;
    vpn = levelBits * levels;
    vaddr = vpn + page;
    require((blocking ? (nsmall == 8 && sets == 1 && ways == 32 &&
                         nbytes == (shuttle  ? 8u
                                    : rocket ? (instruction ? 4u : 8u)
                                             : 16u))
                      : (nsmall == 4 && sets * ways == 16 && nbytes == 8)) &&
                nsector == 4 && nsuper == 4 && levels == 3 && width == 1 &&
                nPMP == (shuttle ? 0u : 8u) && paddr == 32 &&
                core.at("useVM").asBool() &&
                dcache.at("scratch").type == "None",
            "unsupported linked TLB geometry");
    for (unsigned i = 0; i < nsmall; ++i)
      entries.push_back(
          {index(blocking ? "sectored_entries[0]" : "sectored_entries", i),
           nsector, false, false});
    for (unsigned i = 0; i < nsuper; ++i)
      entries.push_back({index("superpage_entries", i), 1, true, true});
    if (!shuttleData)
      entries.push_back({"special_entry", 1, true, false});
    nall = entries.size();
    if (rocket) {
      Scala params(readSource(t.rocket / "rocket/RocketCore.scala"));
      params.seek("val pmpGranularity:Int=if(useHypervisor)4096 else 4");
      require(!core.at("useHypervisor").asBool(),
              "Rocket hypervisor not enabled");
    } else if (shuttle) {
      Scala params(readSource(t.shuttle() / "common/Parameters.scala"));
      params.seek("val pmpGranularity:Int=4");
      require(!core.at("useHypervisor").asBool(),
              "unsupported Shuttle hypervisor");
    } else {
      Scala params(readSource(t.boom / "common/parameters.scala"));
      params.seek("val pmpGranularity:Int=4");
      if (t.boom.filename() == "v3")
        require(!core.at("useHypervisor").asBool(), "unsupported v3 hypervisor");
      else
        params.seek("val useHypervisor=false");
    }
    env["usingHypervisor"] = zero;
    Scala csr(readSource(t.rocket / "rocket/CSR.scala"));
    csr.seek("object PRV { val SZ=2 val U=0 val S=");
    env["PRV.S"] = lit(num(csr.next()));
    csr.seek("val M=");
    env["PRV.M"] = lit(num(csr.next()));
    env["usingVM"] = flag(core.at("useVM").asBool());
    env["usingAtomics"] = flag(core.at("useAtomics").asBool());
    env["usingAtomicsInCache"] = flag(core.at("useAtomics").asBool() &&
                                      !core.at("useAtomicsOnlyForIO").asBool());
    env["haveCFlush"] = flag(core.at("haveCFlush").asBool());
    auto &regions = boundary.regions;
    auto top = 1ull << (paddr - 1);
    require(regions.size() == 2 && regions.at(0).base == top &&
                regions.at(1).base == 0 && regions[0].mask == top - 1 &&
                regions[1].mask == top - 1 && regions[0].acquireT.max &&
                !regions[1].acquireT.max && regions[0].executable &&
                regions[1].executable && regions[0].get.max &&
                regions[1].get.max && regions[0].putFull.max &&
                regions[1].putFull.max,
            "unsupported TLB manager permissions");
    auto src = readSource(t.rocket / "rocket/Consts.scala");
    auto tokens = scalaTokens(src);
    for (size_t i = 0; i + 5 < tokens.size(); ++i) {
      if (tokens[i] == "def" && tokens[i + 1].starts_with("M_") &&
          tokens[i + 2] == "=" && tokens[i + 3].starts_with("\"b")) {
        auto raw = tokens[i + 3];
        auto digits = raw.substr(2, raw.size() - 3);
        require(digits.find_first_not_of("01") == string::npos,
                "non-binary memory command");
        env[tokens[i + 1]] = lit(std::stoul(digits, nullptr, 2));
      }
    }
    Scala helpers(src);
    for (string fn :
         {"isAMOLogical", "isAMOArithmetic", "isAMO", "isRead", "isWrite"}) {
      helpers.seek("def " + fn + "(cmd:UInt)=");
      methods[fn] = helpers.before("def");
    }
    Scala pte(readSource(t.rocket / "rocket/PTW.scala"));
    for (string fn : {"leaf", "sr", "sw", "sx"}) {
      pte.seek("def " + fn + "(dummy:Int=0)=");
      methods[fn] = pte.before("def");
    }
  }
  string fresh(const string &id) { return numbered(id, serial[id]++); }
  string prefix(const string &id) const {
    return target.empty() ? id : target + "_" + id;
  }
  string stem() const { return target.empty() ? "_T" : "_" + target + "_T"; }
  string wireStem() const {
    return target.empty() ? "_WIRE" : "_" + target + "_WIRE";
  }
  string node(const string &id, const string &rhs) {
    auto key = fresh(id);
    def(key, rhs);
    return key;
  }
  string op(const string &fn, const string &x, const string &y = "",
            const string &z = "") {
    return node(stem(), fn + "(" + x + (y.empty() ? "" : ", " + y) +
                            (z.empty() ? "" : ", " + z) + ")");
  }
  string named(const string &id, const string &x) {
    auto &n = serial[stem()];
    if (n && x == numbered(stem(), n - 1) &&
        cls.body.back().starts_with("val " + x + " = ")) {
      --n;
      auto y = fresh(id);
      cls.body.back().replace(4, x.size(), y);
      return y;
    }
    return x;
  }
  string slice(const string &x, unsigned hi, int lo = -1) {
    return op("bits", x, to_string(hi), to_string(lo < 0 ? hi : unsigned(lo)));
  }
  string negate(const string &x) { return op("eq", x, zero); }
  string reg(const string &id, const string &t, const string &init = "") {
    return node(id, init.empty()
                        ? "Reg(" + t + ", clock)"
                        : "RegInit(" + t + ", clock, reset, " + init + ")");
  }
  void when(const string &cond) { emit("when (" + cond + ") {"); }
  string wire(const string &id, const string &t, const string &x = "") {
    auto v = node(id, "Wire(" + t + ")");
    if (!x.empty())
      assign(v, x);
    return v;
  }
  string lookup(const string &id) const {
    auto it = env.find(id);
    return it == env.end() ? id : it->second;
  }
  vector<string> lanes(const string &id, unsigned n) {
    vector<string> v;
    for (unsigned i = 0; i < n; ++i)
      v.push_back(index(id, i));
    return v;
  }
  string initVec(const string &type, const vector<string> &xs) {
    auto v = wire(wireStem(), vectorType(xs.size(), type));
    for (unsigned i = 0; i < xs.size(); ++i)
      assign(index(v, i), xs[i]);
    return v;
  }
  string reduce(const vector<string> &xs) {
    auto v = xs.at(0);
    for (size_t i = 1; i < xs.size(); ++i)
      v = op("or", v, xs[i]);
    return v;
  }
  string pack(const vector<string> &v, const string &path = "",
              unsigned begin = 0, unsigned n = 0) {
    if (!n)
      n = v.size();
    if (n == 1)
      return v.at(begin);
    auto id = path.empty() ? target : path;
    auto name = id.empty() ? "" : id + "_";
    auto lo = pack(v, name + "lo", begin, n / 2);
    auto hi = pack(v, name + "hi", begin + n / 2, n - n / 2);
    auto cat = op("cat", hi, lo);
    return path.empty() ? cat : named(path, cat);
  }
  // Unpacking Entry.data is a bit-level cast. Checking only the total
  // width would accept swapped fields and silently change their meaning.
  void entryLayout(Scala &s) {
    vector<string> members;
    while (s.take("val")) {
      auto id = s.id();
      s.expect("=");
      unsigned w = 1;
      if (!s.take("Bool()")) {
        s.expect("UInt(ppnBits.W)");
        w = ppn;
      }
      fields.emplace_back(id, w);
      members.push_back(id + ": " + bits(w));
    }
    Program declared;
    record(declared, dataType, members);
    require(declared.bundles.at(dataType).encoded ==
                program.bundles.at(dataType).encoded,
            "unsupported " + dataType + " layout");
    std::reverse(fields.begin(), fields.end());
  }
  string sectorHitBody, sectorTagBody;
  const Entry *receiver = nullptr;
  unsigned receiverDepth = 0;
  void sectorMethods(Scala &s) {
    string args = blocking ? "(vpn:UInt,virtual:Bool)=" : "(vpn:UInt)=";
    s.expect("def sectorHit" + args);
    sectorHitBody = s.before("def");
    s.expect("def sectorTagMatch" + args);
    sectorTagBody = s.before("def");
  }
  void entryMethods(Scala &s) {
    s.seek("class NBDTLB(instruction:Boolean,lgMaxSize:Int,cfg:TLBConfig)");
    s.seek(
        "require(!instruction) val io=IO(new Bundle{"
        "val req=Flipped(Vec(" + laneParameter + ",Decoupled(new TLBReq(lgMaxSize))))"
        "val miss_rdy=Output(Bool()) val resp=Output(Vec(" + laneParameter + ",new TLBResp))"
        "val sfence=Input(Valid(new SFenceReq)) val ptw=new TLBPTWIO val "
        "kill=Input(Bool())})");
    if (s.take("io.ptw := DontCare io.resp := DontCare")) {
      emit("invalidate(TLBPTWIO, io.ptw)");
      for (unsigned w = 0; w < width; ++w)
        emit("invalidate(TLBResp_2, " + index("io.resp", w) + ")");
    }
    s.expect("class EntryData extends Bundle {");
    entryLayout(s);
    s.expect(
        "}class Entry(val nSectors:Int,val superpage:Boolean,val "
        "superpageOnly:Boolean)extends Bundle {"
        "require(nSectors==1 || !superpage) require(isPow2(nSectors)) "
        "require(!superpageOnly || superpage)"
        "val level=UInt(log2Ceil(pgLevels).W) val tag=UInt(vpnBits.W)"
        "val data=Vec(nSectors,UInt(new EntryData().getWidth.W)) val "
        "valid=Vec(nSectors,Bool())"
        "def entry_data=data.map(_.asTypeOf(new EntryData))"
        "private def sectorIdx(vpn:UInt)=vpn.extract(log2Ceil(nSectors)-1,0)"
        "def "
        "getData(vpn:UInt)=OptimizationBarrier(data(sectorIdx(vpn)).asTypeOf("
        "new EntryData))");
    sectorMethods(s);
    s.expect(
        "def hit(vpn:UInt)={if(superpage && usingVM){var tagMatch=valid.head "
        "for(j <- 0 until pgLevels){val base=vpnBits-(j+1)*pgLevelBits "
        "val ignore=level < j.U || (superpageOnly && j==pgLevels-1).B "
        "tagMatch=tagMatch && (ignore || "
        "tag(base+pgLevelBits-1,base)===vpn(base+pgLevelBits-1,base))}"
        "tagMatch}else{val idx=sectorIdx(vpn) valid(idx) && "
        "sectorTagMatch(vpn)}}"
        "def ppn(vpn:UInt)={val data=getData(vpn) if(superpage && usingVM){"
        "var res=data.ppn>>pgLevelBits*(pgLevels-1) for(j <- 1 until pgLevels){"
        "val ignore=(level<j.U)||(superpageOnly && j==pgLevels-1).B "
        "res=Cat(res,(Mux(ignore,vpn,0.U)|data.ppn)(vpnBits-j*pgLevelBits-1,"
        "vpnBits-(j+1)*pgLevelBits))}"
        "res}else{data.ppn}}");
    s.expect(
        "def insert(tag:UInt,level:UInt,entry:EntryData){this.tag:=tag "
        "this.level:=level.extract(log2Ceil(pgLevels-superpageOnly.toInt)-1,0) "
        "val idx=sectorIdx(tag) valid(idx):=true.B data(idx):=entry.asUInt}"
        "def invalidate(){valid.foreach(_:=false.B)}"
        "def "
        "invalidateVPN(vpn:UInt){if(superpage){when(hit(vpn)){invalidate()}}"
        "else{"
        "when(sectorTagMatch(vpn)){valid(sectorIdx(vpn)):=false.B}"
        "when(((tag^vpn)>>(pgLevelBits*(pgLevels-1)))===0.U){for((v,e)<-valid "
        "zip entry_data)"
        "when(e.fragmented_superpage){v:=false.B}}}}"
        "def invalidateNonGlobal(){for((v,e)<-valid zip "
        "entry_data)when(!e.g){v:=false.B}}}");
  }
  string unpack(const string &source) {
    auto out = wire(wireStem(), dataType);
    auto raw =
        wire(wireStem(), bits(program.bundles.at(dataType).width), source);
    unsigned start = 0;
    for (auto &[id, w] : fields) {
      assign(out + "." + id, slice(raw, start + w - 1, start));
      start += w;
    }
    return out;
  }
  string getData(const Entry &e, const string &address) {
    auto idx = e.sectors == 1 ? "0" : slice(address, lg(e.sectors) - 1, 0);
    auto data = unpack(e.path + ".data[" + idx + "]");
    auto id = fresh(prefix("barrier"));
    instantiate(id, "OptimizationBarrier_" + dataType);
    connect(dataType, id + ".io.x", data);
    return id + ".io.y";
  }
  string ignore(const Entry &e, unsigned j) {
    auto outer = target;
    target = prefix("ignore");
    auto lt = op("lt", e.path + ".level", lit(j));
    auto out =
        named(target, op("or", lt, flag(e.superOnly && j + 1 == levels)));
    target = outer;
    return out;
  }
  string pageNumber(const Entry &e, const string &address, string data = "") {
    if (data.empty()) {
      auto outer = target;
      if (!blocking)
        target = prefix("data");
      data = getData(e, address);
      target = outer;
    }
    data += ".ppn";
    if (!e.superpage)
      return data;
    auto res = named(prefix("res"),
                     op("shr", data, to_string(levelBits * (levels - 1))));
    for (unsigned j = 1; j < levels; ++j) {
      auto skip = ignore(e, j);
      auto piece = op("or", op("mux", skip, address, zero), data);
      res =
          op("cat", res,
             slice(piece, vpn - j * levelBits - 1, vpn - (j + 1) * levelBits));
    }
    return res;
  }
  string sectorPredicate(const Entry &e, const string &address,
                         const string &virt, bool hitTest) {
    auto saved = env;
    auto parent = receiver;
    receiver = &e;
    env["vpn"] = address;
    env["virtual"] = virt;
    env["valid"] = e.path + ".valid";
    if (blocking) {
      env["tag_vpn"] = e.path + ".tag_vpn";
      env["tag_v"] = e.path + ".tag_v";
    } else
      env["tag"] = e.path + ".tag";
    Scala body(hitTest ? sectorHitBody : sectorTagBody);
    auto result = expr(body);
    require(body.peek().empty(), "unsupported TLB sector predicate");
    receiver = parent;
    env = std::move(saved);
    return result;
  }
  string sectorTag(const Entry &e, const string &address, const string &virt) {
    return sectorPredicate(e, address, virt, false);
  }
  string hit(const Entry &e, const string &address, bool sector = false,
             const string &virt = "") {
    if (!e.superpage) {
      auto valid = e.path + ".valid";
      if (sector)
        return sectorPredicate(e, address, virt, true);
      valid += "[" +
               named(prefix("idx"), slice(address, lg(e.sectors) - 1, 0)) + "]";
      return op("and", valid, sectorTag(e, address, virt));
    }
    auto match = index(e.path + ".valid", 0);
    if (blocking) {
      auto outer = target;
      target = prefix("tagMatch");
      match =
          named(target, op("and", match, op("eq", e.path + ".tag_v", virt)));
      target = outer;
    }
    for (unsigned j = 0; j < levels; ++j) {
      auto skip = ignore(e, j);
      auto base = vpn - (j + 1) * levelBits;
      string same;
      if (blocking)
        same = negate(slice(op("xor", e.path + ".tag_vpn", address),
                            base + levelBits - 1, base));
      else {
        auto tag = slice(e.path + ".tag", base + levelBits - 1, base);
        auto addr = slice(address, base + levelBits - 1, base);
        same = op("eq", tag, addr);
      }
      match = op("and", match, op("or", skip, same));
    }
    return match;
  }
  void insert(const Entry &e, const string &tag, const string &level,
              const string &value, const string &virt) {
    auto base = flat(e.path);
    if (blocking) {
      assign(e.path + ".tag_vpn", tag);
      assign(e.path + ".tag_v", virt);
    } else
      assign(e.path + ".tag", tag);
    target = base + "_level";
    auto n = lg(levels - e.superOnly);
    assign(e.path + ".level",
           level == zero ? lit(0, n) : slice(level, n - 1, 0));
    target.clear();
    auto idx =
        e.sectors == 1 ? "0" : named("idx", slice(tag, lg(e.sectors) - 1, 0));
    assign(e.path + ".valid[" + idx + "]", one);
    vector<string> members;
    for (auto &[id, _] : fields)
      members.push_back(value + "." + id);
    target = base + "_data" + (e.sectors == 1 ? "_0" : "");
    assign(e.path + ".data[" + idx + "]", pack(members));
    target.clear();
  }
  void invalidate(const Entry &e) {
    for (unsigned j = 0; j < e.sectors; ++j)
      assign(index(e.path + ".valid", j), zero);
  }
  // valid zip entry_data evaluates the conversions before iterating, even
  // when the lambda only needs the valid flag.
  enum class Invalidate { Global, Fragment, Index, Virtual };
  void invalidateData(const Entry &e, Invalidate kind, const string &virt = "",
                      const string &address = "") {
    vector<string> data;
    for (unsigned j = 0; j < e.sectors; ++j)
      data.push_back(unpack(index(e.path + ".data", j)));
    for (unsigned j = 0; j < e.sectors; ++j) {
      string match;
      if (blocking)
        match = op("eq", e.path + ".tag_v", virt);
      string test;
      switch (kind) {
      case Invalidate::Global:
        test = negate(data[j] + ".g");
        break;
      case Invalidate::Fragment:
        test = data[j] + ".fragmented_superpage";
        break;
      case Invalidate::Index:
        test = op("eq", lit(j), slice(address, lg(e.sectors) - 1, 0));
        break;
      case Invalidate::Virtual:
        break;
      }
      when(match.empty()  ? test
           : test.empty() ? match
                          : op("and", match, test));
      assign(index(e.path + ".valid", j), zero);
      emit("}");
    }
  }
  void invalidateVPN(const Entry &e, const string &address,
                     const string &virt) {
    if (e.superpage) {
      when(hit(e, address, false, virt));
      invalidate(e);
      emit("}");
    } else {
      when(sectorTag(e, address, virt));
      if (blocking)
        invalidateData(e, Invalidate::Index, virt, address);
      else {
        auto idx = slice(address, lg(e.sectors) - 1, 0);
        assign(e.path + ".valid[" + idx + "]", zero);
      }
      emit("}");
    }
    if (blocking || !e.superpage) {
      auto tag = e.path + (blocking ? ".tag_vpn" : ".tag");
      when(negate(op("shr", op("xor", tag, address),
                     to_string(levelBits * (levels - 1)))));
      invalidateData(e, Invalidate::Fragment, virt);
      emit("}");
    }
  }
  string contains(const string &address, uint64_t base, int64_t mask) {
    auto offset = op("cvt", op("xor", address, lit(base)));
    auto width = std::bit_width(uint64_t(mask < 0 ? ~mask : mask)) + 1;
    auto match = op("and", offset,
                    "(" + to_string(mask) + ").S(" + to_string(width) + ".W)");
    return op("eq", op("asSInt", match), "(0).S(1.W)");
  }
  string legal(const string &address) {
    vector<string> matches;
    for (auto it = boundary.regions.rbegin(); it != boundary.regions.rend();
         ++it)
      matches.push_back(contains(address, it->base, ~int64_t(it->mask)));
    auto v = initVec("U1", matches);
    return reduce(lanes(v, matches.size()));
  }
  string homogeneous(const string &address) {
    auto &high = boundary.regions[0];
    auto &low = boundary.regions[1];
    auto home =
        op("or", zero,
           contains(address, low.base, ~int64_t(high.base | high.mask)));
    if (blocking)
      home = named(target, home);
    for (unsigned i = 0; i < 3; ++i)
      negate(zero);
    negate(op("or", zero, contains(address, low.base, high.base)));
    return home;
  }
  string fast(const string &property, unsigned lane) {
    auto value = [&](const diplomacy::Region &r) {
      if (property == "supportsGet")
        return r.get.max > 0;
      if (property == "supportsPutFull")
        return r.putFull.max > 0;
      if (property == "supportsAcquireT")
        return r.acquireT.max > 0;
      if (property == "executable")
        return r.executable;
      if (property == "regionType")
        return r.kind == "PUT_EFFECTS" || r.kind == "GET_EFFECTS";
      require(property == "supportsLogical" || property == "supportsArithmetic",
              "unknown TL permission " + property);
      return false;
    };
    auto &high = boundary.regions[0];
    auto &low = boundary.regions[1];
    auto address = index("mpu_physaddr", lane);
    string result;
    if (value(high) == value(low)) {
      contains(address, low.base, 0);
      result = flag(value(high));
    } else {
      auto a = contains(address, low.base, high.base);
      auto b = contains(address, high.base, high.base);
      auto d = op("mux", a, flag(value(low)), zero);
      auto e = op("mux", b, flag(value(high)), zero);
      result = wire(wireStem(), "U1", op("or", d, e));
    }
    return op("and", index("legal_address", lane), result);
  }
  void touch(const string &state, const string &index) {
    auto old = target;
    bool banked = state.starts_with("state_vec");
    auto n = banked ? nsmall : nsuper;
    target = banked ? flat(state) : "state_reg";
    auto touched = named(prefix("touch_way_sized"), slice(index, lg(n) - 1, 0));
    assign(state, PseudoLRU{*this}.nextState(state, touched, n));
    target = old;
  }
  string replacement(const string &set, const string &state) {
    auto n = set == "sectored_entries" ? nsmall : nsuper;
    auto alt = PseudoLRU{*this}.olderWay(state, n);
    auto outer = target;
    target = prefix("valids");
    vector<string> flags;
    for (const auto &e : entries)
      if (e.path.starts_with(set + "["))
        flags.push_back(reduce(lanes(e.path + ".valid", e.sectors)));
    require(flags.size() == n, "unexpected TLB replacement candidate count");
    auto valid = named(target, pack(flags));
    target = outer;
    auto full = op("andr", valid);
    auto available = op("not", valid);
    vector<string> mask;
    for (unsigned i = 0; i < flags.size(); ++i)
      mask.push_back(slice(available, i));
    string chosen = lit(flags.size() - 1);
    for (int i = int(flags.size()) - 2; i >= 0; --i)
      chosen = op("mux", mask[i], lit(i), chosen);
    return op("mux", full, alt, chosen);
  }
  std::pair<string, string> popAtLeastTwo(const string &v, unsigned n,
                                          const string &side = "") {
    auto result = [&](const string &id, const string &value) {
      return side.empty() ? value : named(prefix(side + id), value);
    };
    if (n == 1)
      return {result("One", slice(v, 0)), zero};
    auto [a, b] = popAtLeastTwo(slice(v, n / 2 - 1, 0), n / 2, "left");
    auto [c, d] = popAtLeastTwo(slice(v, n - 1, n / 2), n - n / 2, "right");
    auto any = result("One", op("or", a, c));
    auto pair = op("or", b, d);
    auto two = result("Two", op("or", pair, op("and", a, c)));
    return {any, two};
  }
  unsigned integer(Scala &s) {
    if (receiver && (s.take("nSectors.log2") || s.take("log2Ceil(nSectors)")))
      return lg(receiver->sectors);
    auto t = s.next();
    if (t == "entries" || t == "all_entries") {
      s.expect(".size");
      return nall;
    }
    if (t == "ordinary_entries") {
      s.expect(".size");
      return nordinary;
    }
    if (t == "satp") {
      s.expect(".mode.getWidth");
      return 4;
    }
    if (t == "pgIdxBits")
      return page;
    if (t == "pgLevels")
      return levels;
    if (t == "vpnBits")
      return vpn;
    if (t == "ppnBits")
      return ppn;
    if (t == "vaddrBits")
      return vaddr;
    if (t == "special_entry") {
      s.expect(".size");
      return 1;
    }
    if (t == "normal_entries") {
      s.expect("(w).size");
      return nordinary;
    }
    if (t == "io") {
      s.expect(".ptw.");
      auto mode = s.id();
      require(mode == "ptbr" || mode == "vsatp" || mode == "hgatp",
              "unsupported PTBR");
      s.expect(".mode.getWidth");
      return 4;
    }
    if (t == "(") {
      auto x = integer(s);
      s.expect("-1)");
      return x - 1;
    }
    return num(lookup(t));
  }
  // Inline commands from Rocket MemoryOpConstants or permissions from PTE.
  string method(const string &id, const string &x) {
    auto save = env;
    if (id.starts_with("is"))
      env["cmd"] = x;
    else {
      env["this"] = x;
      for (string key : {"v", "a", "r", "w", "x", "d"})
        env[key] = x + "." + key;
    }
    Scala body(methods.at(id));
    auto v = expr(body);
    require(body.peek().empty(), "unexpected body in " + id);
    env = std::move(save);
    return v;
  }
  string ref(Scala &s) {
    auto key = s.id();
    if (receiver) {
      if (key == "sectorTagMatch") {
        // sectorTagMatch has no recursive call in either Entry definition.
        require(receiverDepth == 0, "recursive TLB sector predicate");
        ++receiverDepth;
        s.expect("(");
        auto address = expr(s);
        string virt;
        if (blocking) {
          s.expect(",");
          virt = expr(s);
        }
        s.expect(")");
        auto result = sectorTag(*receiver, address, virt);
        --receiverDepth;
        return result;
      }
      require(key == "valid" || key == "vpn" ||
                  (blocking ? (key == "virtual" || key == "tag_vpn" ||
                               key == "tag_v")
                            : key == "tag"),
              "unknown TLB entry member " + key);
    }
    if (methods.contains(key)) {
      s.expect("(");
      auto receiver = key.starts_with("is") ? expr(s) : env.at("this");
      s.expect(")");
      return method(key, receiver);
    }
    if (key == "PRV") {
      s.expect(".");
      auto id = s.id();
      s.expect(".U");
      return env.at("PRV." + id);
    }
    if (key == "coreParams") {
      s.expect(".haveCFlush.B");
      return lookup("haveCFlush");
    }
    auto value = lookup(key);
    if ((vectors.contains(key) || key == "pmp") && s.take("(")) {
      auto i = integer(s);
      s.expect(")");
      value = key == "pmp" ? key + "_" + to_string(i) : index(value, i);
    }
    while (s.take(".")) {
      auto field = s.id();
      if (field == "B")
        return value;
      if (field == "U")
        return lit(num(value));
      if (field == "orR") {
        if (receiver && key == "valid")
          return reduce(lanes(value, receiver->sectors));
        if (key == "sector_hits" || key == "superpage_hits")
          return reduce(blocking ? sequences.at(key) : lanes(value, 4));
        if (key == "multipleHits")
          return reduce(lanes(value, width));
        return op("orr", value);
      }
      if (field == "asBool" && key == "reset")
        return op("asUInt", "reset");
      if (field == "asUInt" && key == "hitsVec")
        return pack(blocking ? sequences.at(key) : lanes(value, nall));
      if (field == "map") {
        s.expect("(_.");
        auto member = s.id();
        s.expect(").asUInt");
        require(key == "entries" || key == "normal_entries",
                "unsupported TLB entry collection " + key);
        auto values = blocking
                          ? sequences.at(key)
                          : lanes(value, key == "entries" ? nall : nordinary);
        for (auto &v : values)
          v += "." + member;
        return pack(values);
      }
      if (field == "additionalPgLevels")
        return zero;
      if (field == "fire")
        return op("and", value + ".ready", value + ".valid");
      if (field == "isOneOf") {
        s.expect("(");
        vector<string> choices;
        do {
          choices.push_back(op("eq", value, expr(s)));
        } while (s.take(","));
        s.expect(")");
        return reduce(choices);
      }
      if (key == "pte" && methods.contains(field)) {
        s.expect("()");
        return method(field, value);
      }
      if ((!blocking || shuttleData) && value == "io" &&
          (field == "req" || field == "resp")) {
        if (s.take(".last"))
          value = index(value + "." + field, width - 1);
        else {
          s.expect("(");
          value = index(value + "." + field, integer(s));
          s.expect(")");
        }
      } else
        value += "." + field;
    }
    if ((key == "priv" || key == "r_gpa" || key == "need_gpa_mask" ||
         value.ends_with(".addr") || value.ends_with(".vaddr") ||
         value.ends_with(".mode") || value.ends_with(".ppn") || key == "vpn") &&
        s.take("(")) {
      auto hi = integer(s);
      if (s.take("-1"))
        --hi;
      auto lo = s.take(",") ? integer(s) : hi;
      s.expect(")");
      return slice(value, hi, lo);
    }
    return value;
  }
  string vecMap(Scala &s) {
    auto group = s.id();
    if (blocking && group == "sectored_entries")
      s.expect("(memIdx)");
    s.expect(".map(");
    bool enabled = s.take(blocking ? "vm_enabled &&" : "vm_enabled(w)&&");
    s.expect("_.");
    auto fn = s.id();
    s.expect("(");
    auto addr = ref(s);
    string virt;
    if (blocking && fn != "getData") {
      s.expect(",");
      virt = expr(s);
    }
    s.expect(blocking ? "))" : ")))");
    vector<string> results;
    for (const auto &e : entries) {
      if (group == "sectored_entries" && e.superpage)
        continue;
      if (group == "superpage_entries" && !e.superOnly)
        continue;
      if (group == "ordinary_entries" && e.path == "special_entry")
        continue;
      if (fn == "getData")
        results.push_back(getData(e, addr));
      else {
        require(fn == "hit" || fn == "sectorHit",
                "unknown entry mapping " + fn);
        auto matches = hit(e, addr, fn == "sectorHit", virt);
        if (enabled)
          matches = op("and",
                       blocking ? "vm_enabled"
                                : index("vm_enabled", num(lookup("w"))),
                       matches);
        if (blocking)
          matches = named(target + "_" + to_string(results.size()), matches);
        results.push_back(matches);
      }
    }
    if (blocking) {
      sequences[target] = std::move(results);
      return target;
    }
    return initVec(fn == "getData" ? dataType : "U1", results);
  }
  string muxPPN(Scala &s) {
    auto mask = expr(s);
    s.expect(":+");
    auto extra = expr(s);
    vector<string> data;
    if (blocking) {
      s.expect(",(all_entries zip entries).map{case(entry,data)=>entry.ppn(");
      auto vpn = expr(s);
      s.expect(",data)}:+");
      auto &values = sequences.at("entries");
      for (unsigned i = 0; i < entries.size(); ++i)
        data.push_back(pageNumber(entries[i], vpn, values.at(i)));
    } else {
      s.expect(",all_entries.map(_.ppn(");
      auto vpn = expr(s);
      s.expect(")) :+");
      for (const auto &e : entries)
        data.push_back(pageNumber(e, vpn));
    }
    data.push_back(expr(s));
    s.expect(")");
    vector<string> select = blocking ? sequences.at(mask) : lanes(mask, nall);
    select.push_back(extra);
    vector<string> pieces;
    for (unsigned i = 0; i < data.size(); ++i)
      pieces.push_back(op("mux", select[i], data[i], zero));
    return wire(blocking ? target : wireStem(), bits(ppn), reduce(pieces));
  }
  string badAddress(Scala &s) {
    s.expect("val nPgLevelChoices=pgLevels-minPgLevels+1 val "
             "minVAddrBits=pgIdxBits+minPgLevels*pgLevelBits "
             "(for(i <- 0 until nPgLevelChoices)yield{"
             "val "
             "mask=((BigInt(1)<<vaddrBitsExtended)-(BigInt(1)<<(minVAddrBits+i*"
             "pgLevelBits-1))).U "
             "val maskedVAddr=");
    env["mask"] = lit((1ull << (vaddr + 1)) - (1ull << (vaddr - 1)));
    env["i"] = "0";
    auto outer = target;
    target = prefix("maskedVAddr");
    env["maskedVAddr"] = named(target, expr(s));
    target = outer;
    auto result = expr(s);
    s.expect("}).orR}");
    env.erase("i");
    return result;
  }
  // Rocket TLBEntry's virtual bit participates in both hit detection and
  // targeted invalidation. The ordinary entry encodes its sector in the VPN.
  void blockingEntries(Scala &s) {
    s.seek(
        "class TLBEntryData(implicit p:Parameters) extends CoreBundle()(p){");
    entryLayout(s);
    s.expect(
        "}class TLBEntry(val nSectors:Int,val superpage:Boolean,val "
        "superpageOnly:Boolean)"
        "(implicit p:Parameters) extends CoreBundle()(p){"
        "require(nSectors==1 || !superpage) require(!superpageOnly || "
        "superpage)"
        "val level=UInt(log2Ceil(pgLevels).W) val tag_vpn=UInt(vpnBits.W) val "
        "tag_v=Bool()"
        "val data=Vec(nSectors,UInt(new TLBEntryData().getWidth.W)) val "
        "valid=Vec(nSectors,Bool())"
        "def entry_data=data.map(_.asTypeOf(new TLBEntryData))"
        "private def sectorIdx(vpn:UInt)=vpn.extract(nSectors.log2-1,0)"
        "def "
        "getData(vpn:UInt)=OptimizationBarrier(data(sectorIdx(vpn)).asTypeOf("
        "new TLBEntryData))");
    sectorMethods(s);
    s.expect(
        "def hit(vpn:UInt,virtual:Bool):Bool={if(superpage && usingVM){"
        "var tagMatch=valid.head && (tag_v===virtual) "
        "for(j <- 0 until pgLevels){val base=(pgLevels-1-j)*pgLevelBits "
        "val n=pgLevelBits+(if(j==0)hypervisorExtraAddrBits else 0)"
        "val ignore=level < j.U || (superpageOnly && j==pgLevels-1).B "
        "tagMatch=tagMatch && (ignore || (tag_vpn ^ vpn)(base+n-1,base)===0.U)}"
        "tagMatch}else{val idx=sectorIdx(vpn) valid(idx) && "
        "sectorTagMatch(vpn,virtual)}}"
        "def ppn(vpn:UInt,data:TLBEntryData)={val "
        "supervisorVPNBits=pgLevels*pgLevelBits "
        "if(superpage && usingVM){"
        "var res=data.ppn>>pgLevelBits*(pgLevels-1) for(j <- 1 until pgLevels){"
        "val ignore=level<j.U||(superpageOnly && j==pgLevels-1).B "
        "res=Cat(res,(Mux(ignore,vpn,0.U)|data.ppn)(supervisorVPNBits-j*"
        "pgLevelBits-1,supervisorVPNBits-(j+1)*pgLevelBits))}"
        "res}else{data.ppn}}");
    s.expect(
        "def "
        "insert(vpn:UInt,virtual:Bool,level:UInt,entry:TLBEntryData):Unit={"
        "this.tag_vpn:=vpn "
        "this.tag_v:=virtual "
        "this.level:=level.extract(log2Ceil(pgLevels-superpageOnly.toInt)-1,0) "
        "val idx=sectorIdx(vpn) valid(idx):=true.B data(idx):=entry.asUInt}"
        "def invalidate():Unit={valid.foreach(_:=false.B)}"
        "def invalidate(virtual:Bool):Unit={for((v,e)<-valid zip "
        "entry_data)when(tag_v===virtual){v:=false.B}}"
        "def "
        "invalidateVPN(vpn:UInt,virtual:Bool):Unit={if(superpage){when(hit(vpn,"
        "virtual)){invalidate()}}else{"
        "when(sectorTagMatch(vpn,virtual)){for(((v,e),i)<-(valid zip "
        "entry_data).zipWithIndex)"
        "when(tag_v===virtual && i.U===sectorIdx(vpn)){v:=false.B}}}"
        "when(((tag_vpn^vpn)>>(pgLevelBits*(pgLevels-1)))===0.U){for((v,e)<-"
        "valid zip entry_data)"
        "when(tag_v===virtual && e.fragmented_superpage){v:=false.B}}}"
        "def invalidateNonGlobal(virtual:Bool):Unit={for((v,e)<-valid zip "
        "entry_data)"
        "when(tag_v===virtual && !e.g){v:=false.B}}}");
  }
  void blockingBegin(Scala &s) {
    blockingEntries(s);
    s.seek(
        "class TLB(instruction:Boolean,lgMaxSize:Int,cfg:TLBConfig)(implicit "
        "edge:TLEdgeOut,p:Parameters)extends CoreModule()(p){"
        "override def desiredName=if(instruction)\"ITLB\"else\"DTLB\""
        "val io=IO(new Bundle {val req=Flipped(Decoupled(new "
        "TLBReq(lgMaxSize)))"
        "val resp=Output(new TLBResp(lgMaxSize)) val sfence=Flipped(Valid(new "
        "SFenceReq))"
        "val ptw=new TLBPTWIO val kill=Input(Bool())})");
    connection(s);
    s.expect("val pageGranularityPMPs=pmpGranularity >= (1<<pgIdxBits) val");
    declaration(s);
    s.expect(
        "val "
        "memIdx=vpn.extract(cfg.nSectors.log2+cfg.nSets.log2-1,cfg.nSectors."
        "log2)"
        "val sectored_entries=Reg(Vec(cfg.nSets,Vec(cfg.nWays/cfg.nSectors,new "
        "TLBEntry(cfg.nSectors,false,false))))"
        "val superpage_entries=Reg(Vec(cfg.nSuperpageEntries,new "
        "TLBEntry(1,true,true)))"
        "val special_entry=(!pageGranularityPMPs).option(Reg(new "
        "TLBEntry(1,true,false)))"
        "def ordinary_entries=sectored_entries(memIdx) ++ superpage_entries "
        "def all_entries=ordinary_entries ++ special_entry "
        "def all_real_entries=sectored_entries.flatten ++ superpage_entries ++ "
        "special_entry val");
    reg("sectored_entries", vectorType(1, vectorType(nsmall, "TLBEntry")));
    reg("superpage_entries", vectorType(nsuper, "TLBEntry_2"));
    reg("special_entry", "TLBEntry_2");
    blockingState(s, 12);
  }
  void blockingState(Scala &s, unsigned regs) {
    for (unsigned i = 0; i < 4; ++i) {
      env[s.id()] = lit(i, 2);
      s.expect("::");
    }
    s.expect("Nil=Enum(4) val state=RegInit(");
    auto init = expr(s);
    s.expect(")");
    reg("state", "U2", init);
    for (unsigned i = 0; i < regs; ++i) {
      s.expect("val");
      auto id = s.id();
      s.expect("=Reg(");
      bool valid = s.take("Valid(");
      unsigned w = 1;
      if (s.take("UInt(vpnBits.W)"))
        w = vpn;
      else if (s.take("UInt(vaddrBits.W)"))
        w = vaddr;
      else if (s.take("UInt(log2Ceil(")) {
        auto group = s.id();
        if (group == "sectored_entries")
          s.expect(".head");
        s.expect(".size).W)");
        w = lg(group == "sectored_entries" ? nsmall : nsuper);
      } else
        s.expect("Bool()");
      if (valid)
        s.expect(")");
      s.expect(")");
      reg(id, (valid ? "Valid_" : "") + bits(w));
    }
  }
  // Shuttle's own TLB has the same Rocket TLBEntry methods, but no
  // special entry and no guest physical address or PMP state.
  void shuttleBegin(Scala &s) {
    Scala entriesSource(readSource(tree.rocket / "rocket/TLB.scala"));
    blockingEntries(entriesSource);
    s.seek("class ShuttleDTLB(ports:Int,lgMaxSize:Int,cfg:TLBConfig)"
           "(implicit edge:TLEdgeOut,p:Parameters)extends CoreModule()(p){"
           "val io=IO(new Bundle");
    s.skipBlock(); // Already elaborated by interpretIO.
    s.expect(")");
    connection(s);
    s.expect(
        "require(nPMPs==0) require(!usingHypervisor) require(usingVM)"
        "val sectored_entries=Reg(Vec(cfg.nSets,Vec(cfg.nWays/cfg.nSectors,new "
        "TLBEntry(cfg.nSectors,false,false))))"
        "val superpage_entries=Reg(Vec(cfg.nSuperpageEntries,new "
        "TLBEntry(1,true,true))) val");
    reg("sectored_entries", vectorType(1, vectorType(nsmall, "TLBEntry")));
    reg("superpage_entries", vectorType(nsuper, "TLBEntry_2"));
    blockingState(s, 5);
  }
  // Native evaluation of the signed SV39 virtual-address check. The linked
  // core has one translation mode and no guest physical-address extension.
  void badVADefinition(Scala &s) {
    if (shuttleData)
      s.expect(
          "def badVA:Bool={val additionalPgLevels=(satp).additionalPgLevels"
          " val extraBits=0 val signed=true");
    else
      s.expect("def badVA(guestPA:Boolean):Bool={"
               "val additionalPgLevels=(if(guestPA)io.ptw.hgatp else "
               "satp).additionalPgLevels "
               "val extraBits=if(guestPA)hypervisorExtraAddrBits else 0 "
               "val signed= !guestPA");
    s.expect("val nPgLevelChoices=pgLevels-minPgLevels+1 "
             "val minVAddrBits=pgIdxBits+minPgLevels*pgLevelBits+extraBits "
             "(for(");
    levelIndex = s.id();
    s.expect("<-0 until nPgLevelChoices)yield{"
             "val "
             "mask=((BigInt(1)<<vaddrBitsExtended)-(BigInt(1)<<(minVAddrBits+" +
             levelIndex +
             "*"
             "pgLevelBits-signed.toInt))).U "
             "val maskedVAddr=");
    badVABody = s.before("}).orR}");
    s.expect("}).orR}");
  }
  string badVA() {
    Scala source(badVABody);
    auto save = env;
    env["mask"] = lit((1ull << (vaddr + 1)) - (1ull << (vaddr - 1)));
    env[levelIndex] = "0";
    env["signed"] = one;
    env["additionalPgLevels"] = zero;
    auto outer = target;
    target = prefix("maskedVAddr");
    env["maskedVAddr"] = named(target, expr(source));
    target = outer;
    auto result = expr(source);
    require(source.peek().empty(), "unsupported badVA body");
    env = std::move(save);
    return result;
  }
  string localExpr(Scala &s) {
    auto save = env;
    auto outer = target;
    while (s.take("val")) {
      auto id = s.id();
      s.expect("=");
      target = outer + "_" + id;
      auto value = expr(s);
      env[id] = named(target, value);
    }
    target = outer;
    auto value = expr(s);
    s.expect("}");
    env = std::move(save);
    return value;
  }
  bool blockingDeclaration(Scala &s, const string &id) {
    if (id == "sector_hits" || id == "superpage_hits" || id == "hitsVec" ||
        id == "entries") {
      vecMap(s);
    } else if (id == "normal_entries") {
      s.expect("entries.take(ordinary_entries.size)");
      auto &all = sequences.at("entries");
      sequences[id] = vector<string>(all.begin(), all.begin() + nordinary);
    } else if (id == "r_memIdx") {
      s.expect("r_refill_tag.extract(cfg.nSectors.log2+cfg.nSets.log2-1,cfg."
               "nSectors.log2)");
    } else if (shuttleData && id == "memIdx") {
      // nSets == 1, so a lookup always reads the first set.
      s.expect(
          "vpn.extract(cfg.nSectors.log2+cfg.nSets.log2-1,cfg.nSectors.log2)"
          "def ordinary_entries=sectored_entries(memIdx) ++ superpage_entries "
          "def all_entries=ordinary_entries");
    } else if (s.take("RegInit(")) {
      auto value = expr(s);
      s.expect(")");
      reg(id, "U1", value);
    } else if (s.take("Module(new")) {
      if (s.take("PMPChecker(lgMaxSize)"))
        instantiate(id, "PMPChecker_s" + to_string(lg(nbytes)));
      else {
        s.expect("PMAChecker(edge.manager)(p)");
        instantiate(id, "PMAChecker");
      }
      s.expect(")");
    } else if (
        s.take(
            "new SetAssocLRU(cfg.nSets,sectored_entries.head.size,\"plru\")")) {
      auto w = nsmall - 1;
      reg("state_reg", bits(w), lit(0, w));
      auto init = wire("_state_vec_WIRE", vectorType(1, bits(w)));
      assign(index(init, 0), lit(0, w));
      env[id] = index(reg("state_vec", vectorType(1, bits(w)), init), 0);
    } else
      return false;
    return true;
  }
  string atom(Scala &s) {
    if (blocking) {
      if (s.take("if(usingVM)")) {
        auto value = expr(s);
        s.expect("else 0.U");
        return value;
      }
      if (s.take("if(instruction)")) {
        if (!instruction) {
          s.expect("gf_inst_array else");
          return expr(s);
        }
        auto value = expr(s);
        s.expect("else gf_ld_array | gf_st_array");
        return value;
      }
      if (s.take("if(usingAtomicsInCache) c_array else 0.U"))
        return env.at("usingAtomicsInCache") == one ? "c_array" : zero;
      if (s.take("if(!usingHypervisor) false.B else vm_enabled && !stage1_en "
                 "&& badVA(true)"))
        return zero;
      if (s.take(shuttleData ? "badVA" : "badVA(false)"))
        return badVA();
      if (s.take(
              "special_entry.map(e=>e.ppn(vpn,e.getData(vpn))).getOrElse(0.U)"))
        return pageNumber(entries.back(), "vpn");
      if (s.take("p(DebugModuleKey).map(dmp=>dmp.address.contains(")) {
        auto addr = expr(s);
        s.expect(")).getOrElse(false.B)");
        return contains(addr, debugBase, ~int64_t(debugMask));
      }
      if (s.take("0.U(pal_array.getWidth.W)"))
        return lit(0, nall + 1);
    }
    if (s.take("!"))
      return negate(atom(s));
    if (s.take("~"))
      return op("not", atom(s));
    if (s.take("false.B"))
      return zero;
    if (s.take("true.B"))
      return one;
    if (s.take("0.U(pal_array(w).getWidth.W)"))
      return lit(0, nall + 1);
    if (s.take("0.U"))
      return zero;
    if (s.take("1.U"))
      return one;
    if (s.take("special_entry.nonEmpty.B"))
      return one;
    if (s.take("special_entry.map(_.ppn(")) {
      auto addr = expr(s);
      s.expect(")).getOrElse(0.U)");
      return pageNumber(entries.back(), addr);
    }
    if (s.take("(pgLevels-1).U"))
      return lit(levels - 1);
    if (s.take("(instruction || !usingDataScratchpad).B"))
      return one;
    if (s.take("(usingDataScratchpad || usingAtomicsOnlyForIO).B"))
      return flag(core.at("useAtomicsOnlyForIO").asBool());
    if (s.take("(")) {
      auto v = expr(s);
      s.expect(")");
      if (s.take(".orR"))
        return op("orr", v);
      return v;
    }
    if (s.take("if(!usingVM || (minPgLevels==pgLevels && "
               "vaddrBits==vaddrBitsExtended)) false.B else"))
      return expr(s);
    if (s.take("if(special_entry.isEmpty) true.B else"))
      return expr(s);
    if (s.take("{"))
      return blocking ? localExpr(s) : badAddress(s);
    if (s.take("UIntToOH(")) {
      auto arg = expr(s);
      s.expect(")");
      return op("dshl", one, arg);
    }
    if (s.take("Cat(")) {
      auto a = expr(s);
      s.expect(",");
      auto b = expr(s);
      s.expect(")");
      return op("cat", a, b);
    }
    if (s.take("Fill(")) {
      auto n = integer(s);
      s.expect(",");
      auto v = expr(s);
      s.expect(")");
      require(n > 0 && n < 64, "unsupported TLB Fill width");
      return n == 1 ? v : op("mux", v, lit((1ull << n) - 1, n), lit(0, n));
    }
    if (s.take("Mux(") || s.take("Mux[UInt](")) {
      auto cond = expr(s);
      s.expect(",");
      auto a = expr(s);
      s.expect(",");
      auto b = expr(s);
      s.expect(")");
      return op("mux", cond, a, b);
    }
    if (s.take("Mux1H("))
      return muxPPN(s);
    if (s.take("VecInit("))
      return vecMap(s);
    if (s.take("edge.manager.findSafe(")) {
      auto addr = ref(s);
      s.expect(").reduce(_||_)");
      return legal(addr);
    }
    if (s.take("edge.manager.managers.forall(m=> !m.supportsAcquireB || "
               "m.supportsHint).B"))
      return zero;
    if (s.take("fastCheck(")) {
      s.take("Seq(RegionType.PUT_EFFECTS,RegionType.GET_EFFECTS) contains");
      s.expect("_.");
      auto member = s.id();
      s.expect(",");
      auto w = integer(s);
      s.expect(")");
      return fast(member, w);
    }
    if (s.take("TLBPageLookup(edge.manager.managers,xLen,p(CacheBlockBytes),"
               "BigInt(1)<<pgIdxBits,1<<lgMaxSize)(")) {
      auto addr = expr(s);
      s.expect(").homogeneous");
      return homogeneous(addr);
    }
    if (s.take("PopCountAtLeast(")) {
      auto x = expr(s);
      s.expect(",2)");
      return popAtLeastTwo(x, nall).second;
    }
    if (s.take("OHToUInt(")) {
      auto src = ref(s);
      s.expect(")");
      auto values = blocking ? sequences.at(src) : lanes(src, 4);
      return PseudoLRU{*this}.oneHot(pack(values), values.size());
    }
    if (s.take("replacementEntry(")) {
      auto set = s.id();
      if (blocking && set == "sectored_entries")
        s.expect("(memIdx)");
      s.expect(",");
      auto state = lookup(s.id());
      s.expect(".way");
      if (blocking && set == "sectored_entries")
        s.expect("(memIdx)");
      s.expect(")");
      return replacement(set, state);
    }
    return ref(s);
  }
  string expr(Scala &s, int minPrec = 0) {
    static const std::map<string_view, std::pair<int, string>> operators{
        {"^", {1, "xor"}},   {"||", {0, "or"}},  {"|", {0, "or"}},
        {"&&", {1, "and"}},  {"&", {1, "and"}},  {"===", {2, "eq"}},
        {"=/=", {2, "neq"}}, {"<", {3, "lt"}},   {"<=", {3, "leq"}},
        {"<<", {3, "shl"}},  {">>", {3, "shr"}}, {"-", {4, "sub"}}};
    auto x = atom(s);
    while (true) {
      auto it = operators.find(s.peek());
      if (it == operators.end() || it->second.first < minPrec)
        break;
      auto [prec, fn] = it->second;
      s.next();
      if (fn == "shl" || fn == "shr")
        x = op(fn, x, to_string(integer(s)));
      else {
        auto y = expr(s, prec + 1);
        x = op(fn, x, y);
        if (fn == "sub")
          x = op("tail", x, "1");
      }
    }
    return x;
  }
  string mapType(const string &id) {
    if (id == "vpn")
      return bits(vpn);
    if (id == "mpu_ppn")
      return bits(vpn + 1);
    if (id == "mpu_physaddr")
      return bits(vaddr + 1);
    if (id == "ppn")
      return bits(ppn);
    if (id == "sector_hits")
      return vec(nsmall);
    if (id == "superpage_hits")
      return vec(nsuper);
    if (id == "hitsVec")
      return vec(nall);
    if (id == "real_hits" || id == "priv_rw_ok" || id == "priv_x_ok")
      return bits(nall);
    if (id == "hits" || id.find("_array") != string::npos ||
        id == "lrscAllowed")
      return bits(nall + 1);
    if (id == "entries" || id == "normal_entries")
      return vectorType(id == "entries" ? nall : nordinary, "EntryData");
    return "U1";
  }
  void declaration(Scala &s) {
    auto id = s.id();
    s.expect("=");
    target = id;
    if (blocking && blockingDeclaration(s, id))
      return;
    if (s.take("widthMap(w=>")) {
      env["w"] = "0";
      auto value = expr(s);
      s.expect(")");
      wire(id, vectorType(width, mapType(id)));
      assign(index(id, 0), value);
      vectors.insert(id);
    } else if (s.take("new PseudoLRU(")) {
      auto group = s.id();
      s.expect(".size)");
      auto w = (group == "sectored_entries" ? nsmall : nsuper) - 1;
      env[id] = reg("state_reg", bits(w), lit(0, w));
    } else if (s.take("Wire(new " + dataType + ")"))
      wire(id, dataType);
    else if (id == "nPhysicalEntries") {
      auto physical = num(s.next());
      if (!shuttleData) {
        s.expect("+ special_entry.size");
        ++physical;
      }
      env[id] = to_string(physical);
    } else {
      auto x = expr(s);
      env[id] = named(id, x);
    }
  }
  void insertStmt(Scala &s, const Entry &e) {
    s.expect("insert(");
    auto tag = expr(s);
    s.expect(",");
    string virt;
    if (blocking) {
      virt = expr(s);
      s.expect(",");
    }
    auto level = expr(s);
    s.expect(",");
    auto data = expr(s);
    s.expect(")");
    insert(e, tag, level, data, virt);
  }
  void whenStmt(Scala &s, const Entry *e) {
    target.clear();
    s.expect("(");
    auto cond = expr(s);
    s.expect("){");
    when(cond);
    statements(s, true, e);
    if (s.take(".elsewhen")) {
      emit("} else {");
      whenStmt(s, e);
    } else if (s.take(".otherwise{")) {
      emit("} else {");
      statements(s, true, e);
    }
    emit("}");
  }
  void loop(Scala &s) {
    string mode;
    bool single = false;
    if (shuttleData && s.take("(i <- (0 until ports).reverse){"))
      mode = "ports";
    else if (s.take("(w <- 0 until " + laneParameter + "){"))
      mode = "lane";
    else if (s.take(blocking ? "(e <- all_real_entries){"
                             : "(e <- all_entries){"))
      mode = "all";
    else {
      s.expect("((e,i)<-");
      mode = s.id();
      require(mode == "sectored_entries" || mode == "superpage_entries",
              "unknown TLB collection");
      if (blocking && mode == "sectored_entries")
        s.expect("(r_memIdx)");
      s.expect(".zipWithIndex)");
      single = true;
    }
    int depth = single ? 0 : 1;
    string body;
    do {
      auto token = s.next();
      if (token == "{")
        ++depth;
      if (token == "}")
        --depth;
      if (depth || single)
        body += token + " ";
      if (single && depth == 0 && token != "}")
        continue;
      if (!depth)
        break;
    } while (true);
    if (mode == "lane" || mode == "ports") {
      for (unsigned i = 0; i < width; ++i) {
        if (mode == "ports")
          env["i"] = to_string(width - i - 1);
        else
          env["w"] = to_string(i);
        Scala part(body);
        statements(part);
      }
    } else {
      // A nested zipWithIndex can shadow the outer port index.
      auto savedIndex = env.extract("i");
      unsigned i = 0;
      for (const auto &e : entries) {
        if (single && !e.path.starts_with(mode + "["))
          continue;
        if (single)
          env["i"] = to_string(i++);
        Scala part(body);
        statements(part, false, &e);
      }
      env.erase("i");
      env.insert(std::move(savedIndex));
    }
  }
  void connection(Scala &s) {
    auto dst = ref(s);
    s.expect(":=");
    target = flat(dst);
    if (s.take("(io.ptw.pmp:Seq[PMP])")) {
      for (unsigned i = 0; i < nPMP; ++i)
        connect("PMP", index(dst, i), index("io.ptw.pmp", i));
      return;
    }
    auto src = expr(s);
    if (src == "DontCare" && dst == "io.ptw.customCSRs") {
      string type =
          core.type == "ShuttleCoreParams" ? "CustomCSRs" : "BoomCustomCSRs";
      if (!program.bundles.at(type).leaves.empty())
        emit("invalidate(" + type + ", " + dst + ")");
    } else if (src == "DontCare" && dst == "io.ptw.req.bits")
      emit("invalidate(Valid_PTWReq, " + dst + ")");
    else
      assign(dst, src);
  }
  void assertions(Scala &s) {
    target.clear();
    auto test = expr(s);
    s.expect(")");
    when(negate(op("asUInt", "reset")));
    when(negate(test));
    def("printf", "printf(clock, \"Assertion failed\\n    at " +
                      string(blocking ? "TLB.scala" : "tlb.scala") + ":" +
                      to_string(line) + " " + assertion + "\\n\")");
    emit("}");
    def("assert", "assert(clock, " + test + ", \"\")");
    emit("}");
  }
  void statements(Scala &s, bool block = false, const Entry *entry = nullptr) {
    while (!s.peek().empty()) {
      if (block && s.take("}"))
        return;
      if (s.take("val"))
        declaration(s);
      else if (shuttleData && s.take("def all_real_entries="))
        s.expect("sectored_entries.flatten ++ superpage_entries");
      else if (shuttleData && s.take("if(i==0)")) {
        if (env.at("i") == "0") {
          s.expect("{");
          statements(s, true);
        } else
          s.skipBlock();
      } else if (blocking && s.peek() == "def")
        badVADefinition(s);
      else if (s.take("ccover(")) {
        target.clear();
        expr(s);
        s.expect(",");
        auto label = s.next();
        s.expect(",");
        auto text = s.next();
        s.expect(")");
        require(label.starts_with("\"") && text.starts_with("\""),
                "expected TLB coverage strings");
      } else if (s.take("when"))
        whenStmt(s, entry);
      else if (s.take("for"))
        loop(s);
      else if (s.take("special_entry.foreach(_.")) {
        insertStmt(s, entries.back());
        s.expect(")");
      } else if (s.take("e.")) {
        require(entry, "missing entry receiver");
        target.clear();
        if (s.take("invalidate()"))
          invalidate(*entry);
        else if (s.take("invalidateNonGlobal(")) {
          auto virt = blocking ? expr(s) : "";
          s.expect(")");
          invalidateData(*entry, Invalidate::Global, virt);
        } else if (s.take("invalidateVPN(")) {
          auto v = expr(s);
          string virt;
          if (blocking) {
            s.expect(",");
            virt = expr(s);
          }
          s.expect(")");
          invalidateVPN(*entry, v, virt);
        } else if (blocking && s.take("invalidate(")) {
          auto virt = expr(s);
          s.expect(")");
          invalidateData(*entry, Invalidate::Virtual, virt);
        } else
          insertStmt(s, *entry);
      } else if (s.take("assert("))
        assertions(s);
      else if (s.take("if(usingVM){"))
        statements(s, true);
      else if (blocking &&
               s.take("all_real_entries.foreach(_.invalidate(true.B))")) {
        target.clear();
        for (auto &e : entries)
          invalidateData(e, Invalidate::Virtual, one);
      } else if (s.take(blocking ? "all_real_entries.foreach(_.invalidate())"
                                 : "all_entries.foreach(_.invalidate())")) {
        for (auto &e : entries)
          invalidate(e);
      } else if (s.peek() == "sectored_plru" || s.peek() == "superpage_plru") {
        target.clear();
        auto state = lookup(s.id());
        s.expect(".access(");
        if (blocking && state.starts_with("state_vec"))
          s.expect("memIdx,");
        auto idx = expr(s);
        s.expect(")");
        touch(state, idx);
      } else
        connection(s);
    }
    require(!block, "unterminated TLB block");
  }
  void begin(Scala &s) {
    entryMethods(s);
    s.expect(
        "def widthMap[T <: Data](f:Int=>T)=VecInit((0 until " + laneParameter + ").map(f))"
        "val pageGranularityPMPs=pmpGranularity >= (1<<pgIdxBits)"
        "val sectored_entries=Reg(Vec((cfg.nSets*cfg.nWays)/cfg.nSectors,new "
        "Entry(cfg.nSectors,false,false)))"
        "val superpage_entries=Reg(Vec(cfg.nSuperpageEntries,new "
        "Entry(1,true,true)))"
        "val special_entry=(!pageGranularityPMPs).option(Reg(new "
        "Entry(1,true,false)))"
        "def ordinary_entries=sectored_entries ++ superpage_entries "
        "def all_entries=ordinary_entries ++ special_entry val");
    reg("sectored_entries", vectorType(nsmall, "Entry"));
    reg("superpage_entries", vectorType(nsuper, "Entry_2"));
    reg("special_entry", "Entry_2");
    for (unsigned i = 0; i < 4; ++i) {
      env[s.id()] = lit(i, 2);
      s.expect("::");
    }
    s.expect("Nil=Enum(4) val state=RegInit(");
    auto init = expr(s);
    s.expect(")");
    reg("state", "U2", init);
    for (unsigned i = 0; i < 5; ++i) {
      s.expect("val");
      auto id = s.id();
      s.expect("=Reg(");
      unsigned w = 1;
      if (s.take("UInt(vpnBits.W)"))
        w = vpn;
      else if (s.take("UInt(log2Ceil(")) {
        auto group = s.id();
        s.expect(".size).W)");
        w = lg(group == "sectored_entries" ? nsmall : nsuper);
      } else
        s.expect("Bool()");
      s.expect(")");
      reg(id, bits(w));
    }
    s.expect("val priv=if(instruction)io.ptw.status.prv else");
    env["priv"] = s.ref();
    Scala frontend(s.before("val pmp="));
    statements(frontend);
    s.expect("val pmp=Seq.fill(" + laneParameter + "){Module(new PMPChecker(lgMaxSize))}");
    for (unsigned i = 0; i < width; ++i)
      instantiate("pmp_" + to_string(i),
                  "PMPChecker_s" + to_string(lg(nbytes)));
    Scala checks(s.before("def fastCheck"));
    statements(checks);
    s.expect(
        "def fastCheck(member:TLManagerParameters=>Boolean,w:Int)="
        "legal_address(w) && "
        "edge.manager.fastProperty(mpu_physaddr(w),member,(b:Boolean)=>b.B)");
  }
  void run() {
    checkPLRU(tree);
    auto source = readSource(shuttleData ? tree.shuttle() / "dmem/TLB.scala"
                             : blocking  ? tree.rocket / "rocket/TLB.scala"
                                         : tree.boom / "lsu/tlb.scala");
    auto pos = source.find("assert(!io.sfence");
    require(pos != string::npos, "missing TLB fence assertion");
    assertion = string(
        program_detail::trim(source.substr(pos, source.find('\n', pos) - pos)));
    line = 1 + std::count(source.begin(), source.begin() + pos, '\n');
    Scala s(source);
    if (shuttleData)
      shuttleBegin(s);
    else if (blocking)
      blockingBegin(s);
    else
      begin(s);
    Scala body(s.before(blocking && !shuttleData ? "def ccover"
                                                 : "def replacementEntry"));
    statements(body);
    if (blocking && !shuttleData)
      s.before("def replacementEntry");
    s.expect("def replacementEntry(set:Seq[" +
             string(blocking ? "TLBEntry" : "Entry") +
             "],alt:UInt)={"
             "val valids=set.map(_.valid.orR).asUInt "
             "Mux(valids.andR,alt,PriorityEncoder(~valids))}}");
  }
};
} // namespace
void buildNBDTLB(Program &p, const Tree &tree, const Boundary &b,
                 const Value &tile) {
  TLB(p, tree, b, tile, "NBDTLB").run();
}
void buildITLB(Program &p, const Tree &tree, const Boundary &b,
               const Value &tile) {
  TLB(p, tree, b, tile, "ITLB").run();
}
void buildShuttleDTLB(Program &p, const Tree &tree, const Boundary &b,
                      const Value &tile) {
  TLB(p, tree, b, tile, "ShuttleDTLB").run();
}
void rocketTranslationClasses(std::set<string> &keys, const Boundary &) {
  keys.insert({"DTLB", "DTLB_Variant2", "ITLB"});
}
void buildRocketTranslation(Program &p, const Tree &tree, const Boundary &b,
                            const Value &tile) {
  require(tile.type == "RocketTileParams", "expected RocketTileParams");
  for (auto key : {"DTLB", "DTLB_Variant2", "ITLB"})
    TLB(p, tree, b, tile, key).run();
}
} // namespace native::upstream
