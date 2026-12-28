// Rocket's DCacheModuleImpl shares Scala collection, expression, memory,
// Bundle, register and assertion elaboration with the BOOM core interpreter.
namespace {
void Run::rocketCache(const Tree &t, const Boundary &b, const Value &tile,
                      const string &base) {
  rocketCacheImpl = true;
  cache = [&](auto &fn, auto &sc, auto &args) {
    return cacheIntrinsic(m(), t, b, tile, names, fn, sc, args,
                          args.size() == 3 && fn == "storeMask" ? args[2] : "");
  };
  tree = &t;
  const auto &port = b.from("dcache.node");
  auto &p = input.p;
  auto &dc = tile.at("dcache"), &core = tile.at("core");
  auto ways = dc.at("nWays").asInt(), sets = dc.at("nSets").asInt(),
       row = dc.at("rowBits").asInt(), block = dc.at("blockBytes").asInt(),
       word = core.at("xLen").asInt();
  vars["nWays"] = ways;
  vars["nSets"] = sets;
  vars["idxLSB"] = vars["blockOffBits"] = vars["lgCacheBlockBytes"] =
      width(block);
  vars["idxMSB"] = width(block * sets) - 1;
  vars["idxBits"] = width(sets);
  vars["untagBits"] = vars["tagLSB"] = width(block * sets);
  vars["rowOffBits"] = width(row / 8);
  vars["cacheBlockBytes"] = block;
  vars["rowBytes"] = row / 8;
  vars["rowWords"] = vars["beatWords"] = row / word;
  vars["rowBits"] = vars["encRowBits"] = row;
  vars["refillCycles"] = vars["cacheDataBeats"] = block / port.beatBytes;
  vars["maxUncachedInFlight"] = dc.at("nMMIOs").asInt();
  vars["mmioOffset"] = int(port.endSourceId) - integer("maxUncachedInFlight");
  vars["coreDataBytes"] = vars["wordBytes"] = vars["subWordBytes"] = word / 8;
  vars["wordOffBits"] = width(word / 8);
  vars["encBits"] = vars["eccBits"] = dc.at("dataECCBytes").asInt() * 8;
  vars["eccBytes"] = dc.at("dataECCBytes").asInt();
  vars["xBytes"] = word / 8;
  vars["xLen"] = vars["wordBits"] = vars["coreDataBits"] = vars["subWordBits"] =
      vars["encWordBits"] = word;
  vars["paddrBits"] = port.addressBits;
  vars["pgIdxBits"] = 12;
  vars["pgLevelBits"] = 9;
  vars["beatOffBits"] = width(port.beatBytes);
  vars["nPMPs"] = core.at("nPMPs").asInt();
  vars["usingDataScratchpad"] = 0;
  vars["usingAtomics"] = core.at("useAtomics").asBool();
  vars["beatBytes"] = port.beatBytes;
  vars["usingAtomicsInCache"] = core.at("useAtomics").asBool() &&
                                !core.at("useAtomicsOnlyForIO").asBool();
  vars["usingRMW"] = integer("eccBytes") > 1 || integer("usingAtomicsInCache");
  vars["usingVM"] = core.at("useVM").asBool();
  Scala hp(readSource(t.rocket / "rocket/HellaCache.scala"));
  hp.seek("def silentDrop:Boolean= !acquireBeforeRelease");
  // requireManagers checked that neither a tracked, executable manager nor
  // an uncached manager without AcquireB requires a flush on fence.i.
  vars["supports_flush"] = core.at("haveCFlush").asBool();
  require(!integer("supports_flush") && integer("usingRMW"),
          "unsupported Rocket flush / RMW configuration");
  hp.seek("def lrscBackoff=");
  vars["lrscBackoff"] = number(hp.next());
  hp.seek("def blockProbeAfterGrantCycles=");
  vars["blockProbeAfterGrantCycles"] = number(hp.next());
  hp.seek("def flushOnFenceI=cfg.scratch.isEmpty && "
          "!node.edges.out(0).manager.managers.forall(m=>"
          "!m.supportsAcquireB || !m.executable || "
          "m.regionType>=RegionType.TRACKED || "
          "m.regionType<=RegionType.IDEMPOTENT)");
  hp.seek("class HellaCacheBundle");
  hp.seek("val cpu=Flipped(new HellaCacheIO) val ptw=new TLBPTWIO() val "
          "errors=new DCacheErrors val tlb_port=new DCacheTLBPort");
  hp.seek("val(tl_out,_)=outer.node.out(0) val io=IO(new HellaCacheBundle)");
  Scala cp(readSource(t.rocket / "rocket/RocketCore.scala"));
  cp.seek("val lrscCycles:Int=");
  vars["lrscCycles"] = number(cp.next());
  Scala csr(readSource(t.rocket / "tile/CustomCSRs.scala"));
  for (auto name : {"disableDCacheClockGate", "suppressCorruptOnGrantData"}) {
    csr.seek("def " + string(name) + "=getOrElse(chickenCSR,_.value(");
    auto bit = number(csr.next());
    require(bit >= 0 && bit < word, "invalid DCache CSR bit");
    vars[name] = bit;
    csr.expect("),false.B)");
  }
  auto messages = readSource(t.rocket / "tilelink/Bundles.scala");
  for (auto op : {"AccessAck", "AccessAckData", "HintAck", "Grant", "GrantData",
                  "ReleaseAck", "NtoN"}) {
    Scala src(messages);
    src.seek("def " + string(op) + "=");
    vars[op] = uintLit(number(src.next()), string(op) == "NtoN" ? 3 : 0);
  }
  auto commands = classBody(input.load(t.rocket / "rocket/Consts.scala").root,
                            "MemoryOpConstants");
  for (size_t j = 0; j + 3 < commands.size(); ++j)
    if (commands[j].text == "def") {
      auto name = commands[j + 1].text;
      if (name.starts_with("is")) {
        auto part = commands.subspan(j);
        input.functions[name] = nextStmt(part);
      } else if (name.starts_with("M_") &&
                 commands[j + 3].text.starts_with("\"b")) {
        auto w = commands[j + 3].text;
        vars[name] = uintLit(std::stoi(w.substr(2, w.size() - 3), nullptr, 2));
      }
    }
  auto bus = "Bus_" + port.shortName();
  record(p, "RocketDCacheAuto", {"out: " + bus});
  Module dcMod(p, "DCache", "DCache", "auto", "RocketDCacheAuto");
  module = &dcMod;
  dcMod.cls.ports.replace(0, 4, program_detail::word(4));
  dcMod.cls.ports += program_detail::field("io", true) +
                     parseType("RocketHellaCacheBundle", p.bundles).encoded;
  LinkedTypes types(p);
  for (auto &[type, _] : p.bundles)
    for (auto &f : types.fields(type)) {
      input.members[type][f.name] = f.type;
      input.order[type].push_back(f.name);
    }
  m().def("nodeOut", "Wire(" + bus + ")");
  m().emit("invalidate(" + bus + ", nodeOut)");
  m().assign("auto.out", "nodeOut");
  vars["io"] = hw("io", "RocketHellaCacheBundle");
  vars["tl_out"] = hw("nodeOut", bus);
  auto root = classBody(factory.source.root, "DCacheModule");
  auto body = classBody(root, "DCacheModuleImpl");
  Scala source(readSource(t.rocket / "rocket/DCache.scala"));
  source.seek("override lazy val module=new DCacheModule(this)");
  source.seek("val clock_en_reg=Reg(Bool()) io.cpu.clock_enabled:=clock_en_reg "
              "val gated_clock=if(!cacheParams.clockGate)clock");
  // Confirm the constructor forms used by the native primitives below.
  // Their arguments still flow through the shared Scala expression evaluator.
  source.seek("val "
              "replacer=ReplacementPolicy.fromString(cacheParams."
              "replacementPolicy,nWays)");
  source.seek("val "
              "tag_array=DescribedSRAM(name=s\"${tileParams.baseName}_dcache_"
              "tag_array\","
              "desc=\"DCache Tag "
              "Array\",size=nSets,data=Vec(nWays,chiselTypeOf(metaArb.io.out."
              "bits.data)))");
  source.seek("dataArb.io.in.tail.foreach(_.bits.wdata:=dataArb.io.in.head."
              "bits.wdata)");
  source.seek("val a_queue_depth=outer.crossing match {");
  source.seek("case SynchronousCrossing(_)=>0");
  source.seek("Queue(tl_out_a,a_queue_depth,flow=true)");
  source.seek("val(tl_out_c,release_queue_empty)=if(cacheParams."
              "acquireBeforeRelease){");
  source.seek("else{(tl_out.c,true.B)}");
  source.seek(
      "val supports_flush=outer.flushOnFenceI || coreParams.haveCFlush");
  source.seek("val uncachedReqs=Reg(Vec(maxUncachedInFlight,new HellaCacheReq))"
              "val uncachedResp=WireInit(new HellaCacheReq,DontCare)");
  source.seek("val "
              "s1_meta_uncorrected=s1_meta.map(tECC.decode(_).uncorrected."
              "asTypeOf(new L1Metadata))");
  source.seek("val s1_all_data_ways=VecInit(data.io.resp ++ "
              "(!cacheParams.separateUncachedResp).option(tl_d_data_encoded))");
  source.seek("val s1_meta_decoded=s1_meta.map(tECC.decode(_))");
  source.seek("val "
              "s2_meta_correctable_errors=s1_meta_decoded.map(m=>RegEnable(m."
              "correctable,s1_meta_clk_en)).asUInt");
  source.seek("val "
              "s2_meta_uncorrectable_errors=s1_meta_decoded.map(m=>RegEnable(m."
              "uncorrectable,s1_meta_clk_en)).asUInt");
  source.seek("val "
              "s2_meta_corrected=s1_meta_decoded.map(m=>RegEnable(m.corrected,"
              "s1_meta_clk_en).asTypeOf(new L1Metadata))");
  source.seek("val "
              "s1_way_words=s1_all_data_ways.map(_.grouped(dECC.width(eccBits)*"
              "(subWordBits/eccBits)))"
              "if(cacheParams.pipelineWayMux){");
  source.seek("(for(i<-0 until "
              "wordsPerRow)yield{RegEnable(Mux1H(Mux(s1_word_en(i),s1_data_way,"
              "0.U),s1_way_words.map(_(i))),en)}).asUInt");
  source.seek("(whole_opc,whole_opc.isOneOf(uncachedGrantOpcodes),whole_opc."
              "isOneOf(uncachedGrantOpcodesWithData))");
  source.seek("val dcacheImpl=withClock(gated_clock){new DCacheModuleImpl}");
  source.seek("def "
              "encodeData(x:UInt,poison:Bool)=x.grouped(eccBits).map(dECC."
              "encode(_,if(dECC.canDetect)poison else false.B)).asUInt");
  source.seek(
      "def "
      "decodeData(x:UInt)=x.grouped(dECC.width(eccBits)).map(dECC.decode(_))"
      "def eccMask(byteMask:UInt)=byteMask.grouped(eccBytes).map(_.orR).asUInt "
      "def "
      "eccByteMask(byteMask:UInt)=FillInterleaved(eccBytes,eccMask(byteMask))");
  source.seek(
      "def addressToProbe(vaddr:UInt,paddr:UInt):TLBundleB={val res=Wire(new "
      "TLBundleB(edge.bundle))"
      "res :#= DontCare res.address:=paddr res.source:=(mmioOffset-1).U res}");
  source.seek("def acquire(vaddr:UInt,paddr:UInt,param:UInt):TLBundleA={");
  source.seek("else edge.AcquireBlock(0.U,paddr >> lgCacheBlockBytes << "
              "lgCacheBlockBytes,lgCacheBlockBytes.U,param)._2");
  for (auto name :
       {"likelyNeedsRead", "needsRead", "probeIdx", "should_pstore_drain",
        "s1Depends", "pstore1_valid_not_rmw"}) {
    auto decl =
        (string(name) == "probeIdx" || string(name).ends_with("NeedsRead") ||
         string(name) == "needsRead")
            ? root
            : body;
    while (!decl.empty() &&
           !(decl[0].text == "def" && decl.size() > 1 && decl[1].text == name))
      decl = decl.subspan(1);
    input.functions[name] = nextStmt(decl);
  }
  m().def("clock_en_reg", "Reg(U1, clock)");
  m().assign("io.cpu.clock_enabled", "clock_en_reg");
  vars["clock_en_reg"] = hw("clock_en_reg");
  auto inst = [&](string id, string key, string type) {
    m().instantiate(id, key);
    vars[id] = V(V::Inst, id, type);
  };
  vars["baseName"] = V(V::Pattern, base);
  while (!body.empty()) {
    Code line = nextStmt(body);
    try {
      if (line.size() >= 4 && line[0].text == "val") {
        auto id = line[1].text;
        if (line[3].text == "Module") {
          require(line.size() == 5 && line[4].text == "(",
                  "malformed DCache Module");
          Reader ctor{line[4].args};
          ctor.need("new");
          auto key = ctor.next().text;
          if (key == "TLB")
            inst(id, id == "tlb" ? "DTLB" : "DTLB_Variant2", "RocketTLBIO");
          else if (key == "Arbiter") {
            auto args = split(ctor.need("("));
            require(args.size() == 2 && args[0].size() == 2 &&
                        args[0][0].text == "new",
                    "malformed DCache arbiter instantiation");
            key +=
                to_string(value(args.at(1)).count()) + "_" + args.at(0)[1].text;
            auto ports = types.ports(key);
            require(ports.size() == 3 && ports.back().name == "io", "expected Arbiter IO");
            inst(id, key, ports.back().type);
          } else if (key == "DCacheDataArray") {
            auto ports = types.ports(key);
            require(ports.size() == 3 && ports.back().name == "io", "expected DCacheDataArray IO");
            inst(id, key, ports.back().type);
          } else if (key == "AMOALU")
            inst(id, key, "AMOALUIO");
          else
            reject("unsupported DCache child " + key);
          continue;
        }
        if (id == "replacer") {
          Scala repl(readSource(t.rocket / "util/Replacement.scala"));
          repl.seek("class RandomReplacement(n_ways:Int)extends "
                    "ReplacementPolicy{private val replace=Wire(Bool()) "
                    "replace:=false.B def nBits=");
          int n = number(repl.next());
          repl.seek("private val lfsr=LFSR(nBits,replace)");
          require(n == 16, "unexpected replacement width");
          m().def("replace", "Wire(U1)");
          m().assign("replace", literal(0));
          m().instantiate("lfsr_prng", "MaxPeriodFibonacciLFSR");
          m().assign("lfsr_prng.io.seed.valid", literal(0));
          vector<V> outs;
          for (int i = 0; i < n; i++) {
            m().assign(index("lfsr_prng.io.seed.bits", i), "DontCare");
            outs.push_back(hw(index("lfsr_prng.io.out", i)));
          }
          m().assign("lfsr_prng.io.increment", "replace");
          concatenate(outs, "lfsr", "lfsr");
          continue;
        }
        if (id == "tag_array") {
          auto ty =
              vecOf(ways, input.members.at("DCacheMetadataReq").at("data"));
          auto memory = base + "_dcache_tag_array";
          m().def(memory, "SyncReadMem(" + to_string(sets) + ", " + ty + ")");
          vars[id] = V(V::Memory, memory, ty);
          vars[id].i = sets;
          continue;
        }
      }
      execute(line);
    } catch (const std::exception &e) {
      reject("Rocket DCache:" + to_string(line[0].line) + " " + e.what());
    }
  }
}

bool Run::cacheStatement(Code s) {
  if (s.empty())
    return false;
  // Tuple definitions and indexed arguments must be well formed before
  // specialized paths can consume them.
  auto tuple = [&](size_t n) {
    auto xs = split(s[1].args);
    require(xs.size() == n, "wrong DCache tuple arity");
    for (auto x : xs)
      require(x.size() == 1, "expected simple DCache tuple element");
    return xs;
  };
  if (s[0].text == "data" && find(s, "<>") < s.size()) {
    auto n = find(s, "<>");
    auto lhs = value(s.first(n));
    auto rhs = value(s.subspan(n + 1));
    m().assign(lhs.ref(), rhs.ref());
    return true;
  }
  if (s.size() > 3 && s[0].text == "dataArb" && find(s, "tail") < s.size()) {
    for (unsigned i = 1; i < 4; ++i)
      m().assign(index("dataArb.io.in", i) + ".bits.wdata",
                 "dataArb.io.in[0].bits.wdata");
    return true;
  }
  if (s.size() >= 3 && s[0].text == "tl_out" && s[2].text == "a" &&
      s.back().text == "{") {
    auto a = lookup("tl_out_a");
    m().def("nodeOut_a_deq", "Wire(" + a.ty + ")");
    m().assign("nodeOut_a_deq.valid", "tl_out_a.valid");
    m().assign("nodeOut_a_deq.bits", "tl_out_a.bits");
    m().assign("tl_out_a.ready", "nodeOut_a_deq.ready");
    m().assign("nodeOut.a", "nodeOut_a_deq");
    return true;
  }
  if (s[0].text == "val" && s.size() >= 2) {
    auto name = s[1].text;
    if (name == "(" && !s[1].args.empty() && s[1].args[0].text == "tl_out_c") {
      tuple(2);
      vars["tl_out_c"] = member(lookup("tl_out"), "c", "", "");
      vars["release_queue_empty"] = uintLit(1);
      return true;
    }
    if (name == "supports_flush")
      return true;
    if (find(s, "Enum") < s.size()) {
      Reader r{s};
      r.need("val");
      vector<string> names;
      while (!r.take("Nil")) {
        names.push_back(r.next().text);
        if (!r.take("::")) {
          r.need(":");
          r.need(":");
        }
      }
      r.need("=");
      r.need("Enum");
      int n = value(r.need("(")).count();
      require(n == int(names.size()), "release state count");
      for (int i = 0; i < n; ++i)
        vars[names[i]] = uintLit(i, width(n));
      return true;
    }
    if (name == "uncachedResp") {
      m().wire(name, "HellaCacheReq");
      vars[name] = hw(name, "HellaCacheReq");
      return true;
    }
  }
  if (s[0].text == "s0_req" && find(s, "foreach") < s.size())
    return true;
  if (s.size() > 1 && s[0].text == "val" && s[1].text == "uncachedReqs") {
    auto ty = vecOf(integer("maxUncachedInFlight"), "HellaCacheReq");
    m().def("uncachedReqs", "Reg(" + ty + ", clock)");
    vars["uncachedReqs"] = hw("uncachedReqs", ty);
    return true;
  }
  if (s.size() == 5 && s[3].text == "<>" && s[4].text == "DontCare") {
    auto target = value(s.first(3));
    m().emit("invalidate(" + target.ty + ", " + target.ref() + ")");
    return true;
  }
  if (s.size() == 8 && s[1].text == "(" && s[3].text == "if" &&
      s[5].text == "{" && s[7].text == "{") {
    auto outputs = split(s[1].args);
    Code body = s[value(s[4].args).host() ? 5 : 7].args;
    require(!body.empty() && body.back().text == "(",
            "expected DCache value tuple");
    auto names = split(body.back().args);
    require(outputs.size() == names.size(), "wrong DCache tuple arity");
    body = body.first(body.size() - 1);
    while (!body.empty()) {
      auto stmt = nextStmt(body);
      if (stmt.size() > 1 && stmt[0].text == "val")
        for (size_t i = 0; i < outputs.size(); ++i)
          if (names.at(i)[0].text == stmt[1].text) {
            returnName = stmt[1].text;
            returnAs = outputs[i][0].text;
          }
      execute(stmt);
      returnName.clear();
      returnAs.clear();
    }
    for (size_t i = 0; i < outputs.size(); ++i)
      vars[outputs[i][0].text] = value(names[i]);
    return true;
  }
  if (s.size() == 7 && s[1].text == "(" && s[4].text == "." &&
      s[6].text == "(") {
    auto fn = s[5].text;
    if (fn == "onAccess" || fn == "onCacheControl" || fn == "onProbe") {
      auto outs = tuple(3);
      vector<string> args = {lookup(s[3].text).ref(), value(s[6].args).ref()};
      for (auto out : outs) {
        auto id = out[0].text;
        vars[id] = hw(id, args.size() == 2   ? "U1"
                          : args.size() == 3 ? fn == "onAccess" ? "U2" : "U3"
                                             : "ClientMetadata");
        args.push_back(id);
      }
      cache(fn, "", args);
      return true;
    }
  }
  if (s[0].text == "def") {
    require(s.size() >= 4, "incomplete DCache helper");
    if (s[1].text == "s2_store_valid" || s[1].text == "s2_store_valid_pre_kill")
      input.functions[s[1].text] = s.subspan(3);
    else
      require(input.functions.contains(s[1].text),
              "unknown DCache helper " + s[1].text);
    return true;
  }
  if (s[0].text == "ccover" || s[0].text == "ccoverNotScratchpad") {
    require(s.size() > 1, "missing cover argument");
    auto args = split(s[1].args);
    value(args.at(0));
    return true;
  }
  if (s.size() >= 2 && s[0].text == "val" &&
      (s[1].text == "lrscCount" || s[1].text == "blockProbeAfterGrantCount")) {
    require(s.size() == 5 && s[3].text == "RegInit" && s[4].text == "(",
            "invalid counter initializer");
    auto id = s[1].text;
    m().def(id, "RegInit(U, clock, reset, " + value(s[4].args).ref() + ")");
    auto count =
        id == "lrscCount" ? "lrscCycles" : "blockProbeAfterGrantCycles";
    vars[id] = hw(id, bits(width(integer(count))));
    return true;
  }
  if (s[0].text == "tl_out_a" && find(s, "lift") < s.size())
    return true;
  if (s.size() == 7 && s[1].text == "(" && s[3].text == "edge") {
    auto outs = tuple(4);
    auto src = value(s[6].args);
    bool count = s[5].text == "count";
    require(count || s[5].text == "addr_inc", "unsupported beat helper");
    vector<string> names{src.ref()};
    for (auto out : outs) {
      auto id = out[0].text;
      vars[id] = hw(id, names.size() == 4 ? count ? "U8" : "U12" : "U1");
      names.push_back(id);
    }
    cache(count ? "tlCount" : "tlAddress", "", names);
    return true;
  }
  if (s.size() == 4 && s[1].text == "(" && s[3].text == "{" &&
      !s[1].args.empty() && s[1].args[0].text == "d_opc") {
    Code body = s[3].args;
    while (!body.empty() && body[0].text == "val")
      execute(nextStmt(body));
    auto outputs = tuple(3);
    auto opc = lookup("whole_opc");
    vars[outputs[0][0].text] = opc;
    for (size_t i = 1; i < 3; ++i) {
      auto id = outputs[i][0].text;
      auto ops = lookup(i == 1 ? "uncachedGrantOpcodes"
                               : "uncachedGrantOpcodesWithData");
      vector<V> terms;
      for (auto op : ops.values())
        terms.push_back(logic("===", opc, op, "", ops.size() == 1 ? id : ""));
      vars[id] = reduce(terms, "||", "", id);
    }
    return true;
  }
  if (s[0].text == "tl_out_c" && find(s, "lift") < s.size())
    return true;
  if (s[0].text == "io" && find(s, "uncached_resp") < s.size())
    return true;
  if (s.size() >= 3 && s[0].text == "(" && s.back().text == "waiveAll") {
    auto resolve = [&](Code c) { return value(c.first(find(c, ":"))); };
    auto dest = resolve(s[0].args), src = resolve(s[s.size() - 3].args);
    auto &order = input.order.at(dest.ty);
    for (auto it = order.rbegin(); it != order.rend(); ++it)
      if (input.members.at(src.ty).contains(*it))
        m().assign(dest.ref() + "." + *it, src.ref() + "." + *it);
    return true;
  }
  if (s.size() > 4 && s[0].text == "io" && s[4].text == "s2_xcpt") {
    auto n = find(s, ":=");
    require(n + 1 < s.size(), "missing exception RHS");
    auto target = value(s.first(n));
    auto src = value(s.subspan(n + 1), flat(target.ref()));
    m().connect(target.ty, target.ref(), src.ref());
    return true;
  }
  if (s.size() > 1 && s[0].text == "val" && s[1].text == "loadgen") {
    auto args = split(s.back().args);
    require(args.size() == 6 &&
                value(args.back()).host() == integer("wordBytes"),
            "unexpected load width");
    for (unsigned i = 0; i < 5; ++i)
      load.push_back(value(args[i]).ref());
    m().def("size",
            "Wire(" + bits(width(width(integer("wordBytes")) + 1)) + ")");
    m().assign("size", load[0]);
    load[0] = "size";
    return true;
  }
  if (s.size() > 2 && s[0].text == "val" && s[1].text == "amoalus") {
    auto payload = s.back().args;
    require(payload.size() > 2 && payload[0].text == "i" &&
                payload[1].text == "=>",
            "unexpected AMO generation");
    V arms(V::List);
    for (int i = 0; i < integer("coreDataBits") / integer("xLen"); ++i) {
      Frame frame(*this);
      declare("i", i);
      Code body = Code(payload).subspan(2);
      auto ctor = nextStmt(body);
      require(ctor.size() > 3 && ctor[3].text == "Module",
              "expected AMO module");
      auto id = s[1].text + "_" + to_string(i);
      m().instantiate(id, "AMOALU");
      sourceNames[id] = ctor[1].text;
      declare(ctor[1].text, V(V::Inst, id, "AMOALUIO"));
      arms.seq.push_back(block(body, true));
    }
    declare(s[1].text, arms);
    return true;
  }
  if (s.size() >= 8 && s[1].text == "(" && !s[1].args.empty() &&
      s[1].args[0].text == "data_error") {
    require(!value(s[4].args).host() && s[7].text == "{" && !s[7].args.empty(),
            "expected non-scratchpad errors");
    auto outs = split(s[1].args), exprs = split(s[7].args.front().args);
    require(outs.size() == exprs.size(), "error tuple size");
    for (unsigned i = 0; i < outs.size(); ++i) {
      auto id = outs[i][0].text;
      vars[id] = value(exprs[i], "", id);
    }
    if (s.size() == 9) {
      Code errors = s[8].args;
      auto line = nextStmt(errors);
      if (!errors.empty() && errors.front().text == "<<") {
        auto more = nextStmt(errors);
        line = Code(line.data(), line.size() + more.size());
      }
      execute(line);
      block(errors);
    }
    return true;
  }
  if (s.size() > 5 && s[0].text == "io" && s[2].text == "errors" &&
      find(s, "foreach") < s.size())
    return true;
  if (s.size() == 4 && s[0].text == "property" && s[2].text == "cover") {
    require(!s[3].args.empty(), "missing cover property");
    auto args = split(s[3].args.back().args);
    require(args.size() == 3 && args[1].back().args.empty(),
            "unsupported excluded cross property");
    auto axes = value(args[0]).values();
    auto cross = [&](auto &self, size_t i) -> vector<V> {
      vector<V> out;
      for (auto &item : axes.at(i).values()) {
        if (i + 1 == axes.size())
          out.push_back(item);
        else
          for (auto &other : self(self, i + 1))
            out.push_back(logic("&&", item, other, ""));
      }
      return out;
    };
    cross(cross, 0);
    return true;
  }
  return false;
}
std::optional<V> Run::cacheExpression(Code c, const string &sc,
                                      const string &bind) {
  if (c.empty())
    return std::nullopt;
  if (c.size() > 3 && c.back().text == "(" &&
      c[c.size() - 2].text == "getOrElse" && find(c, "idx") < c.size())
    return value(c.back().args, sc, bind);
  if (c.size() == 1 && c[0].text == "{" &&
      find(c[0].args, "foldLeft") < c[0].args.size()) {
    Code inner = c[0].args;
    auto decl = nextStmt(inner);
    auto i = find(decl, "foldLeft");
    require(i >= 2 && i + 2 < decl.size(), "missing mask fold");
    Code body = decl[i + 2].args;
    require(body.size() >= 3 && body[0].text == "case" && body[1].text == "(",
            "invalid mask fold");
    auto mask = value(decl[i + 1].args, sc);
    Frame f(*this);
    auto old = prefix;
    prefix = join(sc, decl[1].text);
    for (int level = width(integer("subWordBytes"));
         level < integer("rowOffBits"); ++level) {
      declare("in", mask);
      declare("i", level);
      auto lines = body.subspan(3);
      while (!lines.empty() && lines[0].text == "val")
        execute(nextStmt(lines));
      require(lines.size() >= 3 && lines[0].text == "upper" &&
                  lines.back().text == "lower",
              "unexpected mask return");
      mask = concatenate(vector<V>{lookup("lower"), lookup("upper")}, prefix,
                         prefix);
    }
    prefix = old;
    declare(decl[1].text, mask);
    return value(inner, sc, bind);
  }
  if (c.size() == 3 && c[2].text == "log2")
    return V(width(integer(c[0].text)));
  if (c.size() == 2 && c.front().text == "BigInt")
    return value(c[1].args);
  if (c.size() == 4 && c[1].text == "." && c[2].text == "isValid" &&
      c[3].text == "(")
    return logic(">", hw(lookup(c[0].text).ref() + ".state", "U2"),
                 uintLit(0, 2), sc, bind);
  if (c.size() == 6 && c[4].text == "isValid")
    return logic(">", hw(value(c.first(3)).ref() + ".state", "U2"),
                 uintLit(0, 2), sc, bind);
  if (c.size() == 5 && c[2].text == "coh" && c.back().text == "asUInt")
    return hw(value(c.first(3)).ref() + ".state", "U2");
  if (c[0].text == "s1_meta" && c.size() == 4 && c[2].text == "map" &&
      sc == "s1_meta_decoded")
    return lookup("s1_meta");
  if ((c[0].text == "s1_meta" && sc == "s1_meta_uncorrected") ||
      c[0].text == "s1_meta_decoded") {
    V out(V::List);
    auto xs = lookup(c[0].text).values();
    bool error = sc.ends_with("_errors");
    for (size_t i = 0; i < xs.size(); ++i) {
      auto src = xs[i];
      if (sc != "s1_meta_uncorrected") {
        if (error)
          src = uintLit(0);
        auto reg = fresh(sc + "_r");
        m().def(reg, "Reg(" + src.ty + ", clock)");
        m().emit("when (" + lookup("s1_meta_clk_en").ref() + ") {");
        m().assign(reg, src.ref());
        m().emit("}");
        src = hw(reg, src.ty);
      }
      if (error)
        out.seq.push_back(src);
      else {
        auto rec = sc + "_" + to_string(i);
        m().def(rec, "Wire(L1Metadata)");
        auto flat = fresh("_" + sc + "_WIRE");
        m().def(flat, "Wire(" + src.ty + ")");
        m().assign(flat, src.ref());
        auto tagWidth = integer("paddrBits") - integer("tagLSB");
        m().assign(rec + ".tag",
                   extract(hw(flat, src.ty), tagWidth - 1, 0, sc).ref());
        m().assign(rec + ".coh.state",
                   extract(hw(flat, src.ty), tagWidth + 1, tagWidth, sc).ref());
        out.seq.push_back(hw(rec, "L1Metadata"));
      }
    }
    if (error)
      return concatenate(out.seq, sc, bind);
    return out;
  }
  if (sc == "s1_meta_hit_state" && c.size() == 4 && c[2].text == "asTypeOf") {
    auto raw = value(c[0].args, sc);
    m().def(sc + "_meta", "Wire(ClientMetadata)");
    m().assign(sc + "_meta.state", uintLit(0, 2).ref());
    auto result = fresh(bind), wire = fresh("_" + sc + "_WIRE");
    m().def(result, "Wire(ClientMetadata)");
    m().def(wire, "Wire(U2)");
    m().assign(wire, raw.ref());
    m().assign(result + ".state", extract(hw(wire, "U2"), 1, 0, sc).ref());
    return hw(result, "ClientMetadata");
  }
  if (c.size() == 2 && c[0].text == "encodeData") {
    auto arg = split(c[1].args);
    require(arg.size() == 2, "expected data and poison arguments");
    auto src = value(arg[0], sc);
    value(arg[1], sc);
    vector<V> bytes;
    int ecc = integer("eccBits");
    for (int i = 0; i < src.width(); i += ecc)
      bytes.push_back(extract(src, i + ecc - 1, i, sc));
    return concatenate(bytes, sc, bind);
  }
  if (c.size() == 4 && c[0].text == "(" && c[2].text == "option") {
    V out(V::List);
    require(!c[0].args.empty() &&
                c[0].args.back().text == "separateUncachedResp",
            "unexpected Option");
    out.seq.push_back(value(c[3].args, sc));
    return out;
  }
  if (c[0].text == "new" && c.size() == 5 && c[1].text == "StoreGen" &&
      c[4].text == "mask") {
    auto parts = split(c[2].args);
    require(parts.size() >= 2, "missing StoreGen arguments");
    auto typ = value(parts[0], sc), addr = value(parts[1], sc);
    return hw(cache("storeMask", sc, {typ.ref(), addr.ref(), bind}), "U8");
  }
  if (c.size() == 1 && c[0].text == "{" && sc == "s2_data") {
    Frame frame(*this);
    Code body = c[0].args;
    auto old = prefix;
    prefix = sc;
    for (int i = 0; i < 3; ++i)
      execute(nextStmt(body));
    auto decl = nextStmt(body);
    require(decl.size() >= 2 && decl[1].text == "s1_way_words",
            "expected s1_way_words");
    auto all = lookup("s1_all_data_ways").values();
    int words = integer("wordsPerRow"), w = integer("subWordBits");
    vector<vector<V>> parts(words);
    for (unsigned i = 0; i < all.size(); ++i)
      for (int j = 0; j < words; ++j)
        parts[j].push_back(extract(
            all[i], w * (j + 1) - 1, w * j, sc,
            join(join(join(sc, decl[1].text), to_string(i)), to_string(j))));
    require(!body.empty() && body.back().text == "{" && body[0].text == "if",
            "unexpected way mux");
    Code branch = body.back().args;
    execute(nextStmt(branch));
    vector<V> outs;
    for (int i = 0; i < words; ++i) {
      auto way = mux(extract(lookup("s1_word_en"), i, i, sc),
                     lookup("s1_data_way"), uintLit(0), sc);
      vector<V> controls;
      for (unsigned j = 0; j < all.size(); ++j)
        controls.push_back(extract(way, j, j, sc));
      auto choice = muxOne(controls, parts[i], sc);
      auto reg = fresh(sc + "_r");
      m().def(reg, "Reg(" + choice.ty + ", clock)");
      m().emit("when (" + lookup("en").ref() + ") {");
      m().assign(reg, choice.ref());
      m().emit("}");
      outs.push_back(hw(reg, choice.ty));
    }
    prefix = old;
    return concatenate(outs, sc, bind);
  }
  if (c.size() == 2 && c[0].text == "decodeData") {
    V result(V::List);
    auto src = value(c[1].args, sc);
    int ecc = integer("eccBits");
    for (int i = 0; i < src.width(); i += ecc)
      result.seq.push_back(extract(src, i + ecc - 1, i, ""));
    return result;
  }
  if (c.size() == 6 && c[0].text == "s2_data_decoded" &&
      c.back().text == "orR") {
    vector<V> values;
    require(!c[3].args.empty(), "missing ECC predicate");
    for (int i = 0; i < lookup(c[0].text).size(); ++i)
      values.push_back(c[3].args.back().text == "error"
                           ? logic("||", uintLit(0), uintLit(0), sc)
                           : uintLit(0));
    return reduce(values, "||", sc, bind);
  }
  if (c.size() == 3 && c[0].text == "(" && c.back().text == "asUInt" &&
      !c[0].args.empty() && c[0].args.front().text == "s2_data_decoded")
    return concatenate(lookup("s2_data_decoded").seq, sc, bind);
  if (c.size() == 2 && c[0].text == "UIntToOH") {
    auto args = split(c[1].args);
    if (args.size() == 1) {
      auto src = value(args[0], sc);
      return node(sc, "dshl(" + literal(1) + ", " + src.ref() + ")", bind,
                  bits(integer("nWays")));
    }
    if (args.size() == 2) {
      auto src = value(args[0], sc);
      auto n = value(args[1]).count();
      require(n >= 2, "narrow one hot");
      auto amt = extract(src, width(n) - 1, 0, sc, join(sc, "shiftAmount"));
      auto shifted = logic("<<", uintLit(1), amt, sc);
      return extract(shifted, n - 1, 0, sc, bind);
    }
  }
  if (c.size() == 3 && c[1].text == "=/=" && vars.contains(c[0].text) &&
      lookup(c[0].text).ty == "ClientMetadata") {
    auto eq = logic("===", lookup(c[0].text), lookup(c[2].text), sc);
    return logic("===", eq, uintLit(0), sc, bind);
  }
  if (c.size() == 4 && c[0].text == "tECC" && c[2].text == "encode") {
    auto old = prefix;
    prefix = sc;
    auto result = c[3].text == "{" ? block(c[3].args, true, bind)
                                   : value(c[3].args, sc, bind);
    prefix = old;
    return result;
  }
  if (c.size() == 3 && c[0].text == "ClientMetadata" &&
      c[2].text == "onReset") {
    auto meta = fresh(join(sc, "meta"));
    m().def(meta, "Wire(ClientMetadata)");
    m().assign(meta + ".state", uintLit(0, 2).ref());
    return hw(meta, "ClientMetadata");
  }
  if (c.size() == 4 && c[0].text == "L1Metadata" && c[3].text == "asUInt") {
    auto args = split(c[1].args);
    require(args.size() == 2, "expected L1Metadata tag and coherence state");
    auto tag = value(args[0], sc), coh = value(args[1], sc);
    auto meta = fresh(join(sc, "meta"));
    m().def(meta, "Wire(L1Metadata)");
    m().assign(meta + ".tag", tag.ref());
    m().assign(meta + ".coh", coh.ref());
    return node(sc, "cat(" + meta + ".coh.state, " + meta + ".tag)", bind,
                "U22");
  }
  if (c.size() == 3 && c[2].text == "asUInt" && vars.contains(c[0].text) &&
      lookup(c[0].text).ty == "L1Metadata") {
    auto meta = lookup(c[0].text).ref();
    return node(sc, "cat(" + meta + ".coh.state, " + meta + ".tag)", bind,
                "U22");
  }
  if (c.size() == 1 &&
      (c[0].text == "s2_store_valid" || c[0].text == "s2_store_valid_pre_kill"))
    return value(input.functions.at(c[0].text), sc, bind);
  if (c[0].text == "{" && c.size() == 3 && c[2].text == "asUInt" &&
      c[0].args.size() >= 3 && c[0].args[0].text == "for") {
    Code body = c[0].args;
    auto gen = body[1].args;
    require(gen.size() >= 2 && gen[1].text == "<-" && body[2].text == "yield",
            "bad byte loop");
    auto collection = value(Code(gen).subspan(2));
    Frame frame(*this);
    vector<V> lanes;
    for (auto &index : collection.values()) {
      declare(gen[0].text, index);
      lanes.push_back(value(body.subspan(3), sc));
    }
    return concatenate(lanes, sc, bind);
  }
  if (c[0].text == "{" && c.size() == 1 && !c[0].args.empty() &&
      (c[0].args[0].text == "val" || c[0].args[0].text == "require")) {
    auto old = prefix;
    prefix = sc;
    Frame frame(*this);
    auto oldReturn = returnName, oldAs = returnAs;
    returnName = c[0].args.back().text;
    returnAs = bind;
    auto result = block(c[0].args, true, bind);
    prefix = old;
    returnName = oldReturn;
    returnAs = oldAs;
    return result;
  }
  if (c[0].text == "dataArb" && c.back().text == "asUInt" &&
      find(c, "grouped") < c.size()) {
    auto bits = unpack(value(c.first(find(c, "asBools") - 1), sc), sc);
    return reduce(bits, "||", sc, bind);
  }
  if (c.size() == 2 && (c[0].text == "eccMask" || c[0].text == "eccByteMask" ||
                        c[0].text == "FillInterleaved")) {
    bool fill = c[0].text == "FillInterleaved";
    auto arg = split(c[1].args);
    require(arg.size() == (fill ? 2 : 1), "incorrect byte mask argument count");
    auto src = value(arg.back(), sc);
    if (!fill) {
      vector<V> lanes;
      for (int i = 0; i < integer("wordBytes"); ++i)
        lanes.push_back(extract(src, i, i, sc));
      for (auto &bit : lanes)
        bit = node(sc, "orr(" + bit.ref() + ")");
      src = concatenate(lanes, sc, c[0].text == "eccMask" ? bind : "");
      if (c[0].text == "eccMask")
        return src;
    }
    auto n = fill ? integer("rowWords") : integer("wordBytes");
    vector<V> lanes;
    for (int i = 0; i < n; ++i)
      lanes.push_back(extract(src, i, i, sc));
    return concatenate(lanes, sc, bind);
  }
  if (c.size() == 3 && c[0].text == "cacheParams") {
    if (c[2].text == "clockGate" || c[2].text == "acquireBeforeRelease" ||
        c[2].text == "pipelineWayMux" || c[2].text == "separateUncachedResp")
      return V(0);
    if (c[2].text == "silentDrop")
      return V(1);
  }
  if (c.size() == 5 && c[0].text == "cacheParams" && c.back().text == "B")
    return uintLit(value(c.first(3)).host());
  if (c.size() == 3 && c[1].text == "min")
    return V(std::min(value(c.first(1)).host(), value(c.last(1)).host()));
  if (c.size() == 6 && c[0].text == "edge" &&
      (c[2].text == "Get" || c[2].text == "Put")) {
    auto type = input.members.at(lookup("tl_out_a").ty).at("bits");
    vector<string> args{type};
    for (auto x : split(c[3].args))
      args.push_back(value(x, sc).ref());
    return hw(cache(c[2].text, sc, args), type);
  }
  if (c.size() == 5 && c[0].text == "if" && sc == "atomics") {
    Code body = c.back().args;
    auto old = prefix;
    prefix = sc;
    execute(nextStmt(body));
    prefix = old;
    auto type = input.members.at(lookup("tl_out_a").ty).at("bits");
    m().def(bind, "Wire(" + type + ")");
    m().emit("invalidate(" + type + ", " + bind + ")");
    return hw(bind, type);
  }
  if (c.size() == 2 && c[0].text == "acquire") {
    auto args = split(c[1].args);
    require(args.size() == 3, "expected acquire arguments");
    auto addr = value(args[1], sc), param = value(args[2], sc);
    auto shift = integer("lgCacheBlockBytes");
    auto aligned = logic("<<", logic(">>", addr, shift, sc), shift, sc);
    auto type = input.members.at(lookup("tl_out_a").ty).at("bits");
    return hw(cache("AcquireBlock", sc,
                    {type, literal(0), aligned.ref(), uintLit(shift).ref(),
                     param.ref()}),
              type);
  }
  if (c.size() == 4 && c[2].text == "onGrant") {
    auto args = split(c[3].args);
    require(args.size() == 2, "expected onGrant arguments");
    auto cmd = value(args[0], sc), param = value(args[1], sc);
    return hw(cache("onGrant", sc, {cmd.ref(), param.ref()}), "ClientMetadata");
  }
  if (c.size() == 7 && (c.back().text == "suppressCorruptOnGrantData" ||
                        c.back().text == "disableDCacheClockGate")) {
    int bit = integer(c.back().text);
    return extract(hw("io.ptw.customCSRs.csrs[0].value", "U64"), bit, bit, sc,
                   bind);
  }
  if (c.size() == 4 && c[0].text == "edge" && c[2].text == "GrantAck") {
    auto d = value(c[3].args, sc);
    auto type =
        input.members.at(member(lookup("tl_out"), "e", "", "").ty).at("bits");
    auto wire = fresh(join(sc, "e"));
    m().def(wire, "Wire(" + type + ")");
    m().assign(wire + ".sink", d.ref() + ".sink");
    return hw(wire, type);
  }
  if (c.size() == 3 && c[0].text == "replacer") {
    if (c.back().text == "perSet")
      return V(0);
    if (c.back().text == "way")
      return extract(hw("lfsr", "U16"), width(integer("nWays")) - 1, 0, sc,
                     bind);
  }
  if (c.size() >= 4 && c[0].text == "edge" &&
      (c[2].text == "ProbeAck" || c[2].text == "Release")) {
    auto type = input.members.at(lookup("tl_out_c").ty).at("bits");
    std::map<string, string> fields;
    for (auto arg : split(c[3].args)) {
      require(arg.size() >= 3 && arg[1].text == "=",
              "named C message argument");
      fields[arg[0].text] = value(arg.subspan(2), sc).ref();
    }
    vector<string> args;
    if (c[2].text == "ProbeAck") {
      auto b = fields.at("b");
      args = {type, fields.at("reportPermissions"), b + ".size", b + ".source",
              b + ".address"};
    } else
      args = {type, fields.at("shrinkPermissions"), fields.at("lgSize"),
              fields.at("fromSource"), fields.at("toAddress")};
    if (fields.contains("data"))
      args.push_back(fields.at("data"));
    return hw(cache(c[2].text, sc, args), type);
  }
  if (c.size() == 3 && c[0].text == "TLPermissions")
    return lookup(c[2].text);
  if (c.size() == 2 && c[0].text == "addressToProbe") {
    auto args = split(c[1].args);
    auto addr = value(args.at(1), sc);
    auto type = lookup("probe_bits").ty;
    auto name = fresh(join(sc, "res"));
    m().def(name, "Wire(" + type + ")");
    m().emit("invalidate(" + type + ", " + name + ")");
    m().assign(name + ".address", addr.ref());
    m().assign(name + ".source", literal(integer("mmioOffset") - 1));
    return hw(name, type);
  }
  if (c.size() == 6 && c[0].text == "0" && c[4].text == "asTypeOf" &&
      sc == "io_cpu_s2_xcpt") {
    auto ty = value(c[5].args, sc).ty;
    auto wire = fresh("_" + sc + "_WIRE");
    m().def(wire, "Wire(" + ty + ")");
    auto zero = [&](auto &self, V x) -> void {
      if (!input.order.contains(x.ty)) {
        m().assign(x.ref(), uintLit(0, x.width()).ref());
        return;
      }
      auto &fields = input.order.at(x.ty);
      for (auto it = fields.rbegin(); it != fields.rend(); ++it)
        self(self, member(x, *it, sc, ""));
    };
    auto out = hw(wire, ty);
    zero(zero, out);
    return out;
  }
  if (c.size() >= 4 && c[c.size() - 2].text == "grouped") {
    auto src = value(c.first(c.size() - 3), sc);
    int width = value(c.back().args).count();
    V groups(V::List);
    require(width && src.width() % width == 0, "unexpected group width");
    for (int i = 0; i < src.width() / width; ++i)
      groups.seq.push_back(extract(src, (i + 1) * width - 1, i * width, sc,
                                   join(sc, to_string(i))));
    return groups;
  }
  if (c.size() == 2 && c[0].text == "words" && c[1].text == "(") {
    auto idx = value(c[1].args, sc);
    auto parts = lookup("words").values();
    require(!parts.empty(), "expected at least one word");
    V result = parts.front();
    for (unsigned i = 1; i < parts.size(); ++i)
      result = mux(logic("===", idx, uintLit(i), sc), parts[i], result, sc,
                   i + 1 == parts.size() ? bind : "");
    return result;
  }
  if (c.size() == 3 && c[0].text == "loadgen") {
    require(c[2].text == "data" || c[2].text == "wordData",
            "unknown LoadGen accessor");
    return hw(
        cache(c[2].text == "wordData" ? "wordData" : "loadData", sc, load),
        bits(integer("wordBits")));
  }
  if (c.size() == 3 && c[0].text == "coreParams" && c[2].text == "useVector")
    return V(0);
  if (c.size() == 3 && c[0].text == "reset" && c[2].text == "asBool")
    return node(sc, "asUInt(reset)", bind);
  if (c.size() == 5 && c[1].text == "until" && c[3].text == "by") {
    int start = value(c.first(1)).count(), end = value(c.subspan(2, 1)).count(),
        step = value(c.last(1)).count();
    require(step > 0, "invalid range step");
    V list(V::List);
    for (int i = start; i < end; i += step)
      list.seq.emplace_back(i);
    return list;
  }
  if (c.size() >= 4 && c[1].text == "+" && c[2].text == "&") {
    auto a = value(c.first(1), sc), b = value(c.subspan(3), sc);
    return node(sc, "add(" + a.ref() + ", " + b.ref() + ")", bind,
                bits(1 + std::max(a.width(), b.width())));
  }
  if (c.size() == 5 && c[1].text == "." && c[2].text == "log2" &&
      c[4].text == "W")
    return V(width(value(c.first(1)).count()));
  if (c.size() >= 3 && c[0].text == "outer" && c[2].text == "crossing" &&
      c.back().text == "{") {
    Code cases = c.back().args;
    require(cases.size() >= 5 && cases[1].text == "SynchronousCrossing" &&
                cases[3].text == "=>",
            "expected synchronous crossing");
    return value(cases.subspan(4, 1));
  }
  if (c.size() == 4 && c[0].text == "property" && c[2].text == "CoverBoolean")
    return value(split(c[3].args).at(0));
  return std::nullopt;
}
} // namespace

void buildBlockingCache(Program &p, const Tree &t, const Boundary &b,
                        const Value &tile, const string &base) {
  Inputs in(p);
  elab::Factory f(p, t.rocket / "rocket/DCache.scala");
  in.blockingSource = &f;
  Run run(in, f);
  run.rocketCache(t, b, tile, base);
}
