// The Rocket variant of Cache. Includes Scala-only cases for no optional
// ITIM slave and identity ECC, evaluated before building Chisel operators.
string baseName;
vector<string> sourceLines;
string rocketAtom(Scala &s) {
  if (s.take("0.U.asTypeOf(s1_tag_hit)"))
    return fill("_" + target + "_WIRE", 1, vector<string>(ways, zero));
  if (s.take("0.U(log2Ceil(wordBits/8).W)"))
    return lit(0, lg(word / 8));
  if (s.take("tl_in.map(tl=>tl.a.valid || tl.d.valid || s1_slaveValid || "
             "s2_slaveValid || s3_slaveValid).getOrElse(")) {
    auto fallback = expr(s);
    s.expect(")");
    return fallback;
  }
  if (s.take("index(")) {
    expr(s);
    s.expect(",");
    auto addr = expr(s);
    s.expect(")");
    return slice(addr, untag - 1, off);
  }
  if (s.take("PopCount(s1_tag_hit zip s1_tag_disparity map { case(h,d)=>")) {
    auto body = s;
    vector<string> terms;
    for (unsigned i = 0; i < ways; i++) {
      names["h"] = index(lookup("s1_tag_hit"), i);
      names["d"] = index(lookup("s1_tag_disparity"), i);
      s = body;
      terms.push_back(expr(s));
    }
    s.expect("})");
    for (unsigned n = 1; terms.size() > 1; n++) {
      for (unsigned i = 0; i < terms.size() / 2; i++)
        terms[i] = slice(op("add", terms[2 * i], terms[2 * i + 1]), n, 0);
      terms.resize(terms.size() / 2);
    }
    return terms.front();
  }
  if (s.peek() == "wordMatch" || s.peek() == "row" ||
      s.peek() == "scratchpadWay" || s.peek() == "scratchpadLine" ||
      s.peek() == "lineInScratchpad" || s.peek() == "addrMaybeInScratchpad" ||
      s.peek() == "addrInScratchpad" || s.peek() == "scratchpadWayValid" ||
      s.peek() == "tECC" || s.peek() == "dECC") {
    auto fn = s.id();
    bool identity = fn == "tECC" || fn == "dECC";
    if (identity && !s.take(".encode"))
      s.expect(".decode");
    s.expect("(");
    auto x = expr(s);
    s.expect(")");
    if (identity)
      return x;
    if (fn == "wordMatch") {
      auto lo = lg(word / 8), hi = lg(edge.beatBytes) - 1;
      auto word = x == zero ? lit(0, hi + 1 - lo) : slice(x, hi, lo);
      return op("eq", word, lit(number(lookup("i"))));
    }
    if (fn == "row")
      return x == zero ? lit(0, lg(depth))
                       : slice(x, untag - 1, off - lg(cycles));
    if (fn == "scratchpadWay")
      return slice(x, untag + lg(ways) - 1, untag);
    if (fn == "scratchpadLine")
      return slice(x, untag + lg(ways) - 1, off);
    if (fn == "scratchpadWayValid")
      return op("lt", x, lit(ways - 1));
    if (fn == "addrInScratchpad") {
      slice(x, untag + lg(ways) - 1, off);
      return op("and", zero, zero);
    }
    return zero;
  }
  return "";
}
void rocketAssertion(Scala &s) {
  auto ln = s.next();
  const auto &src = sourceLines.at(number(ln) - 1);
  s.expect("assert(");
  auto test = expr(s);
  s.expect(")");
  auto prefix = target.empty() ? string{} : target + "_";
  when(negate(op("asUInt", "reset")));
  when(negate(test));
  def(fresh(prefix + "printf"),
      "printf(clock, \"Assertion failed\\n    at ICache.scala:" + ln + " " +
          src + "\\n\")");
  emit("}");
  def(fresh(prefix + "assert"), "assert(clock, " + test + ", \"\")");
  emit("}");
}
void replacement(Scala &s) {
  s.expect("val repl_way=if(isDM)0.U else{val v0=LFSR(");
  auto n = number(s.next());
  s.expect(",");
  target = "repl_way_v0";
  auto en = expr(s);
  s.expect(")(log2Up(nWays)-1,0)");
  require(n == 16, "unsupported ICache replacement LFSR");
  auto prng = target + "_prng";
  instantiate(prng, "MaxPeriodFibonacciLFSR");
  assign(prng + ".io.seed.valid", zero);
  for (unsigned i = 0; i < n; i++)
    assign(index(prng + ".io.seed.bits", i), "DontCare");
  assign(prng + ".io.increment", en);
  names["v0"] = named(
      target, slice(pack(target, lanes(prng + ".io.out", n)), lg(ways) - 1, 0));
  target = "repl_way";
  s.expect("var v=");
  names["v"] = expr(s);
  s.expect("for(i<-log2Ceil(nWays)-1 to 0 by -1){val "
           "mask=nWays-(BigInt(1)<<(i+1)) v=");
  auto body = s;
  for (unsigned i = lg(ways); i-- > 0;) {
    names["mask"] = to_string(ways - (1u << (i + 1)));
    names["i"] = to_string(i);
    s = body;
    auto x = expr(s);
    names["v"] = i ? x : named(target, x);
  }
  s.expect("} atLine");
  rocketAssertion(s);
  names[target] = expr(s);
  s.expect("}");
}
void rocketWrite(Scala &s) {
  auto mem = s.id();
  s.expect(".write(");
  target.clear();
  auto addr = expr(s);
  s.expect(",VecInit(Seq.fill(nWays){");
  auto value = s;
  vector<string> data;
  for (unsigned i = 0; i < ways; i++) {
    s = value;
    data.push_back(expr(s));
  }
  s.expect("}),");
  auto packed = fill("_WIRE", mem == "tag_array" ? tag + 1 : word, data);
  if (!s.take("Seq.tabulate(nWays)("))
    s.expect("(0 until nWays).map(");
  auto sel = ref(s);
  s.expect("=== _.U))");
  vector<string> mask;
  for (unsigned i = 0; i < ways; i++)
    mask.push_back(op("eq", sel, lit(i)));
  write(lookup(mem), addr, packed, mask);
}
string memName(Scala &s, int i = -1) {
  s.expect("DescribedSRAM(name=s");
  auto name = s.next();
  require(name.size() > 2 && name.starts_with("\"") && name.ends_with("\""),
          "invalid DescribedSRAM constructor");
  name = name.substr(1, name.size() - 2);
  auto replace = [&](const string &key, const string &value) {
    auto p = name.find(key);
    require(p != string::npos, "missing DescribedSRAM name component " + key);
    name.replace(p, key.size(), value);
  };
  replace("${tileParams.baseName}", baseName);
  if (i >= 0)
    replace("${i}", to_string(i));
  s.expect(",desc=");
  s.next();
  s.expect(",size=");
  return name;
}
void rocketArrays(Scala &s) {
  s.expect("=Seq.tabulate(tl_out.d.bits.data.getWidth/wordBits){i=>");
  vector<string> arrays;
  auto elem = s;
  for (unsigned i = 0; i < edge.dataBits / word; i++) {
    s = elem;
    auto id = memName(s, i);
    s.expect(
        "nSets*refillCycles,data=Vec(nWays,UInt(dECC.width(wordBits).W)))}");
    arrays.push_back(node(id, "SyncReadMem(" + to_string(depth) + ", " +
                                  vectorType(word) + ")"));
  }
  s.expect(
      "for((data_array,i)<-data_arrays.zipWithIndex){"
      "def "
      "wordMatch(addr:UInt)=addr.extract(log2Ceil(tl_out.d.bits.data.getWidth/"
      "8)-1,log2Ceil(wordBits/8))===i.U "
      "def "
      "row(addr:UInt)=addr(untagBits-1,blockOffBits-log2Ceil(refillCycles))");
  auto body = s;
  for (unsigned i = 0; i < arrays.size(); i++) {
    names["i"] = to_string(i);
    names["data_array"] = arrays[i];
    s = body;
    rocketStatements(s, true);
  }
}
void rocketDeclare(Scala &s) {
  if (s.take("(tl_error,tag)=Split(")) {
    auto v = expr(s);
    s.expect(",tagBits)");
    names["tl_error"] = named("tl_error", slice(v, tag));
    names["tag"] = named("tag", slice(v, tag - 1, 0));
    return;
  }
  if (s.take("data_arrays")) {
    rocketArrays(s);
    return;
  }
  auto save = s;
  if (s.peek() == "(") {
    count(s);
    return;
  }
  target = s.id();
  s.expect("=");
  string out;
  if (s.take("WireDefault(")) {
    auto value = expr(s);
    s.expect(")");
    out = node(target, "Wire(U1)");
    assign(out, value);
  } else if (s.take("Reg(UInt(log2Ceil(outer.size).W))")) {
    out = reg(target, bits(lg(block * sets * ways)), "");
  } else if (s.take("Reg(UInt(wordBits.W))"))
    out = reg(target, bits(word), "");
  else if (s.take("Wire(Vec(nWays,UInt(dECC.width(wordBits).W)))"))
    out = node(target, "Wire(" + vectorType(word) + ")");
  else if (s.take("outer.icacheParams.fetchBytes*8"))
    out = to_string(word);
  else if (s.take("tl_in.map(_.a.fire).getOrElse(") ||
           s.take("tl_in.map(_.a.bits.address).getOrElse(") ||
           s.take("scratchpadBase.map(base=>Mux(s2_scratchpad_hit,base+s2_"
                  "scratchpad_word_addr,0.U)).getOrElse(")) {
    out = expr(s);
    s.expect(")");
  } else if (s.peek() == "DescribedSRAM") {
    auto name = memName(s);
    s.expect("nSets,data=Vec(nWays,UInt(tECC.width(1+tagBits).W)))");
    out = node(name, "SyncReadMem(" + to_string(sets) + ", " +
                         vectorType(tag + 1) + ")");
  } else {
    s = save;
    declare(s);
    return;
  }
  names[target] = out;
}
void rocketStatements(Scala &s, bool block = false) {
  while (!s.peek().empty()) {
    target.clear();
    if (block && s.take("}"))
      return;
    if (s.take("val"))
      rocketDeclare(s);
    else if (s.take("when(")) {
      when(expr(s));
      s.expect("){");
      rocketStatements(s, true);
      emit("}");
    } else if (s.take("for(")) {
      auto var = s.id();
      s.expect("<-0 until nWays){");
      auto body = s;
      for (unsigned i = 0; i < ways; i++) {
        names[var] = to_string(i);
        s = body;
        rocketStatements(s, true);
      }
    } else if (s.take("require(tl_out.d.bits.data.getWidth%wordBits==0)")) {
      require(edge.dataBits % word == 0,
              "non-integral Rocket ICache bank count");
    } else if (s.take("atLine"))
      rocketAssertion(s);
    else if (s.take("dontTouch(")) {
      ref(s);
      s.expect(")");
    } else if (s.take("ccover(")) {
      expr(s);
      s.expect(",");
      s.next();
      s.expect(",");
      s.next();
      s.expect(")");
    } else if (s.peek() == "tag_array" || s.peek() == "data_array")
      rocketWrite(s);
    else {
      auto dst = ref(s);
      s.expect(":=");
      target = flat(dst);
      auto x = expr(s);
      if (dst == "s1_dout" && x == "DontCare") {
        for (auto &v : lanes(dst, ways))
          assign(v, x);
      } else
        assign(dst, x);
    }
  }
  require(!block, "unterminated Rocket ICache statements");
}
vector<string> crossCoverage(const vector<vector<string>> &groups,
                             size_t i = 0) {
  vector<string> result;
  if (i == groups.size())
    return result;
  for (auto &term : groups[i]) {
    auto tail = crossCoverage(groups, i + 1);
    if (tail.empty())
      result.push_back(term);
    for (auto &rhs : tail)
      result.push_back(op("and", term, rhs));
  }
  return result;
}
void checkCoverage(Scala &s) {
  Scala props(readSource(tree.rocket / "util/Property.scala"));
  props.seek("class CrossProperty");
  props.seek("new CoverBoolean(c1.cond && c.cond,c1.labels++c.labels)");
  props.seek("listProperties(c1,crossProperties(cond.tail))");
  std::map<string, vector<string>> options;
  target.clear();
  while (s.take("val")) {
    auto id = s.id();
    s.expect("=");
    if (s.take("new property.CrossProperty(Seq(")) {
      vector<vector<string>> groups;
      do {
        groups.push_back(options.at(s.id()));
      } while (s.take(","));
      s.expect("),");
      crossCoverage(groups);
      s.seek("property.cover(" + id + ")}");
      return;
    }
    s.expect("Seq(");
    do {
      s.expect("property.CoverBoolean(");
      options[id].push_back(expr(s));
      s.expect(",Seq(");
      s.next();
      s.expect("))");
    } while (s.take(","));
    s.expect(")");
  }
  s.fail("missing ICache cross cover");
}
void rocketRun() {
  Scala tile(readSource(tree.rocket / "tile/RocketTile.scala"));
  tile.seek("val baseName=");
  auto base = tile.next();
  require(base.size() > 2 && base.starts_with("\"") && base.ends_with("\""),
          "invalid RocketTile baseName");
  baseName = base.substr(1, base.size() - 2);
  names["nSets"] = to_string(sets);
  names["pgUntagBits"] = to_string(untag);
  // A disabled Option can contain assertions, too. Bind source locations
  // before specialization so pruning one block never shifts another.
  std::istringstream input(readSource(tree.rocket / "rocket/ICache.scala"));
  string source, line;
  while (std::getline(input, line)) {
    sourceLines.emplace_back(program_detail::trim(line));
    if (sourceLines.back().starts_with("assert("))
      line.insert(line.find("assert("),
                  "atLine " + to_string(sourceLines.size()) + " ");
    source += line + "\n";
  }
  Scala s(source);
  s.seek("class ICacheModule(outer:ICache)extends LazyModuleImp(outer) with "
         "HasL1ICacheParameters {"
         "override val cacheParams=outer.icacheParams val io=IO(new "
         "ICacheBundle(outer))"
         "val(tl_out,edge_out)=outer.masterNode.out(0)"
         "val(tl_in,edge_in)=outer.slaveNode.in.headOption.unzip val "
         "tECC=cacheParams.tagCode val dECC=cacheParams.dataCode");
  s.seek("val scratchpadOn=");
  target = "scratchpadOn";
  s.expect("RegInit(");
  names[target] = reg(target, "U1", "", expr(s));
  s.expect(")");
  s.seek("def "
         "lineInScratchpad(line:UInt)=scratchpadMax.map(scratchpadOn&&line<=_)."
         "getOrElse(false.B)");
  s.seek("def "
         "addrMaybeInScratchpad(addr:UInt)=scratchpadBase.map(base=>addr>=base&"
         "&addr<base+outer.size.U).getOrElse(false.B) "
         "def "
         "addrInScratchpad(addr:UInt)=addrMaybeInScratchpad(addr)&&"
         "lineInScratchpad(addr(untagBits+log2Ceil(nWays)-1,blockOffBits)) "
         "def "
         "scratchpadWay(addr:UInt)=addr.extract(untagBits+log2Ceil(nWays)-1,"
         "untagBits) "
         "def scratchpadWayValid(way:UInt)=way<(nWays-1).U "
         "def "
         "scratchpadLine(addr:UInt)=addr(untagBits+log2Ceil(nWays)-1,"
         "blockOffBits)");
  auto until = [&](const string &marker) {
    Scala active(s.before(marker));
    rocketStatements(active);
  };
  until("require(edge_out.manager.minLatency>0)");
  s.expect("require(edge_out.manager.minLatency>0)");
  replacement(s);
  until("outer.icacheParams.latency match");
  s.seek("case 2=>");
  until("io.errors.correctable.foreach");
  s.expect("io.errors.correctable.foreach");
  s.skipBlock();
  s.expect("io.errors.uncorrectable.foreach");
  s.skipBlock();
  s.expect("tl_in.map");
  s.skipBlock();
  s.expect("}");
  until("if(cacheParams.prefetch)");
  s.expect("if(cacheParams.prefetch)");
  s.skipBlock();
  s.expect("tl_out.a.bits.user.lift(AMBAProt).foreach");
  s.skipBlock();
  until("def index(");
  s.expect("def index(vaddr:UInt,paddr:UInt)={val "
           "lsbs=paddr(pgUntagBits-1,blockOffBits)"
           "val "
           "msbs=(idxBits+blockOffBits>pgUntagBits).option(vaddr(idxBits+"
           "blockOffBits-1,pgUntagBits)) msbs ## lsbs}");
  until("def ccover(");
  s.seek("property.cover(cond,s\"ICACHE_$label\",\"MemorySystem;;\"+desc)");
  checkCoverage(s);
}
