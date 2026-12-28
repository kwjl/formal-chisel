// Interpret BOOM v3 opcode tables using the same Chisel expression and
// Rocket DecodeLogic minimization engines as the core's instruction decoder.
namespace {
struct OpcodeRun : Run {
  const Tree &t;
  using Row = vector<string>;
  vector<Code> tables;
  Code defaults;
  explicit OpcodeRun(Inputs &in, const Tree &t, Factory *f = nullptr)
      : Run(in, f ? *f : in.stage), t(t) {
    // Constants are evaluated once per source tree and tile, then copied
    // into each independent module scope along with its inherited parameters.
    if (vars.contains("UOPC_SZ"))
      return;
    auto scalar = classBody(in.constants.root, "ScalarOpConstants");
    auto load = [&](Code source, string label, string prefix) {
      for (size_t i = 0; i + 2 < source.size(); ++i) {
        auto id = source[i + 1].text;
        if (source[i].text != label || !id.starts_with(prefix) ||
            source[i + 2].text != "=" || id == "uopX")
          continue;
        auto rest = source.subspan(i);
        vars[id] = value(nextStmt(rest).subspan(3));
      }
    };
    for (string id : {"X", "Y", "N", "UOPC_SZ"})
      vars[id] = value(definition(scalar, id));
    for (string prefix :
         {"BR_", "DW_", "IS_", "OP1_", "OP2_", "REN_", "RT_", "uop"})
      load(scalar, "val", prefix);
    auto csr = objectBody(in.load(t.rocket / "rocket/CSR.scala").root, "CSR");
    vars["SZ"] = value(definition(csr, "SZ"));
    for (string id : {"N", "X", "R", "I", "W", "S", "C"})
      vars["CSR_" + id] = value(definition(csr, id, "def"));
    auto alu = objectBody(in.load(t.rocket / "rocket/ALU.scala").root, "ALU");
    load(alu, "def", "FN_");
    auto op = classBody(in.load(t.rocket / "rocket/Consts.scala").root,
                        "MemoryOpConstants");
    vars["M_XLR"] = value(definition(op, "M_XLR", "def"));
    in.shared = vars;
  }
  static string pattern(const V &x) {
    if (x.kind == V::Pattern)
      return x.name;
    auto n = number(x.ref().substr(0, x.ref().find('.')));
    require(x.width() < 31 && n < (1 << x.width()), "invalid opcode literal");
    string out;
    for (int b = x.width() - 1; b >= 0; --b)
      out += char('0' + ((n >> b) & 1));
    return out;
  }
  static Code field(Code body, string name) {
    while (!body.empty()) {
      auto line = nextStmt(body);
      if (line.size() > 1 && line[0].text == "val" && line[1].text == name) {
        auto pos = find(line, "=");
        require(pos + 1 < line.size(), "empty initializer for " + name);
        return line.subspan(pos + 1);
      }
    }
    reject("missing decode table " + name);
  }
  Row flags(Code code) {
    Reader r{code};
    r.need("List");
    if (r.is("["))
      r.need("[");
    Row out;
    for (auto arg : split(r.need("(")))
      out.push_back(pattern(value(arg)));
    r.done();
    return out;
  }
  V decode(const string &name, V opcode, Code instructions = {}) {
    auto initial = flags(defaults);
    vector<size_t> widths;
    for (auto &f : initial)
      widths.push_back(f.size());
    std::map<string, Row> rows;
    for (auto table : tables) {
      Reader r{table};
      r.need("Array");
      if (r.is("["))
        r.need("[");
      for (auto row : split(r.need("("))) {
        Reader term{row};
        string key;
        if (instructions.empty()) {
          term.need("BitPat");
          key = pattern(value(term.need("(")));
        } else
          key =
              pattern(value(definition(instructions, term.next().text, "def")));
        term.need("->");
        auto fields = flags(term.code);
        require(fields.size() == widths.size(), "decode column count");
        for (size_t i = 0; i < fields.size(); ++i)
          widths[i] = std::max(widths[i], fields[i].size());
        require(rows.emplace(key, fields).second, "duplicate opcode in table");
      }
      r.done();
    }
    auto flatten = [&](const Row &row) {
      string bits;
      for (size_t i = 0; i < widths.size(); ++i) {
        auto pad = widths[i] - row[i].size();
        require(!pad || row[i].find('?') == string::npos, "narrow bit pattern");
        bits += string(pad, '0') + row[i];
      }
      return bits;
    };
    std::map<string, string> mapping;
    for (auto &[key, row] : rows)
      mapping.emplace(key, flatten(row));
    auto result = pla(name, opcode, minimize(mapping, flatten(initial)));
    int offset = result.width();
    V decoded(V::List);
    for (size_t i = 0; i < widths.size(); ++i) {
      auto upper = offset - 1;
      offset -= widths[i];
      decoded.seq.push_back(
          extract(result, upper, offset, name, name + "_" + to_string(i)));
    }
    return decoded;
  }
  void instruction(const Value &core, Code functions) {
    auto root = Code(input.load(t.boom / "exu/decode.scala").root);
    auto instr = Code(input.load(t.rocket / "rocket/Instructions.scala").root);
    auto body = classBody(root, "DecodeUnit");
    auto isa = classBody(input.constants.root, "RISCVConstants");
    for (string id : {"RD_MSB", "RD_LSB", "RS1_MSB", "RS1_LSB", "RS2_MSB",
                      "RS2_LSB", "RS3_MSB", "RS3_LSB"})
      vars[id] = value(definition(isa, id));
    auto q = classBody(input.constants.root, "IQType");
    for (string id : {"IQT_SZ", "IQT_INT", "IQT_FP", "IQT_MEM", "IQT_MFP"})
      vars[id] = value(definition(q, id));
    auto fu = objectBody(functions, "FUConstants");
    for (string id :
         {"FUC_SZ", "FU_X", "FU_ALU", "FU_JMP", "FU_MEM", "FU_MUL", "FU_DIV",
          "FU_CSR", "FU_FPU", "FU_FDV", "FU_I2F", "FU_F2I", "FU_F2IMEM"})
      vars[id] = value(definition(fu, id));
    auto op = classBody(input.load(t.rocket / "rocket/Consts.scala").root,
                        "MemoryOpConstants");
    for (size_t i = 0; i + 2 < op.size(); ++i) {
      if (op[i].text != "def" || !op[i + 1].text.starts_with("M_"))
        continue;
      auto rest = op.subspan(i);
      vars[op[i + 1].text] = value(nextStmt(rest).subspan(3));
    }
    auto csr =
        objectBody(input.load(t.rocket / "rocket/CSR.scala").root, "CSR");
    vars["CSR_debugTriggerCause"] =
        value(definition(csr, "debugIntCause", "def"));
    for (string key : {"breakpoint", "illegal_instruction", "fetch_access",
                       "fetch_page_fault"}) {
      string raw;
      for (auto &token : definition(objectBody(instr, "Causes"), key))
        raw += token.text;
      require(raw.starts_with("0x"), "invalid cause");
      vars["Causes_" + key] = int(std::stoul(raw, nullptr, 16));
    }
    vars["uopX"] = value(definition(
        classBody(input.constants.root, "ScalarOpConstants"), "uopX"));
    auto constants = classBody(root, "DecodeConstants");
    vars["DC2"] = value(definition(constants, "DC2"));
    vars["xpr64"] = value(definition(constants, "xpr64"));
    auto def = constants.subspan(find(constants, "decode_default"));
    auto line = nextStmt(def);
    defaults = line.subspan(find(line, "=") + 1);
    vars["usingFDivSqrt"] = int(core.at("fpu").at("divSqrt").asBool());
    vars["usingRoCC"] = 0;
    Reader decl{nextStmt(body)};
    decl.need("val");
    decl.need("io");
    decl.need("=");
    decl.need("IO");
    Reader obj{decl.need("(")};
    obj.need("new");
    auto io = obj.next().text;
    Module local(input.p, "DecodeUnit", "DecodeUnit", "io", io);
    module = &local;
    vars["io"] = hw("io", io);
    while (!body.empty() && body.front().text != "var")
      block(nextStmt(body));
    while (!body.empty() && body.front().text != "val") {
      Reader stmt{nextStmt(body)};
      bool enabled = true;
      if (stmt.take("if"))
        enabled = value(stmt.need("(")).host();
      bool initial = stmt.take("var");
      stmt.need("decode_table");
      if (!initial)
        stmt.need("++");
      stmt.need("=");
      if (stmt.is("(")) {
        Reader choice{stmt.need("(")};
        choice.need("if");
        bool arm = value(choice.need("(")).host();
        auto pos = find(choice.code, "else");
        stmt.code = arm ? choice.code.first(pos) : choice.code.subspan(pos + 1);
      }
      auto name = stmt.next().text;
      stmt.need(".");
      stmt.need("table");
      stmt.done();
      if (enabled)
        tables.push_back(field(objectBody(root, name), "table"));
    }
    execute(nextStmt(body));
    Reader call{nextStmt(body)};
    for (string id : {"val", "cs", "=", "Wire"})
      call.need(id);
    Reader ctor{call.need("(")};
    ctor.need("new");
    auto ctrl = ctor.next().text;
    call.need(".");
    call.need("decode");
    auto args = split(call.need("("));
    local.def("cs", "Wire(" + ctrl + ")");
    vars["cs"] = hw("cs", ctrl);
    auto decoded = decode("cs_decoder", value(args.at(0)),
                          objectBody(instr, "Instructions"));
    auto fn = definition(classBody(root, ctrl), "decode", "def");
    Reader method{fn};
    Code code = method.need("{");
    nextStmt(code);
    auto saved = vars;
    vars["decoder"] = decoded;
    for (auto &[key, _] : input.members.at(ctrl))
      vars[key] = member(lookup("cs"), key, "", "");
    block(code.first(code.size() - 1));
    vars = std::move(saved);
    while (!body.empty() && body.front().text != "def")
      block(nextStmt(body));
    checkExceptions(body);
    block(body);
    native::expandPLA(local.cls.body);
  }
  void floating(const string &name) {
    bool div = name == "UOPCodeFDivDecoder", fma = name == "FMADecoder";
    auto &src = input.load(t.boom / "exu/execution-units" /
                           (div ? "fdiv.scala" : "fpu.scala"));
    auto body = classBody(src.root, name);
    auto io = fma ? "Bundle_58" : "Bundle_41";
    Module local(input.p, name, name, "io", io);
    module = &local;
    vars["io"] = hw("io", io);
    if (!fma) {
      for (string k : {"X", "Y", "N"})
        vars[k] = value(definition(body, k));
      vars["S"] = uintLit(0);
      vars["D"] = uintLit(1);
    }
    auto init = field(body, "decoder");
    Reader expr{init.subspan(find(init, "DecodeLogic") + 1)};
    auto args = split(expr.need("("));
    defaults = div ? args[1] : field(body, args[1].front().text);
    if (div)
      tables.push_back(args[2].first(find(args[2], ":")));
    else if (fma)
      tables.push_back(field(body, args[2].front().text));
    else {
      Reader list{field(body, args[2].front().text)};
      do {
        tables.push_back(field(body, list.next().text));
      } while (list.take("++"));
      list.done();
    }
    auto decoder = decode("decoder", value(args.at(0)));
    if (fma)
      local.assign("io.cmd", decoder.at(0).ref());
    else {
      vars["decoder"] = decoder;
      while (!body.empty() && !(body.size() > 1 && body[1].text == "s"))
        nextStmt(body);
      block(body);
    }
    native::expandPLA(local.cls.body);
  }
  V child(string key, string instance) {
    LinkedTypes types(input.p);
    auto name = fresh(instance);
    m().instantiate(name, key, !key.starts_with("RecFNToRecFN"));
    if (key == "RocketALU")
      return V(V::Inst, name, "Bundle_36");
    for (auto &port : types.ports(key))
      if (port.name == "io")
        return V(V::Inst, name, port.type);
    reject("unavailable child IO " + key);
  }
  void functional(string family, int id, const string &io, const Value &core,
                  int stages, bool jump = false) {
    auto root = Code(factory.source.root);
    auto decl = classDecl(root, family);
    auto pos = find(decl, "extends");
    require(pos + 1 < decl.size(), "missing functional-unit superclass");
    auto parent = decl[pos + 1].text;
    auto key = variant(family, id);
    Module local(input.p, key, family, "io", io);
    module = &local;
    tree = &t;
    coreValue = &core;
    vars["S"] = uintLit(0);
    vars["D"] = uintLit(1);
    vars["io"] = hw("io", io);
    vars["isJmpUnit"] = int(jump);
    vars["numStages"] = stages;
    vars["numBypassStages"] = family == "ALUUnit" ? stages : 0;
    vars["earliestBypassStage"] = 0;
    vars["xLen"] = core.at("xLen").asInt();
    vars["dataWidth"] =
        io == "Bundle_47" || family == "MemAddrCalcUnit" ? 65 : 64;
    vars["vaddrBits"] = integer("vaddrBitsExtended") - 1;
    vars["nBreakpoints"] = core.at("nBreakpoints").asInt();
    vars["dfmaLatency"] = core.at("fpu").at("dfmaLatency").asInt();
    vars["intToFpLatency"] = core.at("intToFpLatency").asInt();
    auto scalar = classBody(input.constants.root, "ScalarOpConstants");
    vars["LONGEST_IMM_SZ"] = value(definition(
        classBody(input.constants.root, "RISCVConstants"), "LONGEST_IMM_SZ"));
    for (string id : {"CFI_X", "PC_PLUS4", "PC_BRJMP", "PC_JALR", "CFI_BR",
                      "CFI_JALR", "CFI_JAL"})
      vars[id] = value(definition(scalar, id));
    instantiateSource = [&](Reader &ctor, string name) {
      ctor.need("new");
      auto cls = ctor.next().text;
      while (ctor.take("."))
        cls = ctor.next().text;
      Code args = ctor.is("(") ? ctor.need("(") : Code{};
      ctor.done();
      if (cls == "RecFNToRecFN") {
        auto actual = split(args);
        vector<int> widths;
        for (auto a : actual)
          widths.push_back(value(a.subspan(find(a, "=") + 1)).count());
        if (widths == vector<int>{8, 24, 11, 53})
          cls += "_Variant2";
        else
          require(widths == vector<int>{11, 53, 8, 24},
                  "unsupported RecFN geometry");
      }
      if (cls == "FPUFMAPipe") {
        auto actual = split(args);
        auto latency = value(actual.at(0).subspan(2)).count();
        auto format = value(actual.at(1).subspan(2));
        vars[name + ".t"] = format;
        cls +=
            "_l" + to_string(latency) + (format.name == "D" ? "_f64" : "_f32");
      }
      if (cls == "ALU")
        cls = "RocketALU";
      return child(cls, name);
    };
    auto body = classBody(root, family);
    if (family == "FPU")
      nextStmt(body);
    else {
      auto base =
          Code(input.load(t.boom / "exu/execution-units/functional-unit.scala")
                   .root);
      auto defaults = classBody(base, "FunctionalUnit");
      nextStmt(defaults);
      block(defaults);
      if (parent != "FunctionalUnit")
        block(classBody(base, parent));
    }
    if (family == "MemAddrCalcUnit") {
      auto csr =
          objectBody(input.load(t.rocket / "rocket/CSR.scala").root, "CSR");
      vars["CSR_debugTriggerCause"] =
          value(definition(csr, "debugIntCause", "def"));
      auto causes = objectBody(
          input.load(t.rocket / "rocket/Instructions.scala").root, "Causes");
      for (string key : {"misaligned_load", "misaligned_store", "breakpoint"}) {
        auto num = definition(causes, key);
        string raw;
        for (auto &token : num)
          raw += token.text;
        require(raw.starts_with("0x"), "non-hex cause");
        vars["Causes_" + key] = int(std::stoul(raw, nullptr, 16));
      }
      auto op = classBody(input.load(t.rocket / "rocket/Consts.scala").root,
                          "MemoryOpConstants");
      vars["M_SFENCE"] = value(definition(op, "M_SFENCE", "def"));
      while (!body.empty() && body[0].text != "def")
        block(nextStmt(body));
      checkExceptions(body);
    }
    block(body);
  }
  void pipeline(const Value &core, const Value &queue,
                const std::map<string, int> &lane, Code functions) {
    tree = &t;
    coreValue = &core;
    auto body = classBody(factory.source.root, "FpPipeline");
    auto mod = string("FpPipeline");
    string io = "Bundle_82";
    Module local(input.p, mod, mod, "io", io);
    module = &local;
    vars["io"] = hw("io", io);
    vars["fpIssueParams"] = V(V::Data, "queue");
    for (string id : {"dispatchWidth", "issueWidth"})
      vars["queue." + id] = queue.at(id).asInt();
    vars["numFpPhysRegs"] = core.at("numFpPhysRegisters").asInt();
    vars["memWidth"] = core.at("memWidth").asInt();
    vars["fLen"] = core.at("fpu").at("fLen").asInt();
    vars["fpregSz"] = width(integer("numFpPhysRegs"));
    auto fu = objectBody(functions, "FUConstants");
    for (string key : {"FUC_SZ", "FU_FDV"})
      vars[key] = value(definition(fu, key));
    auto writePort =
        objectBody(input.load(t.boom / "exu/register-read/regfile.scala").root,
                   "WritePort");
    input.functions["WritePort"] = writePort;
    instantiateSource = [&](Reader &ctor, string name) {
      ctor.need("new");
      auto cls = ctor.next().text;
      auto args = split(ctor.need("("));
      ctor.done();
      if (cls == "Arbiter")
        return child("Arbiter" + to_string(value(args.at(1)).count()) +
                         "_ExeUnitResp",
                     name);
      return child(cls, name);
    };
    nextStmt(body);
    while (body.size() > 1 && body[1].text != "io")
      block(nextStmt(body));
    nextStmt(body);
    auto init = nextStmt(body);
    require(find(init, "ExecutionUnits") < init.size(),
            "FpPipeline execution units");
    V units(V::List, "units");
    auto fpu = child("FPUExeUnit", "fpu_exe_unit");
    units.seq.push_back(fpu);
    for (auto &[key, value] : lane)
      vars[fpu.name + "." + key] = value;
    vars[fpu.name + ".supportedFuncUnits"] = V(V::Data, "supported");
    vars["supported.fdiv"] = lane.at("hasFdiv");
    vars["units.fpiu_unit"] = fpu;
    vars["units.numFrfReaders"] = lane.at("readsFrf");
    vars["units.numFrfWritePorts"] = lane.at("writesFrf");
    vars["units.numTotalBypassPorts"] =
        lane.at("numBypassStages") * lane.at("bypassable");
    vars["exe_units"] = units;
    auto issue = nextStmt(body);
    auto rename = nextStmt(body);
    Reader call{issue[find(issue, "Module") + 1].args};
    call.need("new");
    Reader hint{rename.back().args};
    auto quoted = hint.next().text;
    auto iu = child(call.next().text, quoted.substr(1, quoted.size() - 2));
    vars["issue_unit"] = iu;
    vars[iu.name + ".issueWidth"] = queue.at("issueWidth").asInt();
    block(body.first(find(body, "override")));
  }
  void lane(string family, int id, string io, const Value &core,
            const std::map<string, int> &params, Code functions) {
    tree = &t;
    coreValue = &core;
    auto root = Code(factory.source.root);
    Module local(input.p, variant(family, id), family, "io", io);
    module = &local;
    vars["io"] = hw("io", io);
    for (auto &[name, v] : params)
      vars[name] = v;
    for (string key : {"intToFpLatency", "imulLatency", "xLen"})
      vars[key] = core.at(key).asInt();
    vars["dfmaLatency"] = core.at("fpu").at("dfmaLatency").asInt();
    vars["LONGEST_IMM_SZ"] = value(definition(
        classBody(input.constants.root, "RISCVConstants"), "LONGEST_IMM_SZ"));
    auto fu = objectBody(functions, "FUConstants");
    for (string key :
         {"FUC_SZ", "FU_ALU", "FU_JMP", "FU_MEM", "FU_MUL", "FU_DIV", "FU_CSR",
          "FU_FPU", "FU_FDV", "FU_I2F", "FU_F2I"})
      vars[key] = value(definition(fu, key));
    instantiateSource = [&](Reader &ctor, string name) {
      ctor.need("new");
      auto cls = ctor.next().text;
      auto key = cls;
      auto args = ctor.is("(") ? ctor.need("(") : Code{};
      ctor.done();
      if (cls == "ALUUnit") {
        auto actuals = split(args);
        for (auto actual : actuals) {
          Reader arg{actual};
          auto field = arg.next().text;
          arg.need("=");
          auto n = value(arg.code).host();
          require(n == integer(field == "numStages"   ? "numBypassStages"
                               : field == "isJmpUnit" ? "hasJmpUnit"
                                                      : "xLen"),
                  "ALU unit parameters");
        }
        key = variant(cls, id - 1);
      } else if (cls == "BranchKillableQueue") {
        Reader entry{split(args).at(1)};
        entry.need("entries");
        entry.need("=");
        int depth = value(entry.code).count();
        key = variant(cls, family == "ALUExeUnit" ? 3 : depth == 3 ? 5 : 4);
      } else if (cls == "Arbiter")
        key = "Arbiter2_ExeUnitResp";
      return child(key, name.empty() ? cls : name);
    };
    auto base = classBody(root, "ExecutionUnit");
    nextStmt(base);
    while (!base.empty() && base.front().text != "def")
      block(nextStmt(base));
    auto body = classBody(root, family);
    while (!body.empty() && body.front().text == "require")
      block(nextStmt(body));
    auto start = find(body, family == "ALUExeUnit" ? "div_busy" : "fdiv_busy");
    body = body.subspan(start - 1);
    block(body.first(find(body, "override")));
  }
  void registerRead(int id, int lanes, int readPorts, int bypass, int pred,
                    int width) {
    auto key = variant("RegisterRead", id);
    auto io = id == 1 ? "Bundle_81" : "Bundle_100";
    auto body = classBody(
        input.load(t.boom / "exu/register-read/register-read.scala").root,
        "RegisterRead");
    Reader decl{nextStmt(body)};
    decl.need("val");
    decl.need("io");
    Module local(input.p, key, "RegisterRead", "io", io);
    module = &local;
    vars["io"] = hw("io", io);
    vars["issueWidth"] = lanes;
    vars["numTotalReadPorts"] = lanes * readPorts;
    vars["numTotalBypassPorts"] = bypass;
    vars["numTotalPredBypassPorts"] = pred;
    vars["registerWidth"] = width;
    V support(V::List), ports(V::List);
    for (int w = 0; w < lanes; ++w) {
      support.seq.push_back(id + w);
      ports.seq.push_back(readPorts);
    }
    vars["supportedUnitsArray"] = support;
    vars["numReadPortsArray"] = ports;
    auto c = classBody(input.constants.root, "ScalarOpConstants");
    auto method = c.subspan(find(c, "NullMicroOp") - 1);
    input.functions["NullMicroOp"] = nextStmt(method);
    block(body);
  }
  void issue(int id, int wakes, const Value &params, Factory &sub) {
    auto io =
        string("IssueUnitIO") + (id == 1 ? string() : "_" + to_string(id));
    auto &base = factory.source;
    auto body = classBody(base.root, "IssueUnit");
    nextStmt(body);
    auto key = variant("IssueUnitCollapsing", id);
    Module local(input.p, key, "IssueUnitCollapsing", "io", io);
    module = &local;
    vars["io"] = hw("io", io);
    vars["numWakeupPorts"] = wakes;
    vars["numIssueSlots"] = params.at("numEntries").asInt();
    for (string field : {"iqType", "dispatchWidth", "issueWidth"})
      vars[field] = params.at(field).asInt();
    auto tags = classBody(input.constants.root, "IQType");
    vars["IQT_SZ"] = value(definition(tags, "IQT_SZ"));
    for (string id : {"IQT_FP", "IQT_MEM", "IQT_INT"})
      vars[id] = value(definition(tags, id));
    auto src = classBody(base.root, "IssueUnitConstants");
    execute(nextStmt(src));
    while (!body.empty() && !(body.size() > 1 && body[1].text == "slots"))
      block(nextStmt(body));
    Reader slots{nextStmt(body)};
    for (string id : {"val", "slots", "=", "for"})
      slots.need(id);
    Reader loop{slots.need("(")};
    loop.next();
    loop.need("<-");
    loop.need("0");
    loop.need("until");
    auto entries = value(loop.code).count();
    slots.need("yield");
    Reader site{slots.need("{")};
    site.need("val");
    auto slot = site.next().text;
    site.need("=");
    site.need("Module");
    Reader ctor{site.need("(")};
    ctor.need("new");
    auto family = ctor.next().text;
    require(value(ctor.need("(")).count() == wakes, "slot wakeup ports");
    site.need(";");
    site.need(slot);
    site.done();
    auto slotType = string("IssueSlotIO") + (id == 1 ? "" : "_2");
    V members(V::List);
    for (int j = 0; j < entries; ++j) {
      auto name = "slots_" + to_string(j);
      local.instantiate(name, variant(family, id == 1 ? 1 : 2));
      members.seq.emplace_back(V::Inst, name, slotType);
    }
    vars["slots"] = members;
    Reader vec{nextStmt(body)};
    for (string id : {"val", "issue_slots", "=", "VecInit"})
      vec.need(id);
    auto ios = value(vec.need("("));
    auto ty = vecOf(entries, slotType);
    local.def("issue_slots", "Wire(" + ty + ")");
    vars["issue_slots"] = hw("issue_slots", ty);
    connect(vars["issue_slots"], ios);
    while (!body.empty() && body.front().text != "def")
      block(nextStmt(body));
    OpcodeRun child(input, t, &sub);
    child.module = &local;
    child.vars = vars;
    child.names = names;
    child.allocated = allocated;
    child.sourceNames = sourceNames;
    child.block(classBody(sub.source.root, "IssueUnitCollapsing"));
  }
  void issueSlot(int id, int ports, int mem) {
    string io = id == 1 ? "IssueSlotIO" : "IssueSlotIO_2";
    auto body = classBody(factory.source.root, "IssueSlot");
    nextStmt(body);
    Module local(input.p, variant("IssueSlot", id), "IssueSlot", "io", io);
    module = &local;
    vars["io"] = hw("io", io);
    vars["numWakeupPorts"] = ports;
    vars["memWidth"] = mem;
    auto src =
        classBody(input.load(t.boom / "exu/issue-units/issue-unit.scala").root,
                  "IssueUnitConstants");
    execute(nextStmt(src));
    block(body);
  }
  void rrd(int id, const std::set<string> &units) {
    auto family = string("RegisterReadDecode");
    auto key = variant(family, id);
    auto &source =
        input.load(t.boom / "exu/register-read/func-unit-decode.scala");
    auto body = classBody(source.root, family);
    Reader io{nextStmt(body)};
    io.need("val");
    io.need("io");
    io.need("=");
    io.need("IO");
    Reader obj{io.need("(")};
    obj.need("new");
    obj.need("BoomBundle");
    auto ports = bundle(obj.need("{"), "RRdPorts");
    Module local(input.p, key, family, "io", ports);
    module = &local;
    vars["io"] = hw("io", ports);
    execute(nextStmt(body));
    execute(nextStmt(body));
    defaults = field(classBody(source.root, "RRdDecodeConstants"), "default");
    while (body.front().text == "var" || body.front().text == "if") {
      Reader entry{nextStmt(body)};
      bool enabled = true;
      if (entry.take("if")) {
        Reader cond{entry.need("(")};
        cond.need("supportedUnits");
        cond.need(".");
        enabled = units.contains(cond.next().text);
        cond.done();
        entry.need("dec_table");
        entry.need("++");
      } else {
        entry.need("var");
        entry.need("dec_table");
      }
      entry.need("=");
      auto name = entry.next().text;
      entry.need(".");
      entry.need("table");
      entry.done();
      if (enabled)
        tables.push_back(field(objectBody(source.root, name), "table"));
    }
    Reader line{nextStmt(body)};
    line.need("val");
    auto name = line.next().text;
    line.need("=");
    line.need("Wire");
    Reader wire{line.need("(")};
    wire.need("new");
    auto ctrl = wire.next().text;
    line.need(".");
    line.need("decode");
    auto args = split(line.need("("));
    line.done();
    local.def(name, "Wire(" + ctrl + ")");
    vars[name] = hw(name, ctrl);
    auto decoder = decode(name + "_decoder", value(args.at(0)));
    auto fields = classBody(source.root, ctrl);
    auto helper = fields.subspan(find(fields, "def"));
    auto code = helper[find(helper, "{")].args;
    auto sigs = definition(code, "sigs");
    Reader targets{sigs};
    targets.need("Seq");
    int col = 0;
    for (auto arg : split(targets.need("(")))
      local.assign(name + "." + arg.front().text, decoder.at(col++).ref());
    block(body);
    native::expandPLA(local.cls.body);
  }
};
using Features = std::map<string, int>;
struct PortCounts {
  int lanes = 0, bypass = 0, pred = 0, wakes = 0;
};
// Evaluate ExecutionUnits' two host loops. Constructor defaults are bound
// before the inherited arguments and supportedFuncUnits is a virtual method.
struct V3Lanes : Run {
  const Tree &t;
  const Value &core;
  Code cpu, floating, units, unit;
  std::map<string, const Value *> queues;
  vector<Features> integerUnits, fpUnits;
  PortCounts ints, fps;
  int mem;
  static Code declarations(Code code, string first, string name) {
    for (size_t i = 0; i < code.size(); ++i) {
      if (i + 1 < code.size() && code[i].text == first &&
          code[i + 1].text == name) {
        auto rest = code.subspan(i);
        return nextStmt(rest);
      }
      if (!code[i].args.empty()) {
        auto sub = declarations(code[i].args, first, name);
        if (!sub.empty())
          return sub;
      }
    }
    return {};
  }
  static Code method(Code code, string name) {
    auto result = declarations(code, "def", name);
    require(!result.empty(), "missing execution-unit method " + name);
    return result;
  }
  void defaults(Code args) {
    for (auto decl : split(args)) {
      Reader field{decl};
      field.take("val");
      string name = field.next().text;
      field.need(":");
      field.next();
      if (field.take("="))
        vars[name] = value(field.code);
    }
  }
  Features lane(string name, int index) {
    vars["w"] = index;
    auto body = declarations(units, "val", name);
    Reader moduleExpr{body.subspan(find(body, "=") + 1)};
    moduleExpr.need("Module");
    Reader call{moduleExpr.need("(")};
    call.need("new");
    auto cls = call.next().text;
    Reader base{classDecl(unit, "ExecutionUnit")};
    defaults(base.need("("));
    Reader sub{classDecl(unit, cls)};
    defaults(sub.need("("));
    for (auto actual : split(call.need("("))) {
      Reader r{actual};
      auto key = r.next().text;
      r.need("=");
      vars[key] = value(r.code);
    }
    sub.need("(");
    sub.need("extends");
    sub.need("ExecutionUnit");
    Features result;
    for (auto actual : split(sub.need("("))) {
      Reader r{actual};
      auto key = r.next().text;
      r.need("=");
      vars[key] = value(r.code);
    }
    for (auto field : split(classDecl(unit, "ExecutionUnit").front().args)) {
      auto id = field[field.front().text == "val"].text;
      result[id] = integer(id);
    }
    return result;
  }
  std::set<string> supported(const Features &lane) {
    for (auto &[key, v] : lane)
      vars[key] = v;
    auto methodBody =
        method(classBody(unit, "ExecutionUnit"), "supportedFuncUnits");
    Reader make{methodBody.back().args};
    make.need("new");
    make.need("SupportedFuncUnits");
    std::set<string> result;
    for (auto field : split(make.need("("))) {
      Reader r{field};
      auto name = r.next().text;
      r.need("=");
      if (value(r.code).host())
        result.insert(name);
    }
    make.done();
    return result;
  }
  V3Lanes(Inputs &in, const Tree &tree, const Value &core)
      : Run(in, in.stage), t(tree), core(core),
        cpu(classBody(in.cpu.source.root, "BoomCore")),
        floating(classBody(in.load(t.boom / "exu/fp-pipeline.scala").root,
                           "FpPipeline")),
        units(classBody(
            in.load(t.boom / "exu/execution-units/execution-units.scala").root,
            "ExecutionUnits")),
        unit(in.load(t.boom / "exu/execution-units/execution-unit.scala").root),
        mem(core.at("memWidth").asInt()) {
    coreValue = &core;
    vars["None"] = 0;
    auto tags = classBody(in.constants.root, "IQType");
    vars["IQT_SZ"] = value(definition(tags, "IQT_SZ"));
    for (string name : {"FP", "INT", "MEM"}) {
      auto expr = definition(tags, "IQT_" + name);
      auto id = number(expr.front().text);
      for (auto &q : core.at("issueParams").items)
        if (q.at("iqType").asInt() == id)
          queues[name] = &q;
      require(queues.contains(name), "unbound issue parameter " + name);
    }
    vars["usingRoCC"] = 0;
    vars["usingFDivSqrt"] = int(core.at("fpu").at("divSqrt").asBool());
    vars["int_width"] = queues.at("INT")->at("issueWidth").asInt();
    input.functions["is_nth"] = method(units, "is_nth");
    for (int i = 0; i < mem; ++i)
      integerUnits.push_back(lane("memExeUnit", i));
    for (int i = 0; i < integer("int_width"); ++i)
      integerUnits.push_back(lane("alu_exe_unit", i));
    for (int i = 0; i < queues.at("FP")->at("issueWidth").asInt(); ++i)
      fpUnits.push_back(lane("fpu_exe_unit", i));
    for (auto &u : integerUnits) {
      ints.lanes += u.at("readsIrf");
      ints.bypass += u.at("bypassable") * u.at("numBypassStages");
      if (u.at("hasJmpUnit"))
        ints.pred = u.at("numBypassStages");
      ints.wakes +=
          u.at("writesIrf") + u.at("bypassable") - u.at("alwaysBypassable");
    }
    for (auto &u : fpUnits) {
      fps.lanes += u.at("readsFrf");
      fps.wakes += u.at("writesFrf");
    }
    ints.wakes += mem;
    fps.wakes += mem;
  }
  int readCount(Code body, const string &name) {
    auto args = fieldCall(body, name);
    auto mapping = args.at(3);
    require(mapping.size() >= 2 && mapping.back().text == "toSeq",
            "register read port mapping");
    Reader call{mapping[find(mapping, "map") + 1].args};
    call.next();
    call.need("=>");
    return value(call.code).count();
  }
  static vector<Code> fieldCall(Code source, string name) {
    Reader module{definition(source, name)};
    module.need("Module");
    Reader call{module.need("(")};
    call.need("new");
    call.need("RegisterRead");
    return split(call.need("("));
  }
};
void buildV3Opcodes(Inputs &in, const Tree &t, const Value &core) {
  auto &fpu = core.at("fpu");
  require(fpu.at("minFLen").asInt() == 32 && fpu.at("fLen").asInt() == 64,
          "expected S and D floating point formats");
  Scala types(readSource(t.rocket / "tile/FPU.scala"));
  types.seek("val all=List(H,S,D)");
  types.seek("def floatTypes=FType.all.filter(t=>minFLen<=t.ieeeWidth && "
             "t.ieeeWidth<=fLen)");
  types.seek("def typeTag(t:FType)=floatTypes.indexOf(t)");
  types.seek("def S=typeTagGroup(FType.S)");
  types.seek("def D=typeTagGroup(FType.D)");
  V3Lanes lanes(in, t, core);
  for (string name : {"FMADecoder", "UOPCodeFPUDecoder", "UOPCodeFDivDecoder"})
    OpcodeRun(in, t).floating(name);
  int id = 0;
  for (auto *units : {&lanes.fpUnits, &lanes.integerUnits})
    for (auto &unit : *units)
      OpcodeRun(in, t).rrd(++id, lanes.supported(unit));
  auto buildRead = [&](int id, Code body, string name, const PortCounts &counts,
                       int width) {
    OpcodeRun(in, t).registerRead(id, counts.lanes, lanes.readCount(body, name),
                                  counts.bypass, counts.pred, width);
  };
  buildRead(1, lanes.floating, "fregister_read", lanes.fps,
            core.at("fpu").at("fLen").asInt() + 1);
  buildRead(2, lanes.cpu, "iregister_read", lanes.ints,
            core.at("xLen").asInt());
  Factory functional(in.p,
                     t.boom / "exu/execution-units/functional-unit.scala");
  OpcodeRun(in, t).instruction(core, functional.source.root);
  OpcodeRun(in, t, &functional)
      .functional("MemAddrCalcUnit", 1, "Bundle_34", core, 0);
  int alu = 0;
  for (auto &u : lanes.integerUnits)
    if (u.at("hasAlu")) {
      auto n = u.at("numBypassStages");
      auto j = u.at("hasJmpUnit");
      OpcodeRun(in, t, &functional)
          .functional("ALUUnit", ++alu,
                      j        ? "Bundle_37"
                      : n == 1 ? "Bundle_40"
                               : "Bundle_50",
                      core, n, j);
    }
  OpcodeRun(in, t, &functional)
      .functional("PipelinedMulUnit", 1, "Bundle_38", core,
                  core.at("imulLatency").asInt());
  OpcodeRun(in, t, &functional).functional("DivUnit", 1, "Bundle_38", core, 1);
  Factory fp(in.p, t.boom / "exu/execution-units/fpu.scala");
  Factory fdiv(in.p, t.boom / "exu/execution-units/fdiv.scala");
  OpcodeRun(in, t, &fp)
      .functional("FPU", 1, "Bundle_70", core,
                  core.at("fpu").at("dfmaLatency").asInt());
  OpcodeRun(in, t, &fdiv).functional("FDivSqrtUnit", 1, "Bundle_47", core, 1);
  OpcodeRun(in, t, &functional)
      .functional("IntToFPUnit", 1, "Bundle_47", core,
                  core.at("intToFpLatency").asInt());
  OpcodeRun(in, t, &functional)
      .functional("FPUUnit", 1, "Bundle_47", core,
                  core.at("fpu").at("dfmaLatency").asInt());
  Factory execution(in.p, t.boom / "exu/execution-units/execution-unit.scala");
  id = 0;
  for (auto &lane : lanes.integerUnits) {
    string io =
        vector<string>{"Bundle_35", "Bundle_39", "Bundle_49", "Bundle_52"}.at(
            id);
    OpcodeRun(in, t, &execution)
        .lane("ALUExeUnit", ++id, io, core, lane, functional.source.root);
  }
  OpcodeRun(in, t, &execution)
      .lane("FPUExeUnit", 1, "Bundle_78", core, lanes.fpUnits.at(0),
            functional.source.root);
  Factory slots(in.p, t.boom / "exu/issue-units/issue-slot.scala");
  OpcodeRun(in, t, &slots).issueSlot(1, lanes.fps.wakes, lanes.mem);
  OpcodeRun(in, t, &slots).issueSlot(2, lanes.ints.wakes, lanes.mem);
  Factory base(in.p, t.boom / "exu/issue-units/issue-unit.scala");
  Factory child(in.p, t.boom / "exu/issue-units/issue-unit-age-ordered.scala");
  id = 0;
  for (string iq : {"FP", "MEM", "INT"})
    OpcodeRun(in, t, &base)
        .issue(++id, iq == "FP" ? lanes.fps.wakes : lanes.ints.wakes,
               *lanes.queues.at(iq), child);
  Factory pipeline(in.p, t.boom / "exu/fp-pipeline.scala");
  OpcodeRun(in, t, &pipeline)
      .pipeline(core, *lanes.queues.at("FP"), lanes.fpUnits.at(0),
                functional.source.root);
}
} // namespace
