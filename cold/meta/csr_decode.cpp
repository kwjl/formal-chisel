#include "csr.h"
#include "rename.h"
#include <bitset>
#include <numeric>

namespace native::upstream {
namespace {
using Patterns = std::map<string, string>;
using Names = std::map<string, unsigned>;

// A single PLA can drive more outputs than fit in a machine word. Each
// product is named once. The or-plane selects products from the rightmost
// (least significant) output first, as in Chisel's decoder implementation.
struct Matrix {
  Module &m;
  Names &names;
  vector<CsrProof> *proofs = nullptr;
  string fresh(const string &base) { return numbered(base, names[base]++); }
  string emit(const string &base, const string &rhs) {
    auto id = fresh(base);
    m.def(id, rhs);
    return id;
  }
  string extract(const string &id, const string &signal, unsigned bit) {
    auto b = to_string(bit);
    return emit(id, "bits(" + signal + ", " + b + ", " + b + ")");
  }
  string pack(const vector<string> &v, unsigned start, unsigned n,
              const string &name, bool anonymous = false) {
    require(n && start + n <= v.size(), "empty or truncated PLA");
    if (n == 1)
      return v[start];
    auto lo = pack(v, start, n / 2, name + "_lo");
    auto hi = pack(v, start + n / 2, n - n / 2, name + "_hi");
    return emit(anonymous ? "_" + name + "_T" : name,
                "cat(" + hi + ", " + lo + ")");
  }
  string build(const string &scope, const string &input, unsigned width,
               unsigned outputs, const Patterns &rows, string defaults = {}) {
    auto pin = emit(scope + "_plaInput", "Wire(" + bits(width) + ")");
    auto neg = emit(scope + "_invInputs", "not(" + pin + ")");
    auto dst = emit(outputs == 1 ? scope + "_plaOutput" : scope,
                    "Wire(" + bits(outputs) + ")");
    if (defaults.empty())
      defaults.assign(outputs, '?');
    auto terms = rename_decode::minimizeWide(rows, defaults, width);
    if (proofs)
      proofs->push_back({rows, terms, defaults});
    vector<string> products;
    for (auto &term : terms) {
      auto name = scope + "_andMatrixOutputs_" + to_string(term.index) + "_2";
      products.push_back(emit(name, "product(" + pin + ", " + neg + ", \"" +
                                        term.pattern + "\")"));
    }
    if (products.empty())
      m.assign(dst, "0.U(1.W)");
    else {
      auto plane = scope + "_orMatrixOutputs";
      auto inv = scope + "_invMatrixOutputs";
      vector<string> ors, results;
      for (unsigned bit = 0; bit < outputs; bit++) {
        vector<string> hits;
        for (unsigned i = 0; i < terms.size(); ++i)
          if (terms[i].outputs[outputs - 1 - bit] == '1')
            hits.push_back(products[i]);
        if (hits.empty())
          ors.push_back("0.U(1.W)");
        else {
          std::reverse(hits.begin(), hits.end());
          auto word = pack(hits, 0, hits.size(), plane, true);
          ors.push_back(emit(outputs == 1 ? plane : "_" + plane + "_T",
                             "orr(" + word + ")"));
        }
      }
      auto word = pack(ors, 0, outputs, plane);
      for (unsigned i = 0; i < outputs; i++) {
        auto key = outputs == 1 ? inv : "_" + inv + "_T";
        auto signal = extract(key, word, i);
        if (defaults[outputs - i - 1] == '1')
          signal = emit(key, "not(" + signal + ")");
        results.push_back(signal);
      }
      m.assign(dst, pack(results, 0, outputs, inv));
    }
    m.assign(pin, input);
    return dst;
  }
};

// Immutable Scala Map stores singleton entries before collision subtries.
// Access by address remains distinct from insertion order in read_mapping.
void mapOrder(const vector<unsigned> &keys, unsigned shift,
              vector<unsigned> &out) {
  require(shift < 32, "colliding CSR keys");
  vector<unsigned> slots[32];
  for (unsigned key : keys)
    slots[(rename_decode::improveHash(key) >> shift) & 31].push_back(key);
  for (auto &v : slots)
    if (v.size() == 1)
      out.push_back(v.front());
  for (auto &v : slots)
    if (v.size() > 1)
      mapOrder(v, shift + 5, out);
}

Patterns instructions(const Tree &tree) {
  Scala source(readSource(tree.rocket / "rocket/CSR.scala"));
  source.seek("val decode_table = Seq(");
  auto base = readSource(tree.rocket / "rocket/Instructions.scala");
  auto custom = readSource(tree.rocket / "rocket/CustomInstructions.scala");
  Patterns table;
  auto row = [&](bool enabled) {
    auto id = source.id();
    source.expect("->List(");
    string flags;
    do {
      auto x = source.id();
      require(x == "Y" || x == "N", "unsupported system decode flag");
      flags += x == "Y" ? '1' : '0';
    } while (source.take(","));
    source.expect(")");
    if (!enabled)
      return;
    Scala bits(id == "CEASE" ? custom : base);
    bits.seek("def " + id + " = BitPat(");
    auto pattern = bits.next();
    bits.expect(")");
    require(pattern.starts_with("\"b") && pattern.size() == 35 &&
                pattern.back() == '"',
            "invalid instruction");
    require(table.emplace(pattern.substr(2, 32), flags).second,
            "duplicate CSR instruction");
  };
  do {
    row(true);
  } while (source.take(","));
  source.expect(")");
  // These features are fixed by the Large BOOM parameter contract.
  const std::map<string, bool> options = {{"usingDebug", true},
                                          {"usingNMI", false},
                                          {"coreParams.haveCFlush", false},
                                          {"usingSupervisor", true},
                                          {"usingVM", true},
                                          {"usingHypervisor", false}};
  while (source.take("++")) {
    if (source.take("(if(usingHypervisor)")) {
      source.expect("hlsv.map(_->List(N,N,N,N,N,N,N,N,Y))else Seq())");
      break;
    }
    auto feature = source.id();
    if (feature == "coreParams") {
      source.expect(".");
      feature += "." + source.id();
    }
    source.expect(".option(");
    row(options.at(feature));
    source.expect(")");
  }
  source.seek("DecodeLogic(insn,decode_table(0)._2.map(x=>X),decode_table).map("
              "system_insn && _.asBool)");
  source.seek("DecodeLogic(io_dec.inst,decode_table(0)._2.map(x=>X),decode_"
              "table).map(_.asBool)");
  return table;
}
} // namespace

string emitPLA(Module &m, Names &names, const string &scope,
               const string &input, const Patterns &rows,
               const string &defaults, vector<CsrProof> *proofs) {
  require(!rows.empty(), "empty decoder");
  return Matrix{m, names, proofs}.build(scope, input,
                                        rows.begin()->first.size(),
                                        defaults.size(), rows, defaults);
}
Patterns instructionPatterns(const Tree &tree) {
  Patterns result;
  for (auto file : {"Instructions.scala", "CustomInstructions.scala"}) {
    auto tokens = scalaTokens(readSource(tree.rocket / "rocket" / file));
    for (size_t i = 0; i + 6 < tokens.size(); ++i) {
      if (tokens[i] != "def" || tokens[i + 2] != "=" ||
          tokens[i + 3] != "BitPat" || tokens[i + 4] != "(" ||
          tokens[i + 6] != ")")
        continue;
      auto &bits = tokens[i + 5];
      if (bits.size() == 35 && bits.starts_with("\"b") && bits.ends_with('"'))
        result.emplace(tokens[i + 1], bits.substr(2, 32));
    }
  }
  return result;
}
void csrDecode(Module &m, Names &names, const Tree &tree,
               const vector<unsigned> &addresses,
               std::map<unsigned, string> &decoded, vector<CsrProof> *proofs) {
  Scala s(readSource(tree.rocket / "rocket/CSR.scala"));
  s.seek(
      "val decoded_addr={ val addr=Cat(io.status.v,io.rw.addr) "
      "val pats=for(((k,_),i)<-read_mapping.zipWithIndex) yield(BitPat(k.U),(0 "
      "until read_mapping.size).map(j=>BitPat((i==j).B))) "
      "val decoded=DecodeLogic(addr,Seq.fill(read_mapping.size)(X),pats) "
      "val unvirtualized_mapping=(for(((k,_),v)<-read_mapping zip "
      "decoded)yield k -> v.asBool).toMap");
  Matrix pla{m, names, proofs};
  auto addr = pla.emit("decoded_addr_addr", "cat(io.status.v, io.rw.addr)");
  Patterns rows;
  for (unsigned i = 0; i < addresses.size(); i++) {
    auto k = addresses[i];
    string flags(addresses.size(), '0');
    flags[i] = '1';
    require(k < 4096 &&
                rows.emplace(std::bitset<12>(k).to_string(), flags).second,
            "invalid CSR address");
  }
  auto out = pla.build("decoded_addr_decoded_decoded", addr, 12,
                       addresses.size(), rows);
  vector<unsigned> order;
  mapOrder(addresses, 0, order);
  vector<string> selected;
  for (unsigned i = 0; i < addresses.size(); i++)
    selected.push_back(pla.extract("decoded_addr_decoded_" + to_string(i), out,
                                   addresses.size() - 1 - i));
  for (unsigned i = 0; i < addresses.size(); i++) {
    auto pos =
        std::find(order.begin(), order.end(), addresses[i]) - order.begin();
    decoded[addresses[i]] =
        pla.extract("decoded_addr_" + to_string(pos) + "_2", selected[i], 0);
  }
}

vector<string> csrInstructions(Module &m, Names &names, const Tree &tree,
                               const string &insn, bool system,
                               vector<CsrProof> *proofs) {
  Matrix pla{m, names, proofs};
  auto out = pla.build("decoded", insn, 32, 9, instructions(tree));
  vector<string> raw, results;
  for (unsigned i = 0; i < 9; i++)
    raw.push_back(pla.extract("_T", out, 8 - i));
  const vector<string> tags =
      system ? vector<string>{"insn_call",  "insn_break", "insn_ret",
                              "insn_cease", "insn_wfi",   "_T",
                              "_T",         "_T",         "_T"}
             : vector<string>{
                   "_T",     "is_break",  "is_ret",         "_T",
                   "is_wfi", "is_sfence", "is_hfence_vvma", "is_hfence_gvma",
                   "is_hlsv"};
  for (unsigned i = 0; i < 9; i++) {
    auto bit = pla.extract(system ? "_T" : tags[i], raw[i], 0);
    results.push_back(
        system ? pla.emit(tags[i], "and(system_insn, " + bit + ")") : bit);
  }
  return results;
}

string csrFast(Module &m, Names &names, const Tree &tree, const string &scope,
               const string &addr, const vector<unsigned> &matches,
               const vector<unsigned> &addresses) {
  Scala s(readSource(tree.rocket / "rocket/CSR.scala"));
  s.seek(
      "def decodeFast(s: Seq[Int]):Bool = "
      "DecodeLogic(addr,s.map(_.U),(read_mapping -- s).keys.toList.map(_.U))");
  Patterns rows;
  for (auto k : addresses)
    rows[std::bitset<12>(k).to_string()] = "0";
  for (auto k : matches)
    rows[std::bitset<12>(k).to_string()] = "1";
  Matrix pla{m, names};
  auto block = pla.build(scope, addr, 12, 1, rows);
  return pla.extract("_" + scope + "_T", block, 0);
}
} // namespace native::upstream
