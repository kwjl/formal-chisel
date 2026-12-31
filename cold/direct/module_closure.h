// Reduce repeated Slang parses of a generated, single-unit tile. This is
// only a source selection step. The linked product still goes through the
// full check-sv import, and Slang resolves every instance in each proof.
#pragma once

static std::unique_ptr<llvm::MemoryBuffer>
moduleClosure(StringRef text, const Options &opt, bool &hasLoops) {
  // Recognize the generator's flat module records. Anything carrying
  // compilation-unit state or non-local effects needs the original unit.
  struct Record {
    StringRef source;
    bool live = false;
  };
  if (text.contains('\r') || text.contains('\0'))
    return {};
  SmallVector<Record, 64> modules;
  llvm::DenseMap<StringRef, unsigned> index;
  const char *begin = nullptr, *end = text.end();
  auto ident = [](char c) { return llvm::isAlnum(c) || c == '_' || c == '$'; };
  unsigned condition = 0;
  for (auto p = text.begin(); p != end;) {
    char c = *p;
    if (llvm::isSpace(c)) {
      ++p;
      continue;
    }
    if (c == '/' && p + 1 < end && p[1] == '/') {
      auto eol = std::find(p + 2, end, '\n');
      StringRef comment(p, eol - p);
      if (comment.contains_insensitive("translate") ||
          comment.contains_insensitive("pragma") ||
          comment.contains_insensitive("slang"))
        return {};
      p = eol;
      continue;
    }
    if (c == '/' && p + 1 < end && p[1] == '*') {
      if (!StringRef(p, end - p).starts_with("/* unused */"))
        return {};
      p += StringRef("/* unused */").size();
      continue;
    }
    if (!begin) {
      if (!StringRef(p, end - p).starts_with("module "))
        return {};
      begin = p;
      p += 7;
      auto start = p;
      while (p != end && ident(*p))
        ++p;
      StringRef name(start, p - start);
      if (name.empty() || !index.try_emplace(name, modules.size()).second)
        return {};
      continue;
    }
    if (c == '"') {
      for (++p; p != end && *p != '"'; ++p)
        if (*p == '\\' || *p == '\n')
          return {};
      if (p == end)
        return {};
      ++p;
      continue;
    }
    if (c == '`') {
      // The generated plusarg reader contains a local synthesis guard.
      auto eol = std::find(p, end, '\n');
      StringRef directive(p, eol - p);
      if (!condition && directive == "`ifdef SYNTHESIS")
        condition = 1;
      else if (condition == 1 && directive == "`else")
        condition = 2;
      else if (condition && directive == "`endif")
        condition = 0;
      else
        return {};
      p = eol;
      continue;
    }
    if (c == '\\' || !llvm::isASCII(c))
      return {};
    if (!ident(c)) {
      ++p;
      continue;
    }
    auto start = p++;
    while (p != end && ident(*p))
      ++p;
    StringRef token(start, p - start);
    if (token == "endmodule") {
      if (condition)
        return {};
      modules.push_back({StringRef(begin, p - begin)});
      begin = nullptr;
    } else if (token == "module" || token == "bind" || token == "defparam" ||
               token == "macromodule" || token == "$root" || token == "extern")
      return {};
  }
  if (begin || modules.empty())
    return {};

  // Over-approximate dependencies by keeping *every* mention of a module
  // name, including forward references and names in generate branches.
  SmallVector<unsigned> todo;
  size_t size = 0;
  auto retain = [&](StringRef name) {
    auto it = index.find(name);
    if (it == index.end())
      return false;
    auto &record = modules[it->second];
    if (!record.live) {
      record.live = true;
      size += record.source.size() + 1;
      todo.push_back(it->second);
    }
    return true;
  };
  if (!retain(opt.entry(opt.top)))
    return {};
  for (auto v : opt.views)
    if (!v.top.empty() && !retain(opt.entry(v.top)))
      return {};
  for (auto v : opt.transitions)
    if (!retain(v.top))
      return {};
  while (!todo.empty()) {
    auto source = modules[todo.pop_back_val()].source;
    for (auto p = source.begin(); p != source.end();) {
      if (!ident(*p)) {
        ++p;
        continue;
      }
      auto start = p++;
      while (p != source.end() && ident(*p))
        ++p;
      StringRef token(start, p - start);
      // A loop may need canonicalization to expose its bounds. Even a
      // mention in a comment conservatively retains the full schedule.
      if (token == "for" || token == "foreach" || token == "while" ||
          token == "do" || token == "repeat" || token == "forever")
        hasLoops = true;
      retain(token);
    }
  }
  auto out = llvm::WritableMemoryBuffer::getNewUninitMemBuffer(size);
  auto dest = out->getBufferStart();
  for (const auto &record : modules)
    if (record.live) {
      dest = std::copy(record.source.begin(), record.source.end(), dest);
      *dest++ = '\n';
    }
  return out;
}
