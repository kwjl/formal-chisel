"""Synchronous deterministic reset for CIRCT's split, two-state BoomTile exports.

Clear register state and invalidate memory lanes without resetting SRAM.
The one-cycle recovery pulse runs BOOM's own initialization logic
(including nonzero resets) before the first visible active cycle.
"""
from collections import Counter
import hashlib
from pathlib import Path
import re

# The transformation is deliberately specific to the reviewed split-SV
# grammar. Fail closed before editing files on any change of input or output.
ORIGINAL = {
    "hw": "81d0905bf543c441ffb0bcd1f654981061203744f64f91380d4c6287b338485d",
    "firrtl": "9886529ce0b42c47cdc6403e1f22a88845e01149e58917d71eedf36f90e82288",
}
LOGICAL = {
    "hw": "dadf07f12a1d74cb065e0d85006df7f45dcf2024f0e66a564f044c6f59368269",
    "firrtl": "97a870f2318ea93dc98264e8d4b2cbd6f0280423b151c25d6c0381fff8c53c66",
}

DIGESTS = {
    "hw": "9567c9e47986f685dc82c4516272bc2eff0f186be81ba1bd39723ca1ecd9c389",
    "firrtl": "c264d4f60b10f8b31fec1ab76823b162aacae82f4164ce573f6e6cc16f2b7bff",
}

_PROCESS = re.compile(r"\n(  always(?:_ff)? @\(posedge (\w+)\))( begin\n.*?^  end[^\n]*|\n.*?;)", re.M | re.S)
_WRITE = re.compile(r"^ +([a-zA-Z_]\w*) *(?:\[.*?\])? <=", re.M)
_STATE = re.compile(r"\n  (?:reg|var logic|logic) +(?:\[\d+:\d+\]\s+)?(\w+)(\[0:\d+\])?;", re.M)
_INST = re.compile(r"\n  (?!wire |var |logic |reg |assign |always)(\w+) +(\w+) *\(\n")


def _guard(source):
    states = dict(_STATE.findall(source))
    processes = []
    for m in _PROCESS.finditer(source):
        # Most split processes are single register writes. Scan their
        # destination once without traversing a large combinational RHS.
        simple = _WRITE.match(m[3], 1) if m[3].startswith("\n") else None
        targets = [simple[1]] if simple else sorted(set(_WRITE.findall(m[3])))
        processes.append((m, targets))
    assigned = Counter(n for _, targets in processes for n in targets)
    if set(assigned) != states.keys() or any(n != "Memory" and k != 1 for n, k in assigned.items()):
        raise ValueError("unrecognized state or multiple sequential drivers")
    if not states:
        return source
    # CIRCT can emit disjoint write lanes as separate processes. Merge
    # only these adjacent, same-clock writes before adding one array clear.
    if assigned["Memory"] > 1:
        lanes = [m for m, targets in processes if "Memory" in targets]
        if (any(m[1] != lanes[0][1] or not m[3].startswith(" begin\n") for m in lanes)
                or any(source[x.end():y.start(1)] != "\n" for x, y in zip(lanes, lanes[1:]))):
            raise ValueError("unsupported split memory drivers")
        body = "".join(m[3][7:m[3].rindex("  end")] for m in lanes)
        return _guard(source[:lanes[0].start(1)] + lanes[0][1] + " begin\n" + body +
                      "  end // always @(posedge)" + source[lanes[-1].end():])
    constants = set()
    parts, pos = [], 0
    for m, targets in processes:
        if not targets:
            if "assert" not in m[3]:
                raise ValueError("unexpected non-register clocked block")
            continue
        # The synthesis imports fold self-holds and literal-only writes.
        # Keep the same two-state constant on both sides of the guard.
        hold = m[3] == f"\n    {targets[0]} <= {targets[0]};"
        literal = m[3].startswith(" begin\n    if (reset)") and re.fullmatch(
            r" begin\n    if \(reset\)\n      (\w+) <= (\d+'h[0-9A-Fa-f]+);"
            r"\n    else\n      \1 <= \1;\n  end.*", m[3])
        if hold or literal:
            value = literal[2] if literal else "'0"
            constants.add(targets[0])
            parts.extend([source[pos:m.start(1)], f"  assign {targets[0]} = {value};"])
            pos = m.end()
            continue
        if not m[3].startswith(" begin") and m[3].startswith("\n    " + targets[0] + " <= "):
            target, data = m[3][:-1].split(" <= ", 1)
            parts.extend([source[pos:m.start(1)], m[1], target, " <= fcClear ? '0 : (", data, ");"])
            pos = m.end()
            continue
        parts.extend([source[pos:m.start(1)], m[1], " begin\n    if (fcClear) begin\n"])
        for target in targets:
            zero = "'{default:'0}" if states[target] else "'0"
            parts.append(f"      {target} <= {zero};\n")
        parts.extend(["    end else", m[3], "\n  end // fcClear"])
        pos = m.end()
    parts.append(source[pos:])
    guarded = "".join(parts)
    if constants:
        def wire(m):
            if m[1] in constants:
                return re.sub(r"^\n  (?:reg|var logic|logic)", "\n  wire", m[0])
            return m[0]
        guarded = _STATE.sub(wire, guarded)
    return guarded


def _top(source):
    header, sep, body = source.partition("\n);\n")
    outputs = dict((name, width) for width, name in
                   re.findall(r"^  output +(?:(\[\d+:0\]) +)?(\w+),?$", header, re.M))
    if not sep or len(outputs) != 58 or "always" in body:
        raise ValueError("expected the stateless 58-output BoomTile root")
    signals = {"reset": "fcReset", **{n: "fc_" + n for n in outputs}}
    body = re.sub(r"(?<![.\w])(?:reset|auto_\w+)\b", lambda m: signals.get(m[0], m[0]), body)
    setup = """
  wire fcClear = reset;
  var logic fcStart;
  always @(posedge clock)
    fcStart <= reset;
  wire fcReset = reset | fcStart;
"""
    for name, width in outputs.items():
        setup += f"  wire {width} fc_{name};\n  assign {name} = fcReset ? '0 : fc_{name};\n"
    return header + sep + setup + body


def transform(source, name, names):
    header = f"module {name}(\n"
    if source.count(header) != 1 or "fcClear" in source or "fcStart" in source:
        raise ValueError(f"unexpected or previously transformed module {name}")

    def connect(m):
        return m[0] + ("    .fcClear (fcClear),\n" if m[1] in names else "")
    source = _INST.sub(connect, source)
    if name == "BoomTile":
        return _top(source)
    source = source.replace(header, header + "  input fcClear,\n")
    return _guard(source)


def read_split(folder):
    files = [f.removeprefix("./") for f in (folder / "filelist.f").read_text().splitlines()]
    if (not files or len(set(files)) != len(files)
            or any(Path(f).name != f or not (f.endswith(".sv") or f == "plusarg_reader.v")
                   or (folder / f).is_symlink() for f in files)):
        raise ValueError("invalid split file list")
    return {f: (folder / f).read_bytes() for f in files}


def digest_split(sources):
    """Hash ordered split files with the same separators used for linking."""
    digest = hashlib.sha256()
    for index, data in enumerate(sources.values()):
        if index:
            digest.update(b"\n")
        digest.update(data)
    return digest.hexdigest()


def transform_split(original, *, logical=False):
    """Build the new ordered split in memory without modifying the proof inputs."""
    sources = original.copy()
    digest = digest_split(sources)
    kind = next((k for k, v in ORIGINAL.items() if v == digest), None)
    if kind is None:
        raise ValueError("unexpected split BoomTile source")
    # Collect only the instance targets. Keep a single decoded module live
    # during rewriting instead of another copy of the entire tile.
    modules = {}
    for filename, data in original.items():
        if not filename.endswith(".sv"):
            continue
        end = data.find(b");")
        if data.find(b"(\n", 0, len(data) if end < 0 else end) < 0:
            if b"always" in data or b"input" in data or b"output" in data:
                raise ValueError("unsupported empty module")
            data.decode()  # Empty modules must still be valid source text.
            continue
        modules[filename[:-3]] = filename
    if "BoomTile" not in modules:
        raise ValueError("missing BoomTile")
    for name, filename in modules.items():
        try:
            sources[filename] = transform(original[filename].decode(), name, modules).encode()
        except ValueError as e:
            raise ValueError(f"{name}: {e}") from e
    if logical:
        if digest_split(sources) != LOGICAL[kind]:
            raise ValueError("unexpected logical BoomTile output")
    else:
        from boom_sram import lower_split
        sources = lower_split(sources)
        if digest_split(sources) != DIGESTS[kind]:
            raise ValueError("unexpected SRAM BoomTile output")
    return sources


def apply_reset(folder, original=None):
    if original is None:
        original = read_split(folder)
    for name, data in transform_split(original).items():
        if data != original[name]:
            (folder / name).write_bytes(data)
