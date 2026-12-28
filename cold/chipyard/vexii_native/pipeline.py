"""Elaborate Spinal pipeline links from the active plugin producers and consumers.

Each controller is a pair of nodes. The control link connects its input
to its output; a stage link connects that output to the following input.
A plugin can introduce a payload at either end or replace an earlier value.
"""

import re
from collections import defaultdict
from itertools import pairwise

from .logic import Bits, const
from .spinal import Scala, group, lex, split

PIPELINES = {
    "execute_ctrl": "execute/ExecutePipelinePlugin.scala",
    "fetch_logic_ctrls_": "fetch/FetchPipelinePlugin.scala",
    "decode_ctrls_": "decode/DecodePipelinePlugin.scala",
}
STAGES = {
    "FpuPackerPlugin_logic_pip_node_": "execute/fpu/FpuPackerPlugin.scala",
    "FpuAddSharedPlugin_logic_pip_node_": "execute/fpu/FpuAddSharedPlugin.scala",
    "FpuUnpackerPlugin_logic_unpacker_node_": "execute/fpu/FpuUnpackerPlugin.scala",
    "PrefetcherRptPlugin_logic_pip_node_": "execute/lsu/Prefetcher.scala",
    "PrefetcherRptPlugin_logic_pip2_node_": "execute/lsu/Prefetcher.scala",
}
STAGE_REF = re.compile(r"\b(" + "|".join(STAGES) + r")(\d+)_(\w+)")
REF = re.compile(r"\b(" + "|".join(PIPELINES) + r")(\d+)_(up|down)_(\w+)")
CTRL = {"valid", "ready", "cancel", "forgetOne"}
STATUS = {"isReady", "isValid", "isCancel", "isCanceling", "isFiring", "isMoving"}
LOOP = re.compile(r"^( +)for i in 0 until (\d+) \{\n(.*?)^\1\}\n", re.MULTILINE | re.DOTALL)
INDEX = re.compile(r"\$\{i(?:\*(-?\d+))?([+-]\d+)?\}")


def endpoints(text):
    """Collect actual plugin reads and bindings, including lane arrays."""

    def expand(loop):
        body = loop[3]
        if not any(p in body for p in (*PIPELINES, *STAGES)):
            return ""

        def index(m, i):
            return str(i * int(m[1] or 1) + int(m[2] or 0))

        return "".join(INDEX.sub(lambda m, i=i: index(m, i), body) for i in range(int(loop[2])))

    text = LOOP.sub(expand, text)
    types = {name: int(n) for name, n in re.findall(r"val (\w+) = \w+\(U(\d+)", text)}
    nodes = defaultdict(lambda: defaultdict(dict))
    for m in REF.finditer(text):
        prefix, i, side, key = m.groups()
        pos = 2 * int(i) + (side == "down")
        nodes[prefix][pos][key] = types.get(m[0])
    for m in STAGE_REF.finditer(text):
        prefix, i, key = m.groups()
        nodes[prefix][int(i)][key] = types.get(m[0])
    for prefix, path in nodes.items():
        # Solve backwards from each use until the nearest producing plugin.
        for pos in sorted(path):
            for key, n in list(path[pos].items()):
                if n is not None or key in CTRL | STATUS:
                    continue
                start = pos - 1
                while start >= 0 and not path[start].get(key):
                    start -= 1
                if start < 0:
                    raise ValueError(f"No producer for {prefix} {key} at node {pos}")
                for j in range(start + 1, pos + 1):
                    path[j][key] = path[start][key]
    return nodes, types


class Option(list):
    """Spinal marks unrequested Node control/status wires with Option.empty."""


class Pipeline(Scala):
    def member(self, obj, name, args):
        if name == "setAsReg":
            if obj.code in self.m.decls:
                self.m.decls[obj.code] = f"val {obj} = Reg(U{obj.width}, clk)"
            return obj
        if name in ("nonEmpty", "isEmpty"):
            return bool(obj) == (name == "nonEmpty")
        if name == "intersect":
            other = self.expr(args[0])
            return [x for x in obj if x in other]
        if name == "getOrElse":
            return obj[0] if obj else self.expr(args[0])
        if name == "get" and isinstance(obj, dict):
            key = self.expr(args[0])
            return Option([obj[key]] if key in obj else [])
        return super().member(obj, name, args)

    def expr(self, xs, target=False):
        if len(xs) >= 3 and xs[-2] == "match":
            obj = self.expr(xs[:-2])
            if isinstance(obj, bool):
                for case in split(xs[-1].body, ("case",)):
                    if case[0] == ("true" if obj else "false"):
                        return self.scope(case[2:])
                raise ValueError("Unhandled Boolean match")
            if isinstance(obj, Option):
                for case in split(xs[-1].body, ("case",)):
                    if case[0] == ("Some" if obj else "None"):
                        start = case.index("=>") + 1
                        body = [t for t in case[start:] if t != "\n"]
                        binding = {case[1].body[0]: obj[0]} if obj else {}
                        if body:
                            return self.scope(body, bindings=binding)
                        return None
                raise ValueError("Unhandled Option match")
        if "foreach" in xs and xs[xs.index("foreach") - 1] != ".":
            i = xs.index("foreach")
            return self.expr([*xs[:i], ".", *xs[i:]], target)
        return super().expr(xs, target)


def method(src, cls):
    return group(group(lex((src / (cls + ".scala")).read_text()), cls), "build", "def")


def ctrl_name(prefix, pos):
    if prefix in STAGES:
        return prefix + str(pos) + "_"
    return prefix + str(pos // 2) + ("_down_" if pos % 2 else "_up_")


def plugin_inits(root, prefix):
    """Map plugin payload handles to the local names in the instantiated lanes."""
    sources = {
        "execute_ctrl": [
            ("execute/ExecuteLanePlugin.scala", "c.LANE_SEL", r"LANE_SEL_lane\d+"),
            ("execute/lsu/LsuPlugin.scala", "l1.SEL", r"LsuL1_SEL_lane\d+"),
        ],
        "decode_ctrls_": [("decode/DecodePipelinePlugin.scala", "l.LANE_SEL", r"LANE_SEL_\d+")],
        "fetch_logic_ctrls_": [("fetch/FetchL1Plugin.scala", "PREFETCH", "FetchL1Plugin_logic_PREFETCH")],
    }
    for path, field, key in sources[prefix]:
        src = (root / path).read_text()
        for m in re.finditer(r"\.up\(" + re.escape(field) + r"\)(\.setAsReg(?:\(\))?\.init\([^\n]+\))", src):
            yield re.compile(key), lex("payload" + m[1])


def elaborate(text, root, lib, options):
    src = lib / "misc/pipeline"
    stage, control, node_build = [method(src, name) for name in ("StageLink", "CtrlLink", "Node")]
    paths, types = endpoints(text)
    vm = Pipeline("VexiiRiscv")

    def signal(name, width):
        if name in types or name in vm.m.decls:
            return Bits(name, width)
        return vm.m.signal(name, width)

    for prefix, path in paths.items():
        staged = prefix in STAGES
        initializers = []
        if staged:
            plugin = (root / STAGES[prefix]).read_text()
            handle = prefix.split("_")[2]
            build = re.search(r"\b" + handle + r"\.build\((?:withoutCollapse\s*=\s*(true|false))?\)", plugin)
            if not build or not re.search(r"val " + handle + r" = new StagePipeline\b", plugin):
                raise ValueError("Unsupported StagePipeline builder")
            collapse = build[1] != "true"
            hold = False
        else:
            plugin = (root / PIPELINES[prefix]).read_text()
            link = re.search(
                r"new (?:pipeline\.)?StageLink\(from\.(?:link\.)?down, to\.(?:link\.)?up\)(.*)", plugin
            )
            if not link:
                raise ValueError("Unsupported pipeline stage constructor")
            initializers = list(plugin_inits(root, prefix))
            collapse = ".withoutCollapse()" not in link[1]
            hold = ".withPayloadHold()" in link[1]
        override = []
        if prefix == "decode_ctrls_":
            body = group(
                group(group(group(lex(plugin), "DecodePipelinePlugin"), "logic", "val"), "sc", "val"),
                "build",
                "def",
            )
            parent = body.index("super")
            if body[parent + 1 : parent + 3] != [".", "build"]:
                raise ValueError("Unexpected pipeline override")
            override = body[parent + 4 :]
        valid = ctrl_name(prefix, 0) + "valid" in types
        ready = not staged or ctrl_name(prefix, max(path)) + "ready" in types
        nodes = []
        last = max(path)
        for pos in range(last + 1):
            name = ctrl_name(prefix, pos)
            fields = path[pos]
            payload = {key: signal(name + key, w) for key, w in fields.items() if key not in CTRL | STATUS}
            ctrl = {k: Option() for k in CTRL}
            status = {k: Option() for k in STATUS}
            signals = {}
            for k in sorted(CTRL | STATUS):
                if (
                    k in fields
                    or (ready and k in ("ready", "isReady"))
                    or (valid and k in ("valid", "isValid"))
                ):
                    sig = signal(name + k, 1)
                    signals[k] = sig
                    (ctrl if k in CTRL else status)[k].append(sig)
            # Cancel is used lazily when a status request requires it.
            for k in ("isCancel", "isValid", "isReady"):
                signals.setdefault(k, const(k != "isCancel"))
            ctrl["forgetOneSupported"] = True
            nodes.append(dict(payload, **signals, ctrl=ctrl, status=status))
        for pos, (up, down) in enumerate(pairwise(nodes)):
            crossing = staged or pos % 2 == 1
            dest = ctrl_name(prefix, pos + 1)
            matches = [k for k in path[pos + 1] if k not in CTRL | STATUS and dest + k not in types]
            up["fromDown"] = {"payload": set(path[pos])}
            down["fromUp"] = {"payload": matches}
            env = dict(up=up, down=down)
            if crossing:
                env.update(holdPayload=hold, collapseBubble=collapse)
                vm.scope(stage, bindings=env)
                for pattern, init in initializers:
                    for key in matches:
                        if pattern.fullmatch(key):
                            vm.local_expr(init, {"payload": down[key]})
                if override:
                    lanes = []
                    for lane in range(int(options["decoders"])):
                        cancel = Bits(f"{prefix}{(pos + 1) // 2}_lane{lane}_upIsCancel", 1)
                        lanes.append(
                            {
                                "up": dict(
                                    isReady=down["isReady"],
                                    isCancel=cancel,
                                    LANE_SEL=down[f"LANE_SEL_{lane}"],
                                )
                            }
                        )
                    vm.scope(
                        override,
                        bindings={
                            "to": {"lane": lanes},
                            "Decode": {"LANES": len(lanes)},
                            "CtrlLaneApi": {"LANE_SEL": "LANE_SEL"},
                        },
                    )
            else:
                name = prefix + str(pos // 2) + "_"

                def find(tag, name=name):
                    return [Bits(key, 1) for key in types if key.startswith(name + tag + "_")]

                env.update(
                    bypasses={},
                    requests=dict(
                        halts=find("haltRequest"),
                        terminates=find("throwWhen"),
                        ignoresReady=[],
                        duplicates=[],
                    ),
                )
                vm.scope(control, bindings=env)
        for node in nodes:
            vm.scope(node_build, bindings=node)
    decls = [*vm.m.decls.values()]
    i = text.index("  val ")
    return (
        text[:i]
        + "\n".join("  " + s for s in decls)
        + "\n"
        + text[i:].rstrip()[:-1]
        + "\n".join("  " + s for s in vm.m.body)
        + "\n}\n"
    )
