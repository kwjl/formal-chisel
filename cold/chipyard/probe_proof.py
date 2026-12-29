"""Bind BOOM probe, writeback and B/C routing to typed DCache views."""

import json
import re

from fabric_proof import FORMAL, module_proof


def certificate(out):
    binding = json.loads((FORMAL / "modules.json").read_text())["ProbeBase"]
    return module_proof(out, "ProbeBase", binding)


def modules(out):
    return split_modules(certificate(out))


def split_modules(source):
    """Check independent proof branches against one shared RTL module."""
    code, footer = source.rsplit("end NativeSystem.Probe", 1)
    header, *parts = re.split(r"^-- module (\w+)\n", code, flags=re.MULTILINE)
    if parts[::2] != ["ProbeBase", "Probe", "ProbeUnit", "Writeback"]:
        raise ValueError("unexpected BOOM proof modules")
    end = "end NativeSystem.Probe" + footer
    branch = header.replace("import Std.Tactic.BVDecide", "import ProbeBase")
    return {
        name + ".lean": (header if name == "ProbeBase" else branch) + body + end
        for name, body in zip(parts[::2], parts[1::2], strict=True)
    }
