"""Generate typed CIRCT views for the BOOM load pipeline."""

import json

from fabric_proof import FORMAL, module_proof


def _proof(out, name):
    binding = json.loads((FORMAL / "modules.json").read_text())[name]
    return module_proof(out, name, binding)


def certificate(out):
    return _proof(out, "Load")


def miss(out):
    return _proof(out, "LoadMiss")


def lsu(out):
    return _proof(out, "LoadLSU")
