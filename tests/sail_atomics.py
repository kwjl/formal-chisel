"""Supply raw retirement and DCache logs to the Lean checkers for all pairs."""

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

MODULES = (
    "SailHooks", "SailAtom", "SailAtomPort", "SailAtomISA", "SailAtomLR", "SailAtomDecode", "SailAtomRoute",
    "AtomOrder", "AtomPair", "AtomRAM", "AtomExamples", "AtomTrace", "AtomDispatch", "AtomWitness", "AtomStateful",
)

ROOTS = {
    "SailAtom": """
        restore executeSCWith scPortWith scWithD transform address lifted reserved conditional sign rmw executeAMO executeLR executeSC
        Enabled.a Enabled.lrsc Enabled.zaamo Enabled.add addD lrD scD flat lrPort scPort
        wordAligned singlePage mapped atomicFlat
    """,
    "AtomOrder": """
        cut order noForward observed loadValue failure reservation clean origin atomicity
        view shared following writeValue amo lr sc
    """,
    "AtomOrder.Example": "codes operations wrapping collision consumed witnessed",
    "AtomTrace": "status strict shared ldWord sdWord ld sd dispatch witness sound stateful consumed dynamic",
    "AtomSchedule": "preserve authorized later reachable order pair outcome conditional Witness.acquire Witness.release Witness.pair",
    "AtomAgreement": "consistent sound",
    "AtomCounter": "reset idle decision consume acquired countdown reachable last origin duration success sound",
}


def certificates(folder, lines, audit):
    for namespace, names in ROOTS.items():
        audit.extend(f"SailBridge.{namespace}.{name}" for name in names.split())
    words = (ROOT / "examples/rvfi/atom.hex").read_text().split()
    program = ", ".join(f"0x{int(word, 16):08x}" for word in words)
    lines.append(f"def atomicImage : SailBridge.Sequence.Image := [{program}]")
    for pair, tiles in (("boom", (True, True)), ("rocket", (False, False)),
                        ("mixed", (True, False)), ("reverse", (False, True))):
        prefix = f"atomic{pair.title()}"
        for hart, boom in enumerate(tiles):
            name = f"{prefix}{hart}"
            for ext in ("pins", "rvfi"):
                raw = (folder / pair / f"atom{hart}.{ext}").read_text().removesuffix("\n")
                lines.append(f"def {name}{ext} : String := {json.dumps(raw)}")
            args = f"{str(boom).lower()} {hart} {name}pins {name}rvfi"
            lines.extend([
                f"theorem {name}Replay : SailBridge.AtomCounter.check {args} = true := by native_decide",
                f"theorem {name}RTL : SailBridge.AtomCounter.Refines {args} :=",
                f"  SailBridge.AtomCounter.sound {name}Replay",
            ])
            audit.extend([name + "Replay", name + "RTL"])
        args = f"atomicImage {prefix}0rvfi {prefix}1rvfi"
        lines.extend([
            f"theorem {prefix}Trace : SailBridge.AtomTrace.audit {args} = true := by native_decide",
            f"theorem {prefix}Order : SailBridge.AtomTrace.Refines {args} :=",
            f"  SailBridge.AtomTrace.sound {prefix}Trace",
            f"theorem {prefix}Stateful : ∃ es, SailBridge.AtomTrace.collect {args} = some es ∧",
            "    (SailBridge.AtomTrace.global es).Perm es ∧",
            "    SailBridge.AtomTrace.Witness (SailBridge.AtomTrace.global es) ∧",
            "    SailBridge.AtomTrace.Stateful (SailBridge.AtomTrace.global es) :=",
            f"  SailBridge.AtomTrace.dynamic {prefix}Trace",
            f"theorem {prefix}Conflict : SailBridge.AtomTrace.conflict {args} = true := by native_decide",
        ])
        ports = f"atomicImage {str(tiles[0]).lower()} {prefix}0pins {prefix}0rvfi {prefix}1rvfi"
        lines.extend([
            f"theorem {prefix}Link : SailBridge.AtomAgreement.audit {ports} = true := by native_decide",
            f"theorem {prefix}Agreement : SailBridge.AtomAgreement.Refines {ports} :=",
            f"  SailBridge.AtomAgreement.sound {prefix}Order {prefix}0RTL {prefix}Link",
        ])
        audit.extend(prefix + suffix for suffix in ("Trace", "Order", "Stateful", "Conflict", "Link", "Agreement"))
    lines.extend([
        # Alter a physical reservation countdown without touching ISA observations.
        ('example : SailBridge.AtomCounter.check true 0 (atomicBoom0pins.replace "209 60 33554560" '
        '"209 59 33554560") atomicBoom0rvfi = false := by native_decide'),
        # Corrupt the AMO destination, a producer and the taken branch target independently.
        ('example : SailBridge.AtomTrace.audit atomicImage atomicBoom0rvfi '
        '(atomicBoom1rvfi.replace "11712047 12 5" "11712047 12 7") = false := by native_decide'),
        ('example : SailBridge.AtomTrace.audit atomicImage '
        '(atomicRocket0rvfi.replace "5244307 11 5" "5244307 11 6") atomicRocket1rvfi = false := by native_decide'),
        ('example : SailBridge.AtomTrace.audit atomicImage atomicMixed0rvfi '
        '(atomicMixed1rvfi.replace "2147483736 1050003" "2147483732 1050003") = false := by native_decide'),
    ])
