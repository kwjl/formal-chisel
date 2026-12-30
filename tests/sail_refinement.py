"""Check decoded retirement sequences and emitted CPU datapaths against LeanRV64D."""

import hashlib
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

from rvfi_regression import ROOT, workloads

OUT = ROOT / "build/rvfi"
PRODUCT = ROOT / "build/products/mixed"
SAIL = ROOT / "cold/sail"


LOCAL_LEAN = ROOT / ".tools/lean/bin/lean"
LEAN = os.getenv("LEAN") or (str(LOCAL_LEAN) if LOCAL_LEAN.is_file() else "lean")


def integer_views(product, out, *, faults=False):
    """Translate the decoder and execution-unit boundaries of the mixed product."""
    from comb_proof import extract

    views = json.loads((SAIL / "IntegerViews.json").read_text())
    lines = [
        "import Std.Tactic.BVDecide",
        "namespace IntegerFaults" if faults else "namespace IntegerViews",
        "set_option maxRecDepth 16384",
        "set_option maxHeartbeats 3000000",
    ]
    swaps = {
        "boomX": ("_GEN[io_req_bits_uop_op1_sel]", "io_req_bits_rs2_data"),
        "boomImmediate": (
            "{{59{rrd_uop_bits_pimm[4]}}, rrd_uop_bits_pimm}",
            "{59'h0, rrd_uop_bits_pimm}",
        ),
        "rocketX": (
            "ex_ctrl_sel_alu1 == 2'h1 ? div_io_req_bits_in1",
            "ex_ctrl_sel_alu1 == 2'h1 ? div_io_req_bits_in2",
        ),
    }
    # One immutable lowering per source/harness. The C++ worker takes
    # independent cuts for each view. Mutants always use separate inputs.
    groups = {}
    for name, binding in views.items():
        if faults and name not in swaps:
            continue
        key = (binding["file"], binding.get("harness"), name if faults else None)
        groups.setdefault(key, []).append(name)
    for name, *more in groups.values():
        binding = views[name]
        rtl = (product / binding["file"]).read_text()
        if faults:
            # Several ALU variants share this expression. Alter just the
            # declared instance type, keeping every other module intact.
            start = rtl.index("module " + binding["top"] + "(")
            end = rtl.index("endmodule", start)
            module = rtl[start:end]
            before, after = swaps[name]
            if module.count(before) != 1:
                raise AssertionError(f"unexpected {name} mutation site")
            rtl = rtl[:start] + module.replace(before, after) + rtl[end:]
        if "harness" in binding:
            rtl += "\n" + (SAIL / binding["harness"]).read_text()
        lines.append(
            extract(
                rtl, binding["top"], binding["inputs"], binding["outputs"], name,
                slice=True,
                views=[
                    (n, views[n]["inputs"], views[n]["outputs"], views[n]["top"])
                    for n in more
                ],
            )
        )
    lines.append("end IntegerFaults" if faults else "end IntegerViews")
    out.write_text("\n".join(lines) + "\n")


def reject_bad_stage(product):
    """Require fail-closed checks on Rocket's surviving clocked process."""
    from comb_proof import extract

    view = json.loads((SAIL / "IntegerViews.json").read_text())["rocketDX"]
    rtl = (product / view["file"]).read_text() + "\n" + (SAIL / view["harness"]).read_text()
    site = "always @(posedge clock) begin\n    automatic logic id_ctrl_fence;"
    if rtl.count(site) != 1:
        raise AssertionError("unexpected Rocket clock mutation site")
    inputs = view["inputs"]
    missing = inputs.copy()
    del missing["dut.ex_ctrl_alu_dw"]
    for source, cuts, reason in [
        (rtl.replace(site, site.replace("posedge", "negedge")), inputs, "rising clock event"),
        (rtl, missing, "missing current value"),
    ]:
        try:
            extract(source, view["top"], cuts, view["outputs"], "badStage", slice=True)
        except ValueError as error:
            if reason not in str(error):
                raise
        else:
            raise AssertionError(f"expected Rocket stage rejection for {reason}")


def check_counterexample(root, name, binding, before, after):
    """Change the hardware only. Lean must give a semantic counterexample."""
    from fabric_proof import module_proof

    rtl = (root / binding["file"]).read_text()
    top = binding.get("mixed_top", binding["top"])
    start = rtl.index("module " + top + "(")
    end = rtl.index("endmodule", start)
    if rtl.count(before, start, end) != 1:
        raise AssertionError(f"unexpected {top} mutation site")
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work)
        (folder / binding["file"]).write_text(
            rtl[:start] + rtl[start:end].replace(before, after) + rtl[end:]
        )
        source = folder / f"{name}.lean"
        source.write_text(module_proof(folder, name, binding, mixed=True))
        result = subprocess.run(
            [LEAN, "-DwarningAsError=true", source],
            text=True,
            capture_output=True,
            timeout=90,
            check=False,
        )
        log = result.stdout + result.stderr
        if result.returncode != 1 or "counterexample" not in log:
            raise AssertionError(f"expected {name} counterexample, got {log[:450]}")
        print(f"PASS Lean counterexample for corrupted {name}")


def main():
    from fabric_proof import FORMAL, module_proof
    from sail_boom_refill import import_copy, product_source, refill_modules

    bindings = json.loads((FORMAL / "modules.json").read_text())
    manifest = json.loads((PRODUCT / "manifest.json").read_text())
    contract = (FORMAL / "RVFI.lean").read_text()
    order = OUT / "RVFIOrder.lean"
    order.write_text(module_proof(FORMAL, "RVFIOrder", bindings["RVFIOrder"]))
    subprocess.run([LEAN, "-DwarningAsError=true", order], check=True)
    check_counterexample(
        FORMAL, "RVFIOrder", bindings["RVFIOrder"], "retire[0]", "retire[2]"
    )
    shared = [PRODUCT / f"{name}.lean" for name in ("Data", "Load", "Permission")]
    modules = [order, *(import_copy(path, OUT) for path in shared)]
    product_sources = [*shared, PRODUCT / "RVFI.lean"]
    views = OUT / "IntegerViews.lean"
    integer_views(PRODUCT, views)
    faults = OUT / "IntegerFaults.lean"
    integer_views(PRODUCT, faults, faults=True)
    reject_bad_stage(PRODUCT)
    from sail_advance import advance_views
    from sail_atom_counter import atom_counter_views
    from sail_atom_stage import atom_stage_views
    from sail_atomic_write import atomic_write_views
    from sail_atomics import MODULES as ATOMIC_MODULES
    from sail_atomics import certificates as atomic_certificates
    from sail_boom_fresh import fresh_views
    from sail_boom_views import boom_views
    from sail_connected import connected_views
    from sail_coupled import coupled_views
    from sail_mem_hw import mem_views
    from sail_pipe_rtl import pipe_views
    from sail_queue_rtl import queue_views
    from sail_reach import reach_views
    from sail_recovery import recovery_views
    from sail_retirement import retirement_views
    from sail_rob_reach import rob_reach_views
    from sail_rocket_fair import rocket_fair_views
    from sail_rocket_fresh import rocket_fresh_views
    from sail_rocket_operands import operand_views
    from sail_rocket_refill import rocket_refill_views
    from sail_window_rtl import window_views

    refill_imports, refill_sources = refill_modules(PRODUCT, OUT)
    modules.extend(refill_imports)
    product_sources.extend(refill_sources)
    product_sources.extend(PRODUCT / tile for tile in ("BoomTile.sv", "RocketTile.sv", "NativeFabric.sv"))
    rocket_refill_views(PRODUCT, OUT / "RocketRefillViews.lean")
    connected_views(PRODUCT, OUT / "ConnectedViews.lean")
    advance_views(PRODUCT, OUT / "AdvanceViews.lean")
    coupled_views(PRODUCT, OUT / "CoupledViews.lean")
    atom_counter_views(PRODUCT, OUT / "AtomCounterViews.lean")
    atom_stage_views(PRODUCT, OUT / "AtomStageViews.lean")
    atomic_write_views(PRODUCT, OUT / "AtomicWriteViews.lean")
    rocket_fair_views(PRODUCT, OUT / "RocketFairViews.lean")

    retire = OUT / "RetireViews.lean"
    retirement_views(PRODUCT, retire)
    retire_faults = OUT / "RetireFaults.lean"
    retirement_views(PRODUCT, retire_faults, faults=True)
    rocket_inputs = OUT / "RocketOperandViews.lean"
    recovery = OUT / "RecoveryViews.lean"
    reach = OUT / "ReachViews.lean"
    operand_views(PRODUCT, rocket_inputs)
    boom_views(PRODUCT, OUT)
    fresh_views(PRODUCT, OUT / "BoomFreshViews.lean")
    rocket_fresh_views(PRODUCT, OUT / "RocketFreshViews.lean")
    rob_reach_views(PRODUCT, OUT / "RobReachViews.lean")
    mem_views(PRODUCT, OUT / "MemHWViews.lean")
    window_views(PRODUCT, OUT / "WindowRTLViews.lean")
    queue_views(PRODUCT, OUT / "QueueRTLViews.lean")
    pipe_views(PRODUCT, OUT / "PipeRTLViews.lean")
    recovery_views(PRODUCT, recovery)
    reach_views(PRODUCT, reach)
    # Each standalone certificate scopes its own options. The additional
    # address folds also need enough depth outside those namespaces.
    lines = [
        "import Audit",
        "import Refinement",
        "import LoadPort",
        "import Addresses",
        "import PacketChecks",
        "import MixedChecks",
        "import RetireTrace",
        "import RetireLanes",
        "import RocketOperands",
        "import BoomOperands",
        "import ReachOperands",
        "import BoomReorder",
        "import CoreAgreement",
        "import Dispatch",
        "import DiscardedIssue",
        "import ScheduleIssue",
        "import MemoryTrace",
        "import MemoryWitness",
        "import MixedSchedule",
        "import MixedWitness",
        "import WindowRTLWitness",
        "import QueueRTLTrace",
        "import PipeRTLHazard",
        "import ScalarExecution",
        "import ClockGuards",
        "import LastStore",
        "import BoomFreshQueue",
        "import RocketFreshPath",
        "import RobReachTrace",
        "import WholeWitness",
        "import LifetimeWitness",
        "import Joint",
        "import ProvenanceWitness",
        "import PublishBus",
        "import RVWMODecode",
        "import CoupledWitness",
        "import AtomStateful",
        "import AtomExamples",
        "import SailAtomRoute",
        "import AtomAgreement",
        "import AtomScheduleWitness",
        "import AtomScheduleSail",
        "import Concurrent",
        "import Competing",
        "import ExternalWrite",
        "import ExternalProgress",
        "import RocketReady",
        "import AtomStage",
        "import ReservationRun",
        "import ReservationProgress",
        "import ProbeFairTail",
        "import RocketFairCache",
        "import RocketFairWitness",
        "import AtomicWritePath",
        "import ParallelSail",
        "import ParallelPublish",
        "import ParallelExample",
        "import BoomRefillPath",
        "import RocketRefillSail",
        "import ClockSail",
        "import Paired",
        "open SailBridge.Sequence",
        "set_option maxRecDepth 16384",
        "set_option maxHeartbeats 10000000",
    ]
    for name, words, _ in workloads():
        image = ", ".join(f"0x{word}" for word in words)
        lines.append(f"def program{name} : Image := [{image}]")
        # The kernel runs ext_decode and execute for each static word.
        # No decode, ISA model or instruction table is implemented here.
        lines.append(
            f"theorem decoded{name} : DecodedImage program{name} := by sail_image program{name}"
        )
    for core in ("boom", "rocket"):
        observations = OUT / "regression" / core
        alu = core.title() + "ALU"
        binding = bindings[alu]
        path = PRODUCT / f"{alu}.lean"
        product_sources.extend([path, PRODUCT / binding["file"]])
        # The Icarus profile changes lowering. Compare functions in Lean.
        if (
            module_proof(PRODUCT, alu, binding, mixed=True) != product_source(path)
            or product_source(PRODUCT / "RVFI.lean") != contract
        ):
            raise ValueError(f"product and simulation contracts differ for {core}")
        check_counterexample(
            PRODUCT, alu, binding, "io_dw ? out :", "io_dw ? (out ^ 64'h1) :"
        )
        modules.extend([import_copy(path, OUT), observations / f"Sim{alu}.lean"])
        lines.append(
            f"theorem {alu}_correct : Correct {alu}.alu := "
            f"⟨{alu}.add_ok, {alu}.sub_ok, {alu}.xor_ok, {alu}.or_ok, {alu}.and_ok⟩"
        )
        lines.append(
            f"def {alu}_loop := @Loop.arbitrary_length {alu}.alu {alu}_correct"
        )
        for name, _, count in workloads():
            source = (observations / f"{name}.lean").read_text()
            if not source.startswith(contract + "\nnamespace RVFI.Certificate\n"):
                raise ValueError(f"unexpected {core} {name} contract")
            label = core.title() + name
            ns = "RVFI." + label
            lines.append(source[len(contract) :].replace("RVFI.Certificate", ns))
            lines.append(f"example : {ns}.rtl.length = {count + 3} := by rfl")
            lines.append(
                f"theorem {label}_addresses : SailBridge.addresses SailBridge.initial {ns}.rtl = true := by decide"
            )
            lines.append(
                f"def {label}_address := SailBridge.address_at _ _ {label}_addresses"
            )
            lines.extend(
                [
                    f"theorem {label}_fetch : fetched program{name} {ns}.rtl = true := by decide",
                    f"theorem {label}_step : checks reset {ns}.rtl = true := by decide",
                    f"theorem {label}_refines : ProgramRefines {alu}.alu program{name} {ns}.rtl {ns}.sail :=",
                    f"  program_refines {alu}_correct decoded{name} {ns}.checked {label}_fetch {label}_step",
                    f"def {label}_boot := execute_trace {alu}_correct decoded{name}",
                    f"  ({ns}.rtl.take 4) reset (setupState reset) reset_ok",
                    "  (by decide) (by decide) (pure_ready (by decide) _ _)",
                ]
            )
            # Transport only. ClockReplay parses and reconstructs all the
            # signals in Lean, independently of the monitor's RVFI events.
            raw = (observations / f"{name}.pins").read_text().removesuffix("\n")
            if not re.fullmatch(r"[CDWLSBRMT0-9 \n]+", raw):
                raise ValueError(f"unexpected pin log character in {label}")
            kind = "true" if core == "boom" else "false"
            lines.extend([
                f"def {label}_pins : String := {json.dumps(raw)}",
                f"theorem {label}_replay : SailBridge.ClockReplay.replay {kind} {label}_pins =",
                f"  some {ns}.rtl := by native_decide",
                f"theorem {label}_clocks : SailBridge.Memory.Scalar.Refines {kind} {label}_pins",
                f"    {alu}.alu program{name} {ns}.sail :=",
                f"  SailBridge.Memory.Scalar.certify {alu}_correct decoded{name} {label}_replay",
                f"    {ns}.checked {label}_fetch {label}_step",
            ])
            lines.extend([
                f"theorem {label}_fresh : SailBridge.Memory.Scalar.Readback {kind} {label}_pins",
                f"    {alu}.alu program{name} {ns}.rtl :=",
                f"  SailBridge.Memory.Scalar.readback {alu}_correct decoded{name} {label}_replay",
                f"    {label}_fetch {label}_step (by native_decide)",
                f"theorem {label}_refills : SailBridge.ClockFabric.Refills {kind} {label}_pins",
                f"    {alu}.alu program{name} {ns}.rtl :=",
                f"  SailBridge.ClockFabric.refines {alu}_correct decoded{name} {label}_replay",
                f"    {label}_fetch {label}_step (by native_decide)",
            ])
            if core == "rocket":
                lines.extend([
                    f"theorem {label}_pipe : SailBridge.ClockPipe.Reached {label}_pins :=",
                    "  SailBridge.ClockPipe.reaches _ (by native_decide)",
                ])
            else:
                lines.extend([
                    f"theorem {label}_rob : SailBridge.ClockReplay.Banks.Reached {label}_pins :=",
                    "  SailBridge.ClockReplay.Banks.reaches _ (by native_decide)",
                ])
            for lemma in ("load_value", "load_step", "store_step"):
                lines.append(
                    f"def {label}_{lemma} := @SailBridge.{lemma} _ _ {ns}.checked"
                )
    # Compare all common retirement boundaries without assuming that
    # retirement counts, schedules or either set of data observations agree.
    for name, _, _ in workloads():
        lines.extend([
            f"theorem paired{name} : SailBridge.Paired.Together program{name} BoomALU.alu RocketALU.alu",
            f"    Boom{name}_pins Rocket{name}_pins :=",
            f"  SailBridge.Paired.schedules decoded{name} BoomALU_correct RocketALU_correct",
            f"    Boom{name}_replay Rocket{name}_replay",
            f"    RVFI.Boom{name}.checked.2.1 RVFI.Rocket{name}.checked.2.1",
            f"    Boom{name}_fetch Rocket{name}_fetch Boom{name}_step Rocket{name}_step",
        ])
    # These are independent of the existing RVFI mutations. Test missing
    # clocks, crossed queue owners and a prior-cycle Rocket store mismatch.
    for label, old, new in (
        ("BoomLoads", "C 25 ", "C 26 "),
        ("BoomLoads", "L 0 8 ", "L 0 9 "),
        ("BoomLoads", "S 0 6 ", "S 0 7 "),
        ("RocketLoads", "M 2147483656 ", "M 2147483660 "),
        ("RocketLoads", "R 65536 1049235 1 0 0 0 0 26 1", "R 65536 1049235 1 0 0 0 0 26 0"),
    ):
        kind = "true" if label.startswith("Boom") else "false"
        lines.append(
            f"example : SailBridge.ClockReplay.replay {kind} "
            f"({label}_pins.replace {json.dumps(old)} {json.dumps(new)}) = none := by native_decide"
        )
    # Flip BOOM stall, bank 0 busy bit 0, or Rocket wb_reg_valid.
    for label, field in (("BoomLoads", 10), ("BoomLoads", 13), ("RocketLoads", 6)):
        kind = "true" if label.startswith("Boom") else "false"
        lines.append(
            f"example : SailBridge.ClockReplay.replay {kind} "
            f"(SailBridge.ClockReplay.changePin {label}_pins {field}) = none := by native_decide"
        )
    # Keep the retirements intact. Corrupt one payload bit on every
    # active short, forwarded or refill transfer, or corrupt the full
    # LDQ tag by flipping its wrap bit. Also corrupt a Rocket stage.
    for label, enable, field, bit in (
        ("BoomOverlay", 2, 12, 28),  # unrelated valid bit
        ("BoomWrap", 2, 24, 3),  # wrong tail
        ("BoomLoads", 2, 65, 0),  # partial row
        ("BoomCold", 2, 70, 0),  # exception delay
        ("BoomOverlay", 37, 41, 0),
        ("BoomLoads", 48, 54, 0),
        ("BoomCold", 42, 46, 0),
        ("BoomWrap", 48, 49, 5),
        ("RocketLoads", 17, 21, 0),
        ("RocketWrap", 26, 28, 2),
    ):
        kind = "true" if label.startswith("Boom") else "false"
        lines.append(
            f"example : SailBridge.ClockReplay.replay {kind} "
            f"(SailBridge.ClockReplay.damage {label}_pins {enable} {field} {bit}) = none := by native_decide"
        )
    # Require nonvacuous refill coverage. Stop at the last retirement,
    # even if a writeback or install burst still has an outstanding tail.
    for tile, kind, pressure in [
        ("Boom", "true", (17, 35, 68, 68, 20)),
        ("Rocket", "false", (26, 52, 104, 104, 52)),
    ]:
        for name, counts in [
            ("Loads", (1, 0, 4, 4, 0)),
            ("Cold", (1, 0, 4, 3 if tile == "Boom" else 4, 0)),
            ("Overlay", (2, 0, 8, 8, 0)),
            ("Wrap", (1, 0, 4, 4, 0)),
            ("Pressure", pressure),
        ]:
            lines.append(
                f"example : SailBridge.ClockFabric.coverage {kind} {tile}{name}_pins = "
                f"some {counts} := by native_decide"
            )
    # Mutate the raw bus log, leaving the CPU observations untouched.
    for before, after in [
        ("T 119 4 0 0 6 0 0", "T 119 4 0 1 6 0 0"),  # sink
        ("T 120 4 0 0 6 0 0", "T 120 4 1 0 6 0 0"),  # orphan D
        ("T 121 4 0 0 6 0 0", "T 121 1 0 6 2147491840"),  # premature reuse
        ("T 872 4 0 0 6 0 6", "T 872 4 0 0 6 0 0"),  # stale D
        ("T 891 8 1 2147520544 0 16 3 6", "T 891 8 1 2147520544 0 16 3 0"),
        ("T 892 8 1 2147520544 16 16 3", "T 892 8 1 2147520544 16 32 3"),  # way
        ("T 892 8 1 2147520544 16 16 3", "T 892 8 1 2147520544 32 16 3"),  # row
        ("T 873 4 0 0 6 0 2147520512", ""),  # missing cycle
    ]:
        lines.append(
            f'example : SailBridge.ClockFabric.audit true (BoomPressure_pins.replace "{before}" '
            f'"{after}") = false := by native_decide'
        )
    lines.extend([
        # A wrong C beat copied through D and the write port still obeys the
        # transaction protocol. The separate Sail prefix test must reject it.
        ('def staleBus := (((BoomPressure_pins.replace "T 746 2 4 6 2147524608 0 5" '
        '"T 746 2 4 6 2147524608 0 0").replace "T 816 4 3 0 6 0 5" '
        '"T 816 4 3 0 6 0 0").replace "T 836 8 8 2147524624 0 32 3 5" '
        '"T 836 8 8 2147524624 0 32 3 0")'),
        ('example : ((SailBridge.ClockFabric.transfers true staleBus).map '
        '(SailBridge.ClockFabric.checksFrom [])) = some true := by native_decide'),
        'example : SailBridge.ClockFabric.audit true staleBus = false := by native_decide',
        ('example : SailBridge.ClockFabric.audit false (RocketPressure_pins.replace '
        '"T 916 12 0 0 6 0 3 1 2147532800 0 4 3 3" '
        '"T 916 12 0 0 6 0 0 1 2147532800 0 4 3 0") = false := by native_decide'),
    ])
    # Even when the two recorded traces are corrupted identically and
    # still pass Agreement, the independent semantics must reject them.
    for trace, index, fields in (
        ("BoomCold", 7, "value := 12"),  # ADD should be 13
        ("RocketLoads", 5, "wdata := 0"),  # SD ignored its source
        ("RocketLoads", 6, "rdata := 0, value := 0"),  # stale LD
        ("BoomWrap", 9, "pc := 0x80000018"),  # ignored taken BNE
    ):
        changed = f"bad{trace}{index}"
        lines.extend(
            [
                f"def {changed} := RVFI.{trace}.rtl.modify {index} fun e => {{ e with {fields} }}",
                f"example : RVFI.Agreement {changed} {changed} := ⟨rfl, by decide, by decide⟩",
                f"example : checks reset {changed} = false := by decide",
            ]
        )
    lines.append(
        "example : fetched (programCold.set 0 0) RVFI.RocketCold.rtl = false := by decide"
    )
    for source in product_sources:
        digest = hashlib.sha256(source.read_bytes()).hexdigest()
        if digest != manifest["sha256"][source.name]:
            raise ValueError(f"stale product input {source}")
    pair = (OUT / "regression/boom/Competing.pins").read_text().removesuffix("\n")
    lines.extend([
        f"def pairPins : String := {json.dumps(pair)}",
        "theorem competing : SailBridge.Competing.check pairPins = true := by native_decide",
        "theorem pairGrants : SailBridge.Competing.Grant pairPins := SailBridge.Competing.grant competing",
        ('example : SailBridge.Competing.check (pairPins.replace "D 0 1 2147491840 0 1" '
         '"D 0 1 2147491840 0 0") = false := by native_decide'),
        'example : SailBridge.Competing.check (pairPins.replace "T 26\\n" "") = false := by native_decide',
    ])
    for hart in (0, 1):
        raw = (OUT / f"regression/boom/hart{hart}.rvfi").read_text().removesuffix("\n")
        lines.append(f"def hart{hart} : String := {json.dumps(raw)}")
    lines.extend([
        "theorem pairOrder : SailBridge.Litmus.audit hart0 hart1 pairPins = true := by native_decide",
        ("theorem pairMemory : SailBridge.Litmus.Refines hart0 hart1 pairPins := "
         "SailBridge.Litmus.sound pairOrder"),
        ("theorem pairISA : ∀ x, SailBridge.Litmus.collect hart0 hart1 pairPins = some x → "
         "SailBridge.Litmus.Actions (SailBridge.Litmus.globalOrder x) := "
         "SailBridge.Litmus.execute pairOrder"),
        ("theorem pairDecoded : ∀ x, SailBridge.Litmus.collect hart0 hart1 pairPins = some x → "
         "SailBridge.Litmus.Dispatched (SailBridge.Litmus.globalOrder x) := "
         "fun x h => SailBridge.Litmus.run (pairISA x h)"),
        # Change the LW instruction to LWU without changing the result.
        ('example : SailBridge.Litmus.audit (hart0.replace "173443 11 5 1 0" "189827 11 5 1 0") '
         'hart1 pairPins = false := by native_decide'),
        # Corrupt a committed LW result and a retired SW operand independently.
        ('example : SailBridge.Litmus.audit (hart0.replace "173443 11 8 1 0" "173443 11 7 1 0") '
         'hart1 pairPins = false := by native_decide'),
        ('example : SailBridge.Litmus.audit hart0 (hart1.replace "2147491840 2 6" "2147491840 2 5") '
         'pairPins = false := by native_decide'),
        # Keep the four low bytes, corrupt the high half of a nonterminal LW.
        ('example : SailBridge.Litmus.audit (hart0.replace "173443 11 5 1 0" "173443 11 4294967301 1 0") '
         'hart1 pairPins = false := by native_decide'),
        # Wrong x6 base, with the bus address and all data left untouched.
        ('example : SailBridge.Litmus.audit hart0 (hart1.replace "6456115 6 2147495936" '
         '"6456115 6 2147495940") pairPins = false := by native_decide'),
    ])
    audit = [
        "pairOrder",
        "pairMemory",
        "pairISA",
        "pairDecoded",
        "SailBridge.Litmus.decoded",
        "SailBridge.Litmus.dispatch",
        "SailBridge.Litmus.run",
        "SailBridge.Litmus.address",
        "SailBridge.Litmus.instruction",
        "SailBridge.Litmus.actions",
        "SailBridge.Litmus.execute",
        "SailBridge.allocatedAgreement",
        "SailBridge.Provenance.resetPool",
        "SailBridge.Provenance.update",
        "SailBridge.Provenance.adjusted",
        "SailBridge.Provenance.added",
        "SailBridge.Provenance.restored",
        "SailBridge.Provenance.delayed",
        "SailBridge.Provenance.bound",
        "SailBridge.Provenance.warmPool",
        "SailBridge.Provenance.maintained",
        "SailBridge.Provenance.supplies",
        "SailBridge.Provenance.reclaimed",
        "SailBridge.Provenance.consumed",
        "SailBridge.Provenance.single",
        "SailBridge.Provenance.exclusions",
        "SailBridge.Provenance.routes",
        "SailBridge.Provenance.advance",
        "SailBridge.Provenance.publish",
        "SailBridge.Provenance.originOfReturn",
        "SailBridge.Provenance.issuedAgain",
        "SailBridge.Provenance.recover",
        "SailBridge.Provenance.derive",
        "SailBridge.Provenance.refines",
        "SailBridge.Provenance.Witness.quiet",
        "SailBridge.Provenance.Witness.inputs",
        "SailBridge.Provenance.Witness.image",
        "SailBridge.Provenance.Witness.sail",
        "SailBridge.Provenance.Witness.delayedReuse",
        "SailBridge.Advance.head",
        "SailBridge.Advance.flush",
        "SailBridge.Advance.stalled",
        "SailBridge.Advance.idle",
        "SailBridge.Advance.cleared",
        "SailBridge.Advance.output",
        "SailBridge.Advance.moves",
        "SailBridge.Advance.retain",
        "SailBridge.Advance.contents",
        "SailBridge.Advance.connected",
        "SailBridge.Advance.fault",
        "SailBridge.Advance.controls",
        "SailBridge.Advance.resetBuffer",
        "SailBridge.Advance.expand",
        "SailBridge.Advance.initial",
        "SailBridge.Advance.redirect",
        "SailBridge.Advance.advance",
        "SailBridge.Advance.shows",
        "SailBridge.Advance.gap",
        "SailBridge.Advance.consistent",
        "SailBridge.Advance.reset",
        "SailBridge.Advance.ordinary",
        "SailBridge.Advance.canceled",
        "SailBridge.Advance.blocked",
        "SailBridge.Advance.missed",
        "SailBridge.Advance.Example.exercise",
        "SailBridge.Advance.admission",
        "SailBridge.Advance.stored",
        "SailBridge.Advance.window",
        "SailBridge.Advance.stable",
        "SailBridge.Advance.reachable",
        "SailBridge.Advance.room",
        "SailBridge.Advance.outstanding",
        "SailBridge.Advance.delivery",
        "SailBridge.Advance.close",
        "SailBridge.Advance.refines",
        "SailBridge.Publish.History.advance",
        "SailBridge.Publish.History.shared",
        "SailBridge.Publish.History.sampled",
        "SailBridge.Publish.legal",
        "SailBridge.Publish.index",
        "SailBridge.Publish.sent",
        "SailBridge.Publish.Source.complete",
        "SailBridge.Publish.address",
        "SailBridge.Publish.full",
        "SailBridge.Publish.drain",
        "SailBridge.Publish.staysLate",
        "SailBridge.Publish.releaseFirst",
        "SailBridge.Publish.receiveC",
        "SailBridge.Publish.publish",
        "SailBridge.Publish.handoff",
        "SailBridge.Publish.Published.visible",
        "SailBridge.Publish.Published.load",
        "SailBridge.RVWMO.ordered",
        "SailBridge.RVWMO.atCut",
        "SailBridge.RVWMO.latest",
        "SailBridge.RVWMO.bytes",
        "SailBridge.RVWMO.loadValue",
        "SailBridge.RVWMO.initial",
        "SailBridge.RVWMO.step",
        "SailBridge.RVWMO.effect",
        "SailBridge.RVWMO.simulate",
        "SailBridge.RVWMO.certify",
        "SailBridge.RVWMO.Buffer.cut",
        "SailBridge.RVWMO.Buffer.reordered",
        "SailBridge.RVWMO.Buffer.distinct",
        "SailBridge.RVWMO.Buffer.loadValue",
        "SailBridge.RVWMO.Buffer.project",
        "SailBridge.RVWMO.Buffer.read",
        "SailBridge.RVWMO.Buffer.stronger",
        "SailBridge.RVWMO.Buffer.Example.storeBuffering",
        "SailBridge.RVWMO.Buffer.Example.forwarded",
        "SailBridge.Litmus.published",
        "SailBridge.Litmus.sound",
        "competing",
        "pairGrants",
        "SailBridge.Competing.latest",
        "SailBridge.Competing.recover",
        "SailBridge.Competing.grant",
        "SailBridge.commonRegisters",
        "SailBridge.Lifetime.startEmpty",
        "SailBridge.Lifetime.step",
        "SailBridge.Lifetime.older",
        "SailBridge.Lifetime.openAt",
        "SailBridge.Lifetime.during",
        "SailBridge.Lifetime.cancelled",
        "SailBridge.Lifetime.published",
        "SailBridge.Lifetime.noReturn",
        "SailBridge.Lifetime.origin",
        "SailBridge.Lifetime.persists",
        "SailBridge.Lifetime.unique",
        "SailBridge.Lifetime.finished",
        "SailBridge.Lifetime.disjoint",
        "SailBridge.Lifetime.blocked",
        "SailBridge.Lifetime.interval",
        "SailBridge.Lifetime.noticeClears",
        "SailBridge.Lifetime.killed",
        "SailBridge.Lifetime.aligned",
        "SailBridge.Lifetime.stableTag",
        "SailBridge.Lifetime.noForeign",
        "SailBridge.Lifetime.port",
        "SailBridge.Lifetime.matched",
        "SailBridge.Lifetime.edge",
        "SailBridge.Lifetime.switch",
        "SailBridge.Lifetime.warm",
        "SailBridge.Lifetime.restore",
        "SailBridge.Lifetime.derived",
        "SailBridge.Lifetime.refines",
        "SailBridge.Lifetime.Witness.fromPool",
        "SailBridge.Lifetime.Witness.enqueue",
        "SailBridge.Lifetime.Witness.emptyAt",
        "SailBridge.Lifetime.Witness.only",
        "SailBridge.Lifetime.Witness.on",
        "SailBridge.Lifetime.Witness.isolated",
        "SailBridge.Lifetime.Witness.waiting",
        "SailBridge.Lifetime.Witness.slotAtZero",
        "SailBridge.Lifetime.Witness.link",
        "SailBridge.Lifetime.Witness.enabled",
        "SailBridge.Lifetime.Witness.valid",
        "SailBridge.Lifetime.Witness.decode",
        "SailBridge.Lifetime.Witness.aligned",
        "SailBridge.Lifetime.Witness.sail",
        "SailBridge.Lifetime.Witness.silent",
        "SailBridge.Lifetime.Witness.cancelledWrite",
        "SailBridge.External.driven",
        "SailBridge.External.free",
        "SailBridge.External.fields",
        "SailBridge.External.dirtyNext",
        "SailBridge.External.flush",
        "SailBridge.External.pushed",
        "SailBridge.External.balanced",
        "SailBridge.External.serve",
        "SailBridge.External.waitMore",
        "SailBridge.External.sent",
        "SailBridge.External.nextPhase",
        "SailBridge.External.readEpoch",
        "SailBridge.External.slave",
        "SailBridge.External.compliant",
        "SailBridge.External.install",
        "SailBridge.External.firstBeat",
        "SailBridge.External.mark",
        "SailBridge.External.retained",
        "SailBridge.External.busWrite",
        "SailBridge.External.written",
        "SailBridge.Concurrent.admitted",
        "SailBridge.Concurrent.delivery",
        "SailBridge.Concurrent.exclusion",
        "SailBridge.Concurrent.interval",
        "SailBridge.Concurrent.sectorEq",
        "SailBridge.Concurrent.onLine",
        "SailBridge.Concurrent.before",
        "SailBridge.Concurrent.handoff",
        "SailBridge.Concurrent.load",
        "SailBridge.Connected.link",
        "SailBridge.Connected.crossed",
        "SailBridge.Connected.priority",
        "SailBridge.Connected.motion",
        "SailBridge.Connected.preserve",
        "SailBridge.Connected.resolvePC",
        "SailBridge.Connected.step",
        "SailBridge.Connected.preserved",
        "SailBridge.Connected.follows",
        "SailBridge.Connected.base",
        "SailBridge.Connected.aligned",
        "SailBridge.Connected.promote",
        "SailBridge.Connected.waiting",
        "SailBridge.Connected.active",
        "SailBridge.Connected.sourcePC",
        "SailBridge.Connected.fetched",
        "SailBridge.Connected.refines",
        "SailBridge.Connected.Example.redirects",
        "SailBridge.Connected.Example.clean",
        "SailBridge.Connected.Example.normalAt",
        "SailBridge.Connected.Example.corrected",
        "SailBridge.Connected.Example.memory",
        "SailBridge.Connected.Example.ready",
        "SailBridge.Connected.Example.two",
        *(f"paired{name}" for name, _, _ in workloads()),
        "SailBridge.Paired.prediction",
        "SailBridge.Paired.unique",
        "SailBridge.Paired.common",
        "SailBridge.Paired.schedules",
        "SailBridge.Whole.cacheEq",
        "SailBridge.Whole.eligible",
        "SailBridge.Whole.folded",
        "SailBridge.Whole.nextFile",
        "SailBridge.Whole.stable",
        "SailBridge.Whole.captured",
        "SailBridge.Whole.clock",
        "SailBridge.Whole.won",
        "SailBridge.Whole.untouched",
        "SailBridge.Whole.allocated",
        "SailBridge.Whole.locate",
        "SailBridge.Whole.classify",
        "SailBridge.Whole.stamped",
        "SailBridge.Whole.watchLast",
        "SailBridge.Whole.stampNext",
        "SailBridge.Whole.freshAfter",
        "SailBridge.Whole.distinct",
        "SailBridge.Whole.heldOver",
        "SailBridge.Whole.history",
        "SailBridge.Whole.ticks",
        "SailBridge.Whole.refines",
        "SailBridge.Whole.fromReset",
        "SailBridge.Whole.agreeRocket",
        "SailBridge.Whole.connected",
        "SailBridge.Whole.completion",
        "SailBridge.Whole.reads",
        "SailBridge.Whole.operands",
        "SailBridge.Whole.value",
        "SailBridge.Whole.info",
        "SailBridge.Whole.low",
        "SailBridge.Whole.eventAt",
        "SailBridge.Whole.attempt",
        "SailBridge.Whole.shifted",
        "SailBridge.Whole.Witness.execute",
        "SailBridge.Whole.Witness.retired",
        "SailBridge.Whole.Witness.guarded",
        "SailBridge.Whole.Witness.packet",
        "SailBridge.Whole.Witness.one",
        "SailBridge.RocketRefill.acquired",
        "SailBridge.RocketRefill.retained",
        "SailBridge.RocketRefill.location",
        "SailBridge.RocketRefill.payload",
        "SailBridge.RocketRefill.accepted",
        "SailBridge.RocketRefill.reversed",
        "SailBridge.RocketRefill.writesBeat",
        "SailBridge.RocketRefill.stalled",
        "SailBridge.RocketRefill.metaWrite",
        "SailBridge.RocketRefill.resetCounter",
        "SailBridge.RocketRefill.address",
        "SailBridge.RocketRefill.sectorByte",
        "SailBridge.RocketRefill.refill",
        "SailBridge.RocketRefill.included",
        "SailBridge.RocketRefill.backed",
        "SailBridge.RocketRefill.execute",
        "SailBridge.RocketRefill.lastWriter",
        "SailBridge.RocketRefill.fromHistory",
        "SailBridge.RocketRefill.writeback",
        "SailBridge.RocketRefill.counter",
        "SailBridge.RocketRefill.dataBlock",
        "SailBridge.RocketRefill.tagBlock",
        "SailBridge.RocketRefill.transferred",
        "SailBridge.RocketRefill.unique",
        "SailBridge.RocketRefill.delivered",
        "SailBridge.RocketRefill.port",
        "SailBridge.RocketRefill.ext",
        "SailBridge.RocketRefill.reached",
        "SailBridge.RocketRefill.closed",
        "SailBridge.RocketRefill.earlyWrite",
        "SailBridge.BoomRefill.update",
        "SailBridge.BoomRefill.latest",
        "SailBridge.BoomRefill.physical",
        "SailBridge.BoomRefill.writePrefix",
        "SailBridge.BoomRefill.mirror",
        "SailBridge.BoomRefill.executes",
        "SailBridge.BoomRefill.serialized",
        "SailBridge.BoomRefill.seeded",
        "SailBridge.BoomRefill.once",
        "SailBridge.BoomRefill.allocate",
        "SailBridge.BoomRefill.epoch",
        "SailBridge.BoomRefill.liveOfLast",
        "SailBridge.BoomRefill.notEarlier",
        "SailBridge.BoomRefill.first",
        "SailBridge.BoomRefill.observed",
        "SailBridge.BoomRefill.receive",
        "SailBridge.BoomRefill.location_eq",
        "SailBridge.BoomRefill.lane_eq",
        "SailBridge.BoomRefill.arbitrate",
        "SailBridge.BoomRefill.fromManager",
        "SailBridge.BoomRefill.fromAcquire",
        "SailBridge.ClockFabric.atBeat",
        "SailBridge.ClockFabric.installOrigin",
        "SailBridge.ClockFabric.grantOrigin",
        "SailBridge.ClockFabric.allocated",
        "SailBridge.ClockFabric.distinct",
        "SailBridge.ClockFabric.latest",
        "SailBridge.ClockFabric.past",
        "SailBridge.ClockFabric.stable",
        "SailBridge.ClockFabric.payload",
        "SailBridge.ClockFabric.returned",
        "SailBridge.ClockFabric.laterLoads",
        "SailBridge.ClockFabric.wordAt",
        "SailBridge.ClockFabric.cut",
        "SailBridge.ClockFabric.physical",
        "SailBridge.ClockFabric.refines",
        *(f"{tile}{name}_{proof}" for tile in ("Boom", "Rocket")
          for name, _, _ in workloads() for proof in ("clocks", "fresh", "refills")),
        *(f"Rocket{name}_pipe" for name, _, _ in workloads()),
        *(f"Boom{name}_rob" for name, _, _ in workloads()),
        "SailBridge.ClockReplay.Banks.adjacent",
        "SailBridge.ClockReplay.Banks.reaches",
        "SailBridge.Memory.Scalar.readback",
        "SailBridge.RobReach.cancelled",
        "SailBridge.RobReach.connected",
        "SailBridge.RobReach.crossedIndex",
        "SailBridge.RobReach.commitLink",
        "SailBridge.RobReach.valids",
        "SailBridge.RobReach.transition",
        "SailBridge.RobReach.pointerStep",
        "SailBridge.RobReach.fieldBus",
        "SailBridge.RobReach.capture",
        "SailBridge.RobReach.stored",
        "SailBridge.RobReach.delayOK",
        "SailBridge.RobReach.readPort",
        "SailBridge.RobReach.latestWrite",
        "SailBridge.RobReach.modeStep",
        "SailBridge.RobReach.resetState",
        "SailBridge.RobReach.origin",
        "SailBridge.RobReach.fileHistory",
        "SailBridge.RobReach.retained",
        "SailBridge.RobReach.fromOwner",
        "SailBridge.RobReach.published",
        "SailBridge.RobReach.retired",
        "SailBridge.BoomFresh.chooses",
        "SailBridge.BoomFresh.addressed",
        "SailBridge.BoomFresh.crossed",
        "SailBridge.BoomFresh.input",
        "SailBridge.BoomFresh.positioned",
        "SailBridge.BoomFresh.store",
        "SailBridge.BoomFresh.unique",
        "SailBridge.BoomFresh.updated",
        "SailBridge.BoomFresh.fresh",
        "SailBridge.BoomFresh.shifted",
        "SailBridge.BoomFresh.enabled",
        "SailBridge.BoomFresh.progress",
        "SailBridge.BoomFresh.trace",
        "SailBridge.BoomFresh.installed",
        "SailBridge.BoomFresh.loaded",
        "SailBridge.BoomFresh.preserved",
        "SailBridge.BoomFresh.writes",
        "SailBridge.BoomFresh.consume",
        "SailBridge.BoomFresh.backing",
        "SailBridge.BoomFresh.execute",
        "SailBridge.BoomFresh.fromHistory",
        "SailBridge.RocketFresh.localCell",
        "SailBridge.RocketFresh.connected",
        "SailBridge.RocketFresh.updated",
        "SailBridge.RocketFresh.history",
        "SailBridge.RocketFresh.overwritten",
        "SailBridge.RocketFresh.wrongHigh",
        "SailBridge.RocketFresh.tagUpdate",
        "SailBridge.RocketFresh.tagHistory",
        "SailBridge.RocketFresh.matchWay",
        "SailBridge.RocketFresh.readPins",
        "SailBridge.RocketFresh.sampled",
        "SailBridge.RocketFresh.sampledTag",
        "SailBridge.RocketFresh.chosen",
        "SailBridge.RocketFresh.routed",
        "SailBridge.RocketFresh.fresh",
        "SailBridge.RocketFresh.priority",
        "SailBridge.RocketFresh.lastWriter",
        "SailBridge.RocketFresh.writeback",
        "SailBridge.ClockReplay.physical",
        "SailBridge.ClockReplay.producer",
        "SailBridge.ClockPipe.start",
        "SailBridge.ClockPipe.reachable",
        "SailBridge.ClockPipe.decodeSource",
        "SailBridge.ClockPipe.reaches",
        "SailBridge.Memory.Scalar.cell",
        "SailBridge.Memory.Scalar.lastLane",
        "SailBridge.Memory.Scalar.firstRead",
        "SailBridge.Memory.Scalar.suffix",
        "SailBridge.Memory.Scalar.newest",
        "SailBridge.Memory.Scalar.freshLoads",
        "SailBridge.ClockReplay.scheduled",
        "SailBridge.ClockReplay.wbReady",
        "SailBridge.ClockReplay.nextBit",
        "SailBridge.ClockReplay.checkedBank",
        "SailBridge.ClockReplay.consume_live",
        "SailBridge.ClockReplay.dispatched",
        "SailBridge.ClockReplay.loadOwner",
        "SailBridge.ClockReplay.storeOwner",
        "SailBridge.ClockReplay.rocketLoad",
        "SailBridge.ClockReplay.rocketStore",
        "SailBridge.Memory.Scalar.fits",
        "SailBridge.Memory.Scalar.write",
        "SailBridge.Memory.Scalar.contents",
        "SailBridge.Memory.Scalar.readN",
        "SailBridge.Memory.Scalar.ram",
        "SailBridge.Memory.Scalar.merged",
        "SailBridge.Memory.Scalar.shifted",
        "SailBridge.Memory.Scalar.initial",
        "SailBridge.Memory.Scalar.load",
        "SailBridge.Memory.Scalar.store",
        "SailBridge.Memory.Scalar.address",
        "SailBridge.Memory.Scalar.stage",
        "SailBridge.Memory.Scalar.execute",
        "SailBridge.Memory.Scalar.checked_prefix",
        "SailBridge.Memory.Scalar.prefixes",
        "SailBridge.Memory.Scalar.certify",
        "SailBridge.WindowRTL.transition",
        "SailBridge.WindowRTL.delivered",
        "SailBridge.WindowRTL.integerFile",
        "SailBridge.WindowRTL.causes",
        "SailBridge.WindowRTL.cause",
        "SailBridge.WindowRTL.start",
        "SailBridge.WindowRTL.stable",
        "SailBridge.WindowRTL.snoc",
        "SailBridge.WindowRTL.tracks",
        "SailBridge.WindowRTL.sampled",
        "SailBridge.WindowRTL.sameEvent",
        "SailBridge.WindowRTL.release",
        "SailBridge.WindowRTL.retire",
        "SailBridge.WindowRTL.refines",
        "SailBridge.WindowRTL.Witness.path",
        "SailBridge.WindowRTL.Witness.runOne",
        "SailBridge.QueueRTL.cell_eq",
        "SailBridge.QueueRTL.exactRow",
        "SailBridge.QueueRTL.wired",
        "SailBridge.QueueRTL.crossedTag",
        "SailBridge.QueueRTL.searched",
        "SailBridge.QueueRTL.receive",
        "SailBridge.QueueRTL.forward",
        "SailBridge.QueueRTL.priority",
        "SailBridge.QueueRTL.alarmed",
        "SailBridge.QueueRTL.unfolded",
        "SailBridge.QueueRTL.success",
        "SailBridge.QueueRTL.provenance",
        "SailBridge.QueueRTL.detected",
        "SailBridge.QueueRTL.sticky",
        "SailBridge.QueueRTL.violation",
        "SailBridge.QueueRTL.discard",
        "SailBridge.QueueRTL.complete",
        "SailBridge.QueueRTL.emit",
        "SailBridge.QueueRTL.aliases",
        "SailBridge.PipeRTL.launched",
        "SailBridge.PipeRTL.moved",
        "SailBridge.PipeRTL.returned",
        "SailBridge.PipeRTL.rejected",
        "SailBridge.PipeRTL.wrongOwner",
        "SailBridge.PipeRTL.retryOnMiss",
        "SailBridge.PipeRTL.hitLoad",
        "SailBridge.PipeRTL.hitStore",
        "SailBridge.PipeRTL.deliveryLoad",
        "SailBridge.PipeRTL.deliveryStore",
        "SailBridge.PipeRTL.resetScore",
        "SailBridge.PipeRTL.linked",
        "SailBridge.PipeRTL.blocks",
        "SailBridge.PipeRTL.loadUse",
        "SailBridge.PipeRTL.scoreboard",
        "SailBridge.PipeRTL.interlock",
        "SailBridge.PipeRTL.wakeWrites",
        "SailBridge.PipeRTL.tracks",
        "SailBridge.PipeRTL.protectedRead",
        "SailBridge.PipeRTL.loadStep",
        "SailBridge.PipeRTL.storeStep",
        "BoomLoads_refines",
        "RocketLoads_refines",
        "BoomLoads_load_value",
        "BoomLoads_load_step",
        "RocketLoads_store_step",
        "SailBridge.Registers.boom_step",
        "SailBridge.Registers.rocket_step",
        "SailBridge.Registers.sequence_ok",
        "SailBridge.Registers.register_program",
        "SailBridge.Mixed.mixed_program",
        "SailBridge.Retirement.rocket_step",
        "SailBridge.Retirement.boom_step",
        "SailBridge.Retirement.History.refines",
        "SailBridge.Retirement.History.agree",
        "SailBridge.Retirement.paired",
        "SailBridge.Retirement.Attempt.fromExe",
        "SailBridge.Retirement.Attempt.fromOperands",
        "SailBridge.Retirement.Attempt.fromBoomOperands",
        "SailBridge.Reach.drain",
        "SailBridge.Reach.source",
        "SailBridge.Retirement.Attempt.fromFile",
        "SailBridge.Retirement.RocketOperands.wb_effect",
        "SailBridge.Retirement.Operands.mispredict",
        "SailBridge.Retirement.Operands.rollback",
        "SailBridge.Retirement.BoomReach.refines",
        "SailBridge.Retirement.BoomReach.reversed",
        "SailBridge.Reach.throughput",
        "SailBridge.Reach.shift",
        "SailBridge.Reach.forwarded",
        "SailBridge.Reach.refines",
        "SailBridge.Reach.coldStart",
        "SailBridge.Reach.generated",
        "SailBridge.Reach.Overlap.three",
        "SailBridge.Reach.filesAgree",
        "SailBridge.Reach.overlapAgreement",
        "SailBridge.Retirement.BoomReach.twoWriters",
        "SailBridge.Issue.priority",
        "SailBridge.Issue.payload",
        "SailBridge.Issue.direct",
        "SailBridge.Issue.reachable",
        "SailBridge.Issue.allRoutes",
        "SailBridge.Issue.visits",
        "SailBridge.Issue.withinThree",
        "SailBridge.Issue.capture",
        "SailBridge.Issue.reversed",
        "SailBridge.Issue.speculation",
        "SailBridge.Issue.accepted_eq",
        "SailBridge.Issue.scheduled",
        "SailBridge.Issue.wrongReady",
        "SailBridge.Issue.reached",
        "SailBridge.Issue.afterRecovery",
        "SailBridge.Retirement.Checkpoint.capture_ok",
        "SailBridge.Retirement.Checkpoint.recover",
        "SailBridge.Retirement.Checkpoint.restore",
        "SailBridge.Retirement.Checkpoint.allocated",
        "SailBridge.Retirement.Checkpoint.tracked",
        "SailBridge.Retirement.Checkpoint.protectedTag",
        "SailBridge.Retirement.Checkpoint.cold",
        "SailBridge.Retirement.Checkpoint.delivered",
        "SailBridge.FreeList.reset",
        "SailBridge.FreeList.safe",
        "SailBridge.FreeList.held",
        "SailBridge.FreeList.allocation",
        "SailBridge.Reach.Recovery.Witness.both",
        "SailBridge.Retirement.Speculation.noCommit",
        "SailBridge.Retirement.Speculation.silent",
        "SailBridge.Retirement.Speculation.untouched",
        "SailBridge.Retirement.Speculation.aligned",
        "SailBridge.Retirement.Speculation.refines",
        "SailBridge.Reach.Recovery.operands",
        "SailBridge.Reach.Recovery.recovery",
        "SailBridge.Reach.Recovery.refines",
        "SailBridge.Reach.Recovery.agree",
        "SailBridge.Reach.Recovery.Witness.two",
        "SailBridge.Reach.Recovery.files",
        "SailBridge.Retirement.Schedule.historyOf",
        "SailBridge.Retirement.Schedule.issued",
        "SailBridge.Retirement.Schedule.written",
        "SailBridge.Retirement.Schedule.retired",
        "SailBridge.Retirement.Schedule.advance",
        "SailBridge.Retirement.Schedule.fromReset",
        "SailBridge.Retirement.Schedule.refines",
        "SailBridge.Retirement.Schedule.appendPins",
        "SailBridge.Retirement.Schedule.commitMap",
        "SailBridge.Retirement.Schedule.granted",
        "SailBridge.Retirement.Schedule.witness",
        "SailBridge.Retirement.Schedule.agreeRocket",
        "SailBridge.MemHW.addrLoad",
        "SailBridge.MemHW.addrStore",
        "SailBridge.MemHW.rocketWrite_ok",
        "SailBridge.MemHW.boomWrite_ok",
        "SailBridge.MemHW.rocketRead_ok",
        "SailBridge.MemHW.boomRead_ok",
        "SailBridge.MemHW.load",
        "SailBridge.MemHW.store",
        "SailBridge.Memory.read_written",
        "SailBridge.Memory.stored",
        "SailBridge.Memory.get_word",
        "SailBridge.Memory.preserve",
        "SailBridge.Memory.step",
        "SailBridge.Memory.seed_ok",
        "SailBridge.Memory.setupRead",
        "SailBridge.Memory.agree",
        "SailBridge.Memory.transform",
        "SailBridge.Memory.source",
        "SailBridge.Memory.flatRead",
        "SailBridge.Memory.flatWrite",
        "SailBridge.Memory.access",
        "SailBridge.Memory.store_load",
        "SailBridge.StoreBuffer.commit",
        "SailBridge.StoreBuffer.commute",
        "SailBridge.StoreBuffer.stable",
        "SailBridge.StoreBuffer.sampled",
        "SailBridge.InFlight.quiet",
        "SailBridge.InFlight.preserved",
        "SailBridge.InFlight.invalidate_all",
        "SailBridge.InFlight.output",
        "SailBridge.InFlight.simulate",
        "SailBridge.InFlight.agree",
        "SailBridge.Sequence.retireDecoded",
        "SailBridge.Retirement.History.frame",
        "SailBridge.Reach.Recovery.frame",
        "SailBridge.InFlight.Witness.samples",
        "SailBridge.InFlight.Witness.routes",
        "SailBridge.InFlight.Witness.path",
        "SailBridge.InFlight.Witness.decoded",
        "SailBridge.InFlight.Witness.sail",
        "SailBridge.InFlight.Interleave.boom",
        "SailBridge.InFlight.Interleave.rocket",
        "SailBridge.InFlight.Interleave.delivered",
        "SailBridge.InFlight.Interleave.memory",
        "SailBridge.InFlight.Interleave.one",
        "SailBridge.InFlight.Interleave.refines",
        "SailBridge.InFlight.Interleave.agree",
        "SailBridge.InFlight.Interleave.Example.boom",
        "SailBridge.InFlight.Interleave.Example.rocket",
        "SailBridge.MemHW.crossedBase",
    ]
    audit.extend("SailBridge.RocketLive." + name for name in (
        "clearScore", "ready", "idleScore", "issue", "moves", "unblocked",
        "quiet", "drain", "progress", "prefixCount", "fixed", "profile",
        "served", "running", "completion", "executes", "Example.twoWords", "Example.two",
    ))
    audit.extend("SailBridge.AtomStage." + name for name in (
        "coherentCuts", "decoder", "result", "blocks", "scCommand", "sameLine",
        "connected", "exclusion", "stall", "admission", "wonLive", "expired",
        "window",
    ))
    audit.extend("SailBridge.ReservationNet." + name for name in (
        "suppress", "idle", "ready", "beginAccess", "nextIdle", "retain", "latest",
        "unique", "absent", "afterLR", "protect", "edge", "extract", "lineage",
        "delivered", "response", "path", "order", "length", "stable", "predecessors",
        "program", "bytes", "amo", "lr", "sc", "opcode", "supported", "sign", "validReply",
        "shape", "replies", "gate", "opportunity", "space", "upstream", "offered", "probes", "retirement",
    ))
    audit.extend("SailBridge.ProbeFair." + name for name in (
        "stable", "fill", "draining", "stuck", "history", "ports", "starved", "writeback", "step",
        "equal", "legal", "available", "bound", "empty", "issued", "visible", "shifted", "receive",
        "earliest", "drain", "returned", "flow", "immediate", "unblock", "service", "retirement",
        "waitingCount", "nextBeat", "collected", "complete", "parallel",
    ))
    audit.extend("SailBridge.AtomicWrite." + name for name in (
        "commands", "matching", "sail", "same", "active", "oldData", "lanes", "event", "data",
        "starts", "put", "bankStep", "captured", "physical", "advances", "page", "pending",
    ))
    audit.extend("SailBridge.RocketFair." + name for name in (
        "emptyScore", "freeScore", "openings", "stationary", "retain", "silent", "missing",
        "progress", "prefixCount", "completion", "executes", "matchBoom",
    ))
    audit.extend("SailBridge.RocketFair.ICache." + name for name in (
        "valid", "data", "found", "install", "stays", "replyAt", "image", "resident", "service",
        "profile", "fair", "executes",
    ))
    audit.extend("SailBridge.RocketFair.Delayed." + name for name in (
        "stop", "fixed", "profile", "firstVisit", "numbered", "served", "fair", "executes",
    ))
    audit.extend("SailBridge.ReservationNet." + name for name in (
        "eventShape",
    ))
    audit.extend("SailBridge.Parallel.Example." + name for name in ("together", "correct", "offset"))
    audit.extend("SailBridge.Parallel.Chip." + name for name in (
        "members", "distinct", "stamp", "bounded", "before", "rocketData", "rocketValid", "reply",
        "data", "scResult",
    ))
    audit.extend("SailBridge.Parallel." + name for name in (
        "copied", "advance", "start", "keep", "newest", "unique", "resident", "writer", "disjoint",
        "skip", "separate", "intact", "renewed", "tracked", "scGuard", "unchanged", "changed",
        "single", "commute", "lineage", "shape", "response", "ahead", "batch", "extend", "order",
        "program", "bytes", "pairing", "stable", "predecessors", "source", "masked", "amo", "lr", "sc",
        "narrow", "double", "unlane", "storeOp", "physical", "checked",
    ))
    audit.extend("SailBridge.ExternalStall." + name for name in (
        "fixed", "connected", "blocked", "impossible", "rawValid", "silent",
    ))
    audit.extend("SailBridge.External." + name for name in (
        "opened", "selectedBeat", "remains", "eventualBeat", "readReply", "addressReady",
        "dataReady", "staysSent", "answered", "service", "response", "value",
        "manager", "progress", "turn", "rotating", "running",
    ))
    audit.append("NativeSystem.AXI.Memory.memory_step")
    atomic_certificates(OUT / "regression", lines, audit)
    audit.extend("SailBridge.Coupled." + name for name in (
        "noReplay", "preserve", "fault", "fanout", "indices", "independent",
        "stateHW", "drives", "stages", "clocked", "front", "actual",
        "attached", "initial", "presented", "stays", "advance", "reachable",
        "operands", "boundary", "refines", "agrees", "Witness.environment", "Witness.schedule",
        "Witness.result",
    ))
    # Lean resolves every name. Traverse shared dependencies only once
    # and reject unfinished declarations even in imported libraries.
    lines.append("set_option maxHeartbeats 50000000 in")
    lines.append("run_cmd SailAudit.check #[" + ", ".join("``" + name for name in audit) + "]")
    if os.getenv("FC_SAIL_INDIVIDUAL_AXIOMS") == "1":
        lines.extend("#print axioms " + name for name in audit)
    check = OUT / "GeneratedCheck.lean"
    check.write_text("\n".join(lines) + "\n")
    modules.extend(
        [
            SAIL / "Audit.lean",
            SAIL / "Exports.lean",
            SAIL / "Refinement.lean",
            SAIL / "LoadPort.lean",
            SAIL / "Addresses.lean",
            SAIL / "Sequence.lean",
            SAIL / "Decode.lean",
            views,
            SAIL / "IntegerHW.lean",
            SAIL / "IntegerStep.lean",
            SAIL / "IntegerDecoder.lean",
            faults,
            SAIL / "MachineState.lean",
            SAIL / "IntegerChecks.lean",
            SAIL / "ImmediateHW.lean",
            SAIL / "ImmediateStep.lean",
            SAIL / "ImmediateDecoder.lean",
            SAIL / "WordHW.lean",
            SAIL / "WordStep.lean",
            SAIL / "WordDecoder.lean",
            SAIL / "PipelineHW.lean",
            SAIL / "RocketHW.lean",
            SAIL / "MixedChecks.lean",
            retire,
            retire_faults,
            SAIL / "RetireHW.lean",
            SAIL / "RetireStep.lean",
            SAIL / "Execution.lean",
            SAIL / "RetireTrace.lean",
            SAIL / "RetireLanes.lean",
            rocket_inputs,
            SAIL / "RocketOperands.lean",
            OUT / "BoomOperandViews.lean",
            SAIL / "BoomOperands.lean",
            reach,
            SAIL / "Reach.lean",
            SAIL / "ReachOperands.lean",
            SAIL / "SpecMap.lean",
            SAIL / "BoomReach.lean",
            SAIL / "BoomReorder.lean",
            SAIL / "CoreAgreement.lean",
            OUT / "IssueViews.lean",
            SAIL / "Issue.lean",
            SAIL / "Dispatch.lean",
            OUT / "CheckpointViews.lean",
            SAIL / "CheckpointHW.lean",
            SAIL / "Checkpoint.lean",
            SAIL / "CheckpointTags.lean",
            OUT / "FreeListViews.lean",
            SAIL / "FreeList.lean",
            SAIL / "Speculation.lean",
            recovery,
            SAIL / "Recovery.lean",
            SAIL / "RecoveryAgreement.lean",
            SAIL / "DiscardedIssue.lean",
            SAIL / "Schedule.lean",
            SAIL / "ScheduleIssue.lean",
            OUT / "MemHWViews.lean",
            SAIL / "MemHW.lean",
            SAIL / "MemoryRAM.lean",
            SAIL / "Memory.lean",
            SAIL / "MemoryImage.lean",
            SAIL / "MemoryAddress.lean",
            SAIL / "StoreBuffer.lean",
            SAIL / "InFlight.lean",
            SAIL / "MemoryTrace.lean",
            SAIL / "MemoryWitness.lean",
            SAIL / "Interleave.lean",
            SAIL / "MixedSchedule.lean",
            SAIL / "MixedWitness.lean",
            SAIL / "ClockPipe.lean",
            SAIL / "ClockReturn.lean",
            SAIL / "ClockControl.lean",
            SAIL / "ClockReplay.lean",
            SAIL / "ClockGuards.lean",
            SAIL / "ByteRAM.lean",
            SAIL / "ByteMerge.lean",
            SAIL / "ScalarExecution.lean",
            SAIL / "LastStore.lean",
            SAIL / "ClockFabric.lean",
            SAIL / "ClockSail.lean",
            SAIL / "Paired.lean",
            OUT / "WindowRTLViews.lean",
            SAIL / "WindowRTL.lean",
            SAIL / "WindowRTLPath.lean",
            OUT / "RobReachViews.lean",
            SAIL / "RobReach.lean",
            SAIL / "RobReachMemory.lean",
            SAIL / "RobReachTrace.lean",
            SAIL / "Whole.lean",
            SAIL / "WholeTrace.lean",
            SAIL / "WholeHistory.lean",
            SAIL / "WholeWitness.lean",
            SAIL / "Lifetime.lean",
            SAIL / "LifetimePorts.lean",
            SAIL / "LifetimeHistory.lean",
            SAIL / "LifetimeWitness.lean",
            SAIL / "External.lean",
            SAIL / "ExternalRead.lean",
            SAIL / "ExternalWrite.lean",
            SAIL / "ExternalStall.lean",
            SAIL / "ExternalService.lean",
            SAIL / "ExternalAck.lean",
            SAIL / "ExternalProgress.lean",
            SAIL / "Concurrent.lean",
            SAIL / "Competing.lean",
            OUT / "ConnectedViews.lean",
            SAIL / "Connected.lean",
            SAIL / "ConnectedTrace.lean",
            SAIL / "Provenance.lean",
            SAIL / "ProvenanceReturn.lean",
            SAIL / "ProvenanceROB.lean",
            SAIL / "ProvenanceHistory.lean",
            SAIL / "ProvenanceWitness.lean",
            OUT / "AdvanceViews.lean",
            SAIL / "Advance.lean",
            SAIL / "AdvanceTrace.lean",
            SAIL / "AdvanceSail.lean",
            SAIL / "Publish.lean",
            SAIL / "PublishBus.lean",
            SAIL / "RVWMO.lean",
            SAIL / "RVWMORam.lean",
            SAIL / "RVWMOBuffer.lean",
            SAIL / "RVWMOLitmus.lean",
            SAIL / "RVWMOISA.lean",
            SAIL / "RVWMODecode.lean",
            SAIL / "Joint.lean",
            OUT / "CoupledViews.lean",
            SAIL / "CoupledControl.lean",
            SAIL / "Coupled.lean",
            SAIL / "CoupledSail.lean",
            SAIL / "CoupledWitness.lean",
            *(SAIL / (name + ".lean") for name in ATOMIC_MODULES),
            OUT / "AtomCounterViews.lean",
            SAIL / "AtomCounter.lean",
            SAIL / "AtomAgreement.lean",
            SAIL / "AtomSchedule.lean",
            OUT / "AtomStageViews.lean",
            SAIL / "AtomStage.lean",
            SAIL / "AtomScheduleWitness.lean",
            SAIL / "AtomScheduleSail.lean",
            SAIL / "ReservationNet.lean",
            SAIL / "ReservationClocks.lean",
            SAIL / "ReservationRun.lean",
            OUT / "AtomicWriteViews.lean",
            SAIL / "AtomicWrite.lean",
            SAIL / "AtomicWritePath.lean",
            SAIL / "ParallelStage.lean",
            SAIL / "ParallelGrant.lean",
            SAIL / "ParallelReserve.lean",
            SAIL / "ParallelMemory.lean",
            SAIL / "ParallelOrder.lean",
            SAIL / "ParallelSail.lean",
            SAIL / "ParallelPublish.lean",
            SAIL / "ParallelExample.lean",
            SAIL / "ReservationProgress.lean",
            SAIL / "ProbeFairWB.lean",
            SAIL / "ProbeFair.lean",
            SAIL / "ProbeFairPath.lean",
            SAIL / "ProbeFairSystem.lean",
            SAIL / "ProbeFairTail.lean",
            SAIL / "WindowRTLWitness.lean",
            OUT / "QueueRTLViews.lean",
            SAIL / "QueueRTL.lean",
            SAIL / "QueueRTLArb.lean",
            SAIL / "QueueRTLTrace.lean",
            OUT / "BoomFreshViews.lean",
            SAIL / "BoomFresh.lean",
            SAIL / "BoomFreshTrace.lean",
            SAIL / "BoomFreshQueue.lean",
            SAIL / "BoomRefill.lean",
            SAIL / "BoomRefillBus.lean",
            SAIL / "BoomRefillPath.lean",
            OUT / "PipeRTLViews.lean",
            SAIL / "PipeRTL.lean",
            SAIL / "PipeRTLHazard.lean",
            SAIL / "RocketLive.lean",
            SAIL / "RocketProgress.lean",
            SAIL / "RocketReady.lean",
            OUT / "RocketFairViews.lean",
            SAIL / "RocketFair.lean",
            SAIL / "RocketFairWitness.lean",
            SAIL / "RocketFairCache.lean",
            OUT / "RocketFreshViews.lean",
            SAIL / "RocketFresh.lean",
            SAIL / "RocketFreshPath.lean",
            OUT / "RocketRefillViews.lean",
            SAIL / "RocketRefill.lean",
            SAIL / "RocketRefillTrace.lean",
            SAIL / "RocketRefillSail.lean",
            SAIL / "Stuttering.lean",
            SAIL / "Lanes.lean",
            SAIL / "PacketLoop.lean",
            SAIL / "PacketChecks.lean",
            SAIL / "Regression.lean",
        ]
    )
    subprocess.run([SAIL / "setup.sh", "--lean", check, *modules], check=True)
    print(
        "PASS mixed 28-operation integer refinement, Rocket decode through writeback, "
        "overlapping Rocket pipeline, BOOM ALUs, ROB, rename maps and reversed writeback, "
        "checkpoint capture, speculative free list, dispatch reachability, issue arbitration, redirect recovery, "
        "operand provenance and physical register agreement, hardware mutation witnesses, "
        "guarded reorder schedules, aligned LD and SD paths, pending reads and stores, "
        "whole-tile clock log replay, BOOM ROB and LSU transitions, Rocket scoreboard and load interlock, "
        "ROB reset histories, Rocket pipeline continuity, physical RAM histories, last-writer load bytes, "
        "clock-stream issue histories, dirty refill and installation beats, "
        "tag lifetimes and cancellation, Rocket redirect wiring, AXI memory and concurrent handoffs, "
        "allocator and frontend reachability, dirty publication, RVWMO witnesses and Sail RAM, "
        "coupled Rocket control, AMO and LR/SC global orders and DCache counter histories on four pairs, "
        "BOOM reservation ownership and prefix orders, Rocket stream and AXI service progress, "
        "simultaneous BOOM/Rocket issue orders, AMO write paths and fair probe and fetch service, "
        "mixed integer and memory schedules, scalar Sail RAM effects, sparse retirement ranks, "
        "Sail decoding, sequence and loop refinement"
    )


if __name__ == "__main__":
    main()
