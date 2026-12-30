"""Check decoded retirement sequences and emitted CPU datapaths against LeanRV64D."""

import hashlib
import json
import os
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

    bindings = json.loads((FORMAL / "modules.json").read_text())
    manifest = json.loads((PRODUCT / "manifest.json").read_text())
    contract = (FORMAL / "RVFI.lean").read_text()
    order = OUT / "RVFIOrder.lean"
    order.write_text(module_proof(FORMAL, "RVFIOrder", bindings["RVFIOrder"]))
    subprocess.run([LEAN, "-DwarningAsError=true", order], check=True)
    check_counterexample(
        FORMAL, "RVFIOrder", bindings["RVFIOrder"], "retire[0]", "retire[2]"
    )
    modules = [order, PRODUCT / "Data.lean", PRODUCT / "Load.lean"]
    product_sources = modules[1:] + [PRODUCT / "RVFI.lean"]
    views = OUT / "IntegerViews.lean"
    integer_views(PRODUCT, views)
    faults = OUT / "IntegerFaults.lean"
    integer_views(PRODUCT, faults, faults=True)
    reject_bad_stage(PRODUCT)
    from sail_boom_operands import boom_operand_views
    from sail_reach import reach_views
    from sail_retirement import retirement_views
    from sail_rocket_operands import operand_views

    retire = OUT / "RetireViews.lean"
    retirement_views(PRODUCT, retire)
    retire_faults = OUT / "RetireFaults.lean"
    retirement_views(PRODUCT, retire_faults, faults=True)
    rocket_inputs = OUT / "RocketOperandViews.lean"
    boom_inputs = OUT / "BoomOperandViews.lean"
    reach = OUT / "ReachViews.lean"
    operand_views(PRODUCT, rocket_inputs)
    boom_operand_views(PRODUCT, boom_inputs)
    reach_views(PRODUCT, reach)
    # Each standalone certificate scopes its own options. The additional
    # address folds also need enough depth outside those namespaces.
    lines = [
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
        "open SailBridge.Sequence",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 4000000",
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
            module_proof(PRODUCT, alu, binding, mixed=True) != path.read_text()
            or (PRODUCT / "RVFI.lean").read_text() != contract
        ):
            raise ValueError(f"product and simulation contracts differ for {core}")
        check_counterexample(
            PRODUCT, alu, binding, "io_dw ? out :", "io_dw ? (out ^ 64'h1) :"
        )
        modules.extend([path, observations / f"Sim{alu}.lean"])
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
                    f"theorem {label}_refines : ProgramRefines {alu}.alu program{name} {ns}.rtl {ns}.sail :=",
                    f"  program_refines {alu}_correct decoded{name} {ns}.checked (by decide) (by decide)",
                    f"def {label}_boot := execute_trace {alu}_correct decoded{name}",
                    f"  ({ns}.rtl.take 4) reset (setupState reset) reset_ok",
                    "  (by decide) (by decide) (pure_ready (by decide) _ _)",
                ]
            )
            for lemma in ("load_value", "load_step", "store_step"):
                lines.append(
                    f"def {label}_{lemma} := @SailBridge.{lemma} _ _ {ns}.checked"
                )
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
    lines += [
        "#print axioms BoomLoads_refines",
        "#print axioms RocketLoads_refines",
        "#print axioms BoomLoads_load_value",
        "#print axioms BoomLoads_load_step",
        "#print axioms RocketLoads_store_step",
        "#print axioms SailBridge.Registers.boom_step",
        "#print axioms SailBridge.Registers.rocket_step",
        "#print axioms SailBridge.Registers.sequence_ok",
        "#print axioms SailBridge.Registers.register_program",
        "#print axioms SailBridge.Mixed.mixed_program",
        "#print axioms SailBridge.Retirement.rocket_step",
        "#print axioms SailBridge.Retirement.boom_step",
        "#print axioms SailBridge.Retirement.History.refines",
        "#print axioms SailBridge.Retirement.History.agree",
        "#print axioms SailBridge.Retirement.paired",
        "#print axioms SailBridge.Retirement.Attempt.fromExe",
        "#print axioms SailBridge.Retirement.Attempt.fromOperands",
        "#print axioms SailBridge.Retirement.Attempt.fromBoomOperands",
        "#print axioms SailBridge.Reach.drain",
        "#print axioms SailBridge.Reach.source",
        "#print axioms SailBridge.Retirement.Attempt.fromFile",
        "#print axioms SailBridge.Retirement.RocketOperands.wb_effect",
        "#print axioms SailBridge.Retirement.Operands.mispredict",
        "#print axioms SailBridge.Retirement.Operands.rollback",
        "#print axioms SailBridge.Retirement.BoomReach.refines",
        "#print axioms SailBridge.Retirement.BoomReach.reversed",
        "#print axioms SailBridge.Reach.throughput",
        "#print axioms SailBridge.Reach.shift",
        "#print axioms SailBridge.Reach.forwarded",
        "#print axioms SailBridge.Reach.refines",
        "#print axioms SailBridge.Reach.coldStart",
        "#print axioms SailBridge.Reach.generated",
        "#print axioms SailBridge.Reach.Overlap.three",
        "#print axioms SailBridge.Reach.filesAgree",
        "#print axioms SailBridge.Reach.overlapAgreement",
        "#print axioms SailBridge.Retirement.BoomReach.twoWriters",
    ]
    check = OUT / "GeneratedCheck.lean"
    check.write_text("\n".join(lines) + "\n")
    modules.extend(
        [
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
            boom_inputs,
            SAIL / "BoomOperands.lean",
            reach,
            SAIL / "Reach.lean",
            SAIL / "ReachOperands.lean",
            SAIL / "SpecMap.lean",
            SAIL / "BoomReach.lean",
            SAIL / "BoomReorder.lean",
            SAIL / "CoreAgreement.lean",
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
        "operand provenance and physical register agreement, hardware mutation witnesses, "
        "load port, sparse retirement ranks, Sail decoding, sequence and loop refinement"
    )


if __name__ == "__main__":
    main()
