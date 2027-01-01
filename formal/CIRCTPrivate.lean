import CIRCTSlice
import FabricReset

/- Translation validation for the large private HW/Comb/Seq graphs.
   References need 19 bits. The two exporters supply distinct tables,
   including the width table, output IDs, register successors and ROMs.
   The keep mask is a witness. Its correctness is a kernel obligation. -/
namespace CIRCTSSA.Private
open RTLReplay FabricReset.Cert
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

structure Table where
  rows : Pages
  widths : Pages
  literals : Pages
  results : Pages

def Table.width (t : Table) := t.widths.read 19
def Table.pin (t : Table) := t.results.read 19

-- Code 31 carries a literal of arbitrary width, addressed by instruction ID.
def Table.op (t : Table) (i : Nat) : Op :=
  let r := t.rows.read 62 i
  let k := Nat.shiftRight r 57
  ⟨bif Nat.beq k 31 then 0 else k, t.width i,
   bif Nat.beq k 31 then t.literals.get i else Nat.land (Nat.shiftRight r 38) 524287,
   Nat.land (Nat.shiftRight r 19) 524287, Nat.land r 524287⟩

def Table.node (t : Table) (i : Nat) : Node :=
  let o := t.op i
  let tag := match o.kind with
    | 24 => Kind.ugt | 25 => Kind.uge | 26 => Kind.sgt | 27 => Kind.sge
    | k => kind k
  ⟨tag, o.width, o.a, o.b, o.c⟩

structure Design where
  inputs : Array Nat
  outputs : Array Nat
  regs : Nat
  count : Nat
  named : Table
  target : Table
  mask : Pages

namespace Design

def base (d : Design) := d.inputs.size + d.regs
def limit (d : Design) := d.base + d.count
def total (d : Design) := d.outputs.size + d.regs
def keep (d : Design) (i : Nat) := Nat.beq (d.mask.read 1 i) 1

def graph (d : Design) : Graph :=
  ⟨d.inputs, d.outputs, Array.ofFn (n := d.regs) fun i => d.named.width (d.inputs.size + i.val),
   List.ofFn (n := d.count) fun i => d.named.node (d.base + i.val),
   List.ofFn (n := d.total) fun i => d.named.pin i.val,
   Array.ofFn (n := d.limit) fun i => d.named.width i.val⟩

def program (d : Design) : Program :=
  ⟨d.inputs, d.outputs, Array.ofFn (n := d.regs) fun i => d.target.width (d.inputs.size + i.val),
   (List.ofFn (n := d.count) fun i => d.target.op (d.base + i.val)).toArray,
   (List.ofFn (n := d.total) fun i => d.target.pin i.val).toArray,
   Array.ofFn (n := d.limit) fun i => d.target.width i.val⟩

def matchesAt (d : Design) (i : Nat) :=
  let a := encode (d.named.node i)
  let b := d.target.op i
  a.kind == b.kind && a.a == b.a && a.b == b.b && a.c == b.c && a.width == b.width

def checkOp (d : Design) (i : Nat) :=
  d.matchesAt i && validOp d.target.width i (d.target.op i) &&
  ClosedAt d.keep i (d.named.node i)

def checkInput (d : Design) (i : Nat) :=
  let w := d.target.width i
  Nat.ble 1 w && (bif Nat.ble (i+1) d.inputs.size then Nat.beq w d.inputs[i]! else true)

def checkPin (d : Design) (i : Nat) :=
  let n := d.target.pin i
  let port := Nat.ble (i+1) d.outputs.size
  let q := d.inputs.size + (i - d.outputs.size)
  let width := bif port then d.outputs[i]! else d.target.width q
  Nat.ble (n+1) d.limit && Nat.beq (d.target.width n) width &&
    (bif port || d.keep q then d.keep n else true)

structure Checked (d : Design) : Prop where
  widths : d.named.widths = d.target.widths
  pins : d.named.results = d.target.results
  initial : Slice d.checkInput 0 d.base
  steps : Slice d.checkOp d.base d.limit
  yields : Slice d.checkPin 0 d.total

theorem lowered {d : Design} (ok : d.Checked) : lower d.graph = d.program := by
  have hop : (fun i : Fin d.count => encode (d.named.node (d.base + i.val))) =
      (fun i => d.target.op (d.base + i.val)) := by
    funext i
    have h := ok.steps _ (Nat.le_add_right ..) (Nat.add_lt_add_left i.isLt _)
    simp only [checkOp, matchesAt, Bool.and_eq_true, beq_iff_eq] at h
    generalize encode (d.named.node (d.base + i.val)) = a,
      d.target.op (d.base + i.val) = b at *
    cases a
    cases b
    simp_all
  simp [lower, graph, program, List.map_ofFn, Function.comp_def, hop,
    Table.width, Table.pin, ok.widths, ok.pins]

theorem linked {d : Design} (ok : d.Checked) (s u : Array Nat) :
    run d.graph s u = step d.program s u := by
  rw [← lowered ok, compile]

theorem closed {d : Design} (ok : d.Checked) (i : Fin d.graph.body.length) :
    ClosedAt d.keep (d.graph.inputs.size + d.graph.state.size + i.val) d.graph.body[i] = true := by
  have hi : i.val < d.count := by simpa [graph] using i.isLt
  have h := ok.steps _ (Nat.le_add_right ..) (Nat.add_lt_add_left hi _)
  simp only [checkOp, Bool.and_eq_true] at h
  rw [Fin.getElem_fin]
  simpa [graph, base] using h.2

theorem visible {d : Design} (ok : d.Checked) (i : Fin d.graph.yields.length)
    (live : i.val < d.graph.outputs.size ∨ d.keep (d.graph.inputs.size + (i.val - d.graph.outputs.size)) = true) :
    d.keep d.graph.yields[i] = true := by
  have hi : i.val < d.total := by simpa [graph] using i.isLt
  have h := ok.yields _ (Nat.zero_le _) hi
  simp only [graph] at live
  have k : (Nat.ble (i.val+1) d.outputs.size ||
      d.keep (d.inputs.size + (i.val - d.outputs.size))) = true := by
    simpa [Nat.ble_eq, Nat.succ_le_iff] using live
  simp only [checkPin, k, cond_true, Bool.and_eq_true] at h
  rw [Fin.getElem_fin]
  simpa [graph, Table.pin, ok.pins] using h.2

end Design
end CIRCTSSA.Private
