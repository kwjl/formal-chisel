import PrivateBridge
import CIRCTQueue
import SVModule

/- The original BoomTile has a synchronous one-bit holdoff register,
   fcStart. Every top-level output, including unused debug pins, is
   forced to zero while reset | fcStart is set. Recover the internal
   data drivers *before* the guards and put this source logic back.
   No internal data value or register valuation is assumed. -/
namespace CIRCTSSA.Shell
open Private Private.Ports Private.Next
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

structure Control where
  start : Nat
  invert : Nat

def mask (reset start data : Nat) := if reset ||| start = 0 then data else 0

-- Reject unexpected shapes, including misplaced feedback, forward
-- references and a changed reset polarity. The current operands are
-- inspected by the kernel on the actual normalized design tables.
def inside (d : Design) (i : Nat) := decide (d.base ≤ i ∧ i < d.limit)
def literal (d : Design) (i k : Nat) :=
  inside d i && match d.named.node i with
  | ⟨.constant,_,a,_,_⟩ => a == k
  | _ => false

def row (d : Design) (c : Control) (i : Nat) : Bool :=
  inside d i && match d.named.node i with
  | ⟨.mux,_,a,b,t⟩ =>
    a == d.base && decide (a < i ∧ b < i ∧ t < i) && literal d b 0
  | ⟨.and,1,a,b,_⟩ => a == c.invert && decide (a < i ∧ b < i)
  | ⟨.constant,_,a,_,_⟩ => a == 0
  | _ => false

structure Checked (d : Design) (c : Control) : Prop where
  io : d.inputs.size = 29
  count : d.outputs.size = 58
  index : c.start < d.regs
  rst : d.named.width 28 = 1
  reg : d.named.width (d.inputs.size + c.start) = 1
  next : slot d c.start = 28
  en : d.base < d.limit
  ctrl : d.named.node d.base = ⟨.or,1,28,d.inputs.size + c.start,0⟩
  neg : d.base < c.invert ∧ c.invert < d.limit
  inv : d.named.node c.invert = ⟨.xor,1,d.base,(d.named.node c.invert).b,0⟩
  before : (d.named.node c.invert).b < c.invert
  one : literal d (d.named.node c.invert).b 1 = true
  outputs : (List.range 58).all (fun j => row d c (d.named.pin j)) = true

variable {d : Design} {c : Control} {s u : Values}

theorem constant (hs : s.size = d.regs) (hu : u.size = d.inputs.size)
    {i k : Nat} (h : literal d i k = true) : (wires d s u)[i]! = k := by
  simp only [literal, inside, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [wire_eq hs hu i h.1.1 h.1.2]
  obtain ⟨_,h⟩ := h
  split at h <;> simp_all [denote]

def payload (o : Node) (v : Values) : Nat :=
  match o.tag with
  | .mux => v[o.c]!
  | .and => 1 &&& v[o.b]!
  | _ => 0

def exposed (d : Design) (v : Values) (j : Nat) :=
  payload (d.named.node (d.named.pin j)) v

theorem guard (ok : Checked d c) (hs : s.size = d.regs) (hu : u.size = d.inputs.size) :
    (wires d s u)[d.base]! =
      (wires d s u)[28]! ||| (wires d s u)[d.inputs.size + c.start]! := by
  have lo : 28 < d.base := by unfold Design.base; rw [ok.io]; omega
  have hi : d.inputs.size + c.start < d.base := Nat.add_lt_add_left ok.index _
  conv => lhs; rw [wire_eq hs hu d.base (Nat.le_refl _) ok.en, ok.ctrl]
  simp only [denote, prior _ lo, prior _ hi]

theorem polarity (ok : Checked d c) (hs : s.size = d.regs) (hu : u.size = d.inputs.size) :
    (wires d s u)[c.invert]! = (wires d s u)[d.base]! ^^^ 1 := by
  conv => lhs; rw [wire_eq hs hu _ (Nat.le_of_lt ok.neg.1) ok.neg.2, ok.inv]
  simp only [denote, prior _ ok.neg.1, prior _ ok.before, constant hs hu ok.one]

theorem clipped {i : Nat} (f : Nat → Nat) (h : i < d.base) (w : d.named.width i = 1) :
    (wires d (regs d f) (pins d f))[i]! < 2 := by
  rw [Queue.signal (Ports.initial d f i 1 h w) (Nat.lt_of_lt_of_le h (Nat.le_add_right ..))]
  exact (BitVec.ofNat 1 (f i)).isLt

theorem narrow (ok : Checked d c) (f : Nat → Nat) :
    let v := wires d (regs d f) (pins d f)
    v[d.base]! = 0 ∨ v[d.base]! = 1 := by
  have a := clipped (d := d) (i := 28) f (by unfold Design.base; rw [ok.io]; omega) ok.rst
  have b := clipped (d := d) f (Nat.add_lt_add_left ok.index _) ok.reg
  have hs : (regs d f).size = d.regs := by simp [regs, start, Design.base]
  have hu : (pins d f).size = d.inputs.size := by simp [pins, start, Design.base]
  dsimp only
  rw [guard ok hs hu]
  generalize (wires d (regs d f) (pins d f))[28]! = r,
    (wires d (regs d f) (pins d f))[d.inputs.size + c.start]! = t at *
  rcases (by omega : r = 0 ∨ r = 1) with e | e <;>
    rcases (by omega : t = 0 ∨ t = 1) with g | g <;> rw [e,g] <;> decide

theorem driver (ok : Checked d c) (hs : s.size = d.regs) (hu : u.size = d.inputs.size)
    (small : (wires d s u)[d.base]! = 0 ∨ (wires d s u)[d.base]! = 1)
    (i : Nat) (h : row d c i = true) :
    let v := wires d s u
    v[i]! = mask v[28]! v[d.inputs.size + c.start]! (payload (d.named.node i) v) := by
  simp only [row, inside, Bool.and_eq_true, decide_eq_true_eq] at h
  dsimp only [mask]
  rw [← guard ok hs hu, wire_eq hs hu i h.1.1 h.1.2]
  obtain ⟨_, h⟩ := h
  split at h
  · rename_i w a b t e
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rw [e]
    simp only [payload, denote, prior _ (h.1.1 ▸ h.1.2.1 : d.base < i), prior _ h.1.2.2.1, prior _ h.1.2.2.2,
      h.1.1, constant hs hu h.2]
  · rename_i a b z e
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rw [e]
    simp only [payload, denote, prior _ (h.1 ▸ h.2.1 : c.invert < i), prior _ h.2.2, h.1, polarity ok hs hu]
    rcases small with q | q <;> simp [q]
  · rename_i w a b z e
    rw [e]
    simp [payload, denote, beq_iff_eq.mp h]
  · contradiction

-- Source forms recognized by the byte grammar. Keep the sampled
-- pre-edge value distinct from the wire driven after the edge.
inductive Sample where
  | reset | self
  deriving DecidableEq
inductive Test where
  | either | both | bypass
  deriving DecidableEq
inductive Drive where
  | zeroHigh | zeroLow | direct
  deriving DecidableEq

structure Program where
  sample : Sample
  test : Test
  output : Nat → Drive

def Program.sampled (p : Program) (reset start : Nat) :=
  match p.sample with
  | .reset => reset
  | .self => start

def Program.port (p : Program) (j reset start data : Nat) :=
  let gate := match p.test with
    | .either => reset ||| start
    | .both => reset &&& start
    | .bypass => reset
  match p.output j with
  | .zeroHigh => if gate = 0 then data else 0
  | .zeroLow => if gate = 0 then 0 else data
  | .direct => data

def normal : Program := ⟨.reset,.either,fun _ => .zeroHigh⟩

def edge (p : Program) (d : Design) (c : Control) (v next : Values) : Values × Values :=
  let r := v[28]!
  let t := v[d.inputs.size+c.start]!
  (Array.ofFn (n := d.outputs.size) fun j => p.port j.val r t (exposed d v j.val),
   next.setIfInBounds c.start (p.sampled r t))

theorem outputPin (d : Design) (s u : Values) (i : Nat) (h : i < d.outputs.size) :
    (run d.graph s u).1[i]! = (wires d s u)[d.named.pin i]! := by
  have hi : i < d.total := Nat.lt_of_lt_of_le h (Nat.le_add_right ..)
  simp only [run, wires, getElem!_def, Array.getElem?_extract,
    List.size_toArray, List.length_map, List.getElem?_toArray, List.getElem?_map,
    show d.graph.outputs = d.outputs from rfl,
    show d.graph.yields = List.ofFn (n := d.total) (fun j => d.named.pin j.val) from rfl,
    List.length_ofFn, List.getElem?_ofFn]
  unfold Design.total at hi
  simp [hi,h,Design.total,Nat.lt_min]

theorem captured (ok : Checked d c) (s u : Values) :
    (run d.graph s u).2[c.start]! = (wires d s u)[28]! := by
  rw [successor d s u c.start ok.index, ok.next]

theorem sameWrite (xs : Values) (i : Nat) : xs.setIfInBounds i xs[i]! = xs := by
  rw [Array.setIfInBounds_def]
  split
  · rename_i h
    rw [getElem!_pos xs i h]
    simp
  · rfl

theorem exactEdge (ok : Checked d c) (f : Nat → Nat) :
    let v := wires d (regs d f) (pins d f)
    let a := run d.graph (regs d f) (pins d f)
    edge normal d c v a.2 = a := by
  intro v a
  refine Prod.ext ?_ ?_
  · have h : a.1.size = d.outputs.size := by simpa [observed, a] using Ports.size d f
    apply Array.ext
    · simp [edge,h]
    intro j hj hk
    have bound := Nat.lt_of_lt_of_le hk (Nat.le_of_eq h)
    have hs : (regs d f).size = d.regs := by simp [regs, start, Design.base]
    have hu : (pins d f).size = d.inputs.size := by simp [pins, start, Design.base]
    have hr := List.all_eq_true.mp ok.outputs j (List.mem_range.mpr (ok.count ▸ bound))
    have hw := driver ok hs hu (narrow ok f) _ hr
    rw [← getElem!_pos a.1 j hk]
    unfold a
    rw [outputPin _ _ _ j bound]
    simp only [edge, Array.getElem_ofFn]
    exact hw.symm
  · change a.2.setIfInBounds c.start v[28]! = a.2
    rw [show v[28]! = a.2[c.start]! from (captured ok _ _).symm, sameWrite]

end CIRCTSSA.Shell
