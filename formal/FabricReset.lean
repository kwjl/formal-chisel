import RTLReset

/- Prove reset convergence of a closed controller with nonzero arbitration
   masks, CLINT compare registers and AXI attributes. Feedback to reset
   tiles and the cache write packet may vary during reset. The independent
   tile and RAM proofs show why neither can affect the next observation. -/
namespace FabricReset
open RTLReplay RTLReset

def pack (widths : Array Nat) (read : Nat → Nat) : Array Nat :=
  widths.mapIdx fun i width => (BitVec.ofNat width (read i)).toNat

theorem fitsPack (widths : Array Nat) (read : Nat → Nat) :
    Admissible widths (pack widths read) := by
  refine ⟨by simp [pack], ?_⟩
  intro i hi
  simp only [pack, getElem!_def, Array.getElem?_mapIdx, hi, Option.map_some, Option.getD_some]
  have lt := (BitVec.ofNat 1 (read i)).isLt
  omega

def drive (reset : Nat) (pin : BitVec 1) (other : Nat → Nat) (i : Nat) :=
  if i = reset then pin.toNat else other i

def clock (p : Program) (q : Array Nat) (reset : Nat) (pin : BitVec 1) (u : Nat → Nat) :=
  step p (pack p.state (fun j => q.getD j 0)) (pack p.inputs (drive reset pin u))

def visible (ports : Array Nat) (result : Array Nat × Array Nat) :=
  (ports.map (result.1[·]!), result.2)

def settled (v : Array Cell) := (v.map value).all Option.isSome

def check (p : Program) (reset : Nat) (ports : Array Nat) : Bool :=
  let result := analyze p (fresh p.state) ((fresh p.inputs).setIfInBounds reset .one)
  p.inputs[reset]? == some 1 && settled (ports.map (result.1[·]!)) && settled result.2

theorem same {v : Array Cell} {a b : Array Nat} (ha : Related v a) (hb : Related v b)
    (ok : settled v = true) : a = b := by
  have h : v.map value = ((v.map value).map (fun x => x.getD 0)).map some := by
    generalize hv : v.map value = w
    unfold settled at ok
    rw [hv] at ok
    apply Array.ext (by simp)
    intro i hi _
    have e := Array.all_eq_true.mp ok i hi
    simp only [Array.getElem_map]
    cases hx : w[i] <;> simp_all
  exact (unique ha h).trans (unique hb h).symm

theorem converges (p : Program) (reset : Nat) (ports : Array Nat)
    (ok : check p reset ports = true) (a b : Array Nat) (x y : Nat → Nat) :
    visible ports (clock p a reset 1 x) = visible ports (clock p b reset 1 y) := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
  have witnesses (q : Array Nat) (u : Nat → Nat) :=
    analyze_ok p (fresh_ok (fitsPack p.state (fun j => q.getD j 0)))
      (drive_ok (reset := reset) (fitsPack p.inputs (drive reset 1 u))
        (by simp [pack, Array.getElem?_mapIdx, ok.1.1, drive]))
  exact Prod.ext (same ((witnesses a x).1.read ports) ((witnesses b y).1.read ports) ok.1.2)
    (same (witnesses a x).2 (witnesses b y).2 ok.2)

end FabricReset
