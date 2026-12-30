import AtomSchedule
import SailAtomRoute

/-! Instantiate the generated SC from the physical controller at any
issuing edge, including expiration while the global LR is still eligible. -/
noncomputable section
namespace SailBridge.AtomSchedule
open AtomOrder SailAtom Memory Memory.Scalar LeanRV64D LeanRV64D.Functions
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def hit (q : File) (e : Event) :=
  decide (AtomCounter.valid (q e.hart) ∧ (q e.hart).line = line e)

def lookup (q : File) (e : Event) : Probe := fun {_} _ => hit q e

variable {b : Tiles} {slot : Slots} {q : File} {p : Pins} {e : Event}
    {owner : Nat → Nat → Prop} {pre : List Event} {init m : RVWMO.RAM} {r : Ranks}

theorem outcome (port : Link b slot q p (some e) owner) (sc : e.kind = .sc) :
    e.result = if hit q e then 0 else 1 := by
  obtain ⟨_,addr,k,v⟩ := port.result e rfl sc
  have failed := (AtomCounter.decision (b e.hart) (q e.hart) (p e.hart))
  rw [← addr,and_iff_right k] at failed
  apply BitVec.eq_of_toNat_eq
  rw [v]
  split
  next live =>
    have good := of_decide_eq_true live
    have zero := mt failed.mp (fun h => h good)
    have eq : (AtomCounter.step (b e.hart) (q e.hart) (p e.hart)).2 = 0 := by bv_decide
    rw [eq]
    rfl
  next miss =>
    rw [failed.mpr (fun yes => miss (decide_eq_true yes))]
    rfl

-- The reservation query is fixed for this one zero-offset, bare
-- instruction. Unlike the history-only workload, spurious failures
-- are possible. A positive answer has the byte-level pairing proof.
theorem conditional (path : Path b slot init q m r pre)
    (port : Link b slot q p (some e) owner) (sc : e.kind = .sc)
    (fresh : r e.hart ≤ e.rank) (aligned : Sequence.aligned e.addr e.size = true)
    (s : State) {rs1 rs2 rd aq rl}
    (bus : SCBus (state init (pre ++ [e]) pre s) rs1 rs2 e.addr e.operand e.size aq rl) :
    let es := pre ++ [e]
    (storeWith (lookup q e) aq rl rs2 rs1 (width e.size) rd (state init es pre s) =
      commit rd e.result (state init es es s)) ∧
    (hit q e = true → ∃ a lr mid, Pair init pre e a lr mid) := by
  intro es
  have valueAt := outcome port sc
  constructor
  · let t := state init es pre s
    have ctx := scPortWith (lookup q e) (win := hit q e) bus rfl
    have op := executeSCWith (rd := rd) bus.wide ctx (Memory.Scalar.write t e.addr e.operand e.size)
    change storeWith (lookup q e) aq rl rs2 rs1 (width e.size) rd t =
      commit rd (if hit q e then 0 else 1)
        (if hit q e then putN t e.addr.toNat (payload e.operand e.size) (width e.size) else t) at op
    rw [← valueAt] at op
    rw [op]
    change _ = commit rd e.result (state init es (pre ++ [e]) s)
    rw [following]
    cases live : hit q e <;> simp [live] at valueAt <;>
      simp [RVWMO.advance,AtomOrder.effect,writes,value,sc,valueAt,t]
  · intro live
    have win : success e = true := by simp [success,sc,valueAt,live]
    have shape : well e = true := by
      rcases bus.wide with h|h <;> simp [well,sc,h]
    have full := path.issue port fresh shape aligned (by simp [reads,sc])
    exact pair (pre := pre) (post := []) full rfl win

end SailBridge.AtomSchedule
