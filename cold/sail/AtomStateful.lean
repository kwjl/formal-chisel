import AtomWitness
import SailAtomRoute

/-! Give each generated SC the reservation computed from its issuing
hart and its preceding global history. The zero-offset address is fixed
by the decoded instruction and bare translation. No fixed answer at the
same physical location is assumed across instruction boundaries. -/
noncomputable section
namespace SailBridge.AtomTrace
open LeanRV64D LeanRV64D.Functions Memory Memory.Scalar SailAtom AtomOrder
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

-- Query at one SC. SCBus and scPortWith prove that this instruction's
-- only lookup is for e.addr. The history includes every prior SC, even
-- one that did not write any byte.
def query (e : Event) (pre : List Event) : Probe := fun {_} _ => held e pre.reverse

def Stateful (es : List Event) :=
  ∀ pre e post, es = pre ++ e :: post → e.kind = .sc → ∀ s,
    let t := state zero es pre s
    Enabled t → SCBus t x5 x11 e.addr e.operand e.size false false →
    (ext_decode (insn e) >>= executeWith (query e pre)) t =
      commit x12 e.result (state zero es (pre ++ [e]) s)

theorem stateful {es} (ok : verify es = true) : Stateful es := by
  intro pre e post cut k s t en bus
  have statusAt := (witness ok).reservation pre e post cut k
  have shape := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2) e (by rw [cut]; simp)
  have size := beq_iff_eq.mp (Bool.and_eq_true_iff.mp shape).1
  have ctx := scPortWith (query e pre) (win := held e pre.reverse) bus rfl
  have wr := Memory.Scalar.write t e.addr e.operand e.size
  have action := executeSCWith (rd := x12) bus.wide ctx wr
  change storeWith (query e pre) false false x11 x5 (width e.size) x12 t =
    commit x12 (if held e pre.reverse then 0 else 1)
      (if held e pre.reverse then putN t e.addr.toNat (payload e.operand e.size) (width e.size) else t) at action
  rw [← statusAt] at action
  have eight : width e.size = 8 := by rw [size]; rfl
  unfold insn
  rw [k,scWithD (query e pre) bus.profile en,← eight,action,following]
  cases win : held e pre.reverse <;> simp [win] at statusAt <;>
    simp [RVWMO.advance,AtomOrder.effect,writes,value,k,statusAt,t]

-- The reservation cannot survive a second SC, even if the first failed.
theorem consumed {e f : Event} (pre : List Event) (same : e.hart = f.hart) (sc : f.kind = .sc) :
    held e (pre ++ [f]).reverse = false := by
  simp [held,paired,breaks,sc,same]

theorem dynamic {image p q} (ok : audit image p q = true) :
    ∃ es, collect image p q = some es ∧ (global es).Perm es ∧
      Witness (global es) ∧ Stateful (global es) := by
  unfold audit at ok
  split at ok
  next es h => exact ⟨es,h,List.mergeSort_perm _ _,witness ok,stateful ok⟩
  next => contradiction

end SailBridge.AtomTrace
