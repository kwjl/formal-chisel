import LifetimeHistory
import WholeWitness
import FreeList

/-! Discharge the local ownership rules on the four-clock ADDI stream.
The actual physical allocation is the first reset free-list grant. -/
noncomputable section
namespace SailBridge.Lifetime.Witness
open Whole Whole.Witness RetireHW Retirement IntegerHW Sequence
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

theorem fromPool :
    (entry u 0 .first).dst = FreeList.filled.a.2 ∧
    tag u 0 .first = FreeList.filled.a.2 ∧
    (entry u 0 .first).src = (start pc).tags 0 ∧
    (entry u 0 .first).rhs = (start pc).tags 1 := by
  rw [FreeList.allocation.1]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem enqueue {t : Nat} {j : Lane} (h : (input u t).enq j = 1) :
    t = 0 ∧ j = .first := by
  cases j
  · change BitVec.ofBool (t == 0) = 1 at h
    by_cases eq : t = 0
    · exact ⟨eq,rfl⟩
    rw [show (t == 0) = false by simp [eq]] at h
    contradiction
  · exact False.elim ((by decide : (0#1) ≠ 1) h)
  · exact False.elim ((by decide : (0#1) ≠ 1) h)

theorem emptyAt {t : Nat} {j : Lane} {r : Row} (on : live u t j r)
    (p : Cell) : ¬reserved u t p := by
  rintro ⟨l,hs,_⟩
  obtain ⟨rfl,_⟩ := enqueue hs
  exact startEmpty _ _ _ on

theorem only {t : Nat} {p : Cell} (h : pending u t p) : p = 32 := by
  obtain ⟨j,r,_,_,_,same⟩ := h
  exact same.symm

theorem on : live u 1 .first 0 := by
  unfold live
  rw [reached _ (by decide)]
  native_decide

theorem isolated (t : Nat) (j : Lane) (r : Row) : ¬external u t j r := by
  unfold external WindowRTL.external
  simp only [RobReach.pins,input]
  have noHit (i : WindowRTL.Id) : ¬WindowRTL.hit no i := fun k => (by decide : (0#1) ≠ 1) k.1
  simp only [u,raw,noHit,or_self,not_false_eq_true]

theorem waiting : pending u 1 32 := by
  refine ⟨.first,0,on,?_,?_,rfl⟩
  · unfold Lifetime.busy
    rw [reached _ (by decide)]
    native_decide
  · have silent : (notice u 1 .first).valid = 0 ∧ (notice u 1 .second).valid = 0 ∧
        (notice u 1 .third).valid = 0 := by native_decide
    rintro (ext|x|y|z)
    · exact isolated 1 .first 0 ext
    · exact (by decide : (0#1) ≠ 1) (silent.1.symm.trans x.1)
    · exact (by decide : (0#1) ≠ 1) (silent.2.1.symm.trans y.1)
    · exact (by decide : (0#1) ≠ 1) (silent.2.2.symm.trans z.1)

theorem slotAtZero (j : Lane) (r : Row) (h : 0 = WindowRTL.address j r) :
    j = .first ∧ r = 0 := by
  cases j <;> simp [WindowRTL.address,select,Row,WindowRTL.Id] at * <;> bv_decide

theorem link (t : Nat) (bound : t ≤ 3) (j : Lane) (r : Row) (l : Lane)
    (hit : sender u t j r l) : Linked u t j r l := by
  have same : WindowRTL.result (output u t) l = unit u t (file u t) l := by cases l <;> rfl
  unfold sender WindowRTL.targets at hit
  rw [same] at hit
  have gate (x y : Bit) (h : x &&& y = 1) : y = 1 := by bv_decide
  let g := grant u t l
  let e := (u.cycle t).exec l
  have yes : g.valid = 1 :=
    gate (fromFile l e.env e.word (sources g e (file u t)) g.dst).valid _ hit.1.1
  obtain ⟨rfl,rfl⟩ := winner t bound l yes
  have sent : (grant u 1 .third).rob = 0 ∧ (grant u 1 .third).src = 0 ∧
      (grant u 1 .third).rhs = 1 := by native_decide
  obtain ⟨rfl,rfl⟩ := slotAtZero j r (sent.1.symm.trans hit.2)
  have stamp0 : stamp u .first 0 1 = 0 := by have := older on; omega
  refine ⟨on,?_,rfl,execute.2.2.1,?_,?_,?_,?_⟩
  · have on2 : live u 2 .first 0 := by
      unfold live
      rw [reached _ (by decide)]
      native_decide
    exact ((step _ _ _ _).mp on2).2
  · rw [stamp0]; exact sent.2.1
  · rw [stamp0]; exact sent.2.2
  · rw [sent.2.1]; exact fun h => (by decide : (0#7) ≠ 32) (only h)
  · rw [sent.2.2]; exact fun h => (by decide : (1#7) ≠ 32) (only h)

theorem enabled (t : Nat) (bound : t ≤ 3) (l : Lane)
    (w : (WindowRTL.writePort (output u t) l).1 = 1) : t = 1 ∧ l = .third := by
  let r := output u t
  have a := RetireHW.writes r.x.alu r.y.alu r.z.alu l
  have same : select l r.x.alu r.y.alu r.z.alu = (unit u t (file u t) l).alu := by
    cases l <;> rfl
  have v := (a.1.mp w).1
  rw [same] at v
  have gate (x y : Bit) (h : x &&& y = 1) : y = 1 := by bv_decide
  let g := grant u t l
  let e := (u.cycle t).exec l
  exact winner t bound l (gate (fromFile l e.env e.word (sources g e (file u t)) g.dst).valid _ v)

theorem valid : Valid u 4 := by
  intro t lt
  refine ⟨⟨?_,?_⟩,?_,?_,link t (by omega),?_,?_,?_⟩
  · intro j k x y _
    exact (enqueue x).2.trans (enqueue y).2.symm
  · exact fun _ _ h => emptyAt h _
  · intro j r new live
    exact emptyAt live _ ⟨j,new.1,rfl⟩
  · exact fun _ _ h => ⟨emptyAt h _,emptyAt h _⟩
  · exact fun j r h => False.elim (isolated t j r h)
  · have belongs (l : Lane) (w : (WindowRTL.writePort (output u t) l).1 = 1) :
        pending u t (WindowRTL.writePort (output u t) l).2.1 := by
      obtain ⟨rfl,x⟩ := writer t (by omega) l w
      rw [x]; exact waiting
    intro w hw
    simp only [ports,Whole.writes,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl
    · exact fun h => False.elim ((by decide : (0#1) ≠ 1) h)
    · exact belongs .first
    · exact belongs .second
    · exact belongs .third
    · exact fun h => False.elim ((by decide : (0#1) ≠ 1) h)
  · intro l w
    obtain ⟨rfl,rfl⟩ := enabled t (by omega) l w
    intro p mem
    change p ∈ ([(0,0,0)] : List Retirement.Port) at mem
    rw [List.mem_singleton] at mem
    subst p
    exact fun h => False.elim ((by decide : (0#1) ≠ 1) h)

end SailBridge.Lifetime.Witness

noncomputable section
namespace SailBridge.Lifetime.Witness
open Whole Whole.Witness RetireHW Retirement IntegerHW Sequence
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

theorem decode : Lifetime.Decode [op] u (start pc) 3 .first := by
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · change Mixed.legal 0x00100093
    simp only [Mixed.legal,IntegerHW.valid,validI,validW]
    decide
  · change (32#7) < 100
    decide
  · rw [allocatedAtZero]; exact fromPool.2.2.1
  · rw [allocatedAtZero]; exact fromPool.2.2.2

theorem aligned : alignedCode [op] u 0 (start pc) (frames 4) := by
  have idle (t n : Nat) (ht : t < 3)
      (next : alignedCode [op] u (t+1) (start pc) (frames n)) :
      alignedCode [op] u t (start pc) (frames (n+1)) := by
    obtain ⟨f,s,d⟩ := retired t (by omega)
    rw [if_neg (Nat.ne_of_lt ht)] at f
    rw [frames]
    simp only [alignedCode,Whole.fire,after,f,s,d,show (0 : Bit) ≠ 1 by decide,if_false,
      false_implies,true_and]
    refine ⟨?_,next⟩
    rintro r ⟨j,_,bad⟩
    have small : r.zeroExtend 7 ≠ (32#7) := by bv_decide
    exact small bad.symm
  apply idle 0 3 (by decide)
  apply idle 1 2 (by decide)
  apply idle 2 1 (by decide)
  obtain ⟨_,s,d⟩ := retired 3 (by decide)
  simp only [frames,alignedCode,Whole.fire,after,show (slot (rob u 3) .first).2 = 1 from visible,
    s,d,show (0 : Bit) ≠ 1 by decide,if_false,if_true,false_implies,true_implies,true_and,and_true]
  refine ⟨decode,?_⟩
  rintro r ⟨j,bad,_⟩
  exact (by decide : (3 : Nat) ≠ 0) (enqueue bad).1

theorem sail :
    let out := scan u 0 (start pc) (frames 4)
    let init := setupState (boot u pc)
    out.events.map RVFI.Event.order = [0] ∧
      ∃ last z, Sequence.run [op] 1 init = .ok () z ∧ StateOK last z ∧
        z.mem = init.mem ∧ last.pc = pc + 4 ∧ last.reg 1 = 1 ∧
        ∀ r, file u 4 (out.cursor.tags r) = last.reg r := by
  obtain ⟨len,order,step⟩ := Lifetime.refines valid aligned rfl
  rw [← len,Whole.Witness.count] at order step
  obtain ⟨last,z,ran,state,mem,ip,regs⟩ := step
  refine ⟨order,last,z,ran,state,mem,?_,?_,regs⟩
  · rw [← ip,finalCursor]
    rfl
  · rw [← regs 1,finalCursor]
    exact resultValue 4 (by decide) (by decide)

end SailBridge.Lifetime.Witness

noncomputable section
namespace SailBridge.Lifetime.Witness
open Whole Whole.Witness RetireHW Retirement IntegerHW Sequence
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

-- Disturb only the flush pin entering the ALU result register. Its
-- write still reaches p32. The ROB cannot claim it as a completion.
def flushed : Stream :=
  {u with cycle := fun t =>
    let x := u.cycle t
    {x with ctrl := {x.ctrl with flush := BitVec.ofBool (t == 0)}}}

theorem silent (s : Nat) (hs : s < 2) (l : Lane) :
    (notice flushed (s+1) l).valid ≠ 1 := by
  cases s with
  | zero =>
    have low : (notice flushed 1 .first).valid = 0 ∧
        (notice flushed 1 .second).valid = 0 ∧ (notice flushed 1 .third).valid = 0 := by
      native_decide
    intro h
    have never : (0#1) ≠ 1 := by decide
    cases l
    · exact never (low.1.symm.trans h)
    · exact never (low.2.1.symm.trans h)
    · exact never (low.2.2.symm.trans h)
  | succ s =>
    have eq : s = 0 := by omega
    subst s
    apply killed
    left
    cases l <;> rfl

theorem cancelledWrite :
    (grant flushed 1 .third).valid = 1 ∧ file flushed 2 32 = 1 ∧
    (notice flushed 2 .third).valid = 0 ∧
    ∀ t, t ≤ 3 → ∀ j, ¬Whole.fire flushed t j := by
  refine ⟨?_,?_,?_,?_⟩
  · native_decide
  · native_decide
  · native_decide
  intro t ht j visible
  have seen := (classify visible).2.2.2 rfl rfl
  rcases seen with ⟨s,_,_,ext⟩|⟨s,l,_,hi,active⟩
  · unfold foreign WindowRTL.external at ext
    simp only [RobReach.pins,input] at ext
    have noHit (i : WindowRTL.Id) : ¬WindowRTL.hit no i := fun k => (by decide : (0#1) ≠ 1) k.1
    simp only [flushed,u,raw,noHit,or_self] at ext
  · exact silent s (by omega) l ((WindowRTL.delivered _ _ _).1.mpr active).1

end SailBridge.Lifetime.Witness
