import ProvenanceHistory
import LifetimeWitness

/-! One visible ADDI, plus a separate simultaneous three-return run. -/
namespace SailBridge.Provenance.Witness
open Whole Whole.Witness Lifetime RetireHW Retirement IntegerHW Sequence
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

def alloc : Clock := ⟨FreeList.empty,fun t => if t = 0 then {x := 1} else {}⟩

theorem quiet (t : Nat) (lt : t < 4) (p : Cell) : ¬back alloc t p := by
  have no : ∀ k : Fin 4, returned (pool alloc k) (alloc.bus k) = 0 := by native_decide
  have zero : returned (pool alloc t) (alloc.bus t) = 0 := no ⟨t,lt⟩
  simp [back,zero,has]

theorem inputs : Inputs alloc u 4 := by
  refine ⟨fun t lt p h => False.elim (quiet t lt p h),?_,?_⟩
  · intro t _ j en
    obtain ⟨rfl,rfl⟩ := Lifetime.Witness.enqueue en
    have grant : (pool alloc 0).a = (1,32) := by native_decide
    exact ⟨rfl,show offers (pool alloc 0).a 32 from by rw [grant]; exact ⟨rfl,rfl⟩⟩
  · intro t lt
    have h := Lifetime.Witness.valid t lt
    exact ⟨h.vacant,h.issue,h.route,h.producer,h.exclusive⟩

theorem image : program alloc [op] u 0 (start pc) (frames 4) := by
  have ret (t : Nat) (lt : t < 4) (c : Cursor) : Returns alloc u t c :=
    fun p h => False.elim (quiet t lt p h)
  have idle (t n : Nat) (ht : t < 3)
      (next : program alloc [op] u (t+1) (start pc) (frames n)) :
      program alloc [op] u t (start pc) (frames (n+1)) := by
    obtain ⟨f,s,d⟩ := retired t (by omega)
    rw [if_neg (Nat.ne_of_lt ht)] at f
    rw [frames]
    simp only [program,Whole.fire,after,f,s,d,show (0 : Bit) ≠ 1 by decide,if_false,
      false_implies,true_and]
    refine ⟨⟨?_,ret _ (by omega) _⟩,next⟩
    intro j en p use
    obtain ⟨rfl,rfl⟩ := Lifetime.Witness.enqueue en
    rcases use with a|b
    · exact .inl ⟨0,Lifetime.Witness.fromPool.2.2.1.symm.trans a⟩
    · exact .inl ⟨1,Lifetime.Witness.fromPool.2.2.2.symm.trans b⟩
  apply idle 0 3 (by decide)
  apply idle 1 2 (by decide)
  apply idle 2 1 (by decide)
  obtain ⟨_,s,d⟩ := retired 3 (by decide)
  simp only [frames,program,Whole.fire,after,show (slot (rob u 3) .first).2 = 1 from visible,
    s,d,show (0 : Bit) ≠ 1 by decide,if_false,if_true,false_implies,true_implies,true_and,and_true]
  have v := Lifetime.Witness.decode
  refine ⟨⟨v.pc,v.fetch,v.legal,v.reg,v.int,v.plain,v.plainI,v.left,v.right⟩,
    ?_,ret 3 (by decide) _⟩
  intro j en
  exact False.elim ((by decide : (3 : Nat) ≠ 0) (Lifetime.Witness.enqueue en).1)

theorem sail :
    let out := scan u 0 (start pc) (frames 4)
    let init := setupState (boot u pc)
    out.events.map RVFI.Event.order = [0] ∧
      ∃ last z, Sequence.run [op] 1 init = .ok () z ∧ StateOK last z ∧
        z.mem = init.mem ∧ last.pc = pc + 4 ∧ last.reg 1 = 1 ∧
        ∀ r, file u 4 (out.cursor.tags r) = last.reg r := by
  obtain ⟨len,order,step⟩ := Provenance.refines inputs image rfl
  rw [← len,Whole.Witness.count] at order step
  obtain ⟨last,z,ran,state,mem,ip,regs⟩ := step
  refine ⟨order,last,z,ran,state,mem,?_,?_,regs⟩
  · rw [← ip,finalCursor]
    rfl
  · rw [← regs 1,finalCursor]
    exact resultValue 4 (by decide) (by decide)

def three : Clock := ⟨FreeList.empty,fun t => match t with
  | 0 => {x := 1,y := 1,z := 1}
  | 1 => {giveA := (1,32),giveB := (1,33),giveC := (1,34)}
  | 3 => {x := 1,y := 1,z := 1}
  | _ => {}⟩

theorem delayedReuse :
    (pool three 0).a = (1,32) ∧ (pool three 0).b = (1,33) ∧ (pool three 0).c = (1,34) ∧
    returned (pool three 1) (three.bus 1) = 0 ∧
    returned (pool three 2) (three.bus 2) = 0x700000000 ∧
    (pool three 3).a = (1,35) ∧ (pool three 3).b = (1,36) ∧ (pool three 3).c = (1,37) ∧
    (pool three 4).a = (1,32) ∧ (pool three 4).b = (1,33) ∧ (pool three 4).c = (1,34) := by
  native_decide

end SailBridge.Provenance.Witness
