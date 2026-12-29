import Execution

/-! A retirement interface for transitions with arbitrary stalls.
    One edge may be quiet or emit one event. Multiple retirement lanes
    must be linearized in program order before instantiating this theorem. -/
noncomputable section
namespace SailBridge.Sequence
open RVFI LeanRV64D LeanRV64D.Functions

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

abbrev Edge (σ : Type) := σ → Option Event → σ → Prop

inductive Path {σ : Type} (edge : Edge σ) : σ → List Event → σ → Prop
  | stop (u) : Path edge u [] u
  | idle {u v z es} : edge u none v → Path edge v es z → Path edge u es z
  | event {u v z es e} : edge u (some e) v → Path edge v es z → Path edge u (e :: es) z

-- These are per-transition obligations only. There is no premise about
-- a matching Sail trace, a future retirement or an execution of Sail.
structure LocalMap {σ : Type} (edge : Edge σ) (program : Image) where
  relates : σ → Machine → Prop
  idle : ∀ {u v m}, edge u none v → relates u m → relates v m
  retire : ∀ {u v m e}, edge u (some e) v → relates u m →
    lookup program m.pc = some e.insn ∧ matchesEffect m e (effect m e) = true ∧
    relates v (advance m e)

section
variable {σ : Type} {edge : Edge σ} {program : Image} {alu : ALU}

theorem Path.project (map : LocalMap edge program)
    {u v : σ} {es : List Event} (path : Path edge u es v) {m : Machine}
    (start : map.relates u m) :
    fetched program es = true ∧ checks m es = true ∧ map.relates v (es.foldl advance m) := by
  induction path generalizing m with
  | stop => exact ⟨rfl,rfl,start⟩
  | idle h _ ih => exact ih (map.idle h start)
  | event h _ ih =>
    obtain ⟨atPC, check, next⟩ := map.retire h start
    obtain ⟨tailImage, tailCheck, rel⟩ := ih next
    refine ⟨?_, Bool.and_eq_true_iff.mpr ⟨check, tailCheck⟩, rel⟩
    simp only [fetched, List.all_cons, pc_matches check, atPC, beq_self_eq_true,
      Bool.true_and] at tailImage ⊢
    exact tailImage

theorem Path.simulates (ok : Correct alu) (image : DecodedImage program)
    (map : LocalMap edge program) {u v : σ} {es : List Event}
    (path : Path edge u es v) {m : Machine} {s : State}
    (related : map.relates u m) (start : StateOK m s) (mem : MemoryReady m s es) :
    ∃ z, Execution alu program m s es z ∧ run program es.length s = .ok () z ∧
      StateOK (es.foldl advance m) z ∧ map.relates v (es.foldl advance m) := by
  obtain ⟨fetch, check, final⟩ := path.project map related
  obtain ⟨z, history, ran, out⟩ := execute_trace ok image es m s start fetch check mem
  exact ⟨z, history, ran, out, final⟩

def pureWord (w : BitVec 32) : Bool :=
  match decode w with
  | .ld | .st | .bad => false
  | _ => true

theorem pure_ready {es : List Event} (pureWords : es.all (fun e => pureWord e.insn) = true)
    (m : Machine) (s : State) : MemoryReady m s es := by
  induction es generalizing m s with
  | nil => exact True.intro
  | cons e es ih =>
    obtain ⟨word, rest⟩ := Bool.and_eq_true_iff.mp pureWords
    have pureE : NoMemory m e := by
      unfold NoMemory effect
      change pureWord e.insn = true at word
      cases op : decode e.insn <;> first | exact True.intro | skip
      case bne =>
        simp only [predict]
        by_cases h : (x m e != y m e) = true
        · rw [if_pos h]; trivial
        · rw [if_neg h]; trivial
      all_goals unfold pureWord at word; rw [op] at word; contradiction
    obtain ⟨t, stage⟩ := pure_stage m e s pureE
    exact ⟨t, stage, ih rest _ _⟩

-- A non-vacuous instance of the local contract. The program increments
-- x1 with x2=1 and loops on an independently encoded BNE. Its update and
-- event data come from the supplied ALU, including overflow. This small
-- transition system exercises the emitted datapath, not a tile pipeline.
end

namespace Loop
variable {alu : ALU}

def program : Image := [0x002080b3, 0xfe011ee3]

structure Counter where
  branch : Bool
  value : BitVec 64
  order : Nat

def view (q : Counter) : Machine :=
  ⟨if q.branch then 0x80000004 else 0x80000000,
   fun r => if r = 1 then q.value else if r = 2 then 1 else 0, fun _ => 0⟩

def event (alu : ALU) (q : Counter) : Event :=
  if q.branch then ⟨q.order,0x80000004,0xfe011ee3,0,0,0,0,0,0,0⟩
  else ⟨q.order,0x80000000,0x002080b3,1,alu 1 0 1 q.value,0,0,0,0,0⟩

def tick (alu : ALU) (q : Counter) : Counter :=
  ⟨!q.branch, if q.branch then q.value else alu 1 0 1 q.value, q.order + 1⟩

inductive edge (alu : ALU) : Edge Counter
  | stall (q) : edge alu q none q
  | fire (q) : edge alu q (some (event alu q)) (tick alu q)

private theorem projection (q : Counter) (ok : Correct alu) :
    lookup Loop.program (view q).pc = some (event alu q).insn ∧
    matchesEffect (view q) (event alu q) (effect (view q) (event alu q)) = true ∧
    advance (view q) (event alu q) = view (tick alu q) := by
  obtain ⟨b, v, n⟩ := q
  cases b <;> simp only [event, view, tick, Bool.false_eq_true, if_false,
    if_true, Bool.not_false, Bool.not_true, ok.add, advance, effect,
    show decode 0x002080b3 = .add by decide, show decode 0xfe011ee3 = .bne by decide,
    predict, x, y, matchesEffect, visible, decide_eq_true_eq, true_or]
  all_goals simp only [Machine.mk.injEq]
  · refine ⟨by decide, ?_, by decide, ?_, True.intro⟩
    · simp only [show (0x002080b3 : BitVec 32).extractLsb' 7 5 = 1 by decide,
        show (0x002080b3 : BitVec 32).extractLsb' 15 5 = 1 by decide,
        show (0x002080b3 : BitVec 32).extractLsb' 20 5 = 2 by decide]
      rfl
    · funext r
      by_cases h : r = 1
      · subst r; rfl
      rw [if_neg (fun h' => h h'.2.symm), if_neg h, if_neg h]
  · simp only [show (0xfe011ee3 : BitVec 32).extractLsb' 15 5 = 2 by decide,
        show (0xfe011ee3 : BitVec 32).extractLsb' 20 5 = 0 by decide,
        show (2 : BitVec 5) = 1 ↔ False by decide,
        show (0 : BitVec 5) = 1 ↔ False by decide,
        show (0 : BitVec 5) = 2 ↔ False by decide,
        if_true, if_false, show ((1 : BitVec 64) != 0) = true by decide, branch]
    refine ⟨by decide, by decide, by decide, ?_, True.intro⟩
    funext r
    rw [if_neg (fun h => h.1 h.2.symm)]

def mapping (ok : Correct alu) : LocalMap (edge alu) Loop.program where
  relates u m := m = view u
  idle h r := by cases h; exact r
  retire h r := by cases h; subst_vars; exact projection _ ok

theorem decoded : DecodedImage Loop.program := by sail_image Loop.program

theorem any_path (ok : Correct alu) {u v : Counter} {es : List Event}
    (path : Path (edge alu) u es v) :
    ∃ z, Execution alu Loop.program (view u) (setupState (view u)) es z ∧
      run Loop.program es.length (setupState (view u)) = .ok () z ∧ StateOK (view v) z := by
  have pureWords : es.all (fun e => pureWord e.insn) = true := by
    induction path with
    | stop => rfl
    | idle _ _ ih => exact ih
    | event h _ ih =>
      refine Bool.and_eq_true_iff.mpr ⟨?_, ih⟩
      cases h
      simp only [event]
      split
      · exact (by decide : pureWord 0xfe011ee3 = true)
      · exact (by decide : pureWord 0x002080b3 = true)
  obtain ⟨z, trace, ran, final, rel⟩ := path.simulates ok decoded (mapping ok)
    (m := view u) rfl (setupState_ok _ rfl) (pure_ready pureWords _ _)
  change es.foldl advance (view u) = view v at rel
  exact ⟨z, trace, ran, rel ▸ final⟩

theorem arbitrary_length (ok : Correct alu) (q : Counter) (n : Nat) :
    ∃ es v z, es.length = n ∧ Path (edge alu) q es v ∧
      Execution alu Loop.program (view q) (setupState (view q)) es z ∧
      run Loop.program n (setupState (view q)) = .ok () z ∧ StateOK (view v) z := by
  have possible : ∃ es : List Event, ∃ v, es.length = n ∧ Path (edge alu) q es v := by
    induction n generalizing q with
    | zero => exact ⟨[],q,rfl,.stop q⟩
    | succ n ih =>
      obtain ⟨es,v,len,path⟩ := ih (tick alu q)
      exact ⟨event alu q :: es, v, by simp [len], .event (.fire q) path⟩
  obtain ⟨es,v,len,path⟩ := possible
  obtain ⟨z,history,ran,last⟩ := any_path ok path
  exact ⟨es,v,z,len,path,history,len ▸ ran,last⟩

end Loop
end SailBridge.Sequence
