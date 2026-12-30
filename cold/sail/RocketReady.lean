import RocketProgress
import CoupledWitness

/-! Construct a complete service trajectory. For every S2 address the
environment returns the immutable instruction when supported. The
available integer-path resources make the ID hazard mux select run. -/
noncomputable section
namespace SailBridge.RocketLive
open IntegerHW RetireHW Reach Connected Advance Coupled
set_option maxRecDepth 30000
set_option maxHeartbeats 9000000

-- The environment supplies the prediction. Responses refer to each
-- actual pre-edge S2 address, including speculative and replayed ones.
open Classical in
def hit (prog : Sequence.Image) (addr : PC) (prediction : BitVec 39) : Advance.Pins :=
  if h : mapped prog addr then
    ⟨1,h.2.choose,0,0,0,0,prediction,0,0,0,0,0,0,0⟩
  else ⟨0,0,0,0,0,0,prediction,0,0,0,0,0,0,0⟩

def applyROM (w : Env) (prog : Sequence.Image) (s : Nat → Snapshot) : Env :=
  let source := fun t => hit prog (s t).front.f.b (w.frontend.input t).prediction
  { w with
    external := fun t => { w.external t with stall := 0 }
    frontend := { w.frontend with input := source } }

def history (w : Env) (prog : Sequence.Image) : Nat → Snapshot
  | 0 => atTick w 0
  | n+1 =>
    let s := history w prog n
    Coupled.step (applyROM w prog (fun _ => s)) s n

def system (w : Env) (prog : Sequence.Image) := applyROM w prog (history w prog)

theorem fixed (w : Env) (prog : Sequence.Image) (n : Nat) :
    atTick (system w prog) n = history w prog n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [atTick,ih]; rfl

def ordinary (w : Env) :=
  (w.external 0).mreplay = 0 ∧ ∀ n, externalOK (w.external n)

theorem profile {w : Env} (h : ordinary w) (prog : Sequence.Image) :
    Profile (system w prog) prog := by
  refine ⟨h.1,fun n => h.2 n,?_,?_⟩
  · intro n _ _
    simp only [system,applyROM,hit]
    split <;> simp
  · intro n _ _ valid
    rw [fixed] at *
    simp only [system,applyROM,hit] at valid ⊢
    split
    · rename_i m
      exact ⟨m.1,m.2.choose_spec⟩
    · rename_i bad
      simp [bad] at valid

theorem served (w : Env) (prog : Sequence.Image) (t : Nat)
    (yes : mapped prog (cursor (tile (system w prog)) t)) :
    let u := system w prog
    service (state (tile u) u.frontend t) (clock (tile u) u.frontend t)
      (cursor (tile u) t) := by
  intro u _ _ addr
  rw [Coupled.front,fixed] at addr
  change (hit prog (history w prog t).front.f.b (w.frontend.input t).prediction).valid = 1
  have m : mapped prog (history w prog t).front.f.b := addr.symm ▸ yes
  rw [hit,dif_pos m]

-- Validate the chosen stall value against the independently translated
-- hazard cone, on every edge of this same feedback trajectory.
theorem running {w : Env} (h : ordinary w) (prog : Sequence.Image)
    (side : Nat → PipeRTL.Side) (units : ∀ n, available (side n)) :
    Running (tile (system w prog)) (system w prog).frontend prog := by
  have guide := Coupled.boundary (profile h prog)
  refine ⟨guide,⟨side,units,?_⟩,served w prog⟩
  intro n
  rw [issue (close guide) units n,drives]
  rfl

-- Pick the first k retirements in the actual execution. The bound
-- includes the fixed offset between ID and the physical register file.
theorem completion {d : Design} {e : Frontend} {prog : Sequence.Image}
    (h : Running d e prog) (k : Nat) (code : region prog d.base k) :
    ∃ n, n + 3 ≤ 5*k + 3 ∧ count d.seed (bus d) 0 n = k := by
  rw [← (Connected.waiting (close h.boundary)).2] at code
  obtain ⟨n,le,eq⟩ := prefixCount h k 0 code
  exact ⟨n,by omega,eq⟩

theorem executes {w : Env} (h : ordinary w) (prog : Sequence.Image)
    (side : Nat → PipeRTL.Side) (units : ∀ n, available (side n))
    (k : Nat) (code : region prog (restart w.frontend.boot.vector) k) :
    let u := system w prog
    let m : Sequence.Machine := {Sequence.reset with
      pc := (restart w.frontend.boot.vector).signExtend 64
      reg := Retirement.RocketOperands.read w.file}
    ∃ n z last, n + 3 ≤ 5*k + 3 ∧ count w.seed (bus (tile u)) 0 n = k ∧
      Sequence.run prog k (Sequence.setupState m) = .ok () z ∧ Sequence.StateOK last z ∧
      ∀ r, Retirement.RocketOperands.read (atTick u (n+3)).core.rf r = last.reg r := by
  obtain ⟨n,bound,rank⟩ := completion (running h prog side units) k code
  have run := Coupled.refines (profile h prog) n
  change count (system w prog).seed (bus (tile (system w prog))) 0 n = k at rank
  rw [rank] at run
  obtain ⟨z,last,work,state,same⟩ := run
  exact ⟨n,z,last,bound,rank,work,state,same⟩

namespace Example
open Coupled.Witness

def ports : PipeRTL.Side := ⟨1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0x1028⟩

theorem twoWords : region program (restart stream.frontend.boot.vector) 2 := by
  refine ⟨⟨by decide,0x00100093,by decide,?_⟩,⟨by decide,0x001080b3,by decide,?_⟩,trivial⟩
  all_goals
    simp only [wordOK,Mixed.legal,IntegerHW.valid,validI,validW]
    decide

-- The delayed responses in the older witness have been replaced by
-- S2 service at the pre-edge PC. Both paths reach the same x1.
theorem two :
    let u := system stream program
    ∃ n, n + 3 ≤ 13 ∧ count stream.seed (Connected.bus (tile u)) 0 n = 2 ∧
      Retirement.RocketOperands.read (atTick u (n+3)).core.rf 1 = 2 := by
  have ext : ordinary stream := ⟨environment.first,environment.channels⟩
  have avail : available ports := by unfold available ports; decide
  obtain ⟨n,z,last,le,count,ran,good,all⟩ := executes ext program (fun _ => ports) (fun _ => avail) 2 twoWords
  obtain ⟨z',last',ran',good',reg,_⟩ := Coupled.Witness.result
  have same := ran.symm.trans ran'
  injection same with _ eq
  subst z'
  have agree : last.reg 1 = last'.reg 1 :=
    Option.some.inj ((good.regs 1).symm.trans (good'.regs 1))
  exact ⟨n,le,count,(all 1).trans (agree.trans reg)⟩

end Example
end SailBridge.RocketLive
