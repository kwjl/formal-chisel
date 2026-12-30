import CoupledSail
import PipeRTLHazard

/-! The translated Rocket scoreboard, ID stall equation and pending
S2 fetch under the ordinary uncompressed integer profile. -/
noncomputable section
namespace SailBridge.RocketLive
open Reach IntegerHW RetireHW Connected PipeRTL
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

-- Scalar ALU decode and no other long-latency units in flight. The
-- dependency bits, instruction words and register numbers remain free.
def available (s : PipeRTL.Side) :=
   s.other = 0 ∧ s.idcsr = 0 ∧ s.xdiv = 0 ∧ s.xwfd = 0 ∧
   s.mul = 0 ∧ s.mdiv = 0 ∧ s.mvec = 0 ∧ s.mwfd = 0 ∧
   s.wdiv = 0 ∧ s.wvec = 0 ∧ s.wwfd = 0 ∧ s.extra = 0x1028

theorem clearScore (r : Registers) (i : Input) (s : PipeRTL.Side)
    (empty : r.score = 0) (ok : Reach.good r.pipe) (units : available s) :
    (wbPins r i s).2.2.2.2 = 0 := by
  simp only [Reach.good,normal,plainX,plainM,integer,available,wbPins,scorePins,PipeRTLViews.write,
    B,W,Bit] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem ready (r : Registers) (i : Input) (s : PipeRTL.Side)
    (empty : r.score = 0) (ok : Reach.good r.pipe) (units : available s) :
    (hazards r i s).1 = 0 := by
  simp only [Reach.good,normal,plainX,plainM,integer,available,hazards,PipeRTLViews.decode,
    B,W,Bit,a,b,d] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

-- Fold the register update from reset independently of the instruction
-- stream. In particular the stall condition has no free scoreboard input.
def score (d : Design) (side : Nat → PipeRTL.Side) : Nat → W
  | 0 => 0
  | n+1 =>
    let r : Registers := ⟨pipe d n,score d side n,0⟩
    (wbPins r (bus d n) (side n)).2.2.2.2

def interlockAt (d : Design) (side : Nat → PipeRTL.Side) (n : Nat) :=
  (hazards ⟨pipe d n,score d side n,0⟩ (bus d n) (side n)).1

variable {d : Design} {prog : Sequence.Image} {side : Nat → PipeRTL.Side}

theorem idleScore (h : Inputs d prog) (devices : ∀ n, available (side n)) (n : Nat) :
    score d side n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact clearScore ⟨pipe d n,score d side n,0⟩ _ _ ih (preserved h n) (devices n)

theorem issue (h : Inputs d prog) (devices : ∀ n, available (side n)) (n : Nat) :
    interlockAt d side n = 0 :=
  ready ⟨pipe d n,score d side n,0⟩ _ _ (idleScore h devices n) (preserved h n) (devices n)

open Advance

-- A hit is required only at the demanded PC on an enabled S2 lookup.
def service (a : Hardware) (k : Clock) (pc : PC) :=
  a.f.second = 1 → a.f.enabled = 1 → a.f.b = pc → k.pins.valid = 1

-- Without a response, the currently demanded address must be in
-- the retry or S1 state. The retry bit clears. S1 moves to S2.
theorem moves (a : Hardware) (k : Clock) (pc : PC)
    (pending : owed a.f a.q pc) (no : k.req.1 ≠ 1)
    (serve : service a k pc) (silent : (offered a k 0).valid ≠ 1) :
    a.f.second = 0 ∧ (edge a k 0).f.retry = 0 ∧
      (a.f.retry = 0 → (edge a k 0).f.second = 1) := by
  rcases pending with ⟨yes,_⟩ | ⟨free,watch⟩
  · simp [offered,present,yes] at silent
  have v : a.q.v0 ≠ 1 := by rw [free.1]; decide
  rw [offered,present,if_neg v] at silent
  simp only [service,Advance.waiting,Advance.edge,Advance.source,fetch,AdvanceViews.front,Advance.empty,mask,Bit] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

end SailBridge.RocketLive
