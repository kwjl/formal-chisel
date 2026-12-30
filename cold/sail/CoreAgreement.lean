import BoomReach
import ReachOperands

/-! Compare physical registers after replaying the same instruction stream
with two different schedules. No hypothesis about which values retired. -/
noncomputable section
namespace SailBridge.Reach
open IntegerHW RetireHW Sequence Retirement.BoomReach Retirement.RocketOperands
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

-- Compress bubbles only. The BOOM lane and ambient controls can be chosen
-- independently of the Rocket stream at every accepted instruction.
def schedule (u : Stream) (choose : Nat → Lane × BoomExtra) (t : Nat) : Nat → List Issue
  | 0 => []
  | k+1 =>
    let tail := schedule u choose (t+1) k
    if (u t).valid = 1 then ⟨(u t).insn,(choose t).1,(choose t).2⟩ :: tail else tail

theorem scheduled (seed : Pipe) (u : Stream) (init : normal seed) (clean : ∀ t, regular (u t))
    (choose : Nat → Lane × BoomExtra) (prog : Image) (pc : Data) (t n : Nat)
    (words : fetches prog u t n pc) :
    programAt prog pc (schedule u choose t n) ∧
    (schedule u choose t n).length = count seed u t n := by
  induction n generalizing pc t with
  | zero => exact ⟨trivial,rfl⟩
  | succ n ih =>
    rw [fetches] at words
    rw [schedule,count,throughput seed u init (fun k => (clean k).1)]
    by_cases valid : (u t).valid = 1
    · rw [if_pos valid] at words
      obtain ⟨rest,len⟩ := ih _ _ words.2.2
      simp only [if_pos valid,List.length_cons,len]
      exact ⟨⟨words.2.1,(clean t).2.2.2 valid,rest⟩,trivial⟩
    · rw [if_neg valid] at words
      simp only [if_neg valid]
      exact ih _ _ words

theorem filesAgree (seed : Pipe) (u : Stream) (init : cold seed) (clean : ∀ t, regular (u t))
    (choose : Nat → Lane × BoomExtra) (f : File) (old : Nat → Pending)
    (prog : Image) (pc : Data) (n : Nat) (words : fetches prog u 0 n pc) :
    let v := connected seed u f old
    let m : Machine := {reset with pc := pc, reg := Retirement.RocketOperands.read f}
    let boom := runFile (initial m) (schedule u choose 0 n)
    ∀ r, boom.rf (boom.map r) = Retirement.RocketOperands.read (fileAt seed v f (n+3)) r := by
  let v := connected seed u f old
  let m : Machine := {reset with pc := pc, reg := Retirement.RocketOperands.read f}
  obtain ⟨code,len⟩ := scheduled seed u init.1 clean choose prog pc 0 n words
  have same : count seed u 0 n = count seed v 0 n := by
    suffices ∀ t k, count seed u t k = count seed v t k from this 0 n
    intro t k
    induction k generalizing t with
    | zero => rfl
    | succ k ih =>
      rw [count,count,ih,throughput seed u init.1 (fun j => (clean j).1),
        throughput seed v init.1 (fun j => (clean j).1)]
      rfl
  rw [same] at len
  obtain ⟨_,_,_,_,z,last,ran,state,boom⟩ :=
    Retirement.BoomReach.refines prog m (by rfl) (fun _ => 0) _ code
  obtain ⟨z',last',ran',state',rocket⟩ := generated seed u init clean f old prog n pc words
  rw [len] at ran
  have common : z = z' := by
    have e := ran.symm.trans ran'
    cases e
    rfl
  subst z'
  intro _ _ _ r
  exact (boom r).trans ((Option.some.inj ((state.regs r).symm.trans (state'.regs r))).trans
    (rocket r).symm)

theorem overlapAgreement (choose : Nat → Lane × BoomExtra) (f : File) (old : Nat → Pending) :
    let v := connected Overlap.emptyPipe Overlap.inputs f old
    let m : Machine := {reset with pc := 0x80000000, reg := Retirement.RocketOperands.read f}
    let boom := runFile (initial m) (schedule Overlap.inputs choose 0 3)
    ∀ r, boom.rf (boom.map r) =
      Retirement.RocketOperands.read (fileAt Overlap.emptyPipe v f 6) r :=
  filesAgree Overlap.emptyPipe Overlap.inputs (by simp [cold,Overlap.emptyPipe,normal])
    Overlap.clean choose f old _ _ 3 Overlap.words

end SailBridge.Reach
