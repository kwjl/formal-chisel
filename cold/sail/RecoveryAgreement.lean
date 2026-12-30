import Recovery
import Speculation
import CheckpointTags

/-! Compare physical reads after independent speculation on the two
cores. Surviving instruction identities come from the Rocket pipeline.
The BOOM cut starts with a checkpoint and may execute arbitrary discarded
words before resuming the same image. -/
noncomputable section
namespace SailBridge.Reach.Recovery
open Sequence IntegerHW RetireHW Retirement.RocketOperands Retirement.BoomReach
open Retirement.Speculation
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

def survivors (seed : Pipe) (v : Stream) (choose : Nat → Lane × BoomExtra)
    (t : Nat) : Nat → List Retirement.BoomReach.Issue
  | 0 => []
  | k+1 =>
    let tail := survivors seed v choose (t+1) k
    if (pins seed v (t+3)).retire = 1 then
      ⟨(v t).insn,(choose t).1,(choose t).2⟩ :: tail
    else tail

theorem surviving (seed : Pipe) (v : Stream) (choose : Nat → Lane × BoomExtra)
    (prog : Image) (pc : Data) (t n : Nat) (ok : imageOK prog seed v t n pc) :
    programAt prog pc (survivors seed v choose t n) ∧
    (survivors seed v choose t n).length = count seed v t n := by
  induction n generalizing t pc with
  | zero => exact ⟨trivial,rfl⟩
  | succ k ih =>
    rw [imageOK] at ok
    rw [survivors,count]
    split at ok
    · rename_i fire
      obtain ⟨_,word,legal,more⟩ := ok
      obtain ⟨tail,len⟩ := ih _ _ more
      simp only [if_pos fire,List.length_cons,len]
      exact ⟨⟨word,legal,tail⟩,trivial⟩
    · rename_i quiet
      simp only [if_neg quiet]
      exact ih _ _ ok

theorem files (seed : Pipe) (u : Stream) (init : Reach.empty seed)
    (free : ∀ k, isolated (u k)) (f : File) (old : Nat → Pending) (resp : Nat → Bit)
    (prog : Image) (n : Nat) (pc : Data)
    (code : imageOK prog seed (wired seed u f old resp) 0 n pc)
    (s : Retirement.Operands.Snapshots) (pool : FreeList.State)
    (bad : List Retirement.BoomReach.Issue) (choose : Nat → Lane × BoomExtra)
    (grant : let m : Machine := {reset with pc := pc, reg := Retirement.RocketOperands.read f}
             (runWindow (enter m s (Retirement.Checkpoint.first 0).a pool) bad).pool.a.1 = 1) :
    let v := wired seed u f old resp
    let tag := (Retirement.Checkpoint.first 0).a
    let m : Machine := {reset with pc := pc, reg := Retirement.RocketOperands.read f}
    let q := resume (runWindow (enter m s tag pool) bad) tag
    let endBoom := runFile q (survivors seed v choose 0 n)
    ∀ r, endBoom.rf (endBoom.map r) =
      Retirement.RocketOperands.read (stateAt seed u f old resp (n+3)).rf r := by
  let m : Machine := {reset with pc := pc, reg := Retirement.RocketOperands.read f}
  obtain ⟨words,len⟩ := surviving seed _ choose prog pc 0 n code
  obtain ⟨_,_,z,last,ran,state,boom⟩ := Retirement.Speculation.refines prog m rfl s
    (Retirement.Checkpoint.first 0).a pool bad _ grant words
  obtain ⟨z',last',ran',state',rocket⟩ := refines seed u init free f old resp prog n pc code
  rw [len] at ran
  have common : z = z' := by
    have e := ran.symm.trans ran'
    cases e
    rfl
  subst z'
  intro _ _ _ _ _ r
  exact (boom r).trans ((Option.some.inj ((state.regs r).symm.trans (state'.regs r))).trans
    (rocket r).symm)

-- A wrong-path ADDI x1,x0,7 allocates p32, then the physical register
-- remains overwritten across the redirect. The two real ADDIs must
-- read x1 from the recovered map. Rocket's two discarded words can
-- differ from the BOOM instruction and from each other.
namespace Witness

def poison (x : BoomExtra) : Retirement.BoomReach.Issue := ⟨0x00700093,.first,x⟩

def live (a b : BoomExtra) : List Retirement.BoomReach.Issue :=
  [⟨0x00108093,.first,a⟩,⟨0x00108093,.third,b⟩]

theorem resumes (m : Machine) (s : Retirement.Operands.Snapshots) (x : BoomExtra) :
    let w := enter m s 0 FreeList.empty
    request w (poison x) = 1 ∧ (runWindow w [poison x]).pool.a = (1,35) := by
  let w := enter m s 0 FreeList.empty
  have grant : w.pool.a = (1,32) := FreeList.allocation.1
  have req : request w (poison x) = 1 := by
    unfold request
    rw [grant]
    simp only [poison,d]
    decide
  refine ⟨req,?_⟩
  change (FreeList.tick w.pool {req := request w (poison x)}).new.a = _
  rw [req]
  exact FreeList.allocation.2.2.2.1

theorem both (x y : Word) (f : File) (old : Nat → Pending) (resp : Nat → Bit)
    (s : Retirement.Operands.Snapshots) (wrong a b : BoomExtra) :
    let m : Machine := {reset with pc := 0x80000000, reg := Retirement.RocketOperands.read f}
    let resumeFile := resume (runWindow (enter m s 0 FreeList.empty) [poison wrong]) 0
    let out := runFile resumeFile (live a b)
    ∀ r, out.rf (out.map r) = Retirement.RocketOperands.read
      (stateAt Overlap.emptyPipe (diverted x y) f old resp 7).rf r := by
  let m : Machine := {reset with pc := 0x80000000, reg := Retirement.RocketOperands.read f}
  have grant : (runWindow (enter m s 0 FreeList.empty) [poison wrong]).pool.a.1 = 1 :=
    congrArg Prod.fst (resumes m s wrong).2
  have legal : Mixed.legal 0x00108093 := by
    simp only [Mixed.legal,valid,validI,validW]
    decide
  have code : programAt prog m.pc (live a b) := by
    refine ⟨?_,legal,?_,legal,trivial⟩
    · simp only [m,prog]; decide
    · simp only [m,prog]; decide
  obtain ⟨_,_,z,last,ran,state,boom⟩ := Retirement.Speculation.refines prog m rfl s 0
    FreeList.empty [poison wrong] _ grant code
  obtain ⟨_,z',last',ran',state',rocket⟩ := two x y f old resp
  have common : z = z' := by
    have e := ran.symm.trans ran'
    cases e
    rfl
  subst z'
  intro _ _ _ r
  exact (boom r).trans ((Option.some.inj ((state.regs r).symm.trans (state'.regs r))).trans
    (rocket r).symm)

end Witness
end SailBridge.Reach.Recovery
