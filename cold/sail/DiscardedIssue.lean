import RecoveryAgreement
import Issue

/-! One scheduler-generated wrong-path write followed by checkpoint
recovery. The selected dispatch payload is an ADDI writing x1. -/
namespace SailBridge.Issue
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

def divertedDispatch : Env :=
  {second := {valid := 1, rob := 1, dst := 32, rhs := 7, alu := 1, mask := 1}}

def winner := fire (step init divertedDispatch) 0

theorem wrongReady :
    (route init divertedDispatch).ready 1 = 1 ∧
    winner.valid = 1 ∧ winner.mask = 1 ∧ winner.rob = 1 ∧
    winner.dst = 32 ∧ winner.src = 0 ∧ winner.rhs = 7 := by
  native_decide

noncomputable section
open Sequence IntegerHW Retirement.Speculation Retirement.BoomReach Reach.Recovery.Witness

def issuedWindow (w : Window) (x : BoomExtra) :=
  {Retirement.Speculation.advance w (poison x) with
   rf := Retirement.Operands.physical w.rf (launch (bank w) (poison x) (accepted winner))}

theorem reached (m : Machine) (s : Retirement.Operands.Snapshots) (x : BoomExtra) :
    let w := enter m s 0 FreeList.empty
    (accepted winner).valid = 1 ∧
    launch (bank w) (poison x) (accepted winner) = (1,32,Mixed.alu (.boomUnit x) 0x00700093 m) ∧
    issuedWindow w x = runWindow w [poison x] := by
  let w := enter m s 0 FreeList.empty
  obtain ⟨_,valid,_,_,dst,left,right⟩ := wrongReady
  have initBank : bank w = initial m := by
    have src : w.pool.a = (1,32) := FreeList.allocation.1
    unfold bank
    rw [src]
    rfl
  have same : launch (bank w) (poison x) (accepted winner) = wb (bank w) (poison x) := by
    rw [accepted_eq,initBank]
    exact launched _ _ _ dst
      (by rw [left]; dsimp only [initial,poison]; decide)
      (by rw [right]; dsimp only [initial,poison]; decide)
  refine ⟨(congrArg Issued.valid (accepted_eq _)).trans valid,?_,?_⟩
  · rw [same,initBank]
    exact writes_ok (reset_ok m (initial m).map).2 _
  · change issuedWindow w x = Retirement.Speculation.advance w (poison x)
    unfold issuedWindow
    rw [same]
    have req := (resumes m s x).1
    change request w (poison x) = 1 at req
    simp only [Retirement.Speculation.advance,req,if_true]

open Reach Reach.Recovery Retirement.RocketOperands

theorem afterRecovery (x y : Word) (f : File) (old : Nat → Pending) (resp : Nat → RetireHW.Bit)
    (s : Retirement.Operands.Snapshots) (wrong a b : BoomExtra) :
    let m : Machine := {reset with pc := 0x80000000, reg := Retirement.RocketOperands.read f}
    let w := issuedWindow (enter m s 0 FreeList.empty) wrong
    let out := runFile (resume w 0) (live a b)
    ∀ r, out.rf (out.map r) = Retirement.RocketOperands.read
      (stateAt Overlap.emptyPipe (diverted x y) f old resp 7).rf r := by
  let m : Machine := {reset with pc := 0x80000000, reg := Retirement.RocketOperands.read f}
  dsimp only
  rw [(reached m s wrong).2.2]
  exact both x y f old resp s wrong a b

end
end SailBridge.Issue
