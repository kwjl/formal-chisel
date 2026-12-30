import BoomOperands

/-! Speculative and committed maps are separate register banks. Check
all speculative rows and their priority on the emitted next-state logic. -/
namespace SailBridge.Retirement.Operands
open RetireHW BoomOperandViews
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

-- Expand the rectangular port groups in the same order as the view.
-- Only builds an application. There is no hardware logic in the macro.
open Lean in
local macro "mapRows!" f:term "," m:term "," c:term "," s:term : term => do
  let mut args := #[]
  for row in [:32] do
    let r := Syntax.mkNumLit (toString row)
    args := args.push (← `($m $r))
  for row in [:32] do
    let r := Syntax.mkNumLit (toString row)
    args := args.push (← `($c $r))
  for tag in [:16] do
    for row in [:32] do
      let t := Syntax.mkNumLit (toString tag)
      let r := Syntax.mkNumLit (toString row)
      args := args.push (← `($s $t $r))
  `($f $args*)

noncomputable section
abbrev Map := Reg → Cell
abbrev Snapshots := BitVec 4 → Map

def spec (m c : Map) (s : Snapshots) (rst miss : Bit) (tag : BitVec 4)
    (rollback en : Bit) (rd : Reg) (p : Cell) :=
  mapRows! (speculativeHW rst miss tag rollback en (rd.zeroExtend 6) p 0 0 0 0 0 0), m, c, s

theorem speculative (m c : Map) (s : Snapshots) (en : Bit) (rd : Reg) (p : Cell) :
    spec m c s 0 0 0 0 en rd p = image (if en = 1 then install m rd p else m) := by
  cases BitVec.eq_zero_or_eq_one en with
  | inl h =>
    rw [if_neg (by rw [h]; decide), h]
    simp only [spec,speculativeHW,image,Prod.mk.injEq]
    bv_decide
  | inr h =>
    rw [if_pos (show en = 1 from h),h]
    simp only [spec,speculativeHW,image,install,Prod.mk.injEq]
    bv_decide

theorem rollback (m c : Map) (s : Snapshots) (en : Bit) (rd : Reg) (p : Cell) :
    spec m c s 0 0 0 1 en rd p = image c := by
  simp only [spec,speculativeHW,image,Prod.mk.injEq]
  bv_decide

theorem specReset (m c : Map) (s : Snapshots) :
    spec m c s 1 0 0 0 0 0 0 = image (fun r => r.zeroExtend 7) := by
  simp only [spec,speculativeHW,image,Prod.mk.injEq]
  bv_decide

def selectSnapshot (s : Snapshots) (tag : BitVec 4) (r : Reg) : Cell :=
  let rows := s 15 r ++ s 14 r ++ s 13 r ++ s 12 r ++ s 11 r ++ s 10 r ++ s 9 r ++ s 8 r ++
              s 7 r ++ s 6 r ++ s 5 r ++ s 4 r ++ s 3 r ++ s 2 r ++ s 1 r ++ s 0 r
  (rows >>> ((tag.zeroExtend 7) * 7)).extractLsb' 0 7

theorem mispredict (m c : Map) (s : Snapshots) (tag : BitVec 4) (rb en : Bit) (rd : Reg) (p : Cell) :
    spec m c s 0 1 tag rb en rd p = image (s tag) := by
  have pick : selectSnapshot s tag = s tag := by
    funext i
    have cases : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5 ∨ tag = 6 ∨ tag = 7 ∨
        tag = 8 ∨ tag = 9 ∨ tag = 10 ∨ tag = 11 ∨ tag = 12 ∨ tag = 13 ∨ tag = 14 ∨ tag = 15 := by bv_decide
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      unfold selectSnapshot <;> bv_decide
  rw [← pick]
  simp only [spec,speculativeHW,image,Prod.mk.injEq,selectSnapshot]
  bv_decide
end
end SailBridge.Retirement.Operands
