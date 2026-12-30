import SpecMap
import CheckpointViews

noncomputable section
namespace SailBridge.Retirement.Checkpoint
open RetireHW Operands CheckpointViews
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

abbrev Tag := BitVec 4

structure Lane where
  valid : Bit
  tag : Tag
  en : Bit
  rd : Reg
  p : Cell

def remap (m : Map) (x : Lane) : Map :=
  fun r => if x.en = 1 ∧ x.rd = r then x.p else m r

abbrev hits (x : Lane) (t : Tag) := x.valid = 1 ∧ x.tag = t

def save (m : Map) (s : Snapshots) (x y z : Lane) : Snapshots :=
  let a := remap m x
  let b := remap a y
  let c := remap b z
  fun t r => if hits z t then c r else if hits y t then b r else
    if hits x t then a r else s t r

def unitAt (t : Tag) :=
  match t.toNat with
  | 0 => capture0
  | 1 => capture1
  | 2 => capture2
  | 3 => capture3
  | 4 => capture4
  | 5 => capture5
  | 6 => capture6
  | 7 => capture7
  | 8 => capture8
  | 9 => capture9
  | 10 => capture10
  | 11 => capture11
  | 12 => capture12
  | 13 => capture13
  | 14 => capture14
  | _ => capture15

def capture (m : Map) (s : Snapshots) (x y z : Lane) (t : Tag) :=
  let u := s t
  unitAt t x.valid x.tag y.valid y.tag z.valid z.tag
    x.en (x.rd.zeroExtend 6) x.p y.en (y.rd.zeroExtend 6) y.p z.en (z.rd.zeroExtend 6) z.p
    (m 0) (m 1) (m 2) (m 3) (m 4) (m 5) (m 6) (m 7)
    (m 8) (m 9) (m 10) (m 11) (m 12) (m 13) (m 14) (m 15)
    (m 16) (m 17) (m 18) (m 19) (m 20) (m 21) (m 22) (m 23)
    (m 24) (m 25) (m 26) (m 27) (m 28) (m 29) (m 30) (m 31)
    (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7)
    (u 8) (u 9) (u 10) (u 11) (u 12) (u 13) (u 14) (u 15)
    (u 16) (u 17) (u 18) (u 19) (u 20) (u 21) (u 22) (u 23)
    (u 24) (u 25) (u 26) (u 27) (u 28) (u 29) (u 30) (u 31)

-- The sixteen functions come directly from distinct banks in the RTL.
-- Translate the branch tag modulo sixteen, making bank t compare against
-- the same bits as bank zero. One symbolic SAT proof handles the entire
-- packet. The remaining checks compare each lowered circuit by reduction.
private def retag (x : Lane) (t : Tag) := {x with tag := x.tag - t}

private theorem shifted (m : Map) (s : Snapshots) (x y z : Lane) (t : Tag) :
    capture m (fun _ => s t) (retag x t) (retag y t) (retag z t) 0 = image (save m s x y z t) := by
  have eq : unitAt 0 = capture0 := rfl
  simp only [Tag,capture,eq,capture0,image,save,hits,remap,retag,Prod.mk.injEq]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

private theorem offset (x t : Tag) : (x - t == BitVec.ofNat 4 0) = (x == t) := by unfold Tag at *; bv_decide

local macro "checkTag " n:num " using " fn:ident : tactic =>
  `(tactic| (
    rw [← shifted]
    have first : unitAt 0 = capture0 := rfl
    have this : unitAt $n = $fn := rfl
    unfold capture
    rw [first,this]
    unfold $fn:ident capture0
    simp only [retag,offset]
    rfl))

private theorem row0 (m : Map) (s : Snapshots) (x y z : Lane) :
    capture m s x y z 0 = image (save m s x y z 0) := by
  rw [← shifted]
  have zero (x : Tag) : x - 0 = x := by unfold Tag at *; bv_decide
  simp only [capture,retag,zero]

private theorem row1 (m : Map) (s : Snapshots) (x y z : Lane) :
    capture m s x y z 1 = image (save m s x y z 1) := by checkTag 1 using capture1
private theorem row2 (m : Map) (s : Snapshots) (x y z : Lane) :
    capture m s x y z 2 = image (save m s x y z 2) := by checkTag 2 using capture2
private theorem row3 (m : Map) (s : Snapshots) (x y z : Lane) :
    capture m s x y z 3 = image (save m s x y z 3) := by checkTag 3 using capture3
private theorem row4 (m : Map) (s : Snapshots) (x y z : Lane) :
    capture m s x y z 4 = image (save m s x y z 4) := by checkTag 4 using capture4
private theorem row5 (m : Map) (s : Snapshots) (x y z : Lane) :
    capture m s x y z 5 = image (save m s x y z 5) := by checkTag 5 using capture5
private theorem row6 (m : Map) (s : Snapshots) (x y z : Lane) :
    capture m s x y z 6 = image (save m s x y z 6) := by checkTag 6 using capture6
private theorem row7 (m : Map) (s : Snapshots) (x y z : Lane) :
    capture m s x y z 7 = image (save m s x y z 7) := by checkTag 7 using capture7
private theorem row8 (m : Map) (s : Snapshots) (x y z : Lane) :
    capture m s x y z 8 = image (save m s x y z 8) := by checkTag 8 using capture8
private theorem row9 (m : Map) (s : Snapshots) (x y z : Lane) :
    capture m s x y z 9 = image (save m s x y z 9) := by checkTag 9 using capture9
private theorem row10 (m : Map) (s : Snapshots) (x y z : Lane) :
    capture m s x y z 10 = image (save m s x y z 10) := by checkTag 10 using capture10
private theorem row11 (m : Map) (s : Snapshots) (x y z : Lane) :
    capture m s x y z 11 = image (save m s x y z 11) := by checkTag 11 using capture11
private theorem row12 (m : Map) (s : Snapshots) (x y z : Lane) :
    capture m s x y z 12 = image (save m s x y z 12) := by checkTag 12 using capture12
private theorem row13 (m : Map) (s : Snapshots) (x y z : Lane) :
    capture m s x y z 13 = image (save m s x y z 13) := by checkTag 13 using capture13
private theorem row14 (m : Map) (s : Snapshots) (x y z : Lane) :
    capture m s x y z 14 = image (save m s x y z 14) := by checkTag 14 using capture14
private theorem row15 (m : Map) (s : Snapshots) (x y z : Lane) :
    capture m s x y z 15 = image (save m s x y z 15) := by checkTag 15 using capture15

theorem capture_ok (m : Map) (s : Snapshots) (x y z : Lane) (t : Tag) :
    capture m s x y z t = image (save m s x y z t) := by
  have cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨
      t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 := by bv_decide
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row0 _ _ _ _ _
  · exact row1 _ _ _ _ _
  · exact row2 _ _ _ _ _
  · exact row3 _ _ _ _ _
  · exact row4 _ _ _ _ _
  · exact row5 _ _ _ _ _
  · exact row6 _ _ _ _ _
  · exact row7 _ _ _ _ _
  · exact row8 _ _ _ _ _
  · exact row9 _ _ _ _ _
  · exact row10 _ _ _ _ _
  · exact row11 _ _ _ _ _
  · exact row12 _ _ _ _ _
  · exact row13 _ _ _ _ _
  · exact row14 _ _ _ _ _
  · exact row15 _ _ _ _ _

end SailBridge.Retirement.Checkpoint
