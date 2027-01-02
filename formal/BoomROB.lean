import BoomFIFO

/- All 96 Rob validity updates in the two emitted styles. The surrounding
   combinational cones still supply the commit, branch masks, rollback
   and allocation enables. No new valid bit is an input. -/
namespace CIRCTSSA.Shell.ROB
open Channels
open Private.Ports (regs pins)
set_option maxRecDepth 96000
set_option maxHeartbeats 50000000

def step (hw enabled commit atHead mispredict newer inRow younger rollback allocate old : Bool) :=
  let kill := mispredict && (newer || (inRow && younger))
  let keep := allocate || old
  if hw then enabled && !(commit && atHead) && !kill && !rollback && keep
  else enabled && (bif commit then !(atHead || kill || rollback) && keep
                   else !(kill || rollback) && keep)

theorem priority (enabled commit atHead mispredict newer inRow younger rollback allocate old : Bool) :
    step true enabled commit atHead mispredict newer inRow younger rollback allocate old =
    step false enabled commit atHead mispredict newer inRow younger rollback allocate old := by
  unfold step
  generalize (mispredict && (newer || (inRow && younger))) = kill
  generalize (allocate || old) = keep
  revert enabled commit atHead rollback kill keep
  decide +kernel

structure Control where
  enabled : Bool
  head : BitVec 5
  mispredict : Bool
  newer : BitVec 32
  inRow : BitVec 32
  younger : BitVec 3
  rollback : Bool

def bank (hw : Bool) (c : Control) (commit : Bool) (idx : Nat)
    (en : List Bool) (old : Nat → Bool) :=
  let entry := fun i => BitVec.ofBool (step hw c.enabled commit (c.head == BitVec.ofNat 5 i)
    c.mispredict (c.newer.getLsbD i) (c.inRow.getLsbD i) (c.younger.getLsbD idx)
    c.rollback (en.getD i false) (old i))
  -- Both ABI packers order the register suffixes lexicographically.
  entry 0 ++ entry 1 ++ entry 10 ++ entry 11 ++ entry 12 ++ entry 13 ++ entry 14 ++ entry 15 ++
  entry 16 ++ entry 17 ++ entry 18 ++ entry 19 ++ entry 2 ++ entry 20 ++ entry 21 ++ entry 22 ++
  entry 23 ++ entry 24 ++ entry 25 ++ entry 26 ++ entry 27 ++ entry 28 ++ entry 29 ++ entry 3 ++
  entry 30 ++ entry 31 ++ entry 4 ++ entry 5 ++ entry 6 ++ entry 7 ++ entry 8 ++ entry 9

def control (k : Status.Locations) (f : Values) (br : Nat)
    (n r : BitVec 32) (b : BitVec 3) (rollback : Bool) : Control :=
  ⟨!(top k.delay f) && !(FIFO.high f 28), BitVec.ofNat 5 (f k.head), FIFO.high f br,
   n, r, b, rollback⟩

def prior (k : Status.Locations) (f : Values) (lane : List Nat) (i : Nat) :=
  FIFO.high f (k.validBase + lane.getD i 0)

namespace HW
open PrivateHW.RegisterProof

noncomputable def signals (f : Values) :=
  control Status.hw f 6638 (x212455 f) (x212242 f) (x212470 f) (x105125 f)

noncomputable def lane0 (f : Values) :=
  bank true (signals f) (x57466 f) 0
    [x181174 f, x181221 f, x183065 f, x184549 f, x184651 f, x184685 f,
     x184719 f, x184753 f, x184787 f, x184821 f, x181267 f, x181313 f,
     x181359 f, x181405 f, x181451 f, x181497 f, x181543 f, x181589 f,
     x181635 f, x181681 f, x183099 f, x183133 f, x183167 f, x183201 f,
     x183235 f, x183269 f, x183303 f, x183337 f, x183371 f, x183405 f,
     x184583 f, x184617 f]
    (prior Status.hw f Status.lane0)

theorem bank4 (f : Values) :
    lane0 f = PrivateHW.read4
      (CIRCTSSA.Private.Next.edge PrivateHW.tile PrivateHW.rows
        (regs PrivateHW.tile f) (pins PrivateHW.tile f)).2 := by
  rw [PrivateHW.bank4]
  simp only [lane0,bank,signals,control,step,invert]
  rfl

noncomputable def lane1 (f : Values) :=
  bank true (signals f) (x57459 f) 1
    [x181735 f, x181771 f, x182157 f, x182663 f, x182801 f, x182847 f,
     x182893 f, x182939 f, x182985 f, x183031 f, x181805 f, x181839 f,
     x181873 f, x181907 f, x181941 f, x181975 f, x182009 f, x182043 f,
     x182077 f, x182111 f, x182203 f, x182249 f, x182295 f, x182341 f,
     x182387 f, x182433 f, x182479 f, x182525 f, x182571 f, x182617 f,
     x182709 f, x182755 f]
    (prior Status.hw f Status.lane1)

theorem bank5 (f : Values) :
    lane1 f = PrivateHW.read5
      (CIRCTSSA.Private.Next.edge PrivateHW.tile PrivateHW.rows
        (regs PrivateHW.tile f) (pins PrivateHW.tile f)).2 := by
  rw [PrivateHW.bank5]
  simp only [lane1,bank,signals,control,step,invert]
  rfl

noncomputable def lane2 (f : Values) :=
  bank true (signals f) (x57580 f) 2
    [x183459 f, x183495 f, x183869 f, x184243 f, x184345 f, x184379 f,
     x184413 f, x184447 f, x184481 f, x184515 f, x183529 f, x183563 f,
     x183597 f, x183631 f, x183665 f, x183699 f, x183733 f, x183767 f,
     x183801 f, x183835 f, x183903 f, x183937 f, x183971 f, x184005 f,
     x184039 f, x184073 f, x184107 f, x184141 f, x184175 f, x184209 f,
     x184277 f, x184311 f]
    (prior Status.hw f Status.lane2)

theorem bank6 (f : Values) :
    lane2 f = PrivateHW.read6
      (CIRCTSSA.Private.Next.edge PrivateHW.tile PrivateHW.rows
        (regs PrivateHW.tile f) (pins PrivateHW.tile f)).2 := by
  rw [PrivateHW.bank6]
  simp only [lane2,bank,signals,control,step,invert]
  rfl

end HW

namespace FIRRTL
open PrivateFIRRTL.RegisterProof

noncomputable def signals (f : Values) :=
  control Status.ref f 5594 (x153609 f) (x153334 f) (x153628 f) (x78206 f)

noncomputable def lane0 (f : Values) :=
  bank false (signals f) (x37070 f) 0
    [x137985 f, x138037 f, x140096 f, x141795 f, x141912 f, x141951 f,
     x141990 f, x142029 f, x142068 f, x142107 f, x138088 f, x138139 f,
     x138190 f, x138241 f, x138292 f, x138343 f, x138394 f, x138445 f,
     x138496 f, x138547 f, x140135 f, x140174 f, x140213 f, x140252 f,
     x140291 f, x140330 f, x140369 f, x140408 f, x140447 f, x140486 f,
     x141834 f, x141873 f]
    (prior Status.ref f Status.lane0)

theorem bank4 (f : Values) :
    lane0 f = PrivateFIRRTL.read4
      (CIRCTSSA.Private.Next.edge PrivateFIRRTL.tile PrivateFIRRTL.rows
        (regs PrivateFIRRTL.tile f) (pins PrivateFIRRTL.tile f)).2 := by
  rw [PrivateFIRRTL.bank4]
  simp only [lane0,bank,signals,control,step,invert]
  rfl

noncomputable def lane1 (f : Values) :=
  bank false (signals f) (x37063 f) 1
    [x138606 f, x138647 f, x139088 f, x139649 f, x139802 f, x139853 f,
     x139904 f, x139955 f, x140006 f, x140057 f, x138686 f, x138725 f,
     x138764 f, x138803 f, x138842 f, x138881 f, x138920 f, x138959 f,
     x138998 f, x139037 f, x139139 f, x139190 f, x139241 f, x139292 f,
     x139343 f, x139394 f, x139445 f, x139496 f, x139547 f, x139598 f,
     x139700 f, x139751 f]
    (prior Status.ref f Status.lane1)

theorem bank5 (f : Values) :
    lane1 f = PrivateFIRRTL.read5
      (CIRCTSSA.Private.Next.edge PrivateFIRRTL.tile PrivateFIRRTL.rows
        (regs PrivateFIRRTL.tile f) (pins PrivateFIRRTL.tile f)).2 := by
  rw [PrivateFIRRTL.bank5]
  simp only [lane1,bank,signals,control,step,invert]
  rfl

noncomputable def lane2 (f : Values) :=
  bank false (signals f) (x37184 f) 2
    [x140545 f, x140586 f, x141015 f, x141444 f, x141561 f, x141600 f,
     x141639 f, x141678 f, x141717 f, x141756 f, x140625 f, x140664 f,
     x140703 f, x140742 f, x140781 f, x140820 f, x140859 f, x140898 f,
     x140937 f, x140976 f, x141054 f, x141093 f, x141132 f, x141171 f,
     x141210 f, x141249 f, x141288 f, x141327 f, x141366 f, x141405 f,
     x141483 f, x141522 f]
    (prior Status.ref f Status.lane2)

theorem bank6 (f : Values) :
    lane2 f = PrivateFIRRTL.read6
      (CIRCTSSA.Private.Next.edge PrivateFIRRTL.tile PrivateFIRRTL.rows
        (regs PrivateFIRRTL.tile f) (pins PrivateFIRRTL.tile f)).2 := by
  rw [PrivateFIRRTL.bank6]
  simp only [lane2,bank,signals,control,step,invert]
  rfl

end FIRRTL

end CIRCTSSA.Shell.ROB
