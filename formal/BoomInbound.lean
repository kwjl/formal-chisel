import BoomSourceStep

/- The input pins drive the B and D RAM packets at the top of the first
   supply bank. Unlike the packet decoder in the graph machine, this
   computation never samples internal wires. The enable is a transfer
   at the current pointer, even during the queue's recovery cycle. -/
namespace CIRCTSSA.Shell.Inbound
open Channels Private Private.Ports
set_option maxRecDepth 160000
set_option maxHeartbeats 20000000

def bWord (f : Values) :=
  BitVec.ofNat 3 (f 5) ++ BitVec.ofNat 2 (f 6) ++ BitVec.ofNat 4 (f 7) ++
  BitVec.ofNat 4 (f 8) ++ BitVec.ofNat 32 (f 1) ++ BitVec.ofNat 16 (f 4) ++
  BitVec.ofNat 128 (f 3) ++ bit f 2

def dWord (f : Values) :=
  BitVec.ofNat 3 (f 14) ++ BitVec.ofNat 2 (f 15) ++ BitVec.ofNat 4 (f 17) ++
  BitVec.ofNat 4 (f 18) ++ BitVec.ofNat 4 (f 16) ++ bit f 13 ++
  BitVec.ofNat 128 (f 12) ++ bit f 11

def enqueue {n : Nat} (f : Values) (base validPin : Nat) (payload : BitVec n) : BitVec (n+n) :=
  let fire := ready f base && FIFO.high f validPin
  bif FIFO.high f 28 then 0 else
    (Logic.frame 1 n fire (bit f (base+1)) payload).setWidth (n+n)

def bPacket (f : Values) : BitVec 380 := enqueue f 29 9 (bWord f)
def dPacket (f : Values) : BitVec 294 := enqueue f 33 19 (dWord f)

def install (f : Values) (rest : BitVec 1819) :=
  bPacket f ++ (dPacket f ++ rest.extractLsb' 0 1145)

theorem recover (f : Values) (v : BitVec 1819)
    (hb : v.extractLsb' 1439 380 = bPacket f)
    (hd : v.extractLsb' 1145 294 = dPacket f) : install f v = v := by
  unfold install
  rw [← hb, ← hd]
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb', Nat.zero_add]
  split
  · split
    · rfl
    · simp [show 1145 + (i - 1145) = i by omega] <;> rfl
  · simp [show 1439 + (i - 1439) = i by omega] <;> rfl

namespace HW
open PrivateHW


theorem bHolds (f : Values) : Holds tile f 55809 (bWord f) := by
  have h5 := Logic.input tile f 5 3 rfl rfl
  have h6 := Logic.input tile f 6 2 rfl rfl
  have h55803 := Logic.cat tile f 55803 5 6 3 2 _ _ h5 h6 rfl (by decide +kernel)
  have h7 := Logic.input tile f 7 4 rfl rfl
  have h55804 := Logic.cat tile f 55804 55803 7 5 4 _ _ h55803 h7 rfl (by decide +kernel)
  have h8 := Logic.input tile f 8 4 rfl rfl
  have h55805 := Logic.cat tile f 55805 55804 8 9 4 _ _ h55804 h8 rfl (by decide +kernel)
  have h1 := Logic.input tile f 1 32 rfl rfl
  have h55806 := Logic.cat tile f 55806 55805 1 13 32 _ _ h55805 h1 rfl (by decide +kernel)
  have h4 := Logic.input tile f 4 16 rfl rfl
  have h55807 := Logic.cat tile f 55807 55806 4 45 16 _ _ h55806 h4 rfl (by decide +kernel)
  have h3 := Logic.input tile f 3 128 rfl rfl
  have h55808 := Logic.cat tile f 55808 55807 3 61 128 _ _ h55807 h3 rfl (by decide +kernel)
  have h2 := Logic.input tile f 2 1 rfl rfl
  have h55809 := Logic.cat tile f 55809 55808 2 189 1 _ _ h55808 h2 rfl (by decide +kernel)
  exact h55809

theorem bCommand (f : Values) : command0 f = bPacket f := by
  have rst := Logic.input tile f 28 1 rfl rfl
  have ptr := Logic.input tile f 30 1 rfl rfl
  unfold command0
  rw [Logic.sample rst (by decide +kernel), Logic.sample ptr (by decide +kernel),
      Logic.sample (BuffersProof.h55790 f) (by decide +kernel),
      Logic.sample (bHolds f) (by decide +kernel), FIFO.packPush]
  simp only [bPacket, enqueue, ready, invert]
  rfl

theorem dHolds (f : Values) : Holds tile f 55864 (dWord f) := by
  have h14 := Logic.input tile f 14 3 rfl rfl
  have h15 := Logic.input tile f 15 2 rfl rfl
  have h55858 := Logic.cat tile f 55858 14 15 3 2 _ _ h14 h15 rfl (by decide +kernel)
  have h17 := Logic.input tile f 17 4 rfl rfl
  have h55859 := Logic.cat tile f 55859 55858 17 5 4 _ _ h55858 h17 rfl (by decide +kernel)
  have h18 := Logic.input tile f 18 4 rfl rfl
  have h55860 := Logic.cat tile f 55860 55859 18 9 4 _ _ h55859 h18 rfl (by decide +kernel)
  have h16 := Logic.input tile f 16 4 rfl rfl
  have h55861 := Logic.cat tile f 55861 55860 16 13 4 _ _ h55860 h16 rfl (by decide +kernel)
  have h13 := Logic.input tile f 13 1 rfl rfl
  have h55862 := Logic.cat tile f 55862 55861 13 17 1 _ _ h55861 h13 rfl (by decide +kernel)
  have h12 := Logic.input tile f 12 128 rfl rfl
  have h55863 := Logic.cat tile f 55863 55862 12 18 128 _ _ h55862 h12 rfl (by decide +kernel)
  have h11 := Logic.input tile f 11 1 rfl rfl
  have h55864 := Logic.cat tile f 55864 55863 11 146 1 _ _ h55863 h11 rfl (by decide +kernel)
  exact h55864

theorem dCommand (f : Values) : command1 f = dPacket f := by
  have rst := Logic.input tile f 28 1 rfl rfl
  have ptr := Logic.input tile f 34 1 rfl rfl
  unfold command1
  rw [Logic.sample rst (by decide +kernel), Logic.sample ptr (by decide +kernel),
      Logic.sample (BuffersProof.h55845 f) (by decide +kernel),
      Logic.sample (dHolds f) (by decide +kernel), FIFO.packPush]
  simp only [dPacket, enqueue, ready, invert]
  rfl

noncomputable def supply (f : Values) (v : SV.Snapshot) :=
  (install f (Pins.from0 v), (Pins.supply v).2)

theorem installed (f : Values) :
    supply f (SV.atGraph tile f) = Pins.supply (SV.atGraph tile f) := by
  apply Prod.ext
  · change install f (Pins.from0 (SV.atGraph tile f)) = _
    apply recover
    · rw [← bCommand]
      unfold Pins.from0
      apply Commands.left (by decide +kernel)
      apply Commands.left (by decide +kernel)
      apply Commands.left (by decide +kernel)
      apply Commands.left (by decide +kernel)
      exact BitVec.extractLsb'_eq_self
    · rw [← dCommand]
      unfold Pins.from0
      apply Commands.left (by decide +kernel)
      apply Commands.left (by decide +kernel)
      apply Commands.left (by decide +kernel)
      apply Commands.right (by decide +kernel)
      apply Commands.left (by decide +kernel)
      exact BitVec.extractLsb'_eq_self
  · rfl
end HW

namespace FIRRTL
open PrivateFIRRTL


theorem bHolds (f : Values) : Holds tile f 35321 (bWord f) := by
  have h5 := Logic.input tile f 5 3 rfl rfl
  have h6 := Logic.input tile f 6 2 rfl rfl
  have h35315 := Logic.cat tile f 35315 5 6 3 2 _ _ h5 h6 rfl (by decide +kernel)
  have h7 := Logic.input tile f 7 4 rfl rfl
  have h35316 := Logic.cat tile f 35316 35315 7 5 4 _ _ h35315 h7 rfl (by decide +kernel)
  have h8 := Logic.input tile f 8 4 rfl rfl
  have h35317 := Logic.cat tile f 35317 35316 8 9 4 _ _ h35316 h8 rfl (by decide +kernel)
  have h1 := Logic.input tile f 1 32 rfl rfl
  have h35318 := Logic.cat tile f 35318 35317 1 13 32 _ _ h35317 h1 rfl (by decide +kernel)
  have h4 := Logic.input tile f 4 16 rfl rfl
  have h35319 := Logic.cat tile f 35319 35318 4 45 16 _ _ h35318 h4 rfl (by decide +kernel)
  have h3 := Logic.input tile f 3 128 rfl rfl
  have h35320 := Logic.cat tile f 35320 35319 3 61 128 _ _ h35319 h3 rfl (by decide +kernel)
  have h2 := Logic.input tile f 2 1 rfl rfl
  have h35321 := Logic.cat tile f 35321 35320 2 189 1 _ _ h35320 h2 rfl (by decide +kernel)
  exact h35321

theorem bCommand (f : Values) : command0 f = bPacket f := by
  have rst := Logic.input tile f 28 1 rfl rfl
  have ptr := Logic.input tile f 30 1 rfl rfl
  unfold command0
  rw [Logic.sample rst (by decide +kernel), Logic.sample ptr (by decide +kernel),
      Logic.sample (BuffersProof.h35294 f) (by decide +kernel),
      Logic.sample (bHolds f) (by decide +kernel), FIFO.packPush]
  simp only [bPacket, enqueue, ready, invert]
  rfl

theorem dHolds (f : Values) : Holds tile f 35387 (dWord f) := by
  have h14 := Logic.input tile f 14 3 rfl rfl
  have h15 := Logic.input tile f 15 2 rfl rfl
  have h35381 := Logic.cat tile f 35381 14 15 3 2 _ _ h14 h15 rfl (by decide +kernel)
  have h17 := Logic.input tile f 17 4 rfl rfl
  have h35382 := Logic.cat tile f 35382 35381 17 5 4 _ _ h35381 h17 rfl (by decide +kernel)
  have h18 := Logic.input tile f 18 4 rfl rfl
  have h35383 := Logic.cat tile f 35383 35382 18 9 4 _ _ h35382 h18 rfl (by decide +kernel)
  have h16 := Logic.input tile f 16 4 rfl rfl
  have h35384 := Logic.cat tile f 35384 35383 16 13 4 _ _ h35383 h16 rfl (by decide +kernel)
  have h13 := Logic.input tile f 13 1 rfl rfl
  have h35385 := Logic.cat tile f 35385 35384 13 17 1 _ _ h35384 h13 rfl (by decide +kernel)
  have h12 := Logic.input tile f 12 128 rfl rfl
  have h35386 := Logic.cat tile f 35386 35385 12 18 128 _ _ h35385 h12 rfl (by decide +kernel)
  have h11 := Logic.input tile f 11 1 rfl rfl
  have h35387 := Logic.cat tile f 35387 35386 11 146 1 _ _ h35386 h11 rfl (by decide +kernel)
  exact h35387

theorem dCommand (f : Values) : command1 f = dPacket f := by
  have rst := Logic.input tile f 28 1 rfl rfl
  have ptr := Logic.input tile f 34 1 rfl rfl
  unfold command1
  rw [Logic.sample rst (by decide +kernel), Logic.sample ptr (by decide +kernel),
      Logic.sample (BuffersProof.h35360 f) (by decide +kernel),
      Logic.sample (dHolds f) (by decide +kernel), FIFO.packPush]
  simp only [dPacket, enqueue, ready, invert]
  rfl

noncomputable def supply (f : Values) (v : SV.Snapshot) :=
  (install f (Pins.from0 v), (Pins.supply v).2)

theorem installed (f : Values) :
    supply f (SV.atGraph tile f) = Pins.supply (SV.atGraph tile f) := by
  apply Prod.ext
  · change install f (Pins.from0 (SV.atGraph tile f)) = _
    apply recover
    · rw [← bCommand]
      unfold Pins.from0
      apply Commands.left (by decide +kernel)
      apply Commands.left (by decide +kernel)
      apply Commands.left (by decide +kernel)
      apply Commands.left (by decide +kernel)
      exact BitVec.extractLsb'_eq_self
    · rw [← dCommand]
      unfold Pins.from0
      apply Commands.left (by decide +kernel)
      apply Commands.left (by decide +kernel)
      apply Commands.left (by decide +kernel)
      apply Commands.right (by decide +kernel)
      apply Commands.left (by decide +kernel)
      exact BitVec.extractLsb'_eq_self
  · rfl
end FIRRTL
end CIRCTSSA.Shell.Inbound
