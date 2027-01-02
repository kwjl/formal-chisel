import BoomSourceTrace
import BoomChannelsText

/- The five two-entry FIFOs supply every signal the tile drives into
   the shared controller. Evaluate these pins directly on the original
   queue state and valid-masked RAM words. Address zero in a [0:1]
   packed memory is the high word. The graph version indexes from zero
   at the low end, hence the explicit reversal lemma. -/
namespace CIRCTSSA.Shell.Channels
open Private Private.Ports
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

abbrev Values := Nat → Nat
abbrev Layout := List (String × Nat × Nat)

def bit (f : Values) (n : Nat) := BitVec.ofNat 1 (f n)

def top (h : Nat) (f : Values) :=
  (bit f 28).getLsbD 0 || (bit f h).getLsbD 0

def valid (f : Values) (base : Nat) :=
  let equal := bit f (base+1) == bit f base
  let full := (bit f (base+2)).getLsbD 0
  !(equal && !full)

def ready (f : Values) (base : Nat) :=
  let equal := bit f (base+1) == bit f base
  let full := (bit f (base+2)).getLsbD 0
  !(equal && full)

def select (n : Nat) (ptr : BitVec 1) (ram : BitVec (n+n)) :=
  bif ptr == 0 then ram.extractLsb' n n else ram.extractLsb' 0 n

def read (n : Nat) (f : Values) (base : Nat) :=
  select n (bit f base) (BitVec.ofNat (n+n) (f (base+3)))

def flag (rst v : Bool) := (BitVec.ofBool (!rst && v)).toNat

def field (ls : Layout) (rst : Bool) {n : Nat} (x : BitVec n) (i : Nat) : Nat :=
  let (_,lo,w) := ls.getD i ("",0,0)
  if w = 1 then flag rst (x.getLsbD lo)
  else (bif rst then BitVec.ofNat w 0 else x.extractLsb' lo w).toNat

def drive (ls : Layout) (h : Nat) (f : Values) : List Nat :=
  let rst := top h f
  let a := field ls rst (read 191 f 37)
  let c := field ls rst (read 175 f 41)
  let e := field ls rst (read 4 f 45)
  [a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7,flag rst (valid f 37),flag rst (ready f 29),
   c 8,c 9,c 10,c 11,c 12,c 13,c 14,flag rst (valid f 41),flag rst (ready f 33),
   e 15,flag rst (valid f 45)]

theorem reversed (p : BitVec 1) :
    (p == 0) = ((BitVec.ofBool true - p) == BitVec.ofNat 1 1) := by
  revert p
  decide +kernel

theorem invert (x : Bool) : (!x) = (x ^^ true) := by cases x <;> rfl

theorem sink (r : Bool) (x : BitVec 4) :
    field layout r x 15 = (bif r then BitVec.ofNat 4 0 else x).toNat := by
  change (bif r then BitVec.ofNat 4 0 else x.extractLsb' 0 4).toNat = _
  simp

theorem sourceHW (f : Values) :
    drive layout 42938 f = (observed PrivateHW.tile f).take 21 := by
  rw [PrivateHW.outputs]
  simp only [drive, sink]
  simp only [field, layout, read, valid, ready, flag, select, reversed, invert]
  rfl

theorem sourceRef (f : Values) :
    drive layout 23881 f = (observed PrivateFIRRTL.tile f).take 21 := by
  rw [PrivateFIRRTL.outputs]
  simp only [drive, sink]
  simp only [field, layout, read, valid, ready, flag, select, reversed, invert]
  rfl

end CIRCTSSA.Shell.Channels
