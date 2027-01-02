import BoomChannels

namespace CIRCTSSA.Shell.Status
open Channels Private.Ports
set_option maxHeartbeats 12000000
set_option maxRecDepth 36000

structure Locations where
  validBase : Nat
  head : Nat
  tail : Nat
  high : Nat
  low : Nat
  delay : Nat

def hw : Locations := ⟨28929,18458,18559,7119,7241,42938⟩
def ref : Locations := ⟨13510,12255,12356,5667,5780,23881⟩

-- Relative offsets in the lexicographic register ABI. Row numbers
-- increase in *numeric* order in each of the three packed vectors.
def lane0 := [0,1,44,87,90,91,92,93,94,95,2,3,4,5,6,7,8,9,10,11,45,46,47,48,49,50,51,52,53,54,88,89]
def lane1 := [12,13,24,35,38,39,40,41,42,43,14,15,16,17,18,19,20,21,22,23,25,26,27,28,29,30,31,32,33,34,36,37]
def lane2 := [55,56,67,78,81,82,83,84,85,86,57,58,59,60,61,62,63,64,65,66,68,69,70,71,72,73,74,75,76,77,79,80]

def column (bits : Nat → BitVec 1) : (i : Nat) → BitVec (i+1)
  | 0 => bits 31
  | i+1 => column bits i ++ bits (30-i)

def row (x : BitVec 32) (h : BitVec 5) := BitVec.ofBool (x.getLsbD h.toNat)

theorem atHead (x : BitVec 32) (h : BitVec 5) :
    row x h = BitVec.ofBool ((x >>> (0#27 ++ h)).getLsbD 0) := by
  simp [row, BitVec.ushiftRight_eq', BitVec.toNat_append]
  rw [BitVec.toNat_append]; simp

def empty (k : Locations) (f : Values) :=
  let h := BitVec.ofNat 5 (f k.head)
  let t := BitVec.ofNat 5 (f k.tail)
  let hit := fun (indices : List Nat) =>
    row (column (fun i => bit f (k.validBase + indices.getD i 0)) 31) h
  (h == t) && ((hit lane2 ++ hit lane1 ++ hit lane0) == 0#3)

def time (k : Locations) (f : Values) :=
  BitVec.ofNat 58 (f k.high) ++ BitVec.ofNat 6 (f k.low)

def driveStatus (k : Locations) (f : Values) :=
  let rst := top k.delay f
  List.replicate 10 0 ++ [flag rst (empty k f)] ++ List.replicate 24 0 ++
    [(bif rst then 0#64 else time k f).toNat, 0]

-- On the native side the guard also reaches zero-valued wires through
-- BoomCore. The reference folds these at the top-level assignments.
def guarded (r : Bool) : List Nat :=
  let one := (BitVec.ofBool ((r ^^ true) && false)).toNat
  let zero := fun n => (bif r then BitVec.ofNat n 0 else BitVec.ofNat n 0).toNat
  [zero 64,one,zero 40,zero 32,one,zero 3,zero 40,0]

theorem foldZeros (r : Bool) :
    List.replicate 24 0 = guarded r ++ guarded r ++ guarded r := by cases r <;> rfl

theorem native (f : Values) :
    driveStatus hw f = (observed PrivateHW.tile f).drop 21 := by
  rw [PrivateHW.outputs,driveStatus,foldZeros (top hw.delay f)]
  simp only [empty, atHead, flag, invert]
  rfl

theorem reference (f : Values) :
    driveStatus ref f = (observed PrivateFIRRTL.tile f).drop 21 := by
  rw [PrivateFIRRTL.outputs,driveStatus]
  simp only [empty, atHead, flag, invert]
  rfl

def all (k : Locations) (f : Values) := drive layout k.delay f ++ driveStatus k f

theorem outputsHW (f : Values) : all hw f = observed PrivateHW.tile f := by
  unfold all
  rw [native, show hw.delay = 42938 from rfl, sourceHW,List.take_append_drop]

theorem outputsRef (f : Values) : all ref f = observed PrivateFIRRTL.tile f := by
  unfold all
  rw [reference, show ref.delay = 23881 from rfl, sourceRef,List.take_append_drop]

end CIRCTSSA.Shell.Status
