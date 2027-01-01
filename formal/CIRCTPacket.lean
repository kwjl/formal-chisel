import all Init.Data.Range.Basic
import all Init.Control.Basic
import CIRCTLogic
import CIRCTQueue

namespace CIRCTSSA.Private.Logic
open BitVec Ports
set_option maxHeartbeats 4000000

def xorTree {n : Nat} (x : BitVec n) :=
  let a := x ^^^ (x >>> (1 : Nat))
  let a := a ^^^ (a >>> (2 : Nat))
  let a := a ^^^ (a >>> (4 : Nat))
  let a := a ^^^ (a >>> (8 : Nat))
  let a := a ^^^ (a >>> (16 : Nat))
  let a := a ^^^ (a >>> (32 : Nat))
  a.getLsbD 0

theorem parity6 (d : Design) (f : Nat → Nat) (i a n : Nat) (x : BitVec n)
    (ha : Holds d f a x) (ok : valid d i a 0 0 = true)
    (op : d.named.node i = ⟨.parity,1,a,0,0⟩) (size : d.named.width a = n)
    (bits : n.log2 = 5) : Holds d f i (ofBool (xorTree x)) := by
  obtain ⟨l,h,la,_⟩ := check ok
  apply gate l h op
  simp only [denote, Ports.read ha l h la, Ports.width d a n (by omega) size,
    parity, bits, xorTree, toNat_ofBool, getLsbD, toNat_xor, toNat_ushiftRight]
  rw [Nat.testBit_zero]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', show List.range' 0 (Std.Legacy.Range.size [:5+1]) 1 = [0,1,2,3,4,5] by decide +kernel, List.forIn_cons, List.forIn_nil, pure_bind]
  generalize eq : x.toNat = z
  let y := fun x s : Nat => x ^^^ (x >>> s)
  let p := y (y (y (y (y (y z 1) 2) 4) 8) 16) 32
  change p % 2 = (decide (p % 2 = 1)).toNat
  rcases Nat.mod_two_eq_zero_or_one p with a|a <;> rw [a] <;> rfl

def raw (d : Design) (f : Nat → Nat) (i w : Nat) :=
  BitVec.ofNat w (Next.wires d (regs d f) (pins d f))[i]!

theorem sample {d : Design} {f : Nat → Nat} {i w : Nat} {x : BitVec w}
    (h : Holds d f i x) (ok : i < d.limit) : raw d f i w = x := by
  simp [raw, Queue.signal h ok]

def frame (n m : Nat) (en : Bool) (a : BitVec n) (x : BitVec m) :=
  bif en then x ++ a ++ BitVec.ofNat 1 1 else BitVec.ofNat (m+n+1) 0

def identityWord (n : Nat) (x : BitVec n) := x

theorem write (d : Design) (f : Nat → Nat) (e a x n m k : Nat)
    (project : BitVec m → BitVec k) (g : Bool) (addr : BitVec n) (data : BitVec m)
    (he : Holds d f e (ofBool g)) (ha : Holds d f a addr) (hx : Holds d f x data)
    (ok : (Nat.ble (e+1) d.limit && Nat.ble (a+1) d.limit && Nat.ble (x+1) d.limit) = true) :
    frame n k ((raw d f e 1).getLsbD 0) (raw d f a n) (project (raw d f x m)) =
      frame n k g addr (project data) := by
  simp only [Bool.and_eq_true, Nat.ble_eq] at ok
  rw [sample he ok.1.1, sample ha ok.1.2, sample hx ok.2]
  cases g <;> rfl

theorem clear (d : Design) (f : Nat → Nat) (r w m : Nat) (rst : BitVec 1)
    (lhs rhs : BitVec m) (hr : Holds d f r rst) (h : lhs = rhs) (ok : Nat.ble (r+1) d.limit = true) :
    (bif (raw d f r 1).getLsbD 0 then BitVec.ofNat w 0 else lhs.setWidth w) =
    (bif rst.getLsbD 0 then BitVec.ofNat w 0 else rhs.setWidth w) := by
  rw [sample hr (Nat.ble_eq.mp ok), h]

end CIRCTSSA.Private.Logic
