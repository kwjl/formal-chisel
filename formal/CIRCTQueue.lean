import CIRCTBank
/- The three queue SRAMs in the immediate feedback bank have a single
   whole-row port. Their input packet is sampled from the actual SSA
   wires that also control the logical array successor. -/
namespace CIRCTSSA.Private.Queue
open Ports
set_option maxHeartbeats 3000000

def frame (w : Nat) (reset enable address data : Nat) :=
  bif (BitVec.ofNat 1 reset).getLsbD 0 then BitVec.ofNat (w+w) 0 else
  BitVec.setWidth (w+w)
    (bif (BitVec.ofNat 1 enable).getLsbD 0 then
      BitVec.ofNat w data ++ BitVec.ofNat 1 address ++ BitVec.ofNat 1 1
     else BitVec.ofNat (w+2) 0)

def read (d : Design) (f : Nat → Nat) (w reset enable address data : Nat) :=
  let v := Next.wires d (regs d f) (pins d f)
  frame w v[reset]! v[enable]! v[address]! v[data]!

theorem signal {d : Design} {f : Nat → Nat} {i w : Nat} {x : BitVec w}
    (h : Holds d f i x) (hi : i < d.limit) :
    (Next.wires d (regs d f) (pins d f))[i]! = x.toNat := by
  have joined : pins d f ++ regs d f = start d f := by
    unfold pins regs
    rw [Array.extract_append_extract]
    simp [Design.base, start]
  have last := h d.count (Nat.le_refl _) hi
  unfold stage at last
  rw [List.take_of_length_le (by simp [Design.graph])] at last
  unfold Next.wires
  rw [joined, last]

theorem capture {d : Design} {f : Nat → Nat} {w reset enable address data : Nat}
    {r e a : BitVec 1} {x : BitVec w}
    (hr : Holds d f reset r) (he : Holds d f enable e) (ha : Holds d f address a)
    (hx : Holds d f data x)
    (ir : reset < d.limit) (ie : enable < d.limit) (ia : address < d.limit) (ix : data < d.limit) :
    read d f w reset enable address data =
      (bif r.getLsbD 0 then BitVec.ofNat (w+w) 0 else
        BitVec.setWidth (w+w) (bif e.getLsbD 0 then x ++ a ++ BitVec.ofNat 1 1
          else BitVec.ofNat (w+2) 0)) := by
  simp [read, signal hr ir, signal he ie, signal ha ia, signal hx ix, frame]

end CIRCTSSA.Private.Queue
