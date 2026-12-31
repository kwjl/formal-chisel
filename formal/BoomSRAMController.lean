import BoomSRAM

/- A controller returns ordinary register updates plus a finite packet per
   SRAM instance. Projection of dead native fields happens on each port's
   write data. The remaining data coordinates are those of the FIRRTL
   word. Addresses, lane enables, depth and port order cannot be projected. -/
namespace BoomSRAM

structure Shape where
  rows : Nat
  addressBits : Nat
  lanes : Nat
  bits : Nat
  order : List Nat
  deriving DecidableEq, Inhabited

def Shape.width (m : Shape) := m.rows * m.lanes * m.bits

def Shape.check (s : Shape) (a b : Pair) : Bool :=
  let l := a.bank
  let r := b.bank
  s.rows == l.depth && s.rows == r.depth && s.rows > 1 &&
  s.addressBits == Nat.log2 (s.rows - 1) + 1 &&
  s.lanes == l.lanes && s.lanes == r.lanes &&
  s.bits == r.bits && s.bits ≤ l.bits && (s.bits == l.bits || s.lanes == 1) &&
  s.order == l.writes.map Write.lane && s.order == r.writes.map Write.lane &&
  s.order.length * (1 + s.addressBits + s.bits) ≤ s.width

-- The array in the CIRCT controller has unpacked range [0:depth-1].
-- Its lowest bits hold the highest-address row. A validity vector uses
-- [depth-1:0], so validity is indexed by the original address.
def Shape.pack (s : Shape) (q : Words) : BitVec s.width :=
  (BitVec.ofBoolListLE (List.ofFn (n := s.width) fun i =>
    let lane := i.val / s.bits
    let row := s.rows - 1 - lane / s.lanes
    q row (lane % s.lanes) (i.val % s.bits))).cast (by simp)

theorem Shape.readBit (s : Shape) (p : Physical) (i : Nat) (h : i < s.width) :
    (s.pack (image p)).getLsbD i =
      (let l := i / s.bits
       let row := s.rows - 1 - l / s.lanes
       p.data row (l % s.lanes) (i % s.bits) && p.valid row (l % s.lanes)) := by
  simp only [pack, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD,
    List.getElem?_ofFn, dif_pos h, Option.getD_some, image]

-- Use one identifier per occurrence. A disabled mask lane carries zeros
-- in its packet even when a sibling sharing its address is enabled.
def Shape.storage (s : Shape) : Bank :=
  let writes := s.order.zipIdx.map fun (l, j) =>
    let id := toString j
    (⟨id, id, l, id⟩ : Write)
  ⟨"", s.rows, s.bits, s.lanes, "", "", writes, []⟩

def Shape.decode (s : Shape) (clear : Bool) (packet : Nat) : Signals :=
  let offset := fun (id : String) => id.toNat?.getD 0 * (1 + s.addressBits + s.bits)
  ⟨fun id => if id == "fcClear" then clear else packet.testBit (offset id),
   fun id => (packet >>> (offset id + 1)) % (2 ^ s.addressBits),
   fun id => (packet >>> (offset id + 1 + s.addressBits)) % (2 ^ s.bits)⟩

-- The controller is allowed to discard the payload command during reset.
-- Overapproximate those writes by any raw data, independently at every
-- reset. Validity still follows the real priority rule. No projection of
-- payload data is made at any active edge.
def Shape.advance (m : Shape) (p : Physical) (clear : Bool) (packet : Nat)
    (duringReset : Words) : Physical :=
  let r := sramStep m.storage (m.decode clear packet) p
  ⟨if clear then duringReset else r.data, r.valid⟩

theorem Shape.active (m : Shape) (p : Physical) (packet : Nat) (noise : Words) :
    image (m.advance p false packet noise) =
    clearStep m.storage (m.decode false packet) (image p) :=
  successor _ _ _

theorem Shape.reset (m : Shape) (p : Physical) (packet : Nat) (noise : Words) :
    image (m.advance p true packet noise) = fun _ _ _ => false := by
  funext r l b
  simp [advance, sramStep, image, decode]

theorem Shape.congruent (m : Shape) (p q : Physical) (clear : Bool) (packet : Nat)
    (a b : Words) (eq : image p = image q) :
    image (m.advance p clear packet a) = image (m.advance q clear packet b) := by
  cases clear with
  | false => rw [active, active, eq]
  | true => rw [reset, reset]

end BoomSRAM
