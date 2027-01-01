import all Init.Data.String.Search
import all Init.Data.String.Slice
import all Init.Data.String.Iterate
import all Init.Data.String.ToSlice
import all Init.Data.String.Defs
import all Init.Data.Repr
import CIRCTStore
import CIRCTQueue
import PrivateBridge

/- For a two-entry outbound queue the graph has a hold/clear/write
   decision. Check the actual control gates and payload operands. Relate
   the issued packet to the packed bank command, including its bit order. -/
namespace CIRCTSSA.Private.Queue
open Next Ports
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

def shape (w : Nat) : BoomSRAM.Shape := ⟨2, 1, 1, w, [0]⟩

theorem encoding {w : Nat} (h : 2 ≤ w) (a : BitVec 1) (x : BitVec w) :
    (frame w 0 1 a.toNat x.toNat).toNat = x.toNat * 4 + a.toNat * 2 + 1 := by
  unfold frame
  simp only [show (BitVec.ofNat 1 0).getLsbD 0 = false by rfl,
    show (BitVec.ofNat 1 1).getLsbD 0 = true by rfl, cond_true, cond_false,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.toNat_setWidth_of_le (show w+2 ≤ w+w by omega),
    BitVec.toNat_append, show (BitVec.ofNat 1 1).toNat = 1 by rfl]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by decide),
      ← Nat.shiftLeft_add_eq_or_of_lt a.isLt]
  simp only [Nat.shiftLeft_eq]
  omega

def key := toString (0 : Nat)
theorem keyId : key.toNat?.getD 0 = 0 := by
  have zero : "0".toNat? = some 0 := by
    simp only [String.toNat?, String.Slice.toNat?, String.Slice.isNat, String.Slice.foldl,
      ← Std.Iter.foldl_toList, String.Slice.toList_chars, String.copy_toSlice]
    rfl
  rw [show key = "0" by rfl, zero]
  rfl
theorem notClear : (key == "fcClear") = false := by decide +kernel

theorem encodeWrite {w : Nat} (h : 2 ≤ w) (a : BitVec 1) (x : BitVec w) (old : Nat) :
    Memory.packet (shape w) old false (frame w 0 1 a.toNat x.toNat).toNat =
      ⟨false, [⟨w+w, w, 1 - a.toNat, x.toNat⟩]⟩ := by
  rw [encoding h]
  let p := x.toNat * 4 + a.toNat * 2 + 1
  let i := (shape w).decode false p
  have en : i.guardVal key = true := by
    simp only [i, BoomSRAM.Shape.decode, keyId, notClear, Bool.false_eq_true, if_false, Nat.zero_mul, Nat.zero_add]
    change p.testBit 0 = true
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, p]
    omega
  have adr : i.address key = a.toNat := by
    simp only [i, BoomSRAM.Shape.decode, keyId, notClear, Bool.false_eq_true, if_false, Nat.zero_mul, Nat.zero_add]
    change (p >>> 1) % 2 = a.toNat
    rw [Nat.shiftRight_eq_div_pow]
    unfold p
    omega
  have dat : i.value key = x.toNat := by
    simp only [i, BoomSRAM.Shape.decode, keyId, notClear, Bool.false_eq_true, if_false, Nat.zero_mul, Nat.zero_add]
    change (p >>> 2) % (2^w) = x.toNat
    rw [Nat.shiftRight_eq_div_pow, show p / 2^2 = x.toNat by unfold p; omega,
        Nat.mod_eq_of_lt x.isLt]
  change Next.Packet.mk false (Memory.emit (shape w) i old [⟨key,key,0,key⟩]) = _
  simp only [Memory.emit, en, if_true, Memory.rowWrite, adr, dat]
  have bound : a.toNat ≤ 1 := by omega
  simp [Memory.index, denote, shape, BoomSRAM.Shape.width, Memory.edit, Memory.cut,
    Memory.joinParts, Nat.not_lt.mpr bound, Nat.two_mul, show w ≠ 0 by omega]


-- Control logic as emitted by both exports. The row index is reversed.
def request (w r e a x : Nat) : Packet :=
  if (r ||| e) = 0 then ⟨false, []⟩
  else if (e &&& (r ^^^ 1)) = 0 then ⟨true, []⟩
  else ⟨false, [⟨w+w, w, if 1 < a then 3 - a else 1 - a, x⟩]⟩

theorem roundtrip {w : Nat} (h : 2 ≤ w) (r e a : BitVec 1) (x : BitVec w) (old : Nat) :
    request w r.toNat e.toNat a.toNat x.toNat =
      Memory.packet (shape w) old (r.getLsbD 0) (frame w r.toNat e.toNat a.toNat x.toNat).toNat := by
  rcases (BitVec.eq_zero_or_eq_one r) with h0 | h0 <;> subst r
  · rcases (BitVec.eq_zero_or_eq_one e) with h1 | h1 <;> subst e
    · have disabled : ((shape w).decode false 0).guardVal key = false := by
        simp only [BoomSRAM.Shape.decode, keyId, notClear, Bool.false_eq_true, if_false,
          Nat.zero_mul, Nat.zero_add]
        rfl
      have zero : (frame w 0 0 a.toNat x.toNat).toNat = 0 := by
        change (BitVec.setWidth (w+w) (BitVec.ofNat (w+2) 0)).toNat = 0
        simp
      change Packet.mk false [] = Memory.packet (shape w) old false (frame w 0 0 _ _).toNat
      rw [zero]
      change _ = Packet.mk false (Memory.emit (shape w) _ old [⟨key,key,0,key⟩])
      rw [Memory.emit, disabled]
      rfl
    · change request w 0 1 a.toNat x.toNat = Memory.packet _ old false (frame w 0 1 _ _).toNat
      rw [encodeWrite h]
      simp [request, show ¬1 < a.toNat by omega]
  · rcases (BitVec.eq_zero_or_eq_one e) with h1 | h1 <;> subst e <;> rfl

structure Path where
  reset : Nat
  enable : Nat
  addr : Nat
  data : Nat
  one : Nat
  test : Nat
  inv : Nat
  guard : Nat
  offset : Nat
  put : Nat
  active : Nat
  result : Nat

def Path.recipe (p : Path) (w : Nat) : Plan :=
  .branch p.result p.test
    (.branch p.active p.guard (.write p.put (w+w) w p.offset p.data .hold) .clear) .hold

structure Path.Checked (p : Path) (d : Design) (j w : Nat) : Prop where
  plan : decode d (d.inputs.size + j) w 24 (slot d j) = p.recipe w
  bounds : d.base ≤ p.one ∧ p.one < d.limit ∧
    d.base ≤ p.test ∧ p.test < d.limit ∧ d.base ≤ p.inv ∧ p.inv < d.limit ∧
    d.base ≤ p.guard ∧ p.guard < d.limit ∧ d.base ≤ p.offset ∧ p.offset < d.limit
  deps : p.test < p.result ∧ p.guard < p.active ∧ p.data < p.put ∧ p.offset < p.put ∧
    p.reset < p.test ∧ p.enable < p.test ∧ p.enable < p.guard ∧ p.inv < p.guard ∧
    p.reset < p.inv ∧ p.one < p.inv ∧ p.one < p.offset ∧ p.addr < p.offset
  unit : d.named.node p.one = ⟨.constant,1,1,0,0⟩
  outer : d.named.node p.test = ⟨.or,1,p.reset,p.enable,0⟩
  neg : d.named.node p.inv = ⟨.xor,1,p.reset,p.one,0⟩
  inner : d.named.node p.guard = ⟨.and,1,p.enable,p.inv,0⟩
  sub : d.named.node p.offset = ⟨.sub,1,p.one,p.addr,0⟩

def issued (d : Design) (j w : Nat) (f : Nat → Nat) :=
  (decode d (d.inputs.size + j) w 24 (slot d j)).issue (wires d (regs d f) (pins d f))

theorem controls {p : Path} {d : Design} {j w : Nat} (c : p.Checked d j w) (f : Nat → Nat) :
    let v := wires d (regs d f) (pins d f)
    issued d j w f = request w v[p.reset]! v[p.enable]! v[p.addr]! v[p.data]! := by
  intro v
  have step := wire_eq (d := d) (s := regs d f) (u := pins d f)
    (by simp [regs, start, Design.base]) (by simp [pins, start, Design.base])
  obtain ⟨a,b,g,i,k,l,m,n,o,q⟩ := c.bounds
  obtain ⟨f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12⟩ := c.deps
  simp only [issued, c.plan, Path.recipe, Plan.issue, sample, prior _ f1, prior _ f2,
    prior _ f3, prior _ f4, List.nil_append, step _ g i, step _ m n, step _ o q,
    c.outer, c.inner, c.sub, denote, prior _ f5, prior _ f6, prior _ f7, prior _ f8,
    prior _ f11, prior _ f12, step _ k l, step _ a b, c.neg, c.unit, prior _ f9, prior _ f10]
  unfold request v
  split <;> rfl


theorem linked {p : Path} {d : Design} {j w : Nat} (c : p.Checked d j w) (h : 2 ≤ w)
    {f : Nat → Nat} {r e a : BitVec 1} {x : BitVec w}
    (hr : Holds d f p.reset r) (he : Holds d f p.enable e) (ha : Holds d f p.addr a)
    (hx : Holds d f p.data x) (ir : p.reset < d.limit) (ie : p.enable < d.limit)
    (ia : p.addr < d.limit) (ix : p.data < d.limit) (old : Nat) :
    issued d j w f = Memory.packet (shape w) old (r.getLsbD 0)
        (Queue.read d f w p.reset p.enable p.addr p.data).toNat := by
  rw [controls c]
  simp only [Queue.read, signal hr ir, signal he ie, signal ha ia, signal hx ix]
  exact roundtrip h r e a x old

theorem reset (x : BitVec 1) : x.getLsbD 0 = decide (x = 1) := by
  rcases BitVec.eq_zero_or_eq_one x with h | h <;> subst x <;> rfl


theorem saved {d : Design} {rows : FabricReset.Cert.Pages} (j : Nat) (f : Nat → Nat)
    (hj : j < d.regs) (mem : Nat.beq (rows.read 19 j) 0 = false) :
    (edge d rows (regs d f) (pins d f)).2[j]! =
      (issued d j (rows.read 19 j) f).apply
        (BitVec.ofNat (d.named.width (d.inputs.size+j)) (f (d.inputs.size+j))).toNat := by
  simp only [edge, getElem!_def, Array.getElem?_ofFn, dif_pos hj, Option.getD_some,
    commit, mem, cond_false, issued]
  have h : d.inputs.size + j < d.base := Nat.add_lt_add_left hj _
  have e : (regs d f)[j]! =
      (BitVec.ofNat (d.named.width (d.inputs.size+j)) (f (d.inputs.size+j))).toNat := by
    simp [regs, start, getElem!_def, Array.getElem?_extract, h, show j < d.base - d.inputs.size by omega]
  rw [getElem!_def] at e
  rw [e]

end CIRCTSSA.Private.Queue
