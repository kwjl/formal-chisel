import CIRCTPacket
import CIRCTWireWidth
import CIRCTQueueLink

/- Derive a controller from the normalized memory driver's actual operands.
   A command has no feedback other than the earlier ordered writes. -/
namespace CIRCTSSA.Private.Row
deriving instance DecidableEq for Kind
deriving instance DecidableEq for Node
open Next Ports BoomSRAM
set_option maxHeartbeats 3000000

def word (d : Design) (f : Nat → Nat) (i : Nat) := (values d f)[i]!
def bit (d : Design) (f : Nat → Nat) (i : Nat) := word d f i != 0

theorem size {d : Design} (ok : d.Checked) (f : Nat → Nat) (i w : Nat)
    (hi : i < d.limit) (h : d.named.width i = w) : word d f i < 2 ^ w :=
  h ▸ bounded ok f i hi

theorem flag {d : Design} (ok : d.Checked) (f : Nat → Nat) (i : Nat)
    (hi : i < d.limit) (h : d.named.width i = 1) :
    word d f i = (bit d f i).toNat := by
  have k := size ok f _ _ hi h
  unfold bit
  rcases (show word d f i = 0 ∨ word d f i = 1 by omega) with eq | eq <;> rw [eq] <;> rfl

theorem gate (d : Design) (f : Nat → Nat) (i : Nat) (o : Node)
    (h : d.base ≤ i ∧ i < d.limit ∧ o.a < i ∧ o.b < i ∧ o.c < i)
    (op : d.named.node i = o) :
    word d f i = denote d.graph.widths (values d f) o := by
  obtain ⟨lo,hi,ha,hb,hc⟩ := h
  unfold word
  rw [wire _ i lo hi, op]
  cases o
  simp only at ha hb hc
  simp only [denote, prior _ ha, prior _ hb, prior _ hc]

theorem saved {d : Design} {rows : FabricReset.Cert.Pages} (ok : Next.Checked d rows)
    (f : Nat → Nat) (j n : Nat) (hj : j < d.regs) (out : slot d j = n) :
    (edge d rows (regs d f) (pins d f)).2[j]! = word d f n := by
  rw [exact_edge ok (by simp [regs, start, Design.base]) (by simp [pins, start, Design.base]),
    successor _ _ _ _ hj, out]
  rfl

theorem band (x y : Bool) : (x.toNat &&& y.toNat) = (x && y).toNat := by
  cases x <;> cases y <;> rfl
theorem bor (x y : Bool) : (x.toNat ||| y.toNat) = (x || y).toNat := by
  cases x <;> cases y <;> rfl
theorem inv (x : Bool) : (x.toNat ^^^ 1) = (!x).toNat := by cases x <;> rfl
theorem absorb (x y : Bool) : ((x && y) || (!x && y)) = y := by
  cases x <;> cases y <;> rfl

structure Command where
  enable : Bool
  address : Nat
  data : Nat
  lane : Nat

def put (s : Shape) (q : Nat) (p : Command) :=
  let pos := Memory.index s p.address
  let prior := Memory.priorRow s q pos
  let data := Memory.edit (s.lanes * s.bits) s.bits (p.lane * s.bits) prior p.data
  Memory.insertRow s q pos data

def step (s : Shape) (q : Nat) (p : Command) :=
  if p.enable then put s q p else q

def hold (s : Shape) (old : Nat) (ps : List Command) := ps.foldl (step s) old

def run (s : Shape) (reset : Bool) (old : Nat) (ps : List Command) :=
  if reset then 0 else hold s old ps

def active (ps : List Command) (x : Bool) := ps.foldr (fun p e => e || p.enable) x

theorem unchanged (s : Shape) (ps : List Command) (x : Bool) (q : Nat)
    (h : active ps x = false) : x = false ∧ hold s q ps = q := by
  unfold active hold at *
  induction ps with
  | nil => exact ⟨h,rfl⟩
  | cons p ps ih =>
    simp only [List.foldr_cons, Bool.or_eq_false_iff] at h
    simpa [step, h.2] using ih h.1

def mux (c a b : Nat) := if c = 0 then b else a

theorem nextPort (s : Shape) (p : Command) (q : Nat) :
    mux p.enable.toNat (put s q p) q = step s q p := by
  unfold mux step
  cases p.enable <;> rfl

theorem single (s : Shape) (r : Bool) (old : Nat) (p : Command) :
    mux (r || p.enable).toNat (mux (p.enable && !r).toNat (put s old p) 0) old =
      run s r old [p] := by
  simp only [run, hold, List.foldl_cons, List.foldl_nil, step]
  cases r <;> cases p.enable <;> rfl

theorem multiple (s : Shape) (r : Bool) (old : Nat) (ps : List Command) (p : Command) :
    let q := hold s old ps
    let keep := !r && !p.enable
    mux (active ps (!keep)).toNat
      (mux keep.toNat q (mux (p.enable && !r).toNat (put s q p) 0)) old =
      run s r old (ps ++ [p]) := by
  intro q keep
  have eq : hold s old (ps ++ [p]) = step s q p := by
    unfold hold
    rw [List.foldl_append]
    rfl
  simp only [run, eq, step]
  by_cases f : active ps (!keep) = false
  · obtain ⟨h, hq⟩ := unchanged s ps _ old f
    unfold keep at h
    cases hr : r <;> cases he : p.enable <;> simp [hr, he] at h
    rw [f, show q = old from hq]
    rfl
  · rw [show active ps (!keep) = true by simpa using f]
    unfold keep
    cases r <;> cases p.enable <;> rfl

theorem readAt (d : Design) (f : Nat → Nat) (i a b w n : Nat)
    (h : d.base ≤ i ∧ i < d.limit ∧ a < i ∧ b < i)
    (op : d.named.node i = ⟨.arrayGet,w,a,b,0⟩)
    (size : d.named.width a = n) :
    word d f i = if word d f b * w < n then slice (word d f a) (word d f b * w) w else 0 := by
  obtain ⟨lo,hi,ha,hb⟩ := h
  rw [gate d f i _ ⟨lo,hi,ha,hb,Nat.zero_lt_of_lt ha⟩ op]
  simp only [denote, Ports.width d a n (Nat.lt_trans ha hi) size]
  rfl

theorem injectAt (d : Design) (f : Nat → Nat) (i a b c w n : Nat)
    (h : d.base ≤ i ∧ i < d.limit ∧ a < i ∧ b < i ∧ c < i)
    (op : d.named.node i = ⟨.arrayInject,w,a,b,c⟩)
    (size : d.named.width c = n) :
    word d f i = Memory.inject w n (word d f a) (word d f b) (word d f c) := by
  rw [gate d f i _ h op, Memory.inject_eq,
    Ports.width d c n (Nat.lt_trans h.2.2.2.2 h.2.1) size]
  rfl

theorem constantAt (d : Design) (f : Nat → Nat) (i w a b c : Nat)
    (h : d.base ≤ i ∧ i < d.limit ∧ a < i ∧ b < i ∧ c < i)
    (op : d.named.node i = ⟨.constant,w,a,b,c⟩) :
    word d f i = a :=
  gate d f i _ h op

theorem andAt (d : Design) (f : Nat → Nat) (i w a b c : Nat)
    (h : d.base ≤ i ∧ i < d.limit ∧ a < i ∧ b < i ∧ c < i)
    (op : d.named.node i = ⟨.and,w,a,b,c⟩) :
    word d f i = (word d f a) &&& (word d f b) :=
  gate d f i _ h op

theorem orAt (d : Design) (f : Nat → Nat) (i w a b c : Nat)
    (h : d.base ≤ i ∧ i < d.limit ∧ a < i ∧ b < i ∧ c < i)
    (op : d.named.node i = ⟨.or,w,a,b,c⟩) :
    word d f i = (word d f a) ||| (word d f b) :=
  gate d f i _ h op

theorem xorAt (d : Design) (f : Nat → Nat) (i w a b c : Nat)
    (h : d.base ≤ i ∧ i < d.limit ∧ a < i ∧ b < i ∧ c < i)
    (op : d.named.node i = ⟨.xor,w,a,b,c⟩) :
    word d f i = (word d f a) ^^^ (word d f b) :=
  gate d f i _ h op

theorem subAt (d : Design) (f : Nat → Nat) (i w a b c : Nat)
    (h : d.base ≤ i ∧ i < d.limit ∧ a < i ∧ b < i ∧ c < i)
    (op : d.named.node i = ⟨.sub,w,a,b,c⟩) :
    word d f i = if word d f a < word d f b then 2^w + word d f a - word d f b else word d f a - word d f b :=
  gate d f i _ h op

theorem concatAt (d : Design) (f : Nat → Nat) (i w a b c : Nat)
    (h : d.base ≤ i ∧ i < d.limit ∧ a < i ∧ b < i ∧ c < i)
    (op : d.named.node i = ⟨.concat,w,a,b,c⟩) :
    word d f i = (word d f a * 2^c) ||| word d f b :=
  gate d f i _ h op

theorem muxAt (d : Design) (f : Nat → Nat) (i w a b c : Nat)
    (h : d.base ≤ i ∧ i < d.limit ∧ a < i ∧ b < i ∧ c < i)
    (op : d.named.node i = ⟨.mux,w,a,b,c⟩) :
    word d f i = Row.mux (word d f a) (word d f b) (word d f c) :=
  gate d f i _ h op

theorem extractAt (d : Design) (f : Nat → Nat) (i w a b c : Nat)
    (h : d.base ≤ i ∧ i < d.limit ∧ a < i ∧ b < i ∧ c < i)
    (op : d.named.node i = ⟨.extract,w,a,b,c⟩) :
    word d f i = CIRCTSSA.slice (word d f a) b w :=
  gate d f i _ h op

theorem rawWord {d : Design} (ok : d.Checked) (f : Nat → Nat) (j n : Nat)
    (hi : j < d.limit) (width : d.named.width j = n) :
    word d f j = (Logic.raw d f j n).toNat := by
  change word d f j = (BitVec.ofNat n (word d f j)).toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (size ok f j n hi width)]

theorem rawBit {d : Design} (ok : d.Checked) (f : Nat → Nat) (j : Nat)
    (hi : j < d.limit) (width : d.named.width j = 1) :
    bit d f j = (Logic.raw d f j 1).getLsbD 0 := by
  unfold bit
  rw [rawWord ok _ _ _ hi width]
  rcases BitVec.eq_zero_or_eq_one (Logic.raw d f j 1) with h|h <;> rw [h] <;> rfl

-- A packet is built by concatenating enabled fields with the first
-- writer at the low end. Command offsets count even disabled fields.
def chunk (n i p : Nat) := (p >>> (i * n)) % 2 ^ n

theorem low {k n : Nat} (x : BitVec k) (y : BitVec n) :
    chunk n 0 (x ++ y).toNat = y.toNat := by
  rw [chunk, Nat.zero_mul, Nat.shiftRight_zero, BitVec.toNat_append,
      ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt y.isLt]

theorem high {k n : Nat} (i : Nat) (x : BitVec k) (y : BitVec n) :
    chunk n (i+1) (x ++ y).toNat = chunk n i x.toNat := by
  have h : (x ++ y).toNat >>> n = x.toNat := by
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq,
      Nat.mul_comm, Nat.shiftRight_eq_div_pow, Nat.mul_add_div (Nat.two_pow_pos _),
      Nat.div_eq_of_lt y.isLt, Nat.add_zero]
  rw [chunk, Nat.succ_mul, Nat.add_comm (i*n) n, Nat.shiftRight_add, h]
  rfl

theorem top {n : Nat} (x : BitVec n) : chunk n 0 x.toNat = x.toNat := by
  simp [chunk, Nat.mod_eq_of_lt x.isLt]

def port (j lane : Nat) : BoomSRAM.Write :=
  let name := toString j
  ⟨name,name,lane,name⟩

def numbered (i : Nat) :=
  (toString i).toNat?.getD 0 = i ∧ (toString i == "fcClear") = false

private theorem parcel {m n p : Nat} (e : Bool) (a : BitVec n) (x : BitVec m)
    (h : p % 2^(m+n+1) = (Logic.frame n m e a x).toNat) :
    p.testBit 0 = e ∧ (e = true → ((p >>> 1) % 2^n = a.toNat ∧
      (p >>> (1+n)) % 2^m = x.toNat)) := by
  have t : p % 2^(m+n+1) % 2 = p % 2 := Nat.mod_mod_of_dvd p
    (Nat.pow_dvd_pow 2 (show 1 ≤ m+n+1 by omega))
  rw [h] at t
  cases e
  · rw [Nat.testBit_zero, ← t]; exact ⟨rfl, by simp⟩
  · change p % 2^(m+n+1) = ((x ++ a) ++ BitVec.ofNat 1 1).toNat at h
    change ((x ++ a) ++ BitVec.ofNat 1 1).toNat % 2 = p % 2 at t
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), Nat.shiftLeft_eq,
        Nat.mul_add_mod_self_right] at t
    refine ⟨by rw [Nat.testBit_zero, ← t]; rfl, fun _ => ?_⟩
    have q : (p >>> 1) % 2^(m+n) = (x ++ a).toNat := by
      rw [Nat.shiftRight_eq_div_pow, ← Nat.mod_mul_right_div_self, ← Nat.pow_add,
        Nat.add_comm 1, h, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _),
        Nat.shiftLeft_eq, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _),
        Nat.div_eq_of_lt (BitVec.isLt _), Nat.add_zero]
    constructor
    · rw [← Nat.mod_mod_of_dvd (p >>> 1) (Nat.pow_dvd_pow 2 (show n ≤ m+n by omega)), q]
      simpa [chunk] using low x a
    · rw [Nat.shiftRight_add, Nat.shiftRight_eq_div_pow, ← Nat.mod_mul_right_div_self, ← Nat.pow_add,
        Nat.add_comm n m, q, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt a.isLt,
        Nat.shiftLeft_eq, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _),
        Nat.div_eq_of_lt a.isLt, Nat.add_zero]

theorem unframe (s : Shape) (q packet index lane : Nat) (e : Bool)
    (a : BitVec s.addressBits) (x : BitVec s.bits) (id : numbered index)
    (field : chunk (s.bits+s.addressBits+1) index packet =
      (Logic.frame s.addressBits s.bits e a x).toNat) :
    Memory.ssaWrite s (s.decode false packet) q (port index lane) =
      step s q ⟨e,a.toNat,x.toNat,lane⟩ := by
  have e1 := parcel (p := packet >>> (index * (s.bits + s.addressBits + 1))) e a x field
  have off : 1 + s.addressBits + s.bits = s.bits + s.addressBits + 1 := by omega
  have en : packet.testBit (index * (s.bits + s.addressBits + 1)) = e := by
    simpa [Nat.testBit_shiftRight] using e1.1
  simp only [Memory.ssaWrite, Memory.select_eq, port, Shape.decode, id.1, id.2, off,
    Bool.false_eq_true, if_false, en, step, put]
  split
  · next enabled =>
    rw [Nat.shiftRight_add packet _ 1, (e1.2 enabled).1,
      Nat.add_assoc _ 1 s.addressBits, Nat.shiftRight_add packet, (e1.2 enabled).2]
  · rfl

end CIRCTSSA.Private.Row
