import WindowRTL
import RobReachViews

/-! Clocked allocation, retirement, branch cancellation and rollback in
the three banks of the linked BOOM v4 ROB. Reset clears validity even
when the old contents, completion inputs and dispatch are arbitrary. -/
namespace SailBridge.RobReach
open RetireHW WindowRTL RobReachViews
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

abbrev Index := BitVec 7

def bankNo (j : Lane) := select j 0#2 1#2 2#2
def high (b : Index) := b.extractLsb' 2 5
def low (b : Index) := b.extractLsb' 0 2

def younger (j : Lane) (head : Row) (b : Index) (r : Row) :=
  high b - head < r - head ∨ (r = high b ∧ low b < bankNo j)

def marked (j : Lane) (r : Row) (rows same : Word) (banks : BitVec 3) :=
  bit rows r = true ∨ (bit same r = true ∧ banks.getLsbD (select j 0 1 2) = true)

theorem cancelled (j : Lane) (h : Row) (b : Index) (r : Row) :
    let (rows,same,banks) := masks h b
    marked j r rows same banks ↔ younger j h b r := by
  cases j <;> dsimp only [masks,marked,bit,younger,bankNo,high,low,select,Row,Index,Word,IntegerHW.Word] <;>
    bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

def routedIndex (rst : Bit) (tail : Row) (lsb : BitVec 2) (j : Lane) :=
  let (v,a,b,c) := routed rst tail lsb
  (v,select j a b c)

theorem connected (rst : Bit) (tail : Row) (lsb : BitVec 2) (j : Lane) :
    routedIndex rst tail lsb j = (rst,address j tail) := by
  cases j <;> simp only [routedIndex,routed,select,address,Row,Bit,Prod.mk.injEq] <;>
    bv_decide

theorem crossedIndex (rst : Bit) (tail : Row) (lsb : BitVec 2) :
    (crossed rst tail lsb).2.2.1 ≠ (routedIndex rst tail lsb .second).2 := by
  rw [connected]
  dsimp only [crossed,address,select,Row,Bit]
  bv_decide

-- The cut between commit generation and the valid flops is the same
-- for all three outputs. Architectural suppression occurs downstream.
theorem commitLink (x y z : Bit) : commit x y z = (x,y,z) := by rfl

structure Ctl where
  rst : Bit
  head : Row
  tail : Row
  state : BitVec 2
  miss : Bit
  branch : Index

def validWord (j : Lane) (q : Ctl) (c e : Bit) (rows same : Word)
    (banks : BitVec 3) (old : Word) : Word :=
  let rtl := select j valid0 valid1 valid2
  let v := rtl q.head q.tail q.state q.rst q.miss rows same banks c e
    (old.extractLsb' 0 1) (old.extractLsb' 1 1) (old.extractLsb' 2 1) (old.extractLsb' 3 1)
    (old.extractLsb' 4 1) (old.extractLsb' 5 1) (old.extractLsb' 6 1) (old.extractLsb' 7 1)
    (old.extractLsb' 8 1) (old.extractLsb' 9 1) (old.extractLsb' 10 1) (old.extractLsb' 11 1)
    (old.extractLsb' 12 1) (old.extractLsb' 13 1) (old.extractLsb' 14 1) (old.extractLsb' 15 1)
    (old.extractLsb' 16 1) (old.extractLsb' 17 1) (old.extractLsb' 18 1) (old.extractLsb' 19 1)
    (old.extractLsb' 20 1) (old.extractLsb' 21 1) (old.extractLsb' 22 1) (old.extractLsb' 23 1)
    (old.extractLsb' 24 1) (old.extractLsb' 25 1) (old.extractLsb' 26 1) (old.extractLsb' 27 1)
    (old.extractLsb' 28 1) (old.extractLsb' 29 1) (old.extractLsb' 30 1) (old.extractLsb' 31 1)
  let (b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31) := v
  b31 ++ b30 ++ b29 ++ b28 ++ b27 ++ b26 ++ b25 ++ b24 ++
  b23 ++ b22 ++ b21 ++ b20 ++ b19 ++ b18 ++ b17 ++ b16 ++
  b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8 ++
  b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0

def survives (j : Lane) (q : Ctl) (c : Bit) (r : Row) :=
  q.rst = 0 ∧ q.state ≠ 3 ∧ ¬(c = 1 ∧ q.head = r) ∧ ¬(q.miss = 1 ∧ younger j q.head q.branch r)

theorem valids (j : Lane) (q : Ctl) (c e : Bit) (rows same : Word)
    (banks : BitVec 3) (old : Word) (r : Row) :
    bit (validWord j q c e rows same banks old) r = true ↔
      (e = 1 ∧ q.tail = r ∨ bit old r = true) ∧ q.rst = 0 ∧ q.state ≠ 3 ∧
      ¬(c = 1 ∧ q.head = r) ∧ ¬(q.miss = 1 ∧ marked j r rows same banks) := by
  cases j <;>
    dsimp only [validWord,valid0,valid1,valid2,select,bit,marked,Row,Word,Bit,IntegerHW.Word] <;>
    bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

def tickValid (j : Lane) (q : Ctl) (c e : Bit) (w : Word) :=
  let (rows,same,banks) := masks q.head q.branch
  validWord j q c e rows same banks w

theorem transition (j : Lane) (q : Ctl) (c e : Bit) (w : Word) (r : Row) :
    bit (tickValid j q c e w) r = true ↔
      (e = 1 ∧ q.tail = r ∨ bit w r = true) ∧ survives j q c r := by
  have m := cancelled j q.head q.branch r
  unfold tickValid
  generalize masks q.head q.branch = t at *
  obtain ⟨rows,same,banks⟩ := t
  change marked j r rows same banks ↔ _ at m
  dsimp only [survives]
  rw [valids,m]


abbrev Trio (α : Type) := Lane → α

structure Out where
  head : Row
  tail : Row
  part : Bit
  rd : Row
  ren : Bit
  wr : Row
  wen : Bit
  mask : BitVec 3

def packetBits (v : Trio Bit) := v .third ++ v .second ++ v .first

-- Turn a packed bank back into its individual flip-flop ports.
def bits {α : Type} (v : Word) (k :
    Bit → Bit → Bit → Bit → Bit → Bit → Bit → Bit →
    Bit → Bit → Bit → Bit → Bit → Bit → Bit → Bit →
    Bit → Bit → Bit → Bit → Bit → Bit → Bit → Bit →
    Bit → Bit → Bit → Bit → Bit → Bit → Bit → Bit →
    α) : α :=
  k
    (v.extractLsb' 0 1) (v.extractLsb' 1 1) (v.extractLsb' 2 1) (v.extractLsb' 3 1)
    (v.extractLsb' 4 1) (v.extractLsb' 5 1) (v.extractLsb' 6 1) (v.extractLsb' 7 1)
    (v.extractLsb' 8 1) (v.extractLsb' 9 1) (v.extractLsb' 10 1) (v.extractLsb' 11 1)
    (v.extractLsb' 12 1) (v.extractLsb' 13 1) (v.extractLsb' 14 1) (v.extractLsb' 15 1)
    (v.extractLsb' 16 1) (v.extractLsb' 17 1) (v.extractLsb' 18 1) (v.extractLsb' 19 1)
    (v.extractLsb' 20 1) (v.extractLsb' 21 1) (v.extractLsb' 22 1) (v.extractLsb' 23 1)
    (v.extractLsb' 24 1) (v.extractLsb' 25 1) (v.extractLsb' 26 1) (v.extractLsb' 27 1)
    (v.extractLsb' 28 1) (v.extractLsb' 29 1) (v.extractLsb' 30 1) (v.extractLsb' 31 1)

def drive (q : Ctl) (p hold : Bit) (e c : Trio Bit) (w : Trio Word) :=
  let ctl := pointers q.head q.tail q.state q.rst q.miss q.branch p hold
    (e .first) (e .second) (e .third) (c .first) (c .second) (c .third)
  let (h,t,s,rd,re,wr,we,m) := bits (w .third) (bits (w .second) (bits (w .first) ctl))
  Out.mk h t s rd re wr we m

def fullRow (q : Ctl) (p : Bit) (c : Trio Bit) (w : Trio Word) :=
  packetBits c ≠ 0 ∧ packetBits c = packetBits (fun j => BitVec.ofBool (bit (w j) q.head)) ∧
    ¬(p = 1 ∧ q.head = q.tail ∧ q.miss = 0)

theorem pointerStep (q : Ctl) (p hold : Bit) (e c : Trio Bit) (w : Trio Word) :
    let v := drive q p hold e c w
    (q.rst = 1 → v.head = 0 ∧ v.tail = 0 ∧ v.part = 0) ∧
    (q.rst = 0 → v.rd = v.head ∧
      (v.head = q.head+1 ↔ fullRow q p c w) ∧
      (¬fullRow q p c w → v.head = q.head) ∧
      (q.state = 3 → v.tail = q.head) ∧
      (q.state ≠ 3 → q.miss = 1 → v.tail = high q.branch + 1) ∧
      (q.state ≠ 3 → q.miss = 0 →
        (v.tail = q.tail+1 ↔ packetBits e ≠ 0 ∧ hold = 0) ∧
        (v.tail = q.tail ↔ packetBits e = 0 ∨ hold = 1)) ∧
      (v.part = 1 ↔ q.miss = 0 ∧
        (packetBits e = 0 ∧ p = 1 ∨ packetBits e ≠ 0 ∧ hold = 1))) ∧
    v.ren = 1 ∧ v.wr = q.tail ∧ v.wen = 1 ∧ v.mask = packetBits e := by
  dsimp only [drive,pointers,bits,bit,fullRow,packetBits,high,Index,Row,Word,Bit,IntegerHW.Word]
  bv_decide -structures -enums -fixedInt -andFlattening -embeddedConstraintSubst

end SailBridge.RobReach
