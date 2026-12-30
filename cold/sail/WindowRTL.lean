import WindowRTLViews
import RetireHW

/-! Busy state transition at the physical ROB rows inside BoomCore.
All responses carry their physical ROB index, distinct from the integer
register destination. A scalar transition below follows one row through
arbitrary simultaneous writes, allocation and rollback. -/
noncomputable section
namespace SailBridge.WindowRTL
open RetireHW WindowRTLViews
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
abbrev Row := BitVec 5
abbrev Id := BitVec 7
abbrev Word := BitVec 32

structure Port where
  valid : Bit
  idx : Id

structure Pins where
  state : BitVec 2
  tail : Row
  enq : Bit
  fence : Bit
  fencei : Bit
  mem : Port
  long : Port
  x : Port
  y : Port
  z : Port
  fp : Port
  late : Port
  ls0 : Port
  ls1 : Port
  ls2 : Port

def address (j : Lane) (r : Row) : Id := r ++ select j 0#2 1#2 2#2
def hit (p : Port) (i : Id) := p.valid = 1 ∧ p.idx = i
def external (u : Pins) (i : Id) :=
  hit u.mem i ∨ hit u.long i ∨ hit u.fp i ∨ hit u.late i ∨
  hit u.ls0 i ∨ hit u.ls1 i ∨ hit u.ls2 i
def clears (u : Pins) (i : Id) :=
  external u i ∨ hit u.x i ∨ hit u.y i ∨ hit u.z i

def alloc (u : Pins) (r : Row) := u.enq = 1 ∧ u.tail = r

noncomputable def tick (j : Lane) (u : Pins) (old : Word) : Word :=
  let rtl := select j bank0 bank1 bank2
  let v := rtl u.state u.tail u.enq u.fence u.fencei
    u.mem.valid u.mem.idx u.long.valid u.long.idx
    u.x.valid u.x.idx u.y.valid u.y.idx u.z.valid u.z.idx
    u.fp.valid u.fp.idx u.late.valid u.late.idx
    u.ls0.valid u.ls0.idx u.ls1.valid u.ls1.idx u.ls2.valid u.ls2.idx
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

theorem transition (j : Lane) (u : Pins) (old : Word) (r : Row) :
    bit (tick j u old) r = true ↔
      u.state ≠ 3 ∧ ¬clears u (address j r) ∧
      ((alloc u r ∧ u.fence = 0 ∧ u.fencei = 0) ∨ (¬alloc u r ∧ bit old r = true)) := by
  cases j <;>
    dsimp only [bit,tick,select,bank0,bank1,bank2,clears,external,address,hit,alloc,Id,Word,IntegerHW.Word,Bit,Row] <;>
    bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

-- The physical integer write and the registered ROB response share
-- the same ALU result. A killed write can still touch the file, but
-- no ROB wakeup may issue for it.
structure Result where
  alu : ALU
  idx : Id
  mask : BitVec 16
  predicated : Bit
  oldFlush : Bit

structure Branch where
  valid : Bit
  wrong : Bit
  tag : BitVec 4

structure Control where
  a : Branch
  b : Branch
  c : Branch
  flush : Bit

def cancel (p : Result) (b : Branch) : Prop :=
  b.valid = 1 ∧ b.wrong = 1 ∧ (p.mask >>> (0#12 ++ b.tag)).getLsbD 0 = true

def live (p : Result) (u : Control) : Prop :=
  p.alu.valid = 1 ∧ p.oldFlush = 0 ∧ ¬cancel p u.a ∧ ¬cancel p u.b ∧ ¬cancel p u.c

structure Accepted where
  port : Port
  dst : Id
  predicated : Bit
  flush : Bit

def accept (p : Result) (u : Control) : Accepted :=
  let (v,i,d,b,f) := capture p.alu.valid p.idx p.alu.dest p.mask p.predicated
    u.a.valid u.a.wrong u.a.tag u.b.valid u.b.wrong u.b.tag u.c.valid u.c.wrong u.c.tag
    u.flush p.oldFlush
  let (v',i',d',b') := consumer v i d b
  ⟨⟨v',i'⟩,d',b',f⟩

theorem delivered (p : Result) (u : Control) (i : Id) :
    (hit (accept p u).port i ↔ live p u ∧ p.idx = i) ∧
    (accept p u).dst = p.alu.dest ∧ (accept p u).predicated = p.predicated ∧
    (accept p u).flush = u.flush := by
  dsimp only [hit,accept,live,cancel,capture,consumer,Id,Bit]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

structure Triple where
  x : Result
  y : Result
  z : Result

def feed (p : Pins) (t : Triple) (c : Control) : Pins :=
  {p with x := (accept t.x c).port, y := (accept t.y c).port, z := (accept t.z c).port}

def result (t : Triple) (l : Lane) := select l t.x t.y t.z
def writePort (t : Triple) (l : Lane) := write t.x.alu t.y.alu t.z.alu l
def targets (t : Triple) (c : Control) (l : Lane) (i : Id) :=
  live (result t l) c ∧ (result t l).idx = i

theorem integerFile (t : Triple) (c : Control) (l : Lane) (i : Id)
    (aim : targets t c l i) (kind : (result t l).alu.kind = 0) :
    writePort t l = (1,(accept (result t l) c).dst,(result t l).alu.data) := by
  have matched := (delivered (result t l) c i).2.1
  have port := writes t.x.alu t.y.alu t.z.alu l
  have same : select l t.x.alu t.y.alu t.z.alu = (result t l).alu := by cases l <;> rfl
  dsimp only at port
  rw [same] at port
  rw [matched,writePort]
  exact Prod.ext (port.1.mpr ⟨aim.1.1,kind⟩) (Prod.ext port.2.1 port.2.2)

theorem causes (p : Pins) (t : Triple) (c : Control) (i : Id) :
    clears (feed p t c) i ↔ external p i ∨ ∃ l, targets t c l i := by
  dsimp only [clears,feed]
  rw [(delivered t.x c i).1,(delivered t.y c i).1,(delivered t.z c i).1]
  constructor
  · rintro (e|x|y|z)
    · exact .inl e
    · exact .inr ⟨.first,x⟩
    · exact .inr ⟨.second,y⟩
    · exact .inr ⟨.third,z⟩
  · rintro (e|⟨l,h⟩)
    · exact .inl e
    · cases l
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))

end SailBridge.WindowRTL
