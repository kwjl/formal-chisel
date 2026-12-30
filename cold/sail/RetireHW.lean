import RetireViews
import PipelineHW

namespace RetireHW
open IntegerHW RetireViews
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
abbrev Bit := BitVec 1

-- All late-result and fault inputs stay symbolic. A replayed memory result
-- can own the RF port even when the current instruction does not retire.
structure Side where
  valid : Bit
  exception : Bit
  replay : Bit
  rocc : Bit
  nack : Bit
  faults : BitVec 6
  resp : Bit
  hasData : Bit
  retry : Bit
  tag : BitVec 7
  data : Data
  csr : Data
  late : Bit
  lateDst : BitVec 5
  lateData : Data

def fire (p : Side) : Prop :=
  p.valid = 1 ∧ p.exception = 0 ∧ p.replay = 0 ∧ p.nack = 0 ∧ p.rocc = 0

def collision (p : Side) : Prop := p.resp = 1 ∧ p.hasData = 1 ∧ p.tag.getLsbD 0 = false

def rocket (p : Side) (w : Word) (ctrl : BitVec 12) (v : Data) :=
  let fault := fun i => p.faults.extractLsb' i 1
  retireRocket p.valid p.exception p.replay (ctrl.extractLsb' 5 1) p.rocc
    (ctrl.extractLsb' 2 1) (ctrl.extractLsb' 9 3) w v p.nack
    (fault 0) (fault 1) (fault 2) (fault 3) (fault 4) (fault 5)
    p.resp p.hasData p.retry p.tag p.data p.csr p.late p.lateDst p.lateData

-- The 31-entry RF uses the bitwise complement of the architectural
-- address, and has no cell for x0. The collision condition only affects
-- the write mux. Replay, exception and nack also gate CSR retirement.
theorem rocket_ok (p : Side) (w : Word) (ctrl : BitVec 12) (v : Data)
    (integer : ctrl = 5 ∨ ctrl = 7) :
    let (retire,trap,we,addr,data) := rocket p w ctrl v
    (retire = 1 ↔ fire p) ∧ trap = p.exception ∧
    (fire p → ¬collision p → we = BitVec.ofBool (d w != 0) ∧ addr = ~~~(d w) ∧ data = v) ∧
    (¬fire p → p.late = 0 → ¬collision p → we = 0) := by
  dsimp only [rocket,retireRocket,fire,collision,d]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

inductive Lane where
  | first | second | third

def select {α} (j : Lane) (x y z : α) : α :=
  match j with
  | .first => x
  | .second => y
  | .third => z

structure ALU where
  valid : Bit
  kind : BitVec 2
  dest : BitVec 7
  data : Data

def write (x y z : ALU) (j : Lane) :=
  let (p,a,b,q,c,d,r,e,f) := boomWrite x.valid x.kind x.dest x.data
    y.valid y.kind y.dest y.data z.valid z.kind z.dest z.data
  select j (p,a,b) (q,c,d) (r,e,f)

theorem writes (x y z : ALU) (j : Lane) :
    let s := select j x y z
    let (enable,pdst,data) := write x y z j
    (enable = 1 ↔ s.valid = 1 ∧ s.kind = 0) ∧ pdst = s.dest ∧ data = s.data := by
  cases j <;> dsimp only [select,write,boomWrite] <;> bv_decide

structure Bank where
  valid : Word
  busy : Word
  exception : Word
  predicated : Word

structure Rob where
  head : BitVec 5
  state : BitVec 2
  block0 : Bit
  block2 : Bit
  stall : Bit
  missed : Bit
  a : Bank
  b : Bank
  c : Bank

def packet (r : Rob) :=
  boomSlotsPacked r.head r.state r.block0 r.block2 r.stall r.missed
    r.a.valid r.a.busy r.a.exception r.a.predicated
    r.b.valid r.b.busy r.b.exception r.b.predicated
    r.c.valid r.c.busy r.c.exception r.c.predicated

def slot (r : Rob) (j : Lane) :=
  let (x,y,z,p,q,t) := packet r
  select j (x,p) (y,q) (z,t)

def bit (v : Word) (i : BitVec 5) := (v >>> (0#27 ++ i)).getLsbD 0

def good (r : Rob) (b : Bank) :=
  bit b.busy r.head = false ∧ bit b.exception r.head = false

def clear (r : Rob) (b : Bank) := bit b.valid r.head = true → good r b

def ready (r : Rob) (j : Lane) :=
  let b := select j r.a r.b r.c
  (r.state = 1 ∨ r.state = 2) ∧ r.block0 = 0 ∧ r.block2 = 0 ∧
  r.stall = 0 ∧ r.missed = 0 ∧ bit b.valid r.head = true ∧ good r b ∧
  select j True (clear r r.a) (clear r r.a ∧ clear r r.b)

def architectural (r : Rob) (j : Lane) :=
  ready r j ∧ bit (select j r.a r.b r.c).predicated r.head = false

-- Every head position and all three lanes, including bubbles and blocked
-- predecessors. Predication suppresses architectural effects only.
theorem slots (r : Rob) (j : Lane) :
    ((slot r j).1 = 1 ↔ ready r j) ∧ ((slot r j).2 = 1 ↔ architectural r j) := by
  cases j <;> dsimp only [slot,packet,boomSlotsPacked,boomSlots,architectural,ready,
    good,clear,bit,select,Bit,Word] <;>
    bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

end RetireHW

namespace RetireHW
open IntegerHW RetireViews
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

structure Earlier where
  inst : Word
  data : Data
  pc : BitVec 40
  ctrl : BitVec 12
  valid : Bit
  flush : Bit

-- The older WB instruction at this EX edge is distinct from the
-- WB payload at the following MEM edge. Retain the old MEM state as
-- arbitrary inputs to the translated enable muxes.
structure Advance where
  mem : Earlier
  wb : Earlier
  redirect : Bit
  loadUse : Bit
  priorWbMem : Bit
  response : Bit
  reqReady : Bit
  divReady : Bit
  oldReplay : Bit
  oldXcpt : Bit
  oldInterrupt : Bit
  replayNext : Bit
  fpu : Data
  fpuNack : Bit
  debug : BitVec 4
  eret : Bit

-- Accepted nontrapping EX payload. No assumption about MEM valid,
-- replay, exception or interrupt is passed to the WB transition.
def memStatus (u : Advance) (ctrl : BitVec 12) :=
  IntegerViews.rocketMem 1 0 0 0 (ctrl.extractLsb' 5 1) (ctrl.extractLsb' 4 1)
    u.priorWbMem u.response u.reqReady u.divReady u.loadUse
    u.mem.valid u.oldReplay u.oldXcpt u.oldInterrupt u.redirect

def advance (u : Advance) (w : Word) (pc : BitVec 40) (ctrl : BitVec 12) (v : Data) :=
  let a := u.mem
  let b := u.wb
  let (i,wr,value,mem,csr,fp,jump,addr) :=
    executeRocket w 1 0 0 pc (ctrl.extractLsb' 2 1) v a.inst a.valid a.flush a.data
      (a.ctrl.extractLsb' 2 1) (ctrl.extractLsb' 5 1) (ctrl.extractLsb' 9 3)
      (ctrl.extractLsb' 8 1) (ctrl.extractLsb' 7 1) (a.ctrl.extractLsb' 5 1)
      (a.ctrl.extractLsb' 9 3) (a.ctrl.extractLsb' 8 1) (a.ctrl.extractLsb' 7 1) a.pc
  -- Plain integer instruction, C enabled, no older WB fault, replay
  -- or accelerator op. Branch/SFENCE/watchpoint inputs are inactive.
  let d := fun k => u.debug.extractLsb' k 1
  let (present,replay,exc,interrupt) := memStatus u ctrl
  validRocket present replay interrupt exc fp wr jump value
    (b.ctrl.extractLsb' 2 1) b.data u.fpu 4 0 addr i 0 0 0 0 b.inst b.pc
    mem (b.ctrl.extractLsb' 5 1) csr (b.ctrl.extractLsb' 9 3)
    b.valid 0 0 b.flush 0 0 0 0 0 0 0 0 u.eret u.fpuNack 0 0 (d 0) (d 1) (d 2) (d 3)
    u.replayNext 0

def clearPath (u : Advance) :=
  ¬(u.mem.valid = 1 ∧ u.mem.flush = 1) ∧ u.redirect = 0 ∧
    ¬(u.priorWbMem = 1 ∧ u.response = 0 ∧ u.loadUse = 1) ∧
    u.replayNext = 0 ∧ u.wb.flush = 0 ∧ u.eret = 0

theorem status (u : Advance) (ctrl : BitVec 12) (plain : ctrl = 5 ∨ ctrl = 7) :
    let (present,replay,exc,interrupt) := memStatus u ctrl
    (present = 1 ↔ u.redirect = 0 ∧
      ¬(u.priorWbMem = 1 ∧ u.response = 0 ∧ u.loadUse = 1)) ∧
    (replay = 1 ↔ u.redirect = 0 ∧
      u.priorWbMem = 1 ∧ u.response = 0 ∧ u.loadUse = 1) ∧
    exc = 0 ∧ interrupt = 0 := by
  simp only [memStatus,IntegerViews.rocketMem,Bit] at *
  bv_decide

theorem intact (u : Advance) (w : Word) (pc : BitVec 40) (ctrl : BitVec 12)
    (v : Data) (plain : ctrl = 5 ∨ ctrl = 7) (path : clearPath u) :
    advance u w pc ctrl v = (1,v,w,pc,0,0,1,0,0,0) := by
  simp only [advance,clearPath,memStatus,IntegerViews.rocketMem,executeRocket,validRocket,Prod.mk.injEq,Word,Bit,Data] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

structure Recent where
  row : BitVec 5
  live : Bit
  payload : BitVec 30

structure Bypasses where
  a : Recent
  b : Recent
  c : Recent
  d : Recent
  e : Recent
  f : Recent
  row : BitVec 90

def destination (h : BitVec 5) (q : Bypasses) (j : Lane) :=
  let (a,x,k,b,y,l,c,z,m) :=
    boomDest h q.a.row q.a.live q.a.payload q.b.row q.b.live q.b.payload
      q.c.row q.c.live q.c.payload q.d.row q.d.live q.d.payload
      q.e.row q.e.live q.e.payload q.f.row q.f.live q.f.payload q.row
  select j (a,x,k) (b,y,l) (c,z,m)

def latest (h : BitVec 5) (q : Bypasses) (j : Lane) :=
  let f := select j q.a q.b q.c
  let g := select j q.d q.e q.f
  if f.row = h ∧ f.live = 1 then f.payload else
  if g.row = h ∧ g.live = 1 then g.payload else
  select j (q.row.extractLsb' 0 30) (q.row.extractLsb' 30 30) (q.row.extractLsb' 60 30)

theorem fields (h : BitVec 5) (q : Bypasses) (j : Lane) :
    let t := latest h q j
    destination h q j = (t.extractLsb' 14 6,t.extractLsb' 7 7,t.extractLsb' 20 2) := by
  cases j <;> simp only [latest,destination,boomDest,select,Prod.mk.injEq,Bit] <;> bv_decide

end RetireHW

namespace RetireHW
open IntegerHW
set_option maxRecDepth 16384

-- Connect the computed WB register tuple to the actual CSR and RF pins.
-- Side's first four fields are ignored here. They come from advance.
def result (u : Advance) (p : Side) (w : Word) (pc : BitVec 40) (ctrl : BitVec 12) (v : Data) :=
  let (wr,value,i,addr,mem,csr,valid,exc,replay,rocc) := advance u w pc ctrl v
  let pins := {p with valid, exception := exc, replay, rocc}
  (i,addr,rocket pins i (csr ++ 0#3 ++ mem ++ 0#2 ++ wr ++ 0#2) value)

theorem result_ok (u : Advance) (p : Side) (w : Word) (pc : BitVec 40)
    (ctrl : BitVec 12) (v : Data) (integer : ctrl = 5 ∨ ctrl = 7)
    (ok : clearPath u) (free : ¬collision p) :
    let (inst,addr,retire,trap,we,rd,data) := result u p w pc ctrl v
    inst = w ∧ addr = pc ∧ (retire = 1 ↔ p.nack = 0) ∧ trap = 0 ∧
    (retire = 1 → we = BitVec.ofBool (d w != 0) ∧ rd = ~~~(d w) ∧ data = v) := by
  rw [result,intact u w pc ctrl v integer ok]
  simp only [rocket,RetireViews.retireRocket,collision,d] at *
  bv_decide

end RetireHW
