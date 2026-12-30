import PipeRTL
import MixedSchedule

/-! Derive the Rocket stall and EX replay controls from the ID, EX,
MEM and WB register state and the integer scoreboard. -/
noncomputable section
namespace SailBridge.PipeRTL
open Reach IntegerHW Retirement
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

-- Remaining decode pins, pipeline control fields and other execution
-- ports are arbitrary each cycle. Source indices are the I-buffer fields.
structure Side where
  use1 : B
  use2 : B
  define : B
  other : BitVec 5
  idcsr : BitVec 3
  xdiv : B
  xwfd : B
  slow : B
  mul : B
  mdiv : B
  mvec : B
  mwfd : B
  wdiv : B
  wvec : B
  wwfd : B
  fpScore : W
  ready : B
  extra : BitVec 15

structure Registers where
  pipe : Pipe
  score : W
  useLoad : B

def hazards (r : Registers) (i : Input) (s : Side) :=
  let q := r.pipe
  let bit := fun j => s.extra.extractLsb' j 1
  let other := fun j => s.other.extractLsb' j 1
  PipeRTLViews.decode s.use1 s.use2 s.define (other 0) (other 1) (other 2) (other 3) (other 4)
    s.idcsr (a i.insn) (b i.insn) (d i.insn) (i.insn.extractLsb' 27 5) i.insn i.valid i.replay
    i.redirect (tick q i).redirect i.interrupt
    q.x.valid q.x.insn q.x.write q.x.mem s.xdiv q.xfp q.x.csr q.xjump s.xwfd
    q.m.valid q.m.insn q.m.write q.m.mem s.slow q.m.csr s.mul s.mdiv q.mfp q.mrocc s.mvec s.mwfd
    q.w.valid q.w.insn q.w.mem q.w.write q.wrocc s.wdiv s.wvec s.wwfd
    r.score s.fpScore r.useLoad (bit 0) (bit 1) (bit 2) (bit 3) (bit 4) i.late i.lateDst
    (bit 5) (bit 6) (bit 7) (bit 8) (bit 9) (bit 10) (bit 11) (bit 12) (bit 13)
    (bit 14) i.resp i.hasData i.dataReplay i.tag

def replayEX (r : Registers) (i : Input) (s : Side) :=
  PipeRTLViews.retry r.pipe.x.valid i.xreplay r.pipe.x.mem s.xdiv r.useLoad
    r.pipe.w.mem i.resp s.ready (s.extra.extractLsb' 3 1)

def wired (r : Registers) (i : Input) (s : Side) :=
  {i with stall := (hazards r i s).1, retry := replayEX r i s}

def scorePins (rst : B) (r : Registers) (i : Input) (s : Side) :=
  let q := r.pipe
  let f := fun j => i.faults.extractLsb' j 1
  PipeRTLViews.write rst r.score q.w.valid q.w.insn q.w.mem q.w.write q.w.csr q.wrocc
    s.wdiv s.wvec q.wdata q.replay i.resp i.hasData i.dataReplay i.nack i.tag i.data
    i.late i.lateDst i.lateData i.csrData q.error (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)

def wbPins (r : Registers) (i : Input) (s : Side) := scorePins 0 r i s

theorem resetScore (r : Registers) (i : Input) (s : Side) :
    (scorePins 1 r i s).2.2.2.2 = 0 := by
  dsimp only [scorePins,PipeRTLViews.write]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

def edge (r : Registers) (i : Input) (s : Side) : Registers :=
  ⟨(tick r.pipe (wired r i s)).next,(wbPins r i s).2.2.2.2,(hazards r i s).2.2⟩

theorem linked (r : Registers) (i : Input) (s : Side) :
    let pins := tick r.pipe (wired r i s)
    let wb := wbPins r i s
    pins.next.x.valid = (hazards r i s).2.1 ∧ pins.retire = wb.1 ∧
    pins.enable = wb.2.1 ∧ pins.addr = wb.2.2.1 ∧ pins.data = wb.2.2.2.1 := by
  dsimp only [wbPins,scorePins,hazards,wired,tick,ReachViews.cycle,PipeRTLViews.write,PipeRTLViews.decode,
    W,B,RetireHW.Bit,Word,Data,a,b,d]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

def conflicts (i : Input) (s : Side) (k : R) :=
  k ≠ 0 ∧ ((s.use1 = 1 ∧ a i.insn = k) ∨ (s.use2 = 1 ∧ b i.insn = k) ∨
    (s.define = 1 ∧ d i.insn = k))

theorem blocks (r : Registers) (i : Input) (s : Side) :
    let q := r.pipe
    let dep := fun p : Stage => p.valid = 1 ∧ p.write = 1 ∧ p.mem = 1 ∧ conflicts i s (d p.insn)
    (hazards r i s).2.1 = 1 →
      ¬dep q.x ∧ (dep q.m → (hazards r i s).2.2 = 1) ∧ (dep q.w → i.resp = 1) := by
  dsimp only [hazards,conflicts,PipeRTLViews.decode,B,W,R,RetireHW.Bit,Word,a,b,d]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

-- WB missed. The younger consumer that was just marked load-use is
-- forced to replay by the actual EX logic regardless of other traffic.
theorem loadUse (r : Registers) (i j : Input) (s t : Side)
    (issued : (edge r i s).pipe.x.valid = 1)
    (producer : r.pipe.m.valid = 1 ∧ r.pipe.m.write = 1 ∧ r.pipe.m.mem = 1 ∧
      conflicts i s (d r.pipe.m.insn))
    (survives : (edge r i s).pipe.w.valid = 1) (miss : j.resp = 0) :
    (wired (edge r i s) j t).retry = 1 := by
  have accepted := (linked r i s).1.symm.trans issued
  have marked : (edge r i s).useLoad = 1 := (blocks r i s accepted).2.1 producer
  have mem : (edge r i s).pipe.w.mem = 1 := by
    have h := producer.2.2.1
    dsimp only [edge,tick,ReachViews.cycle,RetireHW.Bit] at survives ⊢
    bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst
  change replayEX (edge r i s) j t = 1
  rw [replayEX,issued,mem,miss,marked]
  dsimp only [PipeRTLViews.retry]
  bv_decide


def busy (r : Registers) (k : R) :=
  k ≠ 0 ∧ (r.score >>> k.zeroExtend 32).getLsbD 0 = true

def cacheReturn (i : Input) :=
  i.resp = 1 ∧ i.hasData = 1 ∧ i.dataReplay = 1 ∧ i.tag.getLsbD 0 = false

def wake (r : Registers) (i : Input) (k : R) :=
  (cacheReturn i ∧ i.tag.extractLsb' 1 5 = k) ∨
  (¬cacheReturn i ∧ ¬(r.pipe.w.valid = 1 ∧ r.pipe.w.write = 1) ∧ i.late = 1 ∧ i.lateDst = k)

def reserve (r : Registers) (i : Input) (s : Side) (k : R) :=
  k ≠ 0 ∧ (wbPins r i s).1 = 1 ∧ r.pipe.w.write = 1 ∧ d r.pipe.w.insn = k ∧
    (s.wdiv = 1 ∨ (r.pipe.w.mem = 1 ∧ i.resp = 0) ∨ r.pipe.wrocc = 1 ∨ s.wvec = 1)

theorem scoreboard (r : Registers) (i : Input) (s : Side) (k : R) :
    busy (edge r i s) k ↔ reserve r i s k ∨ (busy r k ∧ ¬wake r i k) := by
  dsimp only [busy,edge,reserve,wake,cacheReturn,wbPins,scorePins,PipeRTLViews.write,d,B,W,R,RetireHW.Bit,Word]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem interlock (r : Registers) (i : Input) (s : Side) (k : R)
    (dep : conflicts i s k) (pending : busy r k)
    (issued : (edge r i s).pipe.x.valid = 1) : wake r i k := by
  have accept := (linked r i s).1.symm.trans issued
  clear issued
  dsimp only [conflicts,busy,wake,cacheReturn,hazards,PipeRTLViews.decode,
    a,b,d,RetireHW.Bit,B,W,R,Word] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem wakeWrites (r : Registers) (i : Input) (s : Side) (k : R)
    (nonzero : k ≠ 0) (release : wake r i k) :
    let p := wbPins r i s
    p.2.1 = 1 ∧ p.2.2.1 = ~~~k ∧ (cacheReturn i → p.2.2.2.1 = i.data) := by
  dsimp only [wake,cacheReturn,wbPins,scorePins,PipeRTLViews.write,B,W,R,RetireHW.Bit,Word] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

-- Logical outstanding writes are reconstructed from retirement and
-- response traffic. A new reservation dominates a concurrent clear.
def path (seed : Registers) (u : Stream) (side : Nat → Side) : Nat → Registers
  | 0 => seed
  | t+1 => edge (path seed u side t) (u t) (side t)

def outstanding (seed : Registers) (u : Stream) (side : Nat → Side) (k : R) : Nat → Prop
  | 0 => False
  | t+1 => let r := path seed u side t
           reserve r (u t) (side t) k ∨ (outstanding seed u side k t ∧ ¬wake r (u t) k)

theorem tracks (seed : Registers) (u : Stream) (side : Nat → Side) (k : R)
    (reset : seed.score = 0) (t : Nat) :
    busy (path seed u side t) k ↔ outstanding seed u side k t := by
  induction t with
  | zero => simp [path,busy,outstanding,reset]
  | succ t ih => rw [path,scoreboard,outstanding,ih]

theorem protectedRead (seed : Registers) (u : Stream) (side : Nat → Side) (k : R)
    (reset : seed.score = 0) (t : Nat) (file : RocketOperands.File)
    (pending : outstanding seed u side k t) (dep : conflicts (u t) (side t) k)
    (issued : (path seed u side (t+1)).pipe.x.valid = 1) :
    let r := path seed u side t
    let p := tick r.pipe (wired r (u t) (side t))
    wake r (u t) k ∧ p.enable = 1 ∧ p.addr = ~~~k ∧
      RocketOperands.read (RocketOperands.store file p.enable p.addr p.data) k = p.data ∧
      (cacheReturn (u t) → p.data = (u t).data) := by
  let r := path seed u side t
  have released := interlock r (u t) (side t) k dep ((tracks seed u side k reset t).mpr pending) issued
  obtain ⟨en,addr,value⟩ := wakeWrites r (u t) (side t) k dep.1 released
  obtain ⟨_,_,hw,ha,hd⟩ := linked r (u t) (side t)
  refine ⟨released,hw.trans en,ha.trans addr,?_,fun h => hd.trans (value h)⟩
  rw [RocketOperands.read_store,hw,ha,en,addr]
  exact if_pos ⟨dep.1,rfl,by simp⟩


open InFlight InFlight.Interleave

-- Infer the cache hit and absence of a stage-one nack from CSR retirement.
-- A token-keyed memory sample is still a premise, as are the instruction
-- image and exception-free WB identity. The register update is derived.
theorem loadStep (f : Front) (m : Middle) (w score : W) (data stale : D)
    (file : RocketOperands.File) (u : Core) (prog : Sequence.Image) (hit : B)
    (enc : w &&& 0x707f = 0x3003) (low : MemHW.baseVal (view u) w < 0x4000000000)
    (fits : MemHW.loadAddr (view u) w < 0x4000000000)
    (align : (MemHW.loadAddr (view u) w).extractLsb' 0 3 = 0)
    (fire : (launch f w 0 3).1 = 1)
    (live : m.kill = 0) (cached : m.grant &&& m.grantData = 0)
    (retired : (run f m w 0 hit score data stale).1 = 1)
    (fetch : Sequence.lookup prog u.pc = some w) (dec : Sequence.Decoded w)
    (ready : u.known (Sequence.index (MemHW.loadAddr (view u) w)))
    (token : u.table (tagOf w).toNat = some (Sequence.index (MemHW.loadAddr (view u) w),data)) :
    let e := MemHW.loadEventFrom false (view u) u.count w data
    Step prog u (.rocket file) (.access (view u) e) (after u e)
      (.rocket (effect file (run f m w 0 hit score data stale))) := by
  have h := (retryOnMiss f m w 0 hit score data stale (.inl rfl) fire live cached).1.symm.trans retired
  have ok : hit = 1 ∧ m.nack = 0 := by bv_decide -structures -enums
  rw [ok.1]
  exact .access (.load w (tagOf w).toNat data enc low fits align ready token)
    (.inl (MemHW.decodeLoad w enc)) dec fetch
    (deliveryLoad f m w score data stale file u enc low fits align fire live cached ok.2)

theorem storeStep (f : Front) (m : Middle) (w score : W) (data stale : D)
    (file : RocketOperands.File) (u : Core) (prog : Sequence.Image) (hit : B)
    (enc : w &&& 0x707f = 0x3023) (low : MemHW.baseVal (view u) w < 0x4000000000)
    (fits : MemHW.storeAddr (view u) w < 0x4000000000)
    (align : (MemHW.storeAddr (view u) w).extractLsb' 0 3 = 0)
    (fire : (launch f w 1 3).1 = 1)
    (live : m.kill = 0) (cached : m.grant &&& m.grantData = 0)
    (retired : (run f m w 1 hit score data stale).1 = 1)
    (fetch : Sequence.lookup prog u.pc = some w) (dec : Sequence.Decoded w) :
    let e := MemHW.storeEvent false (view u) u.count w
    Step prog u (.rocket file) (.access (view u) e) (after u e)
      (.rocket (effect file (run f m w 1 hit score data stale))) := by
  have h := (retryOnMiss f m w 1 hit score data stale (.inr rfl) fire live cached).1.symm.trans retired
  have ok : hit = 1 ∧ m.nack = 0 := by bv_decide -structures -enums
  rw [ok.1]
  exact .access (.store w enc low fits align)
    (.inr (MemHW.decodeStore w enc)) dec fetch
    (deliveryStore f m w score data stale file u fire live cached ok.2)

end SailBridge.PipeRTL
