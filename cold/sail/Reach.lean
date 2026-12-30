import RetireTrace
import ReachViews

/-! Simultaneous clocked projection of the three Rocket stages. Every
    argument not stored in Pipe is a cut input and can change each cycle.
    In particular no fairness of the front end or stalls is assumed. -/
namespace SailBridge.Reach
open IntegerHW RetireHW Sequence
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

abbrev PC := BitVec 40

structure Stage where
  valid : Bit
  insn : Word
  pc : PC
  mem : Bit
  write : Bit
  csr : BitVec 3

structure Pipe where
  x : Stage
  xfp : Bit
  xjump : Bit
  m : Stage
  mfp : Bit
  mjump : Bit
  mrocc : Bit
  mdata : Data
  w : Stage
  wrocc : Bit
  wdata : Data
  flush : Bit
  replay : Bit
  error : Bit

structure Input where
  valid : Bit
  replay : Bit
  interrupt : Bit
  insn : Word
  pc : PC
  xreplay : Bit
  xinterrupt : Bit
  mflush : Bit
  merror : Bit
  minterrupt : Bit
  mreplay : Bit
  sfence : Bit
  replayNext : Bit
  fpuNack : Bit
  nack : Bit
  eret : Bit
  isa : Word
  stall : Bit
  redirect : Bit
  retry : Bit
  trigger : Bit
  target : BitVec 39
  jal : Bit
  branch : Bit
  taken : Bit
  rvc : Bit
  alu : Data
  fpu : Data
  faults : BitVec 6
  resp : Bit
  hasData : Bit
  dataReplay : Bit
  tag : BitVec 7
  data : Data
  csrData : Data
  late : Bit
  lateDst : BitVec 5
  lateData : Data

structure Pins where
  next : Pipe
  retire : Bit
  enable : Bit
  addr : BitVec 5
  data : Data
  redirect : Bit
  killed : Bit

noncomputable def tick (q : Pipe) (i : Input) : Pins :=
  let f := fun j => i.faults.extractLsb' j 1
  let (xv,xw,xp,xm,xe,xc,xf,xj,mv,mw,mp,mm,me,mc,mf,mj,mr,md,wv,ww,wp,wm,we,wc,
        wr,wd,flush,replay,error,retire,en,addr,data,redir,kill) :=
    ReachViews.cycle q.x.valid q.x.insn q.x.pc q.x.mem q.x.write q.x.csr q.xfp q.xjump
      q.m.valid q.m.insn q.m.pc q.m.mem q.m.write q.m.csr q.mfp q.mjump q.mrocc q.mdata
      q.w.valid q.w.insn q.w.pc q.w.mem q.w.write q.w.csr q.wrocc q.wdata q.flush q.replay q.error
      i.valid i.replay i.interrupt i.insn i.pc (a i.insn)
      i.xreplay i.xinterrupt i.mflush i.merror i.minterrupt i.mreplay i.sfence
      i.replayNext i.fpuNack i.nack i.eret i.isa i.stall i.redirect i.retry i.trigger i.target
      i.jal i.branch i.taken i.rvc i.alu i.fpu (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
      i.resp i.hasData i.dataReplay i.tag i.data i.csrData i.late i.lateDst i.lateData
  ⟨⟨⟨xv,xw,xp,xm,xe,xc⟩,xf,xj,⟨mv,mw,mp,mm,me,mc⟩,mf,mj,mr,md,⟨wv,ww,wp,wm,we,wc⟩,
    wr,wd,flush,replay,error⟩,retire,en,addr,data,redir,kill⟩

def integer (s : Stage) := s.mem = 0 ∧ s.write = 1 ∧ s.csr = 0
def plainX (q : Pipe) := integer q.x ∧ q.xfp = 0 ∧ q.xjump = 0
def plainM (q : Pipe) := integer q.m ∧ q.mfp = 0 ∧ q.mjump = 0 ∧ q.mrocc = 0

-- During a MEM flush the payload can be held with the valid flag
-- asserted. Such a stale value will never advance into a valid WB slot.
def liveM (q : Pipe) :=
  q.m.valid = 1 ∧ q.flush = 0 ∧ q.replay = 0 ∧ q.error = 0

def acceptedID (q : Pipe) (i : Input) :=
  i.valid = 1 ∧ i.replay = 0 ∧ i.interrupt = 0 ∧ i.stall = 0 ∧
  i.redirect = 0 ∧ (tick q i).redirect = 0

def noCollision (i : Input) :=
  ¬(i.resp = 1 ∧ i.hasData = 1 ∧ i.tag.getLsbD 0 = false)

theorem idStep (q : Pipe) (i : Input) :
    let p := tick q i
    (p.next.x.valid = 1 ↔ acceptedID q i) ∧
    (p.killed = 1 ↔ ¬acceptedID q i) ∧
    (p.next.x.valid = 1 → p.next.x.insn = i.insn ∧ p.next.x.pc = i.pc) := by
  dsimp only [acceptedID,tick,ReachViews.cycle,a,Bit,Word,PC]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem exStep (q : Pipe) (i : Input) :
    let p := (tick q i).next
    liveM p → q.x.valid = 1 ∧ p.m.insn = q.x.insn ∧ p.m.pc = q.x.pc ∧
      p.mdata = i.alu ∧ (plainX q → plainM p) := by
  dsimp only [liveM,plainX,plainM,integer,tick,ReachViews.cycle,a,Bit,Word,PC,Data]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem memStep (q : Pipe) (i : Input) :
    let p := (tick q i).next
    p.w.valid = 1 → liveM q ∧ p.w.insn = q.m.insn ∧ p.w.pc = q.m.pc ∧
      (plainM q → integer p.w ∧ p.wdata = q.mdata) := by
  dsimp only [liveM,plainM,integer,tick,ReachViews.cycle,a,Bit,Word,PC,Data]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem wbStep (q : Pipe) (i : Input) :
    let p := tick q i
    p.retire = 1 → q.w.valid = 1 ∧
      (integer q.w → noCollision i → p.enable = BitVec.ofBool (d q.w.insn != 0) ∧
       p.addr = ~~~(d q.w.insn) ∧ p.data = q.wdata) := by
  dsimp only [noCollision,integer,d,tick,ReachViews.cycle,a,Bit,Word,PC,Data]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem idInteger (q : Pipe) (i : Input) (legal : Mixed.legal i.insn) :
    (tick q i).next.x.valid = 1 → plainX (tick q i).next := by
  have ok : valid i.insn ∨ validI i.insn ∨ validW i.insn := by
    rcases legal with h | ⟨h,_⟩ | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  clear legal
  simp only [plainX,integer,tick,ReachViews.cycle,a,valid,validI,validW,minor,top7,op7,Bit] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

noncomputable section
abbrev Stream := Nat → Input

def atCycle (seed : Pipe) (u : Stream) : Nat → Pipe
  | 0 => seed
  | t + 1 => (tick (atCycle seed u t) (u t)).next

def pins (seed : Pipe) (u : Stream) (t : Nat) := tick (atCycle seed u t) (u t)

-- The RTL does not reset the three valid flops. Start with arbitrary
-- contents; after three empty decode cycles no live token remains.
def empty (q : Pipe) := q.x.valid ≠ 1 ∧ ¬liveM q ∧ q.w.valid ≠ 1

theorem drain (seed : Pipe) (u : Stream) (start : Nat)
    (bubbles : ∀ t, start ≤ t → t < start + 3 → (u t).valid = 0) :
    empty (atCycle seed u (start + 3)) := by
  have bubble (t : Nat) (lo : start ≤ t) (hi : t < start + 3) :
      (atCycle seed u (t+1)).x.valid ≠ 1 := by
    intro present
    have valid := ((idStep (atCycle seed u t) (u t)).1.mp present).1
    rw [bubbles t lo hi] at valid
    contradiction
  refine ⟨bubble _ (by omega) (by omega), ?_, ?_⟩
  · intro live
    exact bubble (start+1) (by omega) (by omega)
      ((exStep (atCycle seed u (start+2)) (u (start+2))) live).1
  · intro present
    have live := (memStep (atCycle seed u (start+2)) (u (start+2)) present).1
    exact bubble start (by omega) (by omega)
      ((exStep (atCycle seed u (start+1)) (u (start+1))) live).1

-- No retirements before a fresh ID token could have reached WB.
theorem startup (seed : Pipe) (u : Stream) (t : Nat)
    (init : empty (atCycle seed u t)) :
    (pins seed u t).retire ≠ 1 ∧ (pins seed u (t+1)).retire ≠ 1 ∧
      (pins seed u (t+2)).retire ≠ 1 := by
  have valid (k : Nat) (h : (pins seed u k).retire = 1) :=
    (wbStep (atCycle seed u k) (u k) h).1
  have m (k : Nat) (h : (pins seed u (k+1)).retire = 1) :=
    (memStep (atCycle seed u k) (u k) (valid (k+1) h)).1
  exact ⟨fun h => init.2.2 (valid t h), fun h => init.2.1 (m t h),
    fun h => init.1 (exStep (atCycle seed u t) (u t) (m (t+1) h)).1⟩

-- Every actual CSR retirement maps back to the unique decode cycle
-- three edges earlier. Overlapping instructions, redirects and killed
-- slots need no separation or fairness hypothesis.
theorem source (seed : Pipe) (u : Stream) (t : Nat)
    (fire : (pins seed u (t+3)).retire = 1) :
    let w := (atCycle seed u (t+3)).w
    let out := pins seed u (t+3)
    acceptedID (atCycle seed u t) (u t) ∧ w.insn = (u t).insn ∧ w.pc = (u t).pc ∧
    (Mixed.legal (u t).insn → noCollision (u (t+3)) →
      out.enable = BitVec.ofBool (d (u t).insn != 0) ∧ out.addr = ~~~(d (u t).insn) ∧
      out.data = (u (t+1)).alu) := by
  obtain ⟨wv,wb⟩ := wbStep (atCycle seed u (t+3)) (u (t+3)) fire
  obtain ⟨mv,mw,mp,mem⟩ := memStep (atCycle seed u (t+2)) (u (t+2)) wv
  obtain ⟨xv,xw,xp,xd,ex⟩ := exStep (atCycle seed u (t+1)) (u (t+1)) mv
  have id := idStep (atCycle seed u t) (u t)
  obtain ⟨iw,ip⟩ := id.2.2 xv
  have insn : (atCycle seed u (t+3)).w.insn = (u t).insn := mw.trans (xw.trans iw)
  refine ⟨id.1.mp xv, insn, mp.trans (xp.trans ip), ?_⟩
  intro legal free
  obtain ⟨plain,data⟩ := mem (ex (idInteger (atCycle seed u t) (u t) legal xv))
  obtain ⟨en,addr,value⟩ := wb plain free
  rw [insn] at en addr
  exact ⟨en,addr,value.trans (data.trans xd)⟩

-- A sufficient raw-input contract for the unstalled path. Integer
-- execution can overlap at one word per cycle under this contract.
def normal (q : Pipe) :=
  q.flush = 0 ∧ q.replay = 0 ∧ q.error = 0 ∧
  (q.w.valid = 1 → q.wrocc = 0) ∧ (q.m.valid = 1 → q.mrocc = 0)

def clear (i : Input) :=
  i.replay = 0 ∧ i.interrupt = 0 ∧ i.stall = 0 ∧ i.redirect = 0 ∧ i.retry = 0 ∧
  i.mflush = 0 ∧ i.merror = 0 ∧ i.minterrupt = 0 ∧ i.mreplay = 0 ∧ i.replayNext = 0 ∧
  i.fpuNack = 0 ∧ i.nack = 0 ∧ i.eret = 0 ∧ i.trigger = 0 ∧ i.isa.getLsbD 2 = true ∧ i.faults = 0

theorem flow (q : Pipe) (i : Input) (state : normal q) (stable : clear i) :
    let p := tick q i
    normal p.next ∧ p.next.x.valid = i.valid ∧ p.next.m.valid = q.x.valid ∧
      p.next.w.valid = q.m.valid ∧ p.retire = q.w.valid := by
  simp only [normal,clear,tick,ReachViews.cycle,a,Bit] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem throughput (seed : Pipe) (u : Stream) (init : normal seed) (stable : ∀ t, clear (u t))
    (t : Nat) : (pins seed u (t+3)).retire = (u t).valid := by
  have inv (k : Nat) : normal (atCycle seed u k) := by
    induction k with
    | zero => exact init
    | succ k ih => exact (flow (atCycle seed u k) (u k) ih (stable k)).1
  have shift (k) := (flow (atCycle seed u k) (u k) (inv k) (stable k)).2
  exact (shift (t+3)).2.2.2.trans ((shift (t+2)).2.2.1.trans
    ((shift (t+1)).2.1.trans (shift t).1))

end
end SailBridge.Reach
