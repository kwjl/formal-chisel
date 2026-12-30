import Reach
import RocketOperands

/-! The architectural register image at decode includes all older
    in-flight writes. A consumer can issue on every edge. -/
noncomputable section
namespace SailBridge.Reach
open IntegerHW RetireHW Retirement.RocketOperands
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def good (q : Pipe) := normal q ∧ (q.x.valid = 1 → plainX q) ∧
  (q.m.valid = 1 → plainM q) ∧ (q.w.valid = 1 → integer q.w)

def regular (i : Input) := clear i ∧ i.late = 0 ∧ noCollision i ∧
  (i.valid = 1 → Mixed.legal i.insn)

theorem holds (q : Pipe) (i : Input) (ok : good q) (clean : regular i) :
    good (tick q i).next := by
  obtain ⟨norm,xv,mv,wv,_⟩ := flow q i ok.1 clean.1
  refine ⟨norm,?_,?_,?_⟩
  · intro v
    exact idInteger q i (clean.2.2.2 (xv.symm.trans v)) v
  · intro v
    exact (exStep q i ⟨v,norm.1,norm.2.1,norm.2.2.1⟩).2.2.2.2 (ok.2.1 (mv.symm.trans v))
  · intro v
    exact ((memStep q i v).2.2.2 (ok.2.2.1 (wv.symm.trans v))).1

def rfNext (q : Pipe) (i : Input) (f : File) :=
  let p := tick q i
  store f p.enable p.addr p.data

def writeStage (s : Stage) (v : Data) (r : BitVec 5) (base : Data) :=
  if r ≠ 0 ∧ s.valid = 1 ∧ d s.insn = r then v else base

def ahead (q : Pipe) (i : Input) (f : File) (r : BitVec 5) :=
  writeStage q.x i.alu r (writeStage q.m q.mdata r (writeStage q.w q.wdata r (Retirement.RocketOperands.read f r)))

theorem rfStep (q : Pipe) (i : Input) (ok : good q) (clean : regular i) (f : File) (r : BitVec 5) :
    Retirement.RocketOperands.read (rfNext q i f) r = writeStage q.w q.wdata r (Retirement.RocketOperands.read f r) := by
  by_cases v : q.w.valid = 1
  · have fire := (flow q i ok.1 clean.1).2.2.2.2.trans v
    obtain ⟨en,addr,value⟩ := (wbStep q i fire).2 (ok.2.2.2 v) clean.2.2.1
    dsimp only [rfNext]
    rw [en,addr,value,written]
    simp [writeStage,v]
  · have free := clean.2.2.1
    have late := clean.2.1
    have quiet : (tick q i).enable = 0 := by
      clear clean ok
      dsimp only [noCollision,tick,ReachViews.cycle,a,Bit] at *
      bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst
    simp only [rfNext,read_store,quiet,writeStage,v]
    simp

-- Source selection takes actual current producer tags and the real WB
-- pins. Only the previous operand latch contents are left arbitrary.
def pending (q : Pipe) (i : Input) (old : Pending) : Pending :=
  let p := tick q i
  {old with
    exValid := q.x.valid, exWrite := q.x.write, exInst := q.x.insn,
    memValid := q.m.valid, memWrite := q.m.write, memInst := q.m.insn,
    memLoad := q.m.mem, wbWrite := p.enable, wbDst := ~~~p.addr, wbData := p.data}

def forward (q : Pipe) (i : Input) : RocketExtra :=
  ⟨0,i.pc,0,(tick q i).next.mdata,(tick q i).next.wdata,0⟩

theorem forwarded (q : Pipe) (i : Input) (ok : good q) (clean : regular i)
    (f : File) (old : Pending) (r : BitVec 5) :
    visible (pending q i old) (forward q i) f r = ahead q i f r := by
  obtain ⟨norm,_,mv,wv,_⟩ := flow q i ok.1 clean.1
  have first (v : q.x.valid = 1) : q.x.write = 1 ∧ (tick q i).next.mdata = i.alu :=
    ⟨(ok.2.1 v).1.2.1, (exStep q i ⟨mv.trans v,norm.1,norm.2.1,norm.2.2.1⟩).2.2.2.1⟩
  have second (v : q.m.valid = 1) :
      q.m.write = 1 ∧ q.m.mem = 0 ∧ (tick q i).next.wdata = q.mdata :=
    ⟨(ok.2.2.1 v).1.2.1,(ok.2.2.1 v).1.1,((memStep q i (wv.trans v)).2.2.2 (ok.2.2.1 v)).2⟩
  unfold ahead
  rw [← rfStep q i ok clean f r]
  clear norm mv wv clean ok
  dsimp only [rfNext]
  rw [read_store]
  dsimp only [visible,pending,forward,latestWord,writeStage,Retirement.RocketOperands.read]
  generalize tick q i = p at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem shift (q : Pipe) (i j : Input) (ok : good q) (clean : regular i)
    (f : File) (r : BitVec 5) :
    ahead (tick q i).next j (rfNext q i f) r =
      if r ≠ 0 ∧ i.valid = 1 ∧ d i.insn = r then j.alu else ahead q i f r := by
  obtain ⟨norm,xv,mv,wv,_⟩ := flow q i ok.1 clean.1
  have fx := (idStep q i).2.2
  have fm (v : (tick q i).next.m.valid = 1) : (tick q i).next.m.insn = q.x.insn ∧
      (tick q i).next.mdata = i.alu := by
    obtain ⟨_,word,_,value,_⟩ := exStep q i ⟨v,norm.1,norm.2.1,norm.2.2.1⟩
    exact ⟨word,value⟩
  have fw (v : (tick q i).next.w.valid = 1) : (tick q i).next.w.insn = q.m.insn ∧
      (tick q i).next.wdata = q.mdata := by
    obtain ⟨_,word,_,data⟩ := memStep q i v
    exact ⟨word,(data (ok.2.2.1 (wv.symm.trans v))).2⟩
  unfold ahead
  rw [rfStep q i ok clean f r]
  clear ok clean norm
  dsimp only [writeStage,d]
  generalize tick q i = p at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

open LeanRV64D LeanRV64D.Functions Sequence

def fileAt (seed : Pipe) (u : Stream) (f : File) : Nat → File
  | 0 => f
  | t+1 => rfNext (atCycle seed u t) (u t) (fileAt seed u f t)

def represented (seed : Pipe) (u : Stream) (f : File) (t : Nat) (m : Machine) :=
  ∀ r, ahead (atCycle seed u t) (u t) (fileAt seed u f t) r = m.reg r

def count (seed : Pipe) (u : Stream) (t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let rest := count seed u (t+1) n
    if (pins seed u (t+3)).retire = 1 then rest+1 else rest

-- Wiring between the operand and clocked cuts, plus front-end fetch.
-- No reference architectural register, operand value or computed Sail
-- result appears here. The old latch contents are immaterial on issue.
def supplied (program : Image) (seed : Pipe) (u : Stream) (f : File)
    (t n : Nat) (pc : Data) : Prop :=
  match n with
  | 0 => True
  | k+1 =>
    if (u t).valid = 1 then
      (u t).pc.signExtend 64 = pc ∧ lookup program pc = some (u t).insn ∧
      (∃ old, (u (t+1)).alu =
          executeHW (u t).insn (pending (atCycle seed u t) (u t) old)
            (forward (atCycle seed u t) (u t)) (fileAt seed u f t)) ∧
      supplied program seed u f (t+1) k (pc+4)
    else supplied program seed u f (t+1) k pc

private theorem afterExec (w : Word) (s : State) (k : ExecutionResult → SailM Unit) :
    (ext_decode w >>= fun i => execute i >>= k) s =
    ((ext_decode w >>= execute) >>= k) s := by
  change EStateM.bind _ _ s = EStateM.bind (EStateM.bind (ext_decode w) execute) k s
  unfold EStateM.bind
  cases ext_decode w s <;> rfl

theorem invariant (seed : Pipe) (u : Stream) (init : good seed)
    (clean : ∀ t, regular (u t)) (t : Nat) : good (atCycle seed u t) := by
  induction t with
  | zero => exact init
  | succ k ih => exact holds _ _ ih (clean k)

theorem trace (seed : Pipe) (u : Stream) (init : good seed)
    (clean : ∀ t, regular (u t)) (f : File) (program : Image) (t n : Nat) (m : Machine)
    (code : supplied program seed u f t n m.pc)
    (regs : represented seed u f t m) (s : State) (state : StateOK m s) :
    ∃ z last, run program (count seed u t n) s = .ok () z ∧ StateOK last z ∧
      represented seed u f (t+n) last := by
  induction n generalizing t m s with
  | zero => exact ⟨s,m,rfl,state,regs⟩
  | succ n ih =>
    have ok := invariant seed u init clean t
    have update (r : BitVec 5) := shift _ _ (u (t+1)) ok (clean t) (fileAt seed u f t) r
    rw [supplied] at code
    rw [count,throughput seed u init.1 (fun k => (clean k).1) t]
    rw [show t + (n+1) = t+1+n by omega]
    by_cases issued : (u t).valid = 1
    · simp only [issued,if_true] at code ⊢
      obtain ⟨_,fetch,⟨old,link⟩,rest⟩ := code
      let w := (u t).insn
      let e := forward (atCycle seed u t) (u t)
      have legal : Mixed.legal w := (clean t).2.2.2 issued
      have eq := link.trans (execute_ok m w legal e _ _ (fun r =>
        (forwarded _ _ ok (clean t) _ _ r).trans (regs r)))
      let v := Mixed.alu (.rocketUnit e) w m
      let next := {Registers.write m (d w) v with pc := m.pc + 4}
      have rep : represented seed u f (t+1) next := by
        intro r
        unfold next Registers.write
        rw [atCycle,fileAt,update,issued,eq,regs]
        simp only [true_and]
        rfl
      have dispatch := Mixed.dispatch [(w,.rocketUnit e)] m s state (by
        intro i h
        simp only [List.mem_singleton] at h
        exact h.symm ▸ legal)
      simp only [Mixed.Dispatched] at dispatch
      obtain ⟨_,_,exec,advance,valid,_⟩ := dispatch
      have single : Sequence.step program s = .ok () (nextState (install (d w) v s)) := by
        unfold Sequence.step get_arch_pc
        rw [bind_ok (read_reg state.pc),fetch]
        dsimp only
        rw [afterExec,bind_ok exec]
        exact advance
      obtain ⟨z,last,ran,final,repLast⟩ := ih (t+1) next rest rep _ valid
      refine ⟨z,last,?_,final,repLast⟩
      rw [run,bind_ok single]
      exact ran
    · simp only [issued,if_false] at code ⊢
      refine ih (t+1) m code ?_ _ state
      intro r
      rw [atCycle,fileAt,update,regs]
      simp only [issued,false_and,and_false,if_false]

-- The speculative image is exactly the physical register file three
-- edges later, even if the successor instructions write the same rd.
theorem transport (q : Pipe) (i : Input) (ok : good q) (clean : regular i)
    (r : BitVec 5) (v : Data) :
    let p := (tick q i).next
    writeStage p.m p.mdata r v = writeStage q.x i.alu r v ∧
    writeStage p.w p.wdata r v = writeStage q.m q.mdata r v := by
  obtain ⟨norm,_,mv,wv,_⟩ := flow q i ok.1 clean.1
  have fm (h : (tick q i).next.m.valid = 1) :=
    exStep q i ⟨h,norm.1,norm.2.1,norm.2.2.1⟩
  have fw (h : (tick q i).next.w.valid = 1) :
      (tick q i).next.w.insn = q.m.insn ∧ (tick q i).next.wdata = q.mdata := by
    obtain ⟨_,word,_,data⟩ := memStep q i h
    exact ⟨word,(data (ok.2.2.1 (wv.symm.trans h))).2⟩
  clear ok clean norm
  dsimp only [writeStage,d,plainX,plainM,integer] at *
  generalize tick q i = p at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem physical (seed : Pipe) (u : Stream) (init : good seed)
    (clean : ∀ t, regular (u t)) (f : File) (t : Nat) (r : BitVec 5) :
    Retirement.RocketOperands.read (fileAt seed u f (t+3)) r =
      ahead (atCycle seed u t) (u t) (fileAt seed u f t) r := by
  let q := atCycle seed u
  let cell := fun k => Retirement.RocketOperands.read (fileAt seed u f k) r
  have inv := invariant seed u init clean
  have step (k : Nat) : cell (k+1) =
      writeStage (q k).w (q k).wdata r (cell k) :=
    rfStep _ _ (inv k) (clean k) _ r
  have mem (k : Nat) (v : Data) :
      writeStage (q (k+1)).w (q (k+1)).wdata r v =
      writeStage (q k).m (q k).mdata r v := (transport _ _ (inv k) (clean k) r v).2
  have ex (k : Nat) (v : Data) :
      writeStage (q (k+1)).m (q (k+1)).mdata r v =
      writeStage (q k).x (u k).alu r v := (transport _ _ (inv k) (clean k) r v).1
  change cell (t+3) = _
  rw [step (t+2),step (t+1),step t,mem (t+1),mem t,ex t]
  rfl

def cold (q : Pipe) := normal q ∧ q.x.valid ≠ 1 ∧ q.m.valid ≠ 1 ∧ q.w.valid ≠ 1

theorem refines (seed : Pipe) (u : Stream) (init : cold seed)
    (clean : ∀ t, regular (u t)) (f : File) (program : Image) (n : Nat) (m : Machine)
    (code : supplied program seed u f 0 n m.pc)
    (regs : ∀ r, Retirement.RocketOperands.read f r = m.reg r)
    (s : State) (state : StateOK m s) :
    ∃ z last, run program (count seed u 0 n) s = .ok () z ∧ StateOK last z ∧
      ∀ r, Retirement.RocketOperands.read (fileAt seed u f (n+3)) r = last.reg r := by
  obtain ⟨norm,x,mv,w⟩ := init
  have start : good seed := ⟨norm,fun h => (x h).elim,fun h => (mv h).elim,fun h => (w h).elim⟩
  have rep : represented seed u f 0 m := by
    intro r
    simp only [ahead,atCycle,fileAt,writeStage,x,mv,w,false_and,and_false,if_false,regs]
  obtain ⟨z,last,ran,final,repLast⟩ := trace seed u start clean f program 0 n m code rep s state
  rw [Nat.zero_add] at repLast
  exact ⟨z,last,ran,final,fun r => (physical seed u start clean f n r).trans (repLast r)⟩

theorem coldNext (q : Pipe) (i : Input) (drained : empty q)
    (clean : clear i) (bubble : i.valid = 0) : cold (tick q i).next := by
  simp only [cold,normal,empty,liveM,clear,tick,ReachViews.cycle,a,Bit] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

-- None of the incoming flop contents are constrained. Only the last
-- of the four bubbles needs to be free from faults, stalls and replay.
theorem coldStart (seed : Pipe) (u : Stream) (t : Nat)
    (bubbles : ∀ k, t ≤ k → k < t + 4 → (u k).valid = 0)
    (stable : clear (u (t+3))) : cold (atCycle seed u (t+4)) := by
  exact coldNext _ _ (drain seed u t (fun k lo hi => bubbles k lo (by omega)))
    stable (bubbles (t+3) (by omega) (by omega))

-- Close the ALU cut by construction. From arbitrary old latch contents,
-- issue into the translated capture/transfer/drive network. Feed back
-- the resulting value on the next edge alongside the clocked state.
structure Frame where
  pipe : Pipe
  rf : File
  alu : Data

def frame (seed : Pipe) (u : Stream) (f : File) (old : Nat → Pending) : Nat → Frame
  | 0 => ⟨seed,f,0⟩
  | t+1 =>
    let s := frame seed u f old t
    let i := {u t with alu := s.alu}
    ⟨(tick s.pipe i).next,rfNext s.pipe i s.rf,
      executeHW i.insn (pending s.pipe i (old t)) (forward s.pipe i) s.rf⟩

def connected (seed : Pipe) (u : Stream) (f : File) (old : Nat → Pending) : Stream :=
  fun t => {u t with alu := (frame seed u f old t).alu}

theorem sameFrame (seed : Pipe) (u : Stream) (f : File) (old : Nat → Pending) (t : Nat) :
    let v := connected seed u f old
    (frame seed u f old t).pipe = atCycle seed v t ∧
      (frame seed u f old t).rf = fileAt seed v f t := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    let s := frame seed u f old k
    let v := connected seed u f old
    change (tick s.pipe (v k)).next = atCycle seed v (k+1) ∧
      rfNext s.pipe (v k) s.rf = fileAt seed v f (k+1)
    unfold s
    rw [ih.1,ih.2]
    exact ⟨rfl,rfl⟩

def fetches (program : Image) (u : Stream) (t n : Nat) (pc : Data) : Prop :=
  match n with
  | 0 => True
  | k+1 =>
    if (u t).valid = 1 then
      (u t).pc.signExtend 64 = pc ∧ lookup program pc = some (u t).insn ∧
      fetches program u (t+1) k (pc+4)
    else fetches program u (t+1) k pc

theorem connectedSupply (seed : Pipe) (u : Stream) (f : File) (old : Nat → Pending)
    (program : Image) (t n : Nat) (pc : Data) (words : fetches program u t n pc) :
    supplied program seed (connected seed u f old) f t n pc := by
  induction n generalizing t pc with
  | zero => trivial
  | succ n ih =>
    let v := connected seed u f old
    have valid : (v t).valid = (u t).valid := rfl
    rw [fetches] at words
    rw [supplied,valid]
    split
    · rename_i present
      rw [if_pos present] at words
      refine ⟨words.1,words.2.1,⟨old t,?_⟩,ih (t+1) (pc+4) words.2.2⟩
      obtain ⟨pipe,rf⟩ := sameFrame seed u f old t
      rw [← pipe,← rf]
      rfl
    · rename_i absent
      rw [if_neg absent] at words
      exact ih (t+1) pc words

-- Full-rate integer streams with arbitrary RAW and WAW dependencies.
-- No ALU, forwarding, retirement, per-instruction register or
-- intermediate-state hypothesis is needed for this connected cut.
theorem generated (seed : Pipe) (u : Stream) (init : cold seed)
    (clean : ∀ t, regular (u t)) (f : File) (old : Nat → Pending)
    (program : Image) (n : Nat) (pc : Data) (words : fetches program u 0 n pc) :
    let v := connected seed u f old
    let m : Machine := {reset with pc := pc, reg := Retirement.RocketOperands.read f}
    ∃ z last, run program (count seed v 0 n) (setupState m) = .ok () z ∧ StateOK last z ∧
      ∀ r, Retirement.RocketOperands.read (fileAt seed v f (n+3)) r = last.reg r := by
  let v := connected seed u f old
  let m : Machine := {reset with pc := pc, reg := Retirement.RocketOperands.read f}
  exact refines seed v init (fun k => clean k) f program n m
    (connectedSupply seed u f old program 0 n pc words) (fun _ => rfl)
    _ (setupState_ok m (by rfl))

-- Three consecutive writers of x1, ending in ADD x1,x1,x1. The last
-- instruction must select EX twice, despite a matching MEM tag.
namespace Overlap

def emptyPipe : Pipe :=
  let stage : Stage := ⟨0,0,0,0,0,0⟩
  ⟨stage,0,0,stage,0,0,0,0,stage,0,0,0,0,0⟩

def issue (live : Bit) (w : Word) (pc : PC) : Input :=
  { valid := live, replay := 0, interrupt := 0, insn := w, pc := pc,
    xreplay := 0, xinterrupt := 0, mflush := 0, merror := 0, minterrupt := 0,
    mreplay := 0, sfence := 0, replayNext := 0, fpuNack := 0, nack := 0,
    eret := 0, isa := 0x0014112d, stall := 0, redirect := 0, retry := 0,
    trigger := 0, target := 0, jal := 0, branch := 0, taken := 0,
    rvc := 0, alu := 0, fpu := 0, faults := 0, resp := 0,
    hasData := 0, dataReplay := 0, tag := 0, data := 0, csrData := 0,
    late := 0, lateDst := 0, lateData := 0 }

def inputs : Stream
  | 0 => issue 1 0x00108093 0x80000000
  | 1 => issue 1 0x00108093 0x80000004
  | 2 => issue 1 0x001080b3 0x80000008
  | _ => issue 0 0 0

def image : Image := [0x00108093,0x00108093,0x001080b3]

theorem clean (t : Nat) : regular (inputs t) := by
  match t with
  | 0 | 1 | 2 | _+3 =>
    simp only [regular,clear,noCollision,inputs,issue,Mixed.legal,valid,validI,validW,true_and]
    decide

theorem words : fetches image inputs 0 3 0x80000000 := by
  simp only [fetches,inputs,issue,if_true]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem three (f : File) (old : Nat → Pending) :
    let v := connected emptyPipe inputs f old
    let m : Machine := {reset with pc := 0x80000000, reg := Retirement.RocketOperands.read f}
    count emptyPipe v 0 3 = 3 ∧
      ∃ z last, run image 3 (setupState m) = .ok () z ∧ StateOK last z ∧
        ∀ r, Retirement.RocketOperands.read (fileAt emptyPipe v f 6) r = last.reg r := by
  have init : cold emptyPipe := by simp [cold,emptyPipe,normal]
  let v := connected emptyPipe inputs f old
  have exactCount : count emptyPipe v 0 3 = 3 := by
    have fire := throughput emptyPipe v init.1 (fun k => (clean k).1)
    simp only [count,fire]
    rfl
  have witness := generated emptyPipe inputs init clean f old image 3 0x80000000 words
  dsimp only at witness
  rw [exactCount] at witness
  exact ⟨exactCount,witness⟩

end Overlap
end SailBridge.Reach
