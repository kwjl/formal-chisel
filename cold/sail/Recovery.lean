import ReachOperands
import RecoveryViews

/-! Speculative Rocket integer execution. A decoded word need not
survive. Relate its operand taps to the physical file at its WB cycle
only when the projected CSR pins actually retire that word. -/
noncomputable section
namespace SailBridge.Reach.Recovery
open IntegerHW RetireHW Retirement.RocketOperands
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def replay (q : Pipe) (i : Input) :=
  RecoveryViews.memReplay (tick q i).redirect i.redirect i.retry i.mreplay

def isolated (i : Input) := noCollision i ∧ i.late = 0

theorem quiet (q : Pipe) (i : Input) (free : isolated i) (silent : (tick q i).retire ≠ 1) :
    (tick q i).enable = 0 := by
  dsimp only [isolated,noCollision,tick,ReachViews.cycle,a,Bit] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem memClear (q : Pipe) (i : Input) (valid : (tick q i).next.w.valid = 1) :
    (tick q i).redirect = 0 := by
  dsimp only [tick,ReachViews.cycle,a,Bit] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem exClear (q : Pipe) (i : Input) (live : liveM (tick q i).next) :
    (tick q i).redirect = 0 ∧ i.mreplay = 0 := by
  dsimp only [liveM,tick,ReachViews.cycle,a,Bit] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

-- A MEM producer cannot silently disappear while a younger
-- instruction keeps advancing. A suppressed valid generates recovery.
theorem olderM (q : Pipe) (i j : Input)
    (h : (tick q i).redirect = 0) (k : (tick (tick q i).next j).redirect = 0) :
    let p := (tick q i).next
    p.flush = 0 ∧ p.replay = 0 ∧ p.error = 0 ∧
    p.w.valid = q.m.valid ∧ (tick p j).retire = q.m.valid := by
  simp only [tick,ReachViews.cycle,a,Bit] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem olderX (q : Pipe) (i : Input) (issued : acceptedID q i) (ok : replay q i = 0) :
    (tick q i).next.m.valid = q.x.valid := by
  dsimp only [acceptedID,replay,RecoveryViews.memReplay,tick,ReachViews.cycle,a,Bit] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst


def known (seed : Pipe) (u : Stream) (t : Nat) :=
  ((pins seed u (t+1)).retire = 1 → plainM (atCycle seed u t)) ∧
  ((pins seed u (t+2)).retire = 1 → plainX (atCycle seed u t))

theorem advance (seed : Pipe) (u : Stream) (t : Nat)
    (prev : known seed u t)
    (legal : (pins seed u (t+3)).retire = 1 → Mixed.legal (u t).insn) :
    known seed u (t+1) := by
  constructor
  · intro fire
    have w := (wbStep (atCycle seed u (t+2)) (u (t+2)) fire).1
    have m := (memStep (atCycle seed u (t+1)) (u (t+1)) w).1
    exact (exStep (atCycle seed u t) (u t) m).2.2.2.2 (prev.2 fire)
  · intro fire
    exact idInteger (atCycle seed u t) (u t) (legal fire)
      ((idStep _ _).1.mpr (source seed u t fire).1)

theorem retiredM (q : Pipe) (i j : Input) (first : (tick q i).redirect = 0)
    (second : (tick (tick q i).next j).redirect = 0)
    (plain : (tick (tick q i).next j).retire = 1 → plainM q)
    (free : isolated j) (f : File) (r : BitVec 5) :
    let p := (tick q i).next
    Retirement.RocketOperands.read (rfNext p j f) r =
      writeStage q.m p.wdata r (Retirement.RocketOperands.read f r) := by
  let p := (tick q i).next
  obtain ⟨_,_,_,_,fired⟩ := olderM q i j first second
  by_cases v : q.m.valid = 1
  · have fire := fired.trans v
    obtain ⟨valid,write⟩ := wbStep p j fire
    obtain ⟨_,word,_,data⟩ := memStep q i valid
    obtain ⟨en,addr,value⟩ := write (data (plain fire)).1 free.1
    dsimp only [rfNext]
    rw [en,addr,value,word,written]
    simp [writeStage,v,p]
  · have disabled := quiet p j free (fun h => v (fired.symm.trans h))
    dsimp only [rfNext]
    rw [disabled,read_store]
    simp only [writeStage,v,false_and,and_false,if_false]; simp

theorem retiredX (q : Pipe) (i j k : Input)
    (first : acceptedID q i) (second : (tick (tick q i).next j).redirect = 0)
    (third : (tick (tick (tick q i).next j).next k).redirect = 0)
    (linked : replay q i = 0)
    (plain : (tick (tick (tick q i).next j).next k).retire = 1 → plainX q)
    (free : isolated k) (f : File) (r : BitVec 5) :
    let p := (tick q i).next
    let s := (tick p j).next
    Retirement.RocketOperands.read (rfNext s k f) r =
      writeStage q.x p.mdata r (Retirement.RocketOperands.read f r) := by
  let p := (tick q i).next
  obtain ⟨flush,rep,err,_,_⟩ := olderM q i j first.2.2.2.2.2 second
  have m : p.m.valid = q.x.valid := olderX q i first linked
  obtain ⟨_,_,_,_,fire⟩ := olderM p j k second third
  have ex (v : p.m.valid = 1) := exStep q i ⟨v,flush,rep,err⟩
  have mid (h : (tick (tick p j).next k).retire = 1) : plainM p :=
    (ex (fire.symm.trans h)).2.2.2.2 (plain h)
  change Retirement.RocketOperands.read (rfNext (tick p j).next k f) r = writeStage q.x p.mdata r _
  rw [retiredM p j k second third mid free f r]
  by_cases present : p.m.valid = 1
  · have h := fire.trans present
    have mem := memStep p j (wbStep _ _ h).1
    have instr : p.m.insn = q.x.insn := (ex present).2.1
    have val := (mem.2.2.2 (mid h)).2
    simp only [writeStage,val,instr,m]
  · simp only [writeStage,← m,present,false_and,and_false,if_false]


-- If the younger word reaches WB then every matching producer visible
-- at ID survives long enough to affect the architectural read at WB.
-- Both the producer type and its survival come from the pipeline.
theorem operands (seed : Pipe) (u : Stream) (t : Nat) (old : Pending) (f : File)
    (ok : known seed u t)
    (link : (u (t+1)).mreplay = replay (atCycle seed u t) (u t))
    (free : ∀ k, isolated (u k)) (fire : (pins seed u (t+3)).retire = 1)
    (r : BitVec 5) :
    visible (pending (atCycle seed u t) (u t) old) (forward (atCycle seed u t) (u t))
      (fileAt seed u f t) r = Retirement.RocketOperands.read (fileAt seed u f (t+3)) r := by
  let q := atCycle seed u t
  let i := u t
  let j := u (t+1)
  let k := u (t+2)
  let p := (tick q i).next
  let s := (tick p j).next
  have first : acceptedID q i := (source seed u t fire).1
  have wb : (tick s k).next.w.valid = 1 :=
    (wbStep (atCycle seed u (t+3)) (u (t+3)) fire).1
  obtain ⟨second,noreplay⟩ := exClear p j (memStep s k wb).1
  have third := memClear s k wb
  have linked : replay q i = 0 := link.symm.trans noreplay
  have xm : p.m.valid = q.x.valid := olderX q i first linked
  have xtype (v : q.x.valid = 1) : q.x.write = 1 :=
    (ok.2 (((olderM p j k second third).2.2.2.2.trans xm).trans v)).1.2.1
  have mtype (v : q.m.valid = 1) : q.m.write = 1 ∧ q.m.mem = 0 := by
    have typed := ok.1 ((olderM q i j first.2.2.2.2.2 second).2.2.2.2.trans v)
    exact ⟨typed.1.2.1,typed.1.1⟩
  change visible (pending q i old) (forward q i) (fileAt seed u f t) r =
    Retirement.RocketOperands.read (rfNext s k (rfNext p j (rfNext q i (fileAt seed u f t)))) r
  rw [retiredX q i j k first second third linked ok.2 (free _),
      retiredM q i j first.2.2.2.2.2 second ok.1 (free _)]
  change visible (pending q i old) (forward q i) (fileAt seed u f t) r =
    writeStage q.x (tick q i).next.mdata r (writeStage q.m (tick q i).next.wdata r
      (Retirement.RocketOperands.read (rfNext q i (fileAt seed u f t)) r))
  generalize fileAt seed u f t = file
  clear_value q i
  clear first second third linked fire xm wb ok noreplay free link
  dsimp only [rfNext]
  rw [read_store]
  dsimp only [visible,pending,forward,latestWord,writeStage,Retirement.RocketOperands.read]
  generalize tick q i = pins
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst


-- Supply the two internal feedback nets to the clocked proof from
-- the physical operand path and the MEM replay register.
structure StateHW where
  pipe : Pipe
  rf : File
  alu : Data
  retry : Bit

def resolve (q : Pipe) (i : Input) (resp : Bit) :=
  RecoveryViews.resolve q.m.valid q.m.pc q.m.insn q.mjump q.mdata i.sfence i.jal i.branch
    i.taken i.rvc i.merror q.x.valid q.x.pc i.xreplay i.xinterrupt i.valid i.pc resp

def drive (s : StateHW) (i : Input) (resp : Bit) :=
  let dest := resolve s.pipe i resp
  {i with alu := s.alu, mreplay := s.retry, target := dest.1, redirect := dest.2}

def stateAt (seed : Pipe) (u : Stream) (f : File) (old : Nat → Pending) (resp : Nat → Bit) : Nat → StateHW
  | 0 => ⟨seed,f,0,(u 0).mreplay⟩
  | t+1 =>
    let s := stateAt seed u f old resp t
    let i := drive s (u t) (resp t)
    ⟨(tick s.pipe i).next,rfNext s.pipe i s.rf,
      executeHW i.insn (pending s.pipe i (old t)) (forward s.pipe i) s.rf,
      replay s.pipe i⟩

def wired (seed : Pipe) (u : Stream) (f : File) (old : Nat → Pending) (resp : Nat → Bit) : Stream :=
  fun t => drive (stateAt seed u f old resp t) (u t) (resp t)

theorem stateAgree (seed : Pipe) (u : Stream) (f : File) (old : Nat → Pending) (resp : Nat → Bit) (t : Nat) :
    let v := wired seed u f old resp
    (stateAt seed u f old resp t).pipe = atCycle seed v t ∧
      (stateAt seed u f old resp t).rf = fileAt seed v f t := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    let s := stateAt seed u f old resp k
    let v := wired seed u f old resp
    change (tick s.pipe (v k)).next = atCycle seed v (k+1) ∧
      rfNext s.pipe (v k) s.rf = fileAt seed v f (k+1)
    unfold s
    rw [ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem redirectWire (seed : Pipe) (u : Stream) (f : File) (old : Nat → Pending)
    (resp : Nat → Bit) (t : Nat) :
    let v := wired seed u f old resp
    ((v t).target,(v t).redirect) = resolve (atCycle seed v t) (v t) (resp t) := by
  dsimp only
  rw [← (stateAgree seed u f old resp t).1]
  rfl

def connectedAt (seed : Pipe) (v : Stream) (f : File) (old : Nat → Pending) (t : Nat) :=
  let q := atCycle seed v t
  let i := v t
  (v (t+1)).mreplay = replay q i ∧
  (v (t+1)).alu = executeHW i.insn (pending q i (old t)) (forward q i) (fileAt seed v f t)

theorem wiring (seed : Pipe) (u : Stream) (f : File) (old : Nat → Pending) (resp : Nat → Bit) (t : Nat) :
    connectedAt seed (wired seed u f old resp) f old t := by
  obtain ⟨pipe,rf⟩ := stateAgree seed u f old resp t
  dsimp only [connectedAt]
  rw [← pipe,← rf]
  exact ⟨rfl,rfl⟩

open Sequence LeanRV64D LeanRV64D.Functions

-- Fetch obligation at the surviving decode, checked against the image
-- rather than the recorded event value. Squashed words are unrestricted.
def imageOK (prog : Image) (seed : Pipe) (v : Stream) (t n : Nat) (pc : Data) : Prop :=
  match n with
  | 0 => True
  | k+1 =>
    if (pins seed v (t+3)).retire = 1 then
      (v t).pc.signExtend 64 = pc ∧ lookup prog pc = some (v t).insn ∧
      Mixed.legal (v t).insn ∧ imageOK prog seed v (t+1) k (pc+4)
    else imageOK prog seed v (t+1) k pc

private theorem afterExec (w : Word) (s : State) (k : ExecutionResult → SailM Unit) :
    (ext_decode w >>= fun i => execute i >>= k) s =
    ((ext_decode w >>= execute) >>= k) s := by
  change EStateM.bind _ _ s = EStateM.bind (EStateM.bind (ext_decode w) execute) k s
  unfold EStateM.bind
  cases ext_decode w s <;> rfl

def increment (pc : Data) : Nat → Data
  | 0 => pc
  | n+1 => increment (pc+4) n

theorem frame (seed : Pipe) (v : Stream) (f : File) (old : Nat → Pending)
    (links : ∀ t, connectedAt seed v f old t) (free : ∀ k, isolated (v k))
    (prog : Image) (t n : Nat) (m : Machine)
    (code : imageOK prog seed v t n m.pc) (prev : known seed v t)
    (regs : ∀ r, Retirement.RocketOperands.read (fileAt seed v f (t+3)) r = m.reg r)
    (s : State) (start : StateOK m s) :
    ∃ z last, run prog (count seed v t n) s = .ok () z ∧ StateOK last z ∧
      last.mem = m.mem ∧ z.mem = s.mem ∧ last.pc = increment m.pc (count seed v t n) ∧
      ∀ r, Retirement.RocketOperands.read (fileAt seed v f (t+n+3)) r = last.reg r := by
  induction n generalizing t m s with
  | zero => exact ⟨s,m,rfl,start,rfl,rfl,rfl,regs⟩
  | succ n ih =>
    rw [imageOK] at code
    rw [count,show t+(n+1) = t+1+n by omega]
    by_cases fire : (pins seed v (t+3)).retire = 1
    · simp only [if_pos fire] at code ⊢
      obtain ⟨_,fetch,legal,rest⟩ := code
      let w := (v t).insn
      let e := forward (atCycle seed v t) (v t)
      let a := Mixed.alu (.rocketUnit e) w m
      let next := {Registers.write m (d w) a with pc := m.pc + 4}
      have eq : (v (t+1)).alu = a :=
        (links t).2.trans (execute_ok m w legal e _ _ (fun r =>
          (operands seed v t (old t) f prev (links t).1 free fire r).trans (regs r)))
      have regNext (r : BitVec 5) :
          Retirement.RocketOperands.read (fileAt seed v f (t+1+3)) r = next.reg r := by
        obtain ⟨en,addr,value⟩ := (source seed v t fire).2.2.2 legal (free _).1
        change Retirement.RocketOperands.read (store (fileAt seed v f (t+3))
          (pins seed v (t+3)).enable (pins seed v (t+3)).addr (pins seed v (t+3)).data) r = _
        rw [en,addr,value,eq,written,regs]
        rfl
      have dispatch := Mixed.dispatch [(w,.rocketUnit e)] m s start (by
        intro i h
        simp only [List.mem_singleton] at h
        exact h.symm ▸ legal)
      simp only [Mixed.Dispatched] at dispatch
      obtain ⟨_,_,exec,move,valid,_⟩ := dispatch
      have single : Sequence.step prog s = .ok () (nextState (install (d w) a s)) := by
        unfold Sequence.step get_arch_pc
        rw [bind_ok (read_reg start.pc),fetch]
        dsimp only
        rw [afterExec,bind_ok exec]
        exact move
      obtain ⟨z,last,ran,final,mem,bytes,pc,result⟩ := ih (t+1) next rest
        (advance seed v t prev (fun _ => legal)) regNext _ valid
      have same : (nextState (install (d w) a s)).mem = s.mem := by
        unfold install
        split <;> rfl
      refine ⟨z,last,?_,final,mem,bytes.trans same,pc,result⟩
      rw [run,bind_ok single]
      exact ran
    · simp only [if_neg fire] at code ⊢
      refine ih (t+1) m code (advance seed v t prev (fun h => (fire h).elim)) ?_ _ start
      intro r
      have disabled : (pins seed v (t+3)).enable = 0 :=
        quiet (atCycle seed v (t+3)) _ (free _) fire
      change Retirement.RocketOperands.read (store (fileAt seed v f (t+3))
        (pins seed v (t+3)).enable (pins seed v (t+3)).addr (pins seed v (t+3)).data) r = _
      rw [disabled,read_store,regs]
      simp


theorem trace (seed : Pipe) (v : Stream) (f : File) (old : Nat → Pending)
    (links : ∀ t, connectedAt seed v f old t) (free : ∀ k, isolated (v k))
    (prog : Image) (t n : Nat) (m : Machine)
    (code : imageOK prog seed v t n m.pc) (prev : known seed v t)
    (regs : ∀ r, Retirement.RocketOperands.read (fileAt seed v f (t+3)) r = m.reg r)
    (s : State) (start : StateOK m s) :
    ∃ z last, run prog (count seed v t n) s = .ok () z ∧ StateOK last z ∧
      ∀ r, Retirement.RocketOperands.read (fileAt seed v f (t+n+3)) r = last.reg r := by
  obtain ⟨z,last,ran,final,_,_,_,regs'⟩ :=
    frame seed v f old links free prog t n m code prev regs s start
  exact ⟨z,last,ran,final,regs'⟩

theorem stutter (seed : Pipe) (v : Stream) (f : File) (t : Nat)
    (free : isolated (v t)) (silent : (pins seed v t).retire ≠ 1) :
    fileAt seed v f (t+1) = fileAt seed v f t := by
  have disabled := quiet (atCycle seed v t) (v t) free silent
  rw [fileAt,rfNext,disabled]
  funext k
  simp [store]

-- Compare every architectural read at the end of an arbitrary prefix.
-- No restriction on the locations or number of flushes and retries.
theorem refines (seed : Pipe) (u : Stream) (init : Reach.empty seed)
    (free : ∀ k, isolated (u k)) (f : File) (old : Nat → Pending) (resp : Nat → Bit)
    (prog : Image) (n : Nat) (pc : Data)
    (code : imageOK prog seed (wired seed u f old resp) 0 n pc) :
    let v := wired seed u f old resp
    let m : Machine := {reset with pc := pc, reg := Retirement.RocketOperands.read f}
    ∃ z last, run prog (count seed v 0 n) (setupState m) = .ok () z ∧ StateOK last z ∧
      ∀ r, Retirement.RocketOperands.read (stateAt seed u f old resp (n+3)).rf r = last.reg r := by
  let v := wired seed u f old resp
  let m : Machine := {reset with pc := pc, reg := Retirement.RocketOperands.read f}
  obtain ⟨a,b,c⟩ := startup seed v 0 init
  have prev : known seed v 0 := ⟨fun h => (b h).elim, fun h => (c h).elim⟩
  have regs (r : BitVec 5) : Retirement.RocketOperands.read (fileAt seed v f 3) r = m.reg r := by
    rw [stutter seed v f 2 (free 2) c,stutter seed v f 1 (free 1) b,stutter seed v f 0 (free 0) a]
    rfl
  obtain ⟨z,last,ran,state,result⟩ := trace seed v f old (wiring seed u f old resp) (fun k => free k)
    prog 0 n m code prev regs _ (setupState_ok _ rfl)
  rw [Nat.zero_add] at result
  refine ⟨z,last,ran,state,?_⟩
  rw [(stateAgree seed u f old resp (n+3)).2]
  exact result

-- All two runs need in common is their starting architectural image,
-- program, starting PC, and retirement count. No per-event data or
-- equality of stalled, redirected or retried words appears here.
theorem agree (seed seed' : Pipe) (u u' : Stream) (init : Reach.empty seed)
    (init' : Reach.empty seed') (free : ∀ k, isolated (u k)) (free' : ∀ k, isolated (u' k))
    (f : File) (old old' : Nat → Pending) (resp resp' : Nat → Bit) (prog : Image) (n n' : Nat) (pc : Data)
    (code : imageOK prog seed (wired seed u f old resp) 0 n pc)
    (code' : imageOK prog seed' (wired seed' u' f old' resp') 0 n' pc)
    (same : count seed (wired seed u f old resp) 0 n = count seed' (wired seed' u' f old' resp') 0 n') :
    ∀ r, Retirement.RocketOperands.read (stateAt seed u f old resp (n+3)).rf r =
      Retirement.RocketOperands.read (stateAt seed' u' f old' resp' (n'+3)).rf r := by
  obtain ⟨z,last,ran,state,result⟩ := refines seed u init free f old resp prog n pc code
  obtain ⟨z',last',ran',state',result'⟩ := refines seed' u' init' free' f old' resp' prog n' pc code'
  rw [same,ran'] at ran
  cases ran
  intro r
  exact (result r).trans ((Option.some.inj ((state.regs r).symm.trans (state'.regs r))).trans
    (result' r).symm)


-- Resolve a wrong prediction from the actual MEM PC comparator, including
-- the higher priority comparison against EX when it contains a token.
theorem mismatch (q : Pipe) (i : Input) (resp : Bit)
    (mem : q.m.valid = 1) (present : q.x.valid = 1)
    (int : q.mjump = 0) (ok : i.merror = 0)
    (plain : i.sfence = 0 ∧ i.jal = 0 ∧ i.branch = 0 ∧ i.rvc = 0)
    (even : q.m.pc.getLsbD 0 = false) (wrong : q.x.pc ≠ q.m.pc + 4) :
    (resolve q i resp).1 = (q.m.pc + 4#40).extractLsb' 1 39 ∧ (resolve q i resp).2 = 1 := by
  obtain ⟨sf,j,b,r⟩ := plain
  unfold resolve
  rw [mem,present,int,ok,sf,j,b,r]
  clear mem present int ok sf j b r
  simp only [RecoveryViews.resolve]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem kills (q : Pipe) (i : Input) (redirect : i.redirect = 1 ∨ (tick q i).redirect = 1) :
    (tick q i).killed = 1 ∧ (tick q i).next.x.valid = 0 ∧ (tick q i).next.m.valid = 0 := by
  simp only [tick,ReachViews.cycle,a,Bit] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem squash (seed : Pipe) (v : Stream) (t : Nat)
    (redirect : (v t).redirect = 1 ∨ (pins seed v t).redirect = 1) :
    (pins seed v t).killed = 1 ∧ (pins seed v (t+2)).retire ≠ 1 ∧
      (pins seed v (t+3)).retire ≠ 1 := by
  obtain ⟨killed,x,m⟩ := kills (atCycle seed v t) (v t) redirect
  refine ⟨killed,?_,?_⟩
  · intro fire
    have wb := (wbStep (atCycle seed v (t+2)) (v (t+2)) fire).1
    have live := (memStep (atCycle seed v (t+1)) (v (t+1)) wb).1.1
    exact absurd (m.symm.trans live) (by decide)
  · intro fire
    have live := (idStep _ _).1.mpr (source seed v t fire).1
    exact absurd (x.symm.trans live) (by decide)

theorem recovery (seed : Pipe) (u : Stream) (f : File) (old : Nat → Pending)
    (resp : Nat → Bit) (t : Nat) :
    let v := wired seed u f old resp
    let q := atCycle seed v t
    q.m.valid = 1 → q.x.valid = 1 → q.mjump = 0 → (u t).merror = 0 →
    (u t).sfence = 0 ∧ (u t).jal = 0 ∧ (u t).branch = 0 ∧ (u t).rvc = 0 →
    q.m.pc.getLsbD 0 = false → q.x.pc ≠ q.m.pc + 4 →
    (v t).target = (q.m.pc + 4#40).extractLsb' 1 39 ∧ (v t).redirect = 1 ∧
      (pins seed v t).killed = 1 ∧ (pins seed v (t+2)).retire ≠ 1 ∧
      (pins seed v (t+3)).retire ≠ 1 := by
  intro v q mem present int ok plain even wrong
  have wiredPC : ((v t).target,(v t).redirect) = resolve q (v t) (resp t) :=
    redirectWire seed u f old resp t
  have eq := mismatch q (v t) (resp t) mem present int ok plain even wrong
  rw [← wiredPC] at eq
  exact ⟨eq.1,eq.2,squash seed v t (.inl eq.2)⟩


namespace Witness

-- False prediction after an ADDI producer. Even the word accepted
-- into EX on the wrong path is entirely arbitrary.
def diverted (poison ignored : Word) : Stream
  | 0 => Overlap.issue 1 0x00108093 0x80000000
  | 1 => Overlap.issue 1 poison 0x80001000
  | 2 => Overlap.issue 1 ignored 0x80001004
  | 3 => Overlap.issue 1 0x00108093 0x80000004
  | _ => Overlap.issue 0 0 0

def prog : Image := [0x00108093,0x00108093]

theorem isolatedAll (x y : Word) (t : Nat) : isolated (diverted x y t) := by
  match t with
  | 0 | 1 | 2 | 3 | _+4 =>
    simp only [isolated,noCollision,diverted,Overlap.issue]
    decide

theorem progression (q : Pipe) (i : Input) (init : normal q)
    (stable : clear {i with redirect := 0}) :
    let p := tick q i
    normal p.next ∧ p.next.w.valid = q.m.valid ∧ p.retire = q.w.valid ∧
      (i.redirect = 0 → p.next.x.valid = i.valid ∧ p.next.m.valid = q.x.valid) := by
  simp only [normal,clear,tick,ReachViews.cycle,a,Bit] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem noRedirect (q : Pipe) (i : Input) (resp : Bit) (noMem : q.m.valid ≠ 1) :
    (resolve q i resp).2 = 0 := by
  simp only [resolve,RecoveryViews.resolve,Bit] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem replayOff (q : Pipe) (i : Input) (off : i.retry = 0) :
    replay q i = 0 := by
  unfold replay
  rw [off]
  generalize (tick q i).redirect = r
  unfold RecoveryViews.memReplay
  bv_decide

theorem redirect (x y : Word) (f : File) (old : Nat → Pending) (resp : Nat → Bit) :
    let v := wired Overlap.emptyPipe (diverted x y) f old resp
    let q := atCycle Overlap.emptyPipe v 2
    q.x.valid = 1 ∧ q.x.insn = x ∧ (v 2).redirect = 1 ∧ (v 2).target = 0x40000002 ∧
      (pins Overlap.emptyPipe v 2).killed = 1 ∧
      (pins Overlap.emptyPipe v 3).retire = 1 ∧
      (pins Overlap.emptyPipe v 4).retire ≠ 1 ∧
      (pins Overlap.emptyPipe v 5).retire ≠ 1 ∧
      (pins Overlap.emptyPipe v 6).retire = 1 := by
  let u := diverted x y
  let v := wired Overlap.emptyPipe u f old resp
  let q := atCycle Overlap.emptyPipe v 2
  let seed := Overlap.emptyPipe
  let pipe := atCycle seed v
  have off (t : Nat) : (v t).retry = 0 := by
    change (diverted x y t).retry = 0
    match t with
    | 0 | 1 | 2 | 3 | _+4 => rfl
  have stable (t : Nat) : clear {v t with redirect := 0} := by
    have noReplay : (v t).mreplay = 0 := by
      cases t with
      | zero => rfl
      | succ k => exact (wiring seed u f old resp k).1.trans (replayOff _ _ (off k))
    have raw : clear {u t with redirect := 0, mreplay := 0} := by
      match t with
      | 0 | 1 | 2 | 3 | _+4 => simp [clear,u,diverted,Overlap.issue]
    dsimp only [clear] at *
    rw [noReplay]
    exact raw
  have normalAt (t : Nat) : normal (pipe t) := by
    induction t with
    | zero => simp [pipe,atCycle,seed,Overlap.emptyPipe,normal]
    | succ t ih => exact (progression (pipe t) (v t) ih (stable t)).1
  have prog (t : Nat) := progression (pipe t) (v t) (normalAt t) (stable t)
  have emptyM (t : Nat) (h : (pipe t).m.valid ≠ 1) : (v t).redirect = 0 :=
    (congrArg Prod.snd (redirectWire seed u f old resp t)).trans (noRedirect _ _ _ h)
  have cycle0 := (prog 0).2.2.2 (emptyM 0 (by change (0#1) ≠ 1; decide))
  have mx : (pipe 1).m.valid ≠ 1 := by rw [show (pipe 1).m.valid = 0 from cycle0.2]; decide
  have cycle1 := (prog 1).2.2.2 (emptyM 1 mx)
  have mv : q.m.valid = 1 := cycle1.2.trans cycle0.1
  have xv : q.x.valid = 1 := cycle1.1
  have live : liveM q := ⟨mv,(normalAt 2).1,(normalAt 2).2.1,(normalAt 2).2.2.1⟩
  have ex := exStep (pipe 1) (v 1) live
  have first := (idStep (pipe 0) (v 0)).2.2 cycle0.1
  have second := (idStep (pipe 1) (v 1)).2.2 xv
  have legal : Mixed.legal (v 0).insn := by
    change Mixed.legal 0x00108093
    simp only [Mixed.legal,valid,validI,validW]
    decide
  have jump : q.mjump = 0 := (ex.2.2.2.2 (idInteger _ _ legal cycle0.1)).2.2.1
  have mp : q.m.pc = 0x80000000 := ex.2.2.1.trans first.2
  have xp : q.x.pc = 0x80001000 := second.2
  have even : q.m.pc.getLsbD 0 = false := by rw [mp]; decide
  have wrong : q.x.pc ≠ q.m.pc + 4 := by rw [xp,mp]; decide
  have bad := recovery Overlap.emptyPipe u f old resp 2 mv xv jump rfl
    ⟨rfl,rfl,rfl,rfl⟩ even wrong
  have target := bad.1
  change (v 2).target = (q.m.pc + 4#40).extractLsb' 1 39 at target
  rw [mp] at target
  have m3 := (kills q (v 2) (.inl bad.2.1)).2.2
  have cycle3 := (prog 3).2.2.2 (emptyM 3 (by rw [show (pipe 3).m.valid = 0 from m3]; decide))
  have m4 := (kills q (v 2) (.inl bad.2.1)).2.1
  have cycle4 := (prog 4).2.2.2 (emptyM 4 (by
    rw [show (pipe 4).m.valid = 0 from cycle3.2.trans m4]; decide))
  have ret3 : (pins seed v 3).retire = 1 := (prog 3).2.2.1.trans ((prog 2).2.1.trans mv)
  have ret6 : (pins seed v 6).retire = 1 := (prog 6).2.2.1.trans
    ((prog 5).2.1.trans (cycle4.2.trans cycle3.1))
  exact ⟨xv,second.1,bad.2.1,target,bad.2.2.1,ret3,bad.2.2.2.1,bad.2.2.2.2,ret6⟩

-- Two surviving instructions with one wrong-path instruction actually
-- in EX, another at ID, and no constraints on either wrong-path word.
theorem two (x y : Word) (f : File) (old : Nat → Pending) (resp : Nat → Bit) :
    let v := wired Overlap.emptyPipe (diverted x y) f old resp
    let m : Machine := {reset with pc := 0x80000000, reg := Retirement.RocketOperands.read f}
    count Overlap.emptyPipe v 0 4 = 2 ∧
      ∃ z last, run prog 2 (setupState m) = .ok () z ∧ StateOK last z ∧
        ∀ r, Retirement.RocketOperands.read (stateAt Overlap.emptyPipe (diverted x y)
          f old resp 7).rf r = last.reg r := by
  let v := wired Overlap.emptyPipe (diverted x y) f old resp
  obtain ⟨_,_,_,_,_,a,b,c,d⟩ := redirect x y f old resp
  have exactCount : count Overlap.emptyPipe v 0 4 = 2 := by
    unfold v
    simp only [count,if_pos a,if_neg b,if_neg c,if_pos d]
  have words : imageOK prog Overlap.emptyPipe v 0 4 0x80000000 := by
    unfold v
    simp only [imageOK,if_pos a,if_neg b,if_neg c,if_pos d]
    have legal : Mixed.legal 0x00108093 := by
      simp only [Mixed.legal,valid,validI,validW]
      decide
    exact ⟨rfl,rfl,legal,rfl,rfl,legal,trivial⟩
  have seed : Reach.empty Overlap.emptyPipe := by simp [Reach.empty,liveM,Overlap.emptyPipe]
  have result := refines Overlap.emptyPipe (diverted x y) seed (isolatedAll x y) f old resp
    prog 4 0x80000000 words
  dsimp only at result
  unfold v at exactCount
  rw [exactCount] at result
  exact ⟨exactCount,result⟩

end Witness
end SailBridge.Reach.Recovery
