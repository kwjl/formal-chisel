import CoupledControl

/-! Closed Rocket recurrence. The queue, IBuf, MEM comparator, register
file, ALU and EX/MEM/WB pipeline advance from one pre-edge sample. -/
noncomputable section
namespace SailBridge.Coupled
open IntegerHW RetireHW Retirement.RocketOperands Reach Reach.Recovery Connected Advance
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

structure ID where
  response : Bit
  valid : Bit
  pc : PC
  insn : Word
  replay : Bit
  rs1 : BitVec 5
  rs2 : BitVec 5
  rd : BitVec 5
  short : Bit

-- One slice rooted at RocketTile, starting at the shift queue and
-- following the actual response fanout through the compressed decoder.
def sample (b : Buffer) (p : Response) : ID :=
  let w := p.data
  let (resp,v,pc,i,r,x,y,z,t) := CoupledViews.decoder p.valid w.pc w.word w.taken w.idx
    w.replay b.valid b.pc b.data b.replay
  ⟨resp,v,pc,i,r,x,y,z,t⟩

theorem fault (b : Buffer) (p : Response) :
    CoupledViews.broken p.valid ≠ (sample b p).response := by
  change CoupledViews.broken p.valid ≠ p.valid
  unfold CoupledViews.broken
  bv_decide

-- Independent buffer extraction and whole-tile fanout, even on
-- partial instructions, replays, squashes and stalls.
theorem fanout (b : Buffer) (p : Response) (wb mem stall : Bit) :
    let z := sample b p
    let c := AdvanceViews.control stall wb mem
    let d := Advance.decode b 0 c.1 c.2 p
    z.response = p.valid ∧ z.valid = d.valid ∧ z.pc = d.pc ∧ z.insn = d.word ∧
      z.replay = d.replay ∧ z.short = d.short := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- The three register numbers used by the operand and writeback
-- projections must match the actual expander outputs as well.
theorem indices (b : Buffer) (p : Response) (zero : b.valid = 0)
    (ok : full p.data) :
    let z := sample b p
    z.rs1 = z.insn.extractLsb' 15 5 ∧ z.rs2 = z.insn.extractLsb' 20 5 ∧
      z.rd = z.insn.extractLsb' 7 5 := by
  simp only [sample,CoupledViews.decoder,full,Bit] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

-- The current offered packet is independent of the new redirect.
-- Redirects do change queue storage and the next frontend state.
theorem independent (a : Hardware) (k : Clock) :
    offered a k 0 = offered a {k with req := (0,0), wb := 0, mem := 0} 0 := by
  rfl

structure Env where
  seed : Pipe
  init : cold seed
  frontend : Frontend
  file : File
  old : Nat → Pending
  side : Nat → Connected.Side
  external : Stream
  aux : Nat → Aux

structure Snapshot where
  front : Hardware
  core : StateHW
  flags : Flags

def probe (w : Env) (s : Snapshot) (n : Nat) : ID :=
  let k : Clock := ⟨w.frontend.input n,w.frontend.boot.vector,(0,0),0,0,(w.external n).stall⟩
  sample s.front.b (offered s.front k 0)

def plug (w : Env) (s : Snapshot) (n : Nat) : Input :=
  let z := probe w s n
  let f := s.flags
  {w.external n with
    valid := z.valid, pc := z.pc, insn := z.insn, replay := z.replay
    xreplay := f.replay, xinterrupt := f.interrupt, mflush := f.mflush, merror := f.mtrap
    minterrupt := f.minterrupt, sfence := f.sfence, jal := f.mjal, branch := f.mbranch
    rvc := f.mshort, retry := retry s.core.pipe (w.external n) (w.aux n) f}

def pins (w : Env) (s : Snapshot) (n : Nat) :=
  drive s.core (plug w s n) (probe w s n).response

def cycle (w : Env) (s : Snapshot) (n : Nat) : Clock :=
  let q := s.core.pipe
  let i := pins w s n
  ⟨w.frontend.input n,w.frontend.boot.vector,request q i (w.side n),(tick q i).redirect,
    i.redirect,i.stall⟩

def step (w : Env) (s : Snapshot) (n : Nat) : Snapshot :=
  let q := s.core.pipe
  let f := s.core.rf
  let i := pins w s n
  let z := probe w s n
  ⟨edge s.front (cycle w s n) 0,
    ⟨(tick q i).next,rfNext q i f,executeHW i.insn (pending q i (w.old n)) (forward q i) f,
      replay q i⟩,
    update s.flags q i (w.aux n) z.rs1 z.rs2 z.rd z.short (tick q i).killed (tick q i).redirect⟩

def atTick (w : Env) : Nat → Snapshot
  | 0 => ⟨edge w.frontend.seed w.frontend.boot 1,⟨w.seed,w.file,0,(w.external 0).mreplay⟩,blank⟩
  | n+1 => step w (atTick w n) n

def tile (w : Env) : Design :=
  ⟨w.seed,w.init,fun n => plug w (atTick w n) n,w.file,w.old,
    fun n => (probe w (atTick w n) n).response,w.side,restart w.frontend.boot.vector,
    by unfold restart; bv_decide⟩

-- Neither design calls the other recursively. Induction identifies both
-- of the old state recurrences inside the new joint trajectory.
def pipeline (w : Env) :=
  stateAt w.seed (tile w).u w.file w.old (tile w).resp

theorem stateHW (w : Env) (n : Nat) :
    pipeline w n = (atTick w n).core := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold pipeline at *
    rw [stateAt,ih]
    rfl

theorem drives (w : Env) (n : Nat) :
    bus (tile w) n = pins w (atTick w n) n := by
  change drive (pipeline w n) _ _ = _
  rw [stateHW]
  rfl

theorem stages (w : Env) (n : Nat) :
    pipe (tile w) n = (atTick w n).core.pipe := by
  have h := stateAgree w.seed (tile w).u w.file w.old (tile w).resp n
  exact h.1.symm.trans (congrArg StateHW.pipe (stateHW w n))

theorem clocked (w : Env) (n : Nat) :
    clock (tile w) w.frontend n = cycle w (atTick w n) n := by
  unfold clock
  rw [drives,stages]
  rfl

theorem front (w : Env) (n : Nat) :
    state (tile w) w.frontend n = (atTick w n).front := by
  induction n with
  | zero => rfl
  | succ n ih => rw [state,ih,clocked]; rfl

theorem actual (w : Env) (s : Snapshot) (n : Nat) :
    probe w s n = sample s.front.b (offered s.front (cycle w s n) 0) := by
  rw [independent]
  rfl

theorem attached (w : Env) (n : Nat) : sockets (tile w) w.frontend n := by
  let s := atTick w n
  let k := cycle w s n
  dsimp only [sockets]
  rw [front,clocked,drives]
  have closed := fanout s.front.b (offered s.front k 0) k.wb k.mem k.stall
  rw [← actual] at closed
  exact ⟨closed.2.1,closed.2.2.1,closed.2.2.2.1,closed.2.2.2.2.1,closed.1⟩

end SailBridge.Coupled
