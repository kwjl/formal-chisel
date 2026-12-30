import Coupled
import Joint

/-! Derive the frontend, pipeline side controls and response sockets by
induction. No input ID, redirect, RF, retry or retirement schedule. -/
noncomputable section
namespace SailBridge.Coupled
open IntegerHW RetireHW Retirement.RocketOperands Reach Reach.Recovery Connected Advance
set_option maxHeartbeats 9000000
set_option maxRecDepth 30000

def externalOK (i : Input) :=
  i.interrupt = 0 ∧ i.replayNext = 0 ∧ i.fpuNack = 0 ∧ i.nack = 0 ∧ i.eret = 0 ∧
  i.trigger = 0 ∧ i.isa = 0x0014112d ∧ i.faults = 0 ∧ isolated i

structure Profile (w : Env) (prog : Sequence.Image) : Prop where
  first : (w.external 0).mreplay = 0
  channels : ∀ n, externalOK (w.external n)
  metadata : ∀ n, ordinaryPins (atTick w n).front.f (w.frontend.input n)
  image : ∀ n, memory prog (atTick w n).front.f (w.frontend.input n)

structure Invariant (prog : Sequence.Image) (s : Snapshot) : Prop where
  fetch : Advance.valid (authentic prog) s.front
  active : good s.core.pipe
  retry : s.core.retry = 0
  controls : s.flags = blank

variable {w : Env} {prog : Sequence.Image}

theorem initial (h : Profile w prog) : Invariant prog (atTick w 0) := by
  obtain ⟨ok,x,m,y⟩ := w.init
  exact ⟨(Advance.reset _ _ _).1,⟨ok,fun v => (x v).elim,fun v => (m v).elim,fun v => (y v).elim⟩,
    h.first,rfl⟩

theorem presented (h : Profile w prog) (n : Nat) (inv : Invariant prog (atTick w n)) :
    let s := atTick w n
    let z := probe w s n
    let k := cycle w s n
    z.replay = 0 ∧ Advance.valid (authentic prog) (edge s.front k 0) ∧
      (z.valid = 1 → (wordOK prog z.pc z.insn ∧ z.short = 0) ∧
        z.rs1 = a z.insn ∧ z.rs2 = b z.insn ∧ z.rd = d z.insn) := by
  intro s z k
  let p := offered s.front k 0
  have push := admission (a := s.front) (k := k) (h.metadata n) (h.image n)
  have seen : accepts (authentic prog) p.valid p.data := output inv.fetch.1 push
  obtain ⟨live,pc,retry,no,issued⟩ := ordinary s.front k inv.fetch.2 (fun ok => (seen ok).1)
  have wire := fanout s.front.b p k.wb k.mem k.stall
  obtain ⟨_,v,addr,insn,r,short⟩ := wire
  have eq : z = sample s.front.b p := actual w s n
  rw [eq]
  refine ⟨r.trans retry,⟨contents _ _ inv.fetch.1 push,no⟩,?_⟩
  intro ok
  obtain ⟨word,normal,_⟩ := issued (v.symm.trans ok)
  obtain ⟨full,good⟩ := seen (live.symm.trans (v.symm.trans ok))
  refine ⟨⟨?_,short.trans normal⟩,indices _ _ inv.fetch.2 full⟩
  rw [addr.trans pc,insn.trans word]
  exact good

theorem stays (h : Profile w prog) (n : Nat) (inv : Invariant prog (atTick w n)) :
    benign (pins w (atTick w n) n) := by
  let s := atTick w n
  have ok := h.channels n
  have mask := noReplay s.core.pipe (w.external n) (w.aux n) (fun v => (inv.active.2.1 v).1.1)
  have quiet : (probe w s n).replay = 0 := (presented h n inv).1
  change benign (pins w s n)
  have ctl : s.flags = blank := inv.controls
  have ret : s.core.retry = 0 := inv.retry
  simp only [externalOK] at ok
  simp only [benign,Reach.clear,pins,Recovery.drive,plug,ctl,mask,ret,quiet]
  obtain ⟨a,b,c,d,e,f,g,j,_⟩ := ok
  simp only [a,b,c,d,e,f,g,j,blank]
  decide

theorem advance (h : Profile w prog) (n : Nat) (inv : Invariant prog (atTick w n)) :
    Invariant prog (atTick w (n+1)) := by
  let s := atTick w n
  let q := s.core.pipe
  let i := pins w s n
  let z := probe w s n
  obtain ⟨rp,fetch,live⟩ := presented h n inv
  have stable : benign i := stays h n inv
  have correct (accept : acceptedID q i) : Mixed.legal i.insn ∧ z.short = 0 :=
    ⟨(live accept.1).1.1.2.1,(live accept.1).1.2⟩
  have normal (alive : (tick q i).killed ≠ 1) : Mixed.legal i.insn ∧ z.short = 0 :=
    correct (Classical.byContradiction fun bad => alive ((idStep q i).2.1.mpr bad))
  have profile : i.isa = 0x0014112d := (h.channels n).2.2.2.2.2.2.1
  refine ⟨fetch,Connected.preserve q i inv.active stable (fun v => (correct v).1),
    Reach.Recovery.Witness.replayOff q i stable.1.2.2.2.2.1,?_⟩
  change update (atTick w n).flags q i (w.aux n) z.rs1 z.rs2 z.rd z.short
    (tick q i).killed (tick q i).redirect = blank
  rw [inv.controls]
  exact preserve _ _ _ _ _ _ _ _ _
    (fun v => (inv.active.2.1 v).1.1) (fun v => (inv.active.2.2.1 v).1.1)
    profile (h.channels n).1 rp normal

theorem reachable (h : Profile w prog) (n : Nat) : Invariant prog (atTick w n) := by
  induction n with
  | zero => exact initial h
  | succ n ih => exact advance h n ih

theorem operands (h : Profile w prog) (n : Nat) :
    let i := bus (tile w) n
    let z := probe w (atTick w n) n
    i.valid = 1 → z.rs1 = a i.insn ∧ z.rs2 = b i.insn ∧ z.rd = d i.insn := by
  dsimp only
  rw [drives]
  exact fun v => ((presented h n (reachable h n)).2.2 v).2

theorem boundary (h : Profile w prog) : Boundary (tile w) w.frontend prog := by
  refine ⟨rfl,?_,fun n => (h.channels n).2.2.2.2.2.2.2.2,attached w,?_,?_⟩
  · intro n
    have stable := stays h n (reachable h n)
    have rp := (presented h n (reachable h n)).1
    have eq : (pins w (atTick w n) n).replay = 0 := rp
    rw [drives,← eq]
    exact stable
  · intro n
    rw [front]
    exact h.metadata n
  · intro n
    rw [front]
    exact h.image n

theorem refines (h : Profile w prog) (n : Nat) :
    let m : Sequence.Machine := {Sequence.reset with
      pc := (restart w.frontend.boot.vector).signExtend 64
      reg := Retirement.RocketOperands.read w.file}
    ∃ z last, Sequence.run prog (count w.seed (bus (tile w)) 0 n) (Sequence.setupState m) =
      .ok () z ∧ Sequence.StateOK last z ∧
      ∀ r, Retirement.RocketOperands.read (atTick w (n+3)).core.rf r = last.reg r := by
  rw [← stateHW]
  exact Advance.refines (boundary h) n

theorem agrees {u : Whole.Stream} {n k : Nat} {x : Provenance.Clock}
    (alloc : Provenance.Inputs x u n)
    (code : Provenance.program x prog u 0
      (Whole.start ((restart w.frontend.boot.vector).signExtend 64)) (Whole.frames n))
    (h : Profile w prog)
    (initial : ∀ r : Retirement.Operands.Reg,
      u.file (r.zeroExtend 7) = Retirement.RocketOperands.read w.file r)
    (rank : (Whole.scan u 0 (Whole.start ((restart w.frontend.boot.vector).signExtend 64))
      (Whole.frames n)).cursor.n = count w.seed (bus (tile w)) 0 k) :
    let out := Whole.scan u 0 (Whole.start ((restart w.frontend.boot.vector).signExtend 64)) (Whole.frames n)
    ∀ r, Whole.file u n (out.cursor.tags r) =
      Retirement.RocketOperands.read (atTick w (k+3)).core.rf r := by
  rw [← stateHW]
  exact allocatedAgreement (d := tile w) (k := k) (n := n) (frontend := w.frontend) (x := x)
    (prog := prog) (u := u) alloc code (boundary h) initial rank

end SailBridge.Coupled
