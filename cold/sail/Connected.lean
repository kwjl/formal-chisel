import Recovery
import ConnectedViews

/-! Drive MEM redirects through the tile to the frontend PC register.
The oldest active stage determines the address still to validate. -/
namespace SailBridge.Connected
open IntegerHW RetireHW Reach Reach.Recovery
set_option maxRecDepth 30000
set_option maxHeartbeats 9000000

structure Side where
  vector : PC
  replay : Bit
  retryPC : PC
  prediction : BitVec 39
  held : PC

def request (q : Pipe) (i : Input) (s : Side) :=
  let f := fun j => i.faults.extractLsb' j 1
  let p := ConnectedViews.request i.nack q.replay q.w.valid q.wrocc q.error q.w.mem
    (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) i.redirect i.target q.w.pc q.flush i.eret s.vector
  ConnectedViews.link p.1 p.2

def capture (q : Pipe) (i : Input) (s : Side) :=
  let p := request q i s
  ConnectedViews.capture p.1 p.2 s.replay s.retryPC s.prediction s.held

theorem link (valid : Bit) (pc : PC) : ConnectedViews.link valid pc = (valid,pc) := rfl

-- Change bit two on the tile wire and observe the wrong frontend PC.
theorem crossed (s : Side) :
    let bad := ConnectedViews.broken 1 0x80000004
    ConnectedViews.capture bad.1 bad.2 s.replay s.retryPC s.prediction s.held = 0x80000000 := by
  simp only [ConnectedViews.broken,ConnectedViews.capture]
  bv_decide

theorem priority (q : Pipe) (i : Input) (s : Side) :
    (request q i s).1 = ((tick q i).redirect ||| i.redirect) ∧
    ((tick q i).redirect = 0 → i.redirect = 1 → capture q i s = i.target ++ 0#1) ∧
    (i.eret = 1 → capture q i s = s.vector.extractLsb' 1 39 ++ 0#1) ∧
    (i.eret = 0 → q.error = 0 → i.faults = 0 → i.nack = 1 →
      capture q i s = q.w.pc.extractLsb' 1 39 ++ 0#1) := by
  simp only [request,capture,ConnectedViews.link,ConnectedViews.request,ConnectedViews.capture,
    tick,ReachViews.cycle,a,Bit] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

-- Integer execution without exceptional side paths. Stalls, speculative
-- decode addresses, both fetch-present bits and the predictor are symbolic.
def benign (i : Input) :=
  Reach.clear {i with redirect := 0, stall := 0} ∧ i.xreplay = 0 ∧ i.xinterrupt = 0 ∧
    i.sfence = 0 ∧ i.jal = 0 ∧ i.branch = 0 ∧ i.rvc = 0

theorem motion (q : Pipe) (i : Input) (h : normal q) (ok : benign i) :
    let z := tick q i
    normal z.next ∧ z.next.w.valid = q.m.valid ∧ z.retire = q.w.valid ∧
    z.redirect = 0 ∧
    z.next.x.valid = (if i.redirect = 1 ∨ i.stall = 1 then 0 else i.valid) ∧
    z.next.m.valid = (if i.redirect = 1 then 0 else q.x.valid) := by
  simp only [benign,Reach.clear,normal,tick,ReachViews.cycle,a,Bit] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem preserve (q : Pipe) (i : Input) (h : good q) (ok : benign i)
    (legal : acceptedID q i → Mixed.legal i.insn) : good (tick q i).next := by
  obtain ⟨norm,wv,_,_,_,mv⟩ := motion q i h.1 ok
  refine ⟨norm,?_,?_,?_⟩
  · intro v
    exact idInteger q i (legal ((idStep q i).1.mp v)) v
  · intro v
    have ex := exStep q i ⟨v,norm.1,norm.2.1,norm.2.2.1⟩
    exact ex.2.2.2.2 (h.2.1 ex.1)
  · intro v
    exact ((memStep q i v).2.2.2 (h.2.2.1 (wv.symm.trans v))).1

def presented (i : Input) (response : Bit) := i.valid = 1 ∨ response = 1

-- The unconsumed address. A request takes priority over the held
-- instruction buffer head and can itself be delayed before delivery.
def hold (q : Pipe) (i : Input) (s : Side) (response : Bit) (pending : PC) :=
  if (request q i s).1 = 1 then capture q i s
  else if i.valid = 1 ∨ response = 1 then i.pc else pending

def oldest (q : Pipe) (pending : PC) :=
  if q.m.valid = 1 then q.m.pc else if q.x.valid = 1 then q.x.pc else pending

def delivered (q : Pipe) (i : Input) (r : Bit) (pending : PC) :=
  q.m.valid ≠ 1 → q.x.valid ≠ 1 → presented i r → i.pc = pending

theorem resolvePC (q : Pipe) (i : Input) (r : Bit) (h : good q) (ok : benign i)
    (wired : (i.target,i.redirect) = resolve q i r)
    (aligned : (oldest q 0).getLsbD 0 = false ∨ q.m.valid ≠ 1) :
    (q.m.valid ≠ 1 → i.redirect = 0) ∧
    (q.m.valid = 1 → (q.m.pc + 4#40) = i.target ++ 0#1 ∧
      (i.redirect ≠ 1 → (q.x.valid = 1 → q.x.pc = q.m.pc + 4) ∧
        (q.x.valid ≠ 1 → presented i r ∧ i.pc = q.m.pc + 4))) := by
  have jump : q.m.valid = 1 → q.mjump = 0 := fun v => (h.2.2.1 v).2.2.1
  clear h
  simp only [oldest,presented,benign,Reach.clear,resolve,RecoveryViews.resolve,Bit,Prod.mk.injEq] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem step (q : Pipe) (i : Input) (r : Bit) (s : Side) (pending : PC)
    (h : good q) (ok : benign i)
    (wired : (i.target,i.redirect) = resolve q i r)
    (aligned : (oldest q pending).getLsbD 0 = false)
    (front : delivered q i r pending) :
    oldest (tick q i).next (hold q i s r pending) =
      if q.m.valid = 1 then oldest q pending + 4 else oldest q pending := by
  have even : (oldest q 0).getLsbD 0 = false ∨ q.m.valid ≠ 1 := by
    by_cases mv : q.m.valid = 1
    · left
      simpa [oldest,mv] using aligned
    · exact .inr mv
  obtain ⟨idle,live⟩ := resolvePC q i r h ok wired even
  obtain ⟨norm,_,_,quiet,xv,mv⟩ := motion q i h.1 ok
  have ex (v : (tick q i).next.m.valid = 1) :=
    (exStep q i ⟨v,norm.1,norm.2.1,norm.2.2.1⟩).2.2.1
  have id (v : (tick q i).next.x.valid = 1) := ((idStep q i).2.2 v).2
  obtain ⟨req,pc,_⟩ := priority q i s
  generalize tick q i = z at quiet xv mv ex id req pc ⊢
  unfold oldest hold
  generalize (request q i s).1 = send at req ⊢
  generalize capture q i s = addr at pc ⊢
  clear h ok wired aligned even norm
  -- Use the established widths to distinguish stalls from cancellation.
  simp only [presented,delivered,Bit,PC] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

end SailBridge.Connected
