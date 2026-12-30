import RetireStep
import Execution

/-! Retirement attempts at the observation cuts. Each visible event comes
    from a translated circuit. The caller supplies a program image, the
    operand/ownership relation and a sequence of pipeline environments.
    Neither a Sail state nor a reference result occurs in the premises. -/
noncomputable section
namespace SailBridge.Retirement
open LeanRV64D LeanRV64D.Functions IntegerHW Sequence RetireHW
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

inductive Attempt (m : Machine) (n : Nat) (w : Word) : Option RVFI.Event → Prop
  | rocket (e : RocketExtra) (u : Advance) (p : Side)
      (path : clearPath u) (free : ¬collision p) (pc : e.pc.signExtend 64 = m.pc) :
      Attempt m n w (rocketEvent u p e w m n)
  | boom (e : BoomExtra) (r : Rob) (b : Bypasses) (lane exec : Lane)
      (x y z : RetireHW.ALU) (rf : RF) (ws : List Port)
      (issued : (select exec x y z).valid = 1)
      (integer : (select exec x y z).kind = 0)
      (port : (select exec x y z).data = Mixed.alu (.boomUnit e) w m)
      (same : (latest r.head b lane).extractLsb' 7 7 = (select exec x y z).dest)
      (reg : (latest r.head b lane).extractLsb' 14 6 = (d w).zeroExtend 6)
      (kind : (latest r.head b lane).extractLsb' 20 2 = 0)
      (live : survives (select exec x y z).dest ws) :
      Attempt m n w (observed n m.pc w r b lane
        (ws.foldl update (update rf (RetireHW.write x y z exec))))

theorem Attempt.sound {m n w out} (a : Attempt m n w out)
    (legal : Mixed.legal w) {s : State} (start : StateOK m s) :
    ∀ ev, out = some ev →
      ev.order = n ∧ ev.pc = m.pc ∧ ev.insn = w ∧ ev.rd = d w ∧ effect ev s := by
  cases a with
  | rocket e u p path free pc =>
    exact (rocket_step e w legal m s start n u p path free pc).2
  | boom e r b lane exec x y z rf ws issued integer port same reg kind live =>
    exact (boom_step e w legal m s start n r b lane exec x y z rf ws
      issued integer port same reg kind live).2

def commitWord (m : Machine) (ev : RVFI.Event) :=
  {Registers.write m ev.rd ev.value with pc := m.pc + 4}

-- Top-level order is a mathematical counter. An unsuccessful attempt
-- leaves the reference register file, PC and order unchanged. One step
-- represents a single lane observation, not necessarily a clock tick.
inductive History (program : Image) : Machine → Nat → List (Option RVFI.Event) → Machine → Prop
  | stop (m n) : History program m n [] m
  | quiet {m n es last w} : Attempt m n w none →
      History program m n es last → History program m n (none :: es) last
  | retire {m n es last w ev} :
      lookup program m.pc = some w → Mixed.legal w → Attempt m n w (some ev) →
      History program (commitWord m ev) (n+1) es last →
      History program m n (some ev :: es) last

-- Group the generated decoder and dispatcher before applying the
-- continuation in Sequence.step. EStateM also propagates exceptions.
private theorem afterExec (w : Word) (s : State) (k : ExecutionResult → SailM Unit) :
    (ext_decode w >>= fun i => execute i >>= k) s =
    ((ext_decode w >>= execute) >>= k) s := by
  change EStateM.bind _ _ s = EStateM.bind (EStateM.bind (ext_decode w) execute) k s
  unfold EStateM.bind
  cases ext_decode w s <;> rfl

theorem History.frame {program m n es last} (path : History program m n es last)
    {s : State} (start : StateOK m s) :
    let events := es.filterMap id
    events.map RVFI.Event.order = List.range' n events.length ∧
    ∃ t, run program events.length s = .ok () t ∧ StateOK last t ∧
      last.mem = m.mem ∧ t.mem = s.mem := by
  induction path generalizing s with
  | stop => exact ⟨rfl, s, rfl, start, rfl, rfl⟩
  | quiet _ _ ih => exact ih start
  | @retire m n es last w ev fetch legal a _ ih =>
    obtain ⟨rank,_,word,_,exec⟩ := a.sound legal start ev rfl
    let t := install ev.rd ev.value s
    have npc : t.regs.get? .nextPC = some (m.pc + 4) :=
      (install_next _ _).trans start.next
    have regs : Registers (commitWord m ev) t := by
      intro r
      unfold t
      rw [installed, start.regs]
      dsimp only [commitWord,Registers.write]
      split <;> rfl
    have next : StateOK (commitWord m ev) (nextState t) := by
      unfold nextState
      rw [npc]
      exact prepared _ (start.profile.install _ _) regs
    have tick : Sequence.step program s = .ok () (nextState t) := by
      unfold effect at exec
      rw [word] at exec
      unfold Sequence.step get_arch_pc
      rw [bind_ok (read_reg start.pc), fetch]
      dsimp only
      rw [afterExec, bind_ok exec]
      exact advancePC_ok _ _ npc
    obtain ⟨ranks,z,ran,final,mem,bytes⟩ := ih next
    have same : (nextState t).mem = s.mem := by
      unfold t install
      split <;> rfl
    have emitted : (some ev :: es).filterMap id = ev :: es.filterMap id := rfl
    simp only [emitted]
    refine ⟨?_,z,?_,final,mem,bytes.trans same⟩
    · simp only [List.map_cons,List.length_cons,rank,ranks,List.range'_succ]
    · rw [List.length_cons,run,bind_ok tick]
      exact ran

theorem History.refines {program m n es last} (path : History program m n es last)
    {s : State} (start : StateOK m s) :
    let events := es.filterMap id
    events.map RVFI.Event.order = List.range' n events.length ∧
    ∃ t, run program events.length s = .ok () t ∧ StateOK last t := by
  obtain ⟨ranks,t,ran,done,_,_⟩ := path.frame start
  exact ⟨ranks,t,ran,done⟩

-- Equal-length architectural prefixes of the same image agree even when
-- the two implementations, event payloads and quiet observations differ.
theorem History.agree {program m n k es fs last other}
    (left : History program m n es last) (right : History program m k fs other)
    (zero : m.reg 0 = 0)
    (count : (es.filterMap id).length = (fs.filterMap id).length) :
    last.pc = other.pc ∧ ∀ r, last.reg r = other.reg r := by
  have start := setupState_ok m zero
  obtain ⟨_,t,runL,l⟩ := left.refines start
  obtain ⟨_,u,runR,r⟩ := right.refines start
  rw [count,runR] at runL
  cases runL
  exact ⟨Option.some.inj (l.pc.symm.trans r.pc),
    fun i => Option.some.inj ((l.regs i).symm.trans (r.regs i))⟩

end SailBridge.Retirement
