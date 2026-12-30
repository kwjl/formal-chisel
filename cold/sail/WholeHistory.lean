import WholeTrace

/-! Sparse BOOM retirement in physical lane order, including simultaneous
retirements. Advance the physical cycle exactly once after the third lane. -/
noncomputable section
namespace SailBridge.Whole
open RetireHW Retirement IntegerHW Sequence
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

structure End where
  cursor : Cursor
  events : List RVFI.Event

def cons (ev : Option RVFI.Event) (out : End) : End :=
  {out with events := ev.toList ++ out.events}

def frames : Nat → List (Option Lane)
  | 0 => []
  | n+1 => some .first :: some .second :: some .third :: none :: frames n

def after (u : Stream) (t : Nat) (c : Cursor) (j : Lane) :=
  if (slot (rob u t) j).2 = 1 then move u t c j else c

def scan (u : Stream) (t : Nat) (c : Cursor) : List (Option Lane) → End
  | [] => ⟨c,[]⟩
  | none :: rest => scan u (t+1) c rest
  | some j :: rest => cons (sample u t c j) (scan u t (after u t c j) rest)

def protect (u : Stream) (t : Nat) (c : Cursor) :=
  ∀ r, Retirement.survives (c.tags r) (ports u t)

def domain (prog : Image) (u : Stream) (t : Nat) (c : Cursor) : List (Option Lane) → Prop
  | [] => True
  | none :: rest => protect u t c ∧ domain prog u (t+1) c rest
  | some j :: rest => (fire u t j → Guard prog u c t j) ∧ domain prog u t (after u t c j) rest

theorem heldOver {u t c m} (ok : Related u t c m) (safe : protect u t c) :
    Related u (t+1) c m := by
  refine ⟨ok.pc,fun r => ?_⟩
  rw [nextFile,held _ _ _ (safe r)]
  exact ok.regs r

theorem history {prog u t c m xs} (ok : Related u t c m) (h : domain prog u t c xs) :
    let z := scan u t c xs
    z.cursor.n = c.n + z.events.length ∧
    ∃ last, History prog m c.n (z.events.map some) last ∧
      Related u (t + (xs.filter Option.isNone).length) z.cursor last := by
  induction xs generalizing m t c with
  | nil => exact ⟨rfl,m,.stop ..,ok⟩
  | cons x xs ih =>
    cases x with
    | none =>
      obtain ⟨r,s⟩ := h
      have next := ih (heldOver ok r) s
      simpa only [scan,List.filter_cons,Option.isNone_none,if_true,List.length_cons,
        Nat.add_assoc,Nat.add_comm 1] using next
    | some j =>
      obtain ⟨first,rest⟩ := h
      by_cases fired : (slot (rob u t) j).2 = 1
      · have g := first fired
        have edge := attempt ok fired g
        have ev := eventAt fired g
        rw [ev] at edge
        rw [after,if_pos fired] at rest
        obtain ⟨len,last,trace,final⟩ := ih (shifted ok fired g) rest
        have step : (move u t c j).n = c.n+1 := by
          unfold move
          rw [info fired g]
          rfl
        rw [step] at trace len
        simp only [scan,cons,after,if_pos fired,ev,Option.toList_some,List.singleton_append,
          List.length_cons,List.map_cons,List.filter_cons,Option.isNone_some,Bool.false_eq_true,if_false]
        refine ⟨by omega,last,.retire (ok.pc ▸ g.fetch) g.legal edge trace,final⟩
      · have silent : sample u t c j = none := by
          unfold sample Retirement.observed
          rw [fields]
          simp only [fired,false_and,if_false]
        rw [after,if_neg fired] at rest
        simp only [scan,cons,after,if_neg fired,silent,Option.toList_none,List.nil_append,
          List.filter_cons,Option.isNone_some,Bool.false_eq_true,if_false]
        exact ih ok rest

theorem ticks (n : Nat) : ((frames n).filter Option.isNone).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [frames,ih]

theorem refines {prog u t c m s n}
    (ok : Related u t c m) (profile : StateOK m s) (h : domain prog u t c (frames n)) :
    let z := scan u t c (frames n)
    z.cursor.n = c.n + z.events.length ∧
    z.events.map RVFI.Event.order = List.range' c.n z.events.length ∧
    ∃ last result, Sequence.run prog z.events.length s = .ok () result ∧ StateOK last result ∧
      result.mem = s.mem ∧ z.cursor.pc = last.pc ∧
      ∀ r, file u (t+n) (z.cursor.tags r) = last.reg r := by
  obtain ⟨count,last,tr,reg⟩ := history ok h
  obtain ⟨order,result,ran,state,_,mem⟩ := tr.frame profile
  have same : ∀ es : List RVFI.Event, (es.map some).filterMap id = es := by
    intro es
    rw [List.filterMap_map]
    exact List.filterMap_some
  rw [same] at order ran
  rw [ticks] at reg
  exact ⟨count,order,last,result,ran,state,mem,reg.pc,fun r => (reg.regs r).2⟩

def start (pc : Data) : Cursor := ⟨fun i => i.zeroExtend 7,pc,0⟩

def boot (u : Stream) (pc : Data) : Machine :=
  {Sequence.reset with pc,reg := fun i => u.file (i.zeroExtend 7)}

theorem fromReset {prog : Image} {u : Stream} {pc : Data} {n : Nat}
    (zero : u.file 0 = 0) (h : domain prog u 0 (start pc) (frames n)) :
    let out := scan u 0 (start pc) (frames n)
    let s := setupState (boot u pc)
    out.cursor.n = out.events.length ∧
    out.events.map RVFI.Event.order = List.range' 0 out.events.length ∧
    ∃ last result, Sequence.run prog out.events.length s = .ok () result ∧ StateOK last result ∧
      result.mem = s.mem ∧ out.cursor.pc = last.pc ∧
      ∀ r, file u n (out.cursor.tags r) = last.reg r := by
  have initial : Related u 0 (start pc) (boot u pc) := by
    refine ⟨rfl,fun r => ⟨?_,rfl⟩⟩
    change r.zeroExtend 7 < 100
    bv_decide
  have main := refines initial (setupState_ok _ zero) h
  dsimp only [start] at main ⊢
  simpa only [Nat.zero_add] using main

end SailBridge.Whole

namespace SailBridge.Whole
open RetireHW Retirement IntegerHW Sequence
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

-- Agreement after independently timed instruction schedules. Both files
-- are compared at their own cycle boundaries. The PC and code conditions
-- mention only the common static program and the selected words.
theorem agreeRocket {prog : Image} {u : Stream} {pc : Data} {n : Nat}
    (h : domain prog u 0 (start pc) (frames n))
    (seed : Reach.Pipe) (v : Reach.Stream) (resetPipe : Reach.empty seed)
    (free : ∀ k, Reach.Recovery.isolated (v k)) (f : RocketOperands.File)
    (old : Nat → RocketOperands.Pending) (resp : Nat → Bit) (k : Nat)
    (image : Reach.Recovery.imageOK prog seed (Reach.Recovery.wired seed v f old resp) 0 k pc)
    (initial : ∀ r : Operands.Reg, u.file (r.zeroExtend 7) = RocketOperands.read f r)
    (same : (scan u 0 (start pc) (frames n)).cursor.n =
      Reach.count seed (Reach.Recovery.wired seed v f old resp) 0 k) :
    ∀ r, file u n ((scan u 0 (start pc) (frames n)).cursor.tags r) =
      RocketOperands.read (Reach.Recovery.stateAt seed v f old resp (k+3)).rf r := by
  have zero : u.file 0 = 0 := (initial 0).trans rfl
  obtain ⟨count,_,last,_,ran,state,_,_,boom⟩ := fromReset zero h
  obtain ⟨_,_,ran',state',rocket⟩ :=
    Reach.Recovery.refines seed v resetPipe free f old resp prog k pc image
  have before : boot u pc = {Sequence.reset with pc,reg := RocketOperands.read f} := by
    have eq := funext initial
    unfold boot
    rw [eq]
  rw [before,← count,same,ran'] at ran
  cases ran
  intro r
  exact (boom r).trans ((Option.some.inj ((state.regs r).symm.trans (state'.regs r))).trans
    (rocket r).symm)

end SailBridge.Whole
