import WindowRTL
import ScheduleIssue

/-! Follow one live ROB index through a window path. Response identity
and index ownership are local hypotheses. The readiness of the job
at an architectural commit is a consequence, not a path guard. -/
noncomputable section
namespace SailBridge.WindowRTL
open RetireHW Retirement Retirement.Schedule Sequence
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

structure Cycle where
  pins : Pins
  alu : Triple
  control : Control

def step (j : Lane) (w : Word) (u : Cycle) :=
  tick j (feed u.pins u.alu u.control) w

-- The watched index belongs to an integer job. A noninteger unit
-- must not complete it. All other rows can be active.
structure Owned (j : Lane) (r : Row) (u : Cycle) : Prop where
  normal : u.pins.state ≠ 3
  other : ¬external u.pins (address j r)

def quiet (j : Lane) (r : Row) (u : Cycle) :=
  ∀ l, ¬targets u.alu u.control l (address j r)

structure New (j : Lane) (r : Row) (u : Cycle) : Prop extends Owned j r u where
  reserve : alloc u.pins r
  plain : u.pins.fence = 0 ∧ u.pins.fencei = 0
  unique : quiet j r u

structure Hold (j : Lane) (r : Row) (u : Cycle) : Prop extends Owned j r u where
  keep : ¬alloc u.pins r
  silent : quiet j r u

theorem cause {j : Lane} {r : Row} {u : Cycle} {w : Word}
    (own : Owned j r u) (keep : ¬alloc u.pins r) (busy : bit w r = true) :
    bit (step j w u) r = false ↔ ∃ l, targets u.alu u.control l (address j r) := by
  rw [Bool.eq_false_iff,ne_eq,step,transition,causes]
  change ¬(u.pins.state ≠ 3 ∧ _ ∧
    ((alloc u.pins r ∧ u.pins.fence = 0 ∧ u.pins.fencei = 0) ∨
    (¬alloc u.pins r ∧ bit w r = true))) ↔ _
  constructor
  · intro blocked
    apply Classical.byContradiction; intro missed
    exact blocked ⟨own.normal,fun h => h.elim own.other missed,.inr ⟨keep,busy⟩⟩
  · exact fun h blocked => blocked.2.1 (.inr h)

theorem start {j : Lane} {r : Row} {u : Cycle} (v : New j r u) (w : Word) :
    bit (step j w u) r = true := by
  rw [step,transition,causes]
  exact ⟨v.normal,fun h => h.elim v.other (fun ⟨l,t⟩ => v.unique l t),.inl ⟨v.reserve,v.plain⟩⟩

theorem stable {j : Lane} {r : Row} {u : Cycle} (v : Hold j r u) (w : Word) :
    bit (step j w u) r = bit w r := by
  rw [Bool.eq_iff_iff,step,transition,causes]
  exact ⟨fun h => (h.2.2.resolve_left (fun x => v.keep x.1)).2,
    fun h => ⟨v.normal,fun c => c.elim v.other (fun ⟨l,t⟩ => v.silent l t),.inr ⟨v.keep,h⟩⟩⟩

-- Follow an enqueue at the selected bank and row until the watched
-- job becomes oldest. The surrounding window may change on either side.
-- The response happens at the ROB consumer. Its physical write happened
-- at the ALU edge captured by the registered response.
inductive Track (prog : Image) (init : Core) (jobs : List Job) (j : Lane) (r : Row) :
    Core → List Job → Job → List Job → Word → List (Option RVFI.Event) → Prop
  | enqueue (w : Word) (u : Cycle) (i : BoomReach.Issue) (tag : Cell)
      (own : New j r u) (room : fresh init.committed tag) (unused : tag ∉ jobs.map Job.tag) :
    Track prog init jobs j r init jobs ⟨i,tag,.waiting⟩ [] (step j w u) [none]
  | other {q xs x ys w es q' xs' ys' e} (u : Cycle)
      (prev : Track prog init jobs j r q xs x ys w es) (hold : Hold j r u)
      (h : Edge prog q (xs ++ x :: ys) e q' (xs' ++ x :: ys')) :
    Track prog init jobs j r q' xs' x ys' (step j w u) (es ++ [e])
  | issue {q xs x ys w es} (u : Cycle) (offer : SailBridge.Issue.Issued)
      (prev : Track prog init jobs j r q xs x ys w es) (hold : Hold j r u)
      (index : offer.rob = address j r) (grant : offer.valid = 1) (waits : x.phase = .waiting) (live : available (before q xs) x)
      (dest : offer.dst = x.tag) (left : offer.src = (before q xs).tags (IntegerHW.a x.op.word))
      (right : offer.rhs = (before q xs).tags (IntegerHW.b x.op.word)) :
    Track prog init jobs j r q xs {x with phase := .issued (response q xs x offer)} ys
      (step j w u) (es ++ [none])
  | retry {q xs x ys w es p} (u : Cycle)
      (prev : Track prog init jobs j r q xs x ys w es) (hold : Hold j r u)
      (pending : x.phase = .issued p) :
    Track prog init jobs j r q xs {x with phase := .waiting} ys (step j w u) (es ++ [none])
  | complete {q xs x ys w es} (u : Cycle) (l : Lane)
      (prev : Track prog init jobs j r q xs x ys w es) (own : Owned j r u)
      (keep : ¬alloc u.pins r) (hit : targets u.alu u.control l (address j r))
      (kind : (result u.alu l).alu.kind = 0) (dst : (result u.alu l).alu.dest = x.tag)
      (pending : x.phase = .issued (1,x.tag,(result u.alu l).alu.data)) :
    Track prog init jobs j r {q with rf := Operands.physical q.rf (writePort u.alu l)}
      xs {x with phase := .done} ys (step j w u) (es ++ [none])

theorem snoc {prog q xs es z zs e y ys}
    (p : Schedule.Path prog q xs es z zs) (a : Edge prog z zs e y ys) :
    Schedule.Path prog q xs (es ++ [e]) y ys := by
  induction p with
  | stop => exact .tick a (.stop ..)
  | tick h _ ih => exact .tick h (ih a)

theorem tracks {prog init jobs j r q xs x ys w es}
    (p : Track prog init jobs j r q xs x ys w es) :
    Schedule.Path prog init jobs es q (xs ++ x :: ys) ∧ (bit w r = false ↔ x.phase = .done) := by
  induction p with
  | enqueue w u i tag own room unused =>
    exact ⟨.tick (.append _ _ _ _ room unused) (.stop ..), by simp [start own]⟩
  | other u _ hold h ih =>
    exact ⟨snoc ih.1 h, by rw [stable hold]; exact ih.2⟩
  | @issue q xs x ys w es u offer _ hold _ grant waits live dest left right ih =>
    refine ⟨snoc ih.1 (granted q xs x ys offer grant waits live dest left right).2,?_⟩
    simp [stable hold,ih.2,waits]
  | retry u _ hold pending ih =>
    exact ⟨snoc ih.1 (.replay _ _ _ _ _ pending),by simp [stable hold,ih.2,pending]⟩
  | @complete q xs x ys w es u l _ own keep hit kind dst pending ih =>
    have port := integerFile _ _ _ _ hit kind
    rw [(delivered _ _ (address j r)).2.1,dst] at port
    have busy : bit w r = true := by
      rw [← Bool.not_eq_false,ih.2,pending]; simp
    refine ⟨snoc ih.1 (.writeback _ _ _ _ _ (by rw [port]; exact pending)),?_⟩
    exact ⟨fun _ => rfl,fun _ => (cause own keep busy).mpr ⟨l,hit⟩⟩

-- The two instantiations of the ROB observer see the same physical
-- and logical destination if the selected compact uop names this job.
def names (rob : Rob) (j : Lane) (b : Bypasses) (x : Job) :=
  let t := latest rob.head b j
  t.extractLsb' 14 6 = (IntegerHW.d x.op.word).zeroExtend 6 ∧
  t.extractLsb' 7 7 = x.tag ∧ t.extractLsb' 20 2 = 0

def sample (q : Core) (x : Job) (rob : Rob) (j : Lane) (b : Bypasses) :=
  observed q.order q.pc x.op.word rob b j q.rf

theorem sampled (q : Core) (x : Job) (rob : Rob) (j : Lane) (b : Bypasses)
    (info : names rob j b x) (fire : (slot rob j).2 = 1) :
    sample q x rob j b =
      some (event q.order q.pc x.op.word (IntegerHW.d x.op.word) (q.rf x.tag)) := by
  obtain ⟨reg,dst,kind⟩ := info
  have low : ((IntegerHW.d x.op.word).zeroExtend 6).extractLsb' 0 5 = IntegerHW.d x.op.word := by
    bv_decide -structures -enums
  unfold sample Retirement.observed
  rw [fields]
  simp only [reg,dst,kind,low,fire,true_and,if_true]

theorem sameEvent (q : Core) (x : Job) (rob : Rob) (j : Lane) (b : Bypasses)
    (info : names rob j b x) (fire : (slot rob j).2 = 1) :
    sample q x rob j b = output q x := by
  let u := BoomReach.dispatch x.op.word x.tag (q.committed (IntegerHW.d x.op.word))
  have t : latest BoomReach.head.head u .first =
      0#10 ++ (IntegerHW.d x.op.word).zeroExtend 6 ++ x.tag ++
        q.committed (IntegerHW.d x.op.word) := rfl
  have m : names BoomReach.head .first u x := by
    unfold names
    rw [t]
    bv_decide -structures -enums
  have ready : (slot BoomReach.head .first).2 = 1 := (slots _ _).2.mpr (by
    simp [architectural,RetireHW.ready,good,RetireHW.bit,select,BoomReach.head])
  exact (sampled _ _ _ _ _ info fire).trans (sampled q x _ _ _ m ready).symm

theorem release {prog init jobs j q x ys es} (rob : Rob)
    (p : Track prog init jobs j rob.head q [] x ys (select j rob.a rob.b rob.c).busy es)
    (fire : (slot rob j).2 = 1) :
    x.phase = .done := by
  obtain ⟨⟨_,_,_,_,_,_,busy,_⟩,_⟩ := (slots rob j).2.mp fire
  exact (tracks p).2.mp busy.1

theorem retire {prog init jobs j q x ys es} (rob : Rob) (b : Bypasses)
    (p : Track prog init jobs j rob.head q [] x ys (select j rob.a rob.b rob.c).busy es)
    (fire : (slot rob j).2 = 1) (info : names rob j b x)
    (fetch : Sequence.lookup prog q.pc = some x.op.word) (legal : Mixed.legal x.op.word) :
    Schedule.Path prog init jobs (es ++ [sample q x rob j b]) (Schedule.commit q x) ys := by
  rw [sameEvent _ _ _ _ _ info fire]
  exact snoc (tracks p).1 (.retire q x ys (release rob p fire) fetch legal)

theorem refines {prog init jobs j q x ys es} (rob : Rob) (b : Bypasses)
    (p : Track prog init jobs j rob.head q [] x ys (select j rob.a rob.b rob.c).busy es)
    (fire : (slot rob j).2 = 1) (info : names rob j b x)
    (fetch : Sequence.lookup prog q.pc = some x.op.word) (legal : Mixed.legal x.op.word)
    {m : Machine} {s : State} (ok : Invariant init jobs m) (st : StateOK m s) :
    let seen := (es ++ [sample q x rob j b]).filterMap id
    q.order+1 = init.order + seen.length ∧
    seen.map RVFI.Event.order = List.range' init.order seen.length ∧
    ∃ t last, run prog seen.length s = .ok () t ∧ StateOK last t ∧
      Invariant (Schedule.commit q x) ys last ∧ (Schedule.commit q x).pc = last.pc ∧
      ∀ i, q.rf ((Schedule.commit q x).committed i) = last.reg i :=
  Schedule.refines (retire rob b p fire info fetch legal) ok st

end SailBridge.WindowRTL
