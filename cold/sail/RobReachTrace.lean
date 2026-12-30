import RobReachMemory
import WindowRTLPath

/-! Provenance of architectural retirement in a reset-reachable ROB.
All rows share one head/tail pair and one branch decision on each clock.
External LSU clears and all seven response indices are unrestricted. -/
noncomputable section
namespace SailBridge.RobReach
open RetireHW WindowRTL RobReachViews
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

structure ControlRegs where
  cur : Bit
  prev : Bit
  alt : Bit
  both : Bit
  lock : Bit
  delayed : Bit
  blocked : Bit

def lockStep (q : ControlRegs) (thrown : Bit) :=
  let (a,b,c,d,e,f,g) := blocks thrown q.cur q.alt q.delayed
  ControlRegs.mk a b c d e f g

structure Snapshot where
  head : Row
  tail : Row
  part : Bit
  state : BitVec 2
  ctrl : ControlRegs
  valid : Trio Word
  busy : Trio Word
  file : File

structure Input where
  enq : Trio Bit
  fence : Trio Bit
  unique : Trio Bit
  ops : Trio Meta
  stall : Bit
  hold : Bit
  miss : Bit
  branch : Index
  exception : Trio Word
  predicated : Trio Word
  thrown : Bit
  mem : WindowRTL.Port
  long : WindowRTL.Port
  x : WindowRTL.Port
  y : WindowRTL.Port
  z : WindowRTL.Port
  fp : WindowRTL.Port
  late : WindowRTL.Port
  ls0 : WindowRTL.Port
  ls1 : WindowRTL.Port
  ls2 : WindowRTL.Port

def ctl (q : Snapshot) (u : Input) (rst : Bit) : Ctl :=
  ⟨rst,q.head,q.tail,q.state,u.miss,u.branch⟩

def observe (q : Snapshot) (u : Input) : Rob :=
  let b := fun j => Bank.mk (q.valid j) (q.busy j) (u.exception j) (u.predicated j)
  ⟨q.head,q.state,q.ctrl.lock,q.ctrl.blocked,u.stall,u.miss,b .first,b .second,b .third⟩

def leaving (q : Snapshot) (u : Input) (j : Lane) := (slot (observe q u) j).1

def ptr (q : Snapshot) (u : Input) (rst : Bit) :=
  drive (ctl q u rst) q.part u.hold u.enq (leaving q u) q.valid

def stateStep (q : Snapshot) (u : Input) (rst : Bit) :=
  let f := mode rst q.state q.head q.tail q.ctrl.prev q.ctrl.both
    (u.enq .first) (u.enq .second) (u.enq .third)
    (u.unique .first) (u.unique .second) (u.unique .third)
  bits (q.valid .third) (bits (q.valid .second) (bits (q.valid .first) f))

theorem modeStep (q : Snapshot) (u : Input) (rst : Bit) :
    let z := stateStep q u rst
    (rst = 1 → z = 0) ∧ (rst = 0 →
      ((q.state = 0 ∨ q.state = 3) → z = 1) ∧
      (q.state = 1 → (z = 3 ↔ q.ctrl.prev = 1)) ∧
      (q.state = 2 → (z = 3 ↔ q.ctrl.both = 1))) := by
  dsimp only [stateStep,bits,mode,Bit,Row,Word]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

def pins (q : Snapshot) (u : Input) (j : Lane) : Pins :=
  ⟨q.state,q.tail,u.enq j,u.fence j,(u.ops j).fencei,u.mem,u.long,u.x,u.y,u.z,
    u.fp,u.late,u.ls0,u.ls1,u.ls2⟩

def edge (rst : Bit) (q : Snapshot) (u : Input) : Snapshot :=
  let p := ptr q u rst
  ⟨p.head,p.tail,p.part,stateStep q u rst,lockStep q.ctrl u.thrown,
    fun j => tickValid j (ctl q u rst) (leaving q u j) (u.enq j) (q.valid j),
    fun j => tick j (pins q u j) (q.busy j),
    store q.file p u.enq u.ops q.tail⟩

theorem busPins (q : Snapshot) (u : Input) (rst : Bit) :
    wired (ptr q u rst) q.tail u.enq :=
  (pointerStep (ctl q u rst) q.part u.hold u.enq (leaving q u) q.valid).2.2

def initial (q : Snapshot) (u : Input) :=
  edge 1 q u

theorem resetState (q : Snapshot) (u : Input) :
    let z := initial q u
    z.head = 0 ∧ z.tail = 0 ∧ z.part = 0 ∧ z.state = 0 ∧ delayed z.file ∧
      ∀ j r, bit (z.valid j) r = false := by
  obtain ⟨a,b,c⟩ := (pointerStep (ctl q u 1) q.part u.hold u.enq (leaving q u) q.valid).1 rfl
  refine ⟨a,b,c,(modeStep q u 1).1 rfl,delayOK _ _ _ _ _ (busPins q u 1),?_⟩
  intro j r
  apply Bool.eq_false_iff.mpr
  intro h
  have f := (transition j (ctl q u 1) (leaving q u j) (u.enq j) (q.valid j) r).mp h
  exact (by decide : (1#1) ≠ 0) f.2.1

def run (q : Snapshot) (xs : List Input) := xs.foldl (edge 0) q

theorem runAppend (q : Snapshot) (xs ys : List Input) :
    run q (xs ++ ys) = run (run q xs) ys := List.foldl_append

def allocAt (q : Snapshot) (u : Input) (j : Lane) (r : Row) := issue u.enq q.tail j r

def keep (q : Snapshot) (u : Input) (j : Lane) (r : Row) :=
  survives j (ctl q u 0) (leaving q u j) r

theorem next (q : Snapshot) (u : Input) (j : Lane) (r : Row) :
    bit ((edge 0 q u).valid j) r = true ↔
      (allocAt q u j r ∨ bit (q.valid j) r = true) ∧ keep q u j r :=
  transition j (ctl q u 0) (leaving q u j) (u.enq j) (q.valid j) r

def untouched (j : Lane) (r : Row) : Snapshot → List Input → Prop
  | _, [] => True
  | q, u :: us => ¬allocAt q u j r ∧ keep q u j r ∧ untouched j r (edge 0 q u) us

def owner (q : Snapshot) (j : Lane) (r : Row) (u : Input) (after : List Input) :=
  allocAt q u j r ∧ keep q u j r ∧ untouched j r (edge 0 q u) after

-- The cut identifies an actual dispatch clock and the entire suffix
-- during which no later dispatch, commit, rollback or redirect removed it.
theorem origin (q : Snapshot) (xs : List Input) (j : Lane) (r : Row)
    (live : bit ((run q xs).valid j) r = true) :
    (bit (q.valid j) r = true ∧ untouched j r q xs) ∨
      ∃ pre u post, xs = pre ++ u :: post ∧ owner (run q pre) j r u post := by
  induction xs generalizing q with
  | nil => exact .inl ⟨live,trivial⟩
  | cons x xs ih =>
    rcases ih (edge 0 q x) live with ⟨was,rest⟩ | ⟨pre,u,post,eq,h⟩
    · obtain ⟨which,survive⟩ := (next q x j r).mp was
      by_cases a : allocAt q x j r
      · exact .inr ⟨[],x,xs,rfl,a,survive,rest⟩
      · exact .inl ⟨which.resolve_left a,a,survive,rest⟩
    · exact .inr ⟨x::pre,u,post,congrArg (List.cons x) eq,h⟩


def connectedFile (q : Snapshot) :=
  delayed q.file ∧
  ∀ j, bit (q.valid j) q.head = true →
    latest q.head (visible q.file) j = word q.file q.head j

theorem fileStep (q : Snapshot) (u : Input) (h : connectedFile q) : connectedFile (edge 0 q u) := by
  have rd : (ptr q u 0).rd = (ptr q u 0).head :=
    ((pointerStep (ctl q u 0) q.part u.hold u.enq (leaving q u) q.valid).2.1 rfl).1
  have link := busPins q u 0
  exact ⟨delayOK _ _ _ _ _ link,fun j _ => latestWrite q.file _ _ u.ops _ link rd h.1 j⟩

theorem fileHistory (q : Snapshot) (xs : List Input) (h : connectedFile q) :
    connectedFile (run q xs) := by
  induction xs generalizing q with
  | nil => exact h
  | cons x xs ih => exact ih _ (fileStep q x h)

theorem fileReset (q : Snapshot) (u : Input) : connectedFile (initial q u) := by
  obtain ⟨_,_,_,_,d,none⟩ := resetState q u
  refine ⟨d,?_⟩
  intro j h
  rw [none] at h
  contradiction

def sent (j : Lane) (r : Row) (u : Input) :=
  let bus := Pins.mk 0 0 0 0 0 u.mem u.long u.x u.y u.z u.fp u.late u.ls0 u.ls1 u.ls2
  clears bus (address j r)

theorem retained (q : Snapshot) (j : Lane) (r : Row) (xs : List Input)
    (safe : untouched j r q xs) :
    word (run q xs).file r j = word q.file r j ∧
    (bit ((run q xs).valid j) r = true ↔ bit (q.valid j) r = true) ∧
    (bit ((run q xs).busy j) r = true ↔ bit (q.busy j) r = true ∧ ∀ x ∈ xs, ¬sent j r x) := by
  induction xs generalizing q with
  | nil => simp [run]
  | cons u us ih =>
    obtain ⟨fresh,ok,rest⟩ := safe
    obtain ⟨same,valid,busy⟩ := ih (edge 0 q u) rest
    have hold : ¬alloc (pins q u j) r := fresh
    have normal : (pins q u j).state ≠ 3 := ok.2.1
    refine ⟨same.trans ((stored q.file _ _ u.ops _ (busPins q u 0) j r).2 fresh),?_,?_⟩
    · apply valid.trans
      rw [next]
      exact ⟨fun h => h.1.resolve_left fresh,fun h => ⟨.inr h,ok⟩⟩
    · apply busy.trans
      rw [show (edge 0 q u).busy j = tick j (pins q u j) (q.busy j) from rfl,WindowRTL.transition]
      simp only [hold,false_and,false_or,not_false_eq_true,true_and,List.forall_mem_cons]
      exact ⟨fun h => ⟨h.1.2.2,h.1.2.1,h.2⟩,fun h => ⟨⟨normal,h.2.1,h.1⟩,h.2.2⟩⟩

theorem fromOwner (q : Snapshot) (j : Lane) (r : Row) (u : Input) (post : List Input)
    (made : owner q j r u post) :
    let z := run q (u :: post)
    word z.file r j = compact (u.ops j) ∧ bit (z.valid j) r = true ∧
    (bit (z.busy j) r = false → u.fence j = 0 → (u.ops j).fencei = 0 →
      ∃ x ∈ u :: post, sent j r x) := by
  obtain ⟨new,ok,rest⟩ := made
  obtain ⟨same,valid,busy⟩ := retained _ _ _ _ rest
  refine ⟨same.trans ((stored q.file _ _ u.ops _ (busPins q u 0) j r).1 new),
    valid.mpr ((next q u j r).mpr ⟨.inl new,ok⟩),?_⟩
  intro done plain ordinary
  apply Classical.byContradiction
  intro absent
  have start : bit ((edge 0 q u).busy j) r = true :=
    (WindowRTL.transition j (pins q u j) (q.busy j) r).mpr
      ⟨ok.2.1,fun h => absent ⟨u,.head _,h⟩,.inl ⟨new,plain,ordinary⟩⟩
  have out := busy.mpr ⟨start,fun x hx c => absent ⟨x,.tail _ hx,c⟩⟩
  exact Bool.noConfusion (out.symm.trans done)

def reach (seed : Snapshot) (rst : Input) (xs : List Input) :=
  run (initial seed rst) xs

def liveOwner (seed : Snapshot) (rst : Input) (xs : List Input) (j : Lane) (r : Row)
    (pre : List Input) (u : Input) (post : List Input) :=
  xs = pre ++ u :: post ∧ owner (reach seed rst pre) j r u post

-- Architectural retirement can only follow a surviving actual enqueue.
-- Its metadata comes from that enqueue. For ordinary jobs, some matching
-- completion or LSU clear occurred during the lifetime, including the
-- enqueue clock. Matching the index alone does not prove source identity.
theorem published (seed : Snapshot) (rst : Input) (xs : List Input) (u : Input) (j : Lane)
    (fire : (slot (observe (reach seed rst xs) u) j).2 = 1) :
    let q := reach seed rst xs
    ∃ pre d post, liveOwner seed rst xs j q.head pre d post ∧
      (∀ low, (routedIndex 0 (reach seed rst pre).tail low j).2 = address j q.head) ∧
      latest q.head (visible q.file) j = compact (d.ops j) ∧
      destination q.head (visible q.file) j = ((d.ops j).dst,(d.ops j).phys,(d.ops j).kind) ∧
      (d.fence j = 0 → (d.ops j).fencei = 0 → ∃ x ∈ d :: post, sent j q.head x) := by
  let q := reach seed rst xs
  obtain ⟨⟨_,_,_,_,_,live,good,_⟩,_⟩ := (slots _ _).2.mp fire
  have val : bit (q.valid j) q.head = true := by cases j <;> exact live
  have done : bit (q.busy j) q.head = false := by cases j <;> exact good.1
  rcases origin (initial seed rst) xs j q.head val with ⟨h,_⟩ | ⟨pre,d,post,eq,made⟩
  · rw [(resetState seed rst).2.2.2.2.2] at h
    contradiction
  have fs : run (run (initial seed rst) pre) (d :: post) = q := by
    rw [← runAppend,← eq]
    rfl
  have law := fromOwner _ _ _ _ _ made
  dsimp only at law
  rw [fs] at law
  have ready := fileHistory _ xs (fileReset seed rst)
  have info : latest q.head (visible q.file) j = compact (d.ops j) :=
    (ready.2 j val).trans law.1
  refine ⟨pre,d,post,⟨eq,made⟩,?_,info,?_,law.2.2 done⟩
  · intro l
    rw [connected]
    exact congrArg (address j) made.1.2
  · rw [fields,info]
    simp only [compact,Prod.mk.injEq]
    bv_decide -structures -enums


-- The job association belongs at dispatch. No bypass tuple or architectural
-- destination is supplied as a hypothesis at the retirement edge.
open Retirement Retirement.Schedule Sequence in
theorem retired (seed : Snapshot) (rst : Input) (xs : List Input) (u : Input) (j : Lane)
    {prog init jobs q x ys es}
    (p : Track prog init jobs j (reach seed rst xs).head q [] x ys ((reach seed rst xs).busy j) es)
    (fire : (slot (observe (reach seed rst xs) u) j).2 = 1)
    (binding : ∀ pre d post, liveOwner seed rst xs j (reach seed rst xs).head pre d post →
      (d.ops j).dst = (IntegerHW.d x.op.word).zeroExtend 6 ∧
      (d.ops j).phys = x.tag ∧ (d.ops j).kind = 0)
    (fetch : Sequence.lookup prog q.pc = some x.op.word) (legal : Mixed.legal x.op.word)
    {m : Machine} {s : State} (ok : Invariant init jobs m) (st : StateOK m s) :
    let z := reach seed rst xs
    let seen := (es ++ [sample q x (observe z u) j (visible z.file)]).filterMap id
    q.order+1 = init.order + seen.length ∧
    seen.map RVFI.Event.order = List.range' init.order seen.length ∧
    ∃ t last, Sequence.run prog seen.length s = .ok () t ∧ StateOK last t ∧
      Invariant (Schedule.commit q x) ys last ∧ (Schedule.commit q x).pc = last.pc ∧
      ∀ i, q.rf ((Schedule.commit q x).committed i) = last.reg i := by
  obtain ⟨pre,d,post,owner,_,_,dst,_⟩ := published seed rst xs u j fire
  let z := reach seed rst xs
  have info : names (observe z u) j (visible z.file) x := by
    rw [fields] at dst
    simp only [Prod.mk.injEq] at dst
    obtain ⟨a,b,c⟩ := binding pre d post owner
    exact ⟨dst.1.trans a,dst.2.1.trans b,dst.2.2.trans c⟩
  have hist : Track prog init jobs j (observe z u).head q [] x ys
      (select j (observe z u).a (observe z u).b (observe z u).c).busy es := by
    cases j <;> exact p
  exact WindowRTL.refines _ _ hist fire info fetch legal ok st

end SailBridge.RobReach
