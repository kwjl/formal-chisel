import RobReachTrace

/-! Clocked BOOM projection. A single stream drives the issue banks,
the ALUs, write ports and delayed ROB notifications. All three grants
and all five physical writes in a cycle use the same old file. -/
noncomputable section
namespace SailBridge.Whole
open RetireHW Retirement IntegerHW Sequence
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

abbrev Row := WindowRTL.Row
abbrev Tags := Operands.Reg → Cell

structure Decode where
  pc : Data
  word : Word

structure Exec where
  word : Word
  env : BoomExtra
  other : Nat → Operands.Request
  pred : Bit

structure Cycle where
  rob : RobReach.Input
  dispatch : Lane → Decode
  issue : Issue.Env
  exec : Lane → Exec
  ctrl : WindowRTL.Control
  load : Retirement.Port
  other : Retirement.Port

structure Stream where
  seed : RobReach.Snapshot
  reset : RobReach.Input
  queue : Issue.System
  file : RF
  cycle : Nat → Cycle

-- Share each of the three banks while evaluating a concrete history.
-- Out-of-range indices retain the original function.
def share {α : Type} (f : Nat → α) :=
  let a := f 0
  let b := f 1
  let c := f 2
  fun n => match n with
    | 0 => a
    | 1 => b
    | 2 => c
    | k+3 => f (k+3)

def cache (q : Issue.System) : Issue.System := ⟨share q.banks,share q.sels⟩

theorem cacheEq (q : Issue.System) : cache q = q := by
  have eq {α : Type} (f : Nat → α) : share f = f := by
    funext n
    match n with
    | 0 | 1 | 2 | _+3 => rfl
  unfold cache
  rw [eq,eq]

def banks (u : Stream) : Nat → Issue.System
  | 0 => cache u.queue
  | t+1 => cache (Issue.step (banks u t) (u.cycle t).issue)

def position (j : Lane) := select j 0 1 2
def grant (u : Stream) (t : Nat) (j : Lane) :=
  Issue.accepted (Issue.fire (banks u t) (position j))

theorem eligible (u : Stream) (t : Nat) (j : Lane) :
    (grant u t j).valid = 1 ↔
      Issue.requests ((banks u t).banks (position j)).slots ≠ 0 := by
  unfold grant
  rw [Issue.accepted_eq]
  exact (Issue.priority _ 0).2.2.trans ⟨And.right,fun h => ⟨rfl,h⟩⟩

def sources (g : Issue.Issued) (e : Exec) (f : RF) : Operands.Sources :=
  let tags := fun r => if r = a e.word then g.src else g.rhs
  ⟨BoomReach.pack tags,f,⟨(0,0,0),BoomReach.off,BoomReach.off,BoomReach.off⟩,e.other⟩

def alu (j : Lane) (g : Issue.Issued) (e : Exec) (f : RF) :=
  let p := fromFile j e.env e.word (sources g e f) g.dst
  {p with valid := p.valid &&& g.valid}

def unit (u : Stream) (t : Nat) (f : RF) (j : Lane) : WindowRTL.Result :=
  let g := grant u t j
  let e := (u.cycle t).exec j
  let flush := if t = 0 then 0 else (u.cycle (t-1)).ctrl.flush
  ⟨alu j g e f,g.rob,g.mask,e.pred,flush⟩

def triple (u : Stream) (t : Nat) (f : RF) : WindowRTL.Triple :=
  ⟨unit u t f .first,unit u t f .second,unit u t f .third⟩

def writes (u : Stream) (t : Nat) (f : RF) :=
  let p := WindowRTL.writePort (triple u t f)
  [(u.cycle t).load,p .first,p .second,p .third,(u.cycle t).other]

def file (u : Stream) : Nat → RF
  | 0 => u.file
  | t+1 => (writes u t (file u t)).foldl Operands.physical (file u t)

def output (u : Stream) (t : Nat) := triple u t (file u t)
def ports (u : Stream) (t : Nat) := writes u t (file u t)

theorem folded (xs : List Retirement.Port) (f : RF) :
    xs.foldl Operands.physical f = xs.foldl update f := by
  induction xs generalizing f with
  | nil => rfl
  | cons p ps ih => rw [List.foldl_cons,Operands.store_ok,ih,List.foldl_cons]

theorem nextFile (u : Stream) (t : Nat) :
    file u (t+1) = (ports u t).foldl update (file u t) := folded _ _

def unchanged (u : Stream) (p : Cell) (start stop : Nat) :=
  ∀ n, start ≤ n → n < stop → Retirement.survives p (ports u n)

theorem stable {u : Stream} {p : Cell} {start stop : Nat}
    (order : start ≤ stop) (h : unchanged u p start stop) :
    file u stop p = file u start p := by
  induction stop with
  | zero => have := Nat.eq_zero_of_le_zero order; subst start; rfl
  | succ t ih =>
    by_cases eq : start = t+1
    · rw [eq]
    have ht : start ≤ t := by omega
    rw [nextFile,held _ _ _ (h t ht (by omega)),ih ht (fun k a b => h k a (by omega))]

def suffix (u : Stream) (t : Nat) (j : Lane) :=
  let p := WindowRTL.writePort (output u t)
  select j [p .second,p .third,(u.cycle t).other] [p .third,(u.cycle t).other]
    [(u.cycle t).other]

theorem captured {u : Stream} {t : Nat} {j : Lane} {p : Cell} {v : Data}
    (hit : WindowRTL.writePort (output u t) j = (1,p,v))
    (apart : Retirement.survives p (suffix u t j)) :
    file u (t+1) p = v := by
  have split : ∃ left, ports u t = left ++ (1,p,v) :: suffix u t j := by
    rw [← hit]
    let w := WindowRTL.writePort (output u t)
    cases j
    · exact ⟨[(u.cycle t).load],rfl⟩
    · exact ⟨[(u.cycle t).load,w .first],rfl⟩
    · exact ⟨[(u.cycle t).load,w .first,w .second],rfl⟩
  obtain ⟨left,eq⟩ := split
  rw [nextFile,eq,List.foldl_append,List.foldl_cons,held _ _ _ apart]
  exact if_pos ⟨rfl,rfl⟩

def bus (u : Stream) (t : Nat) (l : Lane) :=
  (WindowRTL.accept (WindowRTL.result (output u t) l) (u.cycle t).ctrl).port

-- The physical write is at t. Its registered notification reaches
-- the ROB at t+1. Reset starts without an outstanding ALU notice.
def notice (u : Stream) (t : Nat) (l : Lane) : WindowRTL.Port :=
  match t with
  | 0 => ⟨0,0⟩
  | s+1 => bus u s l

def input (u : Stream) (t : Nat) :=
  {(u.cycle t).rob with x := notice u t .first,
                         y := notice u t .second, z := notice u t .third}

def tape (u : Stream) (t : Nat) := (List.range t).map (input u)
def state (u : Stream) (t : Nat) := RobReach.reach u.seed u.reset (tape u t)
def rob (u : Stream) (t : Nat) := RobReach.observe (state u t) (input u t)
def bypass (u : Stream) (t : Nat) := RobReach.visible (state u t).file
def fire (u : Stream) (t : Nat) (j : Lane) := (slot (rob u t) j).2 = 1

theorem clock (u : Stream) (t : Nat) :
    state u (t+1) = RobReach.edge 0 (state u t) (input u t) := by
  unfold state tape RobReach.reach
  rw [List.range_succ,List.map_append,RobReach.runAppend]
  rfl

def row (u : Stream) (t : Nat) := (state u t).head
def code (u : Stream) (t : Nat) (j : Lane) := WindowRTL.address j (row u t)
def active (u : Stream) (t : Nat) (j : Lane) (s : Nat) (l : Lane) :=
  WindowRTL.targets (output u s) (u.cycle s).ctrl l (code u t j)

theorem won {u : Stream} {t : Nat} {j : Lane} {s : Nat} {l : Lane}
    (hit : active u t j s l) :
    (grant u s l).valid = 1 ∧ (grant u s l).rob = code u t j ∧
      Issue.requests ((banks u s).banks (position l)).slots ≠ 0 := by
  have same : WindowRTL.result (output u s) l = unit u s (file u s) l := by cases l <;> rfl
  unfold active WindowRTL.targets at hit
  rw [same] at hit
  have valid := hit.1.1
  let g := grant u s l
  let e := (u.cycle s).exec l
  have gate (v : Bit) (b : Bit) (h : v &&& b = 1) : b = 1 := by bv_decide
  have yes : g.valid = 1 := gate (fromFile l e.env e.word (sources g e (file u s)) g.dst).valid _ valid
  exact ⟨yes,hit.2,(eligible u s l).mp yes⟩

end SailBridge.Whole

namespace SailBridge.Whole
open RetireHW Retirement IntegerHW Sequence
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

/-- A ghost timestamp, solely to choose the dispatch PC and instruction.
The compact data and eligibility come from the translated arrays. -/
def watch (j : Lane) (r : Row) (q : RobReach.Snapshot) (start old : Nat) :
    List RobReach.Input → Nat
  | [] => old
  | y :: ys =>
    let born := if y.enq j = 1 ∧ q.tail = r then start else old
    watch j r (RobReach.edge 0 q y) (start+1) born ys

theorem untouched {j r q xs} (h : RobReach.untouched j r q xs) (n old : Nat) :
    watch j r q n old xs = old := by
  induction xs generalizing q n old with
  | nil => rfl
  | cons y ys ih =>
    rw [watch,if_neg (show ¬(y.enq j = 1 ∧ q.tail = r) from h.1)]
    exact ih h.2.2 _ _

theorem allocated {j r q front y rest}
    (h : RobReach.owner (RobReach.run q front) j r y rest) (n old : Nat) :
    watch j r q n old (front ++ y::rest) = n + front.length := by
  induction front generalizing q n old with
  | nil =>
    rw [List.nil_append,watch,if_pos (show y.enq j = 1 ∧ q.tail = r from h.1)]
    exact untouched h.2.2 _ _
  | cons z zs ih =>
    rw [List.cons_append,watch]
    have keep : RobReach.owner (RobReach.run (RobReach.edge 0 q z) zs) j r y rest := h
    rw [ih keep,List.length_cons]
    omega

def born (u : Stream) (t : Nat) (j : Lane) :=
  watch j (row u t) (RobReach.initial u.seed u.reset) 0 0 (tape u t)

def dispatch (u : Stream) (t : Nat) (j : Lane) :=
  (u.cycle (born u t j)).dispatch j

def metadata (u : Stream) (t : Nat) (j : Lane) :=
  (input u (born u t j)).ops j

theorem locate {u t pre rest y} (h : tape u t = pre ++ y :: rest) :
    pre.length < t ∧ input u pre.length = y := by
  have len := congrArg List.length h
  simp only [tape,List.length_map,List.length_range,List.length_append,List.length_cons] at len
  have lt : pre.length < t := by omega
  have eq := congrArg (fun xs : List RobReach.Input => xs[pre.length]?) h
  simp only [tape,List.getElem?_map,List.getElem?_range lt,
    List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at eq
  exact ⟨lt,Option.some.inj eq⟩

def foreign (u : Stream) (j : Lane) (t s : Nat) :=
  WindowRTL.external (RobReach.pins (state u s) (input u s) j) (code u t j)

/-- An unrestricted classification. Simultaneous notices at allocation
are possible here. They come from physical writes *before* allocation. -/
theorem classify {u : Stream} {t : Nat} {j : Lane} (visible : fire u t j) :
    born u t j < t ∧ (input u (born u t j)).enq j = 1 ∧
    destination (row u t) (bypass u t) j =
      ((metadata u t j).dst,(metadata u t j).phys,(metadata u t j).kind) ∧
    ((input u (born u t j)).fence j = 0 → (metadata u t j).fencei = 0 →
      (∃ s, born u t j ≤ s ∧ s < t ∧ foreign u j t s) ∨
        ∃ s l, born u t j ≤ s+1 ∧ s+1 < t ∧ active u t j s l) := by
  obtain ⟨pre,d,post,⟨eq,made⟩,_,_,identity,finished⟩ :=
    RobReach.published u.seed u.reset (tape u t) (input u t) j visible
  have own : born u t j = pre.length := by
    unfold born
    rw [eq]
    exact (allocated (q := RobReach.initial u.seed u.reset) (front := pre)
      made 0 0).trans (Nat.zero_add _)
  obtain ⟨lt,which⟩ := locate eq
  have same : input u (born u t j) = d := by rw [own,which]
  refine ⟨own ▸ lt,?_,?_,?_⟩
  · rw [same]; exact made.1.1
  · unfold metadata
    rw [same]
    exact identity
  · unfold metadata
    rw [same]
    intro ord normal
    obtain ⟨y,member,hit⟩ := finished ord normal
    obtain ⟨xs,ys,sep⟩ := List.mem_iff_append.mp member
    have all : tape u t = pre ++ (xs ++ y::ys) := eq.trans (congrArg (pre ++ ·) sep)
    rw [← List.append_assoc] at all
    obtain ⟨bound,record⟩ := locate all
    have lower : born u t j ≤ (pre ++ xs).length := by rw [own,List.length_append]; omega
    rw [← record] at hit
    generalize (pre ++ xs).length = n at bound lower hit
    have found : foreign u j t n ∨ ∃ l, WindowRTL.hit (notice u n l) (code u t j) := by
      rcases hit with ext|x|y|z
      · exact .inl ext
      · exact .inr ⟨.first,x⟩
      · exact .inr ⟨.second,y⟩
      · exact .inr ⟨.third,z⟩
    rcases found with ext|⟨l,resp⟩
    · exact .inl ⟨n,lower,bound,ext⟩
    cases n with
    | zero => exact False.elim ((by decide : (0#1) ≠ 1) resp.1)
    | succ s =>
      exact .inr ⟨s,l,lower,bound,(WindowRTL.delivered _ _ _).1.mp resp⟩

end SailBridge.Whole

namespace SailBridge.Whole
open RetireHW
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

def stamp (u : Stream) (j : Lane) (r : Row) (t : Nat) :=
  watch j r (RobReach.initial u.seed u.reset) 0 0 (tape u t)

theorem stamped {u : Stream} {t : Nat} {j : Lane} (yes : fire u t j) :
    (state u (born u t j)).tail = row u t := by
  obtain ⟨pre,d,post,⟨eq,made⟩,_⟩ :=
    RobReach.published u.seed u.reset (tape u t) (input u t) j yes
  have own : born u t j = pre.length := by
    unfold born
    rw [eq]
    exact (allocated (q := RobReach.initial u.seed u.reset) (front := pre)
      made 0 0).trans (Nat.zero_add _)
  obtain ⟨lt,_⟩ := locate eq
  have preTape : tape u pre.length = pre := by
    have k : (tape u t).take pre.length = pre := by rw [eq,List.take_left]
    unfold tape at k ⊢
    rw [← List.map_take,List.take_range,Nat.min_eq_left (Nat.le_of_lt lt)] at k
    exact k
  unfold state
  rw [own,preTape]
  exact made.1.2

theorem watchLast (j : Lane) (r : Row) (q : RobReach.Snapshot) (n old : Nat)
    (xs : List RobReach.Input) (y : RobReach.Input) :
    watch j r q n old (xs ++ [y]) =
      if y.enq j = 1 ∧ (RobReach.run q xs).tail = r then n+xs.length
      else watch j r q n old xs := by
  induction xs generalizing q n old with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,watch,ih,watch,List.length_cons,show n + 1 + xs.length = n+(xs.length+1) by omega]
    rfl

theorem stampNext (u : Stream) (j : Lane) (r : Row) (t : Nat) :
    stamp u j r (t+1) =
      if (input u t).enq j = 1 ∧ (state u t).tail = r then t
      else stamp u j r t := by
  unfold stamp tape
  rw [List.range_succ,List.map_append,List.map_singleton,watchLast,
      List.length_map,List.length_range,Nat.zero_add]
  rfl

-- No lifetime or tag premises. Even an immediate overwrite, a
-- cancellation or an arbitrary late wakeup cannot re-retire this owner.
theorem freshAfter {u : Stream} {t : Nat} {j : Lane} (yes : fire u t j)
    {k : Nat} (later : t < k) (live : bit ((state u k).valid j) (row u t) = true) :
    t < stamp u j (row u t) k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [clock] at live
    obtain ⟨prior,keep⟩ := (RobReach.next _ _ _ _).mp live
    have earlier : t < k := by
      apply Classical.byContradiction; intro impossible
      have same : k = t := by omega
      subst k
      have done := (slots (rob u t) j).1.mpr ((slots _ _).2.mp yes).1
      exact keep.2.2.1 ⟨done,rfl⟩
    rw [stampNext]
    split
    · exact earlier
    · rename_i away
      exact ih earlier (prior.resolve_left away)

theorem distinct {u : Stream} {t k : Nat} {j : Lane}
    (first : fire u t j) (second : fire u k j) (later : t < k) :
    born u t j ≠ born u k j := by
  intro alias
  have same : row u t = row u k := by rw [← stamped first,← stamped second,alias]
  have valid : bit ((state u k).valid j) (row u t) = true := by
    rw [same]
    have on := ((slots (rob u k) j).2.mp second).1.2.2.2.2.2.1
    cases j <;> exact on
  have recent := freshAfter first later valid
  rw [same] at recent
  change t < born u k j at recent
  rw [← alias] at recent
  exact Nat.lt_asymm (classify first).1 recent

end SailBridge.Whole
