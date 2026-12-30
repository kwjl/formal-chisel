import BoomReorder

/-! A BOOM integer reorder window at the translated operand, write and
retirement cuts. The machine carries no reference values. Only the
proof computes the sequential meaning of an unretired prefix. -/
noncomputable section
namespace SailBridge.Retirement.Schedule
open Sequence IntegerHW RetireHW Operands BoomReach
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

inductive Phase where
  | waiting
  | issued (port : Port)
  | done

structure Job where
  op : Issue
  tag : Cell
  phase : Phase

abbrev Mapping := Reg → Cell

structure Layout where
  tags : Mapping
  hot : Reg → Prop

def released (t : Mapping) : Layout := ⟨t, fun _ => True⟩

def rename (t : Mapping) (x : Job) : Mapping :=
  if d x.op.word = 0 then t else Operands.install t (d x.op.word) x.tag

def push (u : Layout) (x : Job) : Layout :=
  ⟨rename u.tags x,fun r =>
    if r ≠ 0 ∧ d x.op.word = r then x.phase = .done else u.hot r⟩

def value (m : Machine) (x : Job) := Mixed.alu (.boomUnit x.op.env) x.op.word m
def portOf (m : Machine) (x : Job) : Port := (1,x.tag,value m x)
def arch (m : Machine) (x : Job) :=
  commitWord m (event 0 m.pc x.op.word (d x.op.word) (value m x))

def linked (m : Machine) (rf : RF) (x : Job) : Prop :=
  match x.phase with
  | .waiting => True
  | .issued p => p = portOf m x
  | .done => rf x.tag = value m x

def pending (rf : RF) (m : Machine) : List Job → Prop
  | [] => True
  | x :: xs => linked m rf x ∧ pending rf (arch m x) xs

theorem split (rf : RF) (m : Machine) (xs ys : List Job) :
    pending rf m (xs ++ ys) ↔ pending rf m xs ∧ pending rf (xs.foldl arch m) ys := by
  induction xs generalizing m with
  | nil => exact ⟨fun h => ⟨trivial,h⟩,And.right⟩
  | cons x xs ih => simp only [List.cons_append,pending,List.foldl_cons,ih,and_assoc]

def fresh (t : Mapping) (p : Cell) := p < 100 ∧ ∀ r, t r ≠ p

def safe (t : Mapping) (xs : List Job) :=
  (xs.map Job.tag).Nodup ∧ ∀ p ∈ xs.map Job.tag, fresh t p

def correct (u : Layout) (rf : RF) (m : Machine) :=
  (∀ r, u.tags r < 100) ∧ (∀ r s, u.tags r = u.tags s → r = s) ∧
    ∀ r, u.hot r → rf (u.tags r) = m.reg r

theorem mapping (t : Mapping) (x : Job) (r : Reg) :
    rename t x r = if r ≠ 0 ∧ d x.op.word = r then x.tag else t r := by
  unfold rename Operands.install
  by_cases z : d x.op.word = 0
  · rw [if_pos z,if_neg (fun h => h.1 (h.2.symm.trans z))]
  rw [if_neg z]
  by_cases a : d x.op.word = r
  · rw [if_pos a,if_pos ⟨a ▸ z,a⟩]
  rw [if_neg a,if_neg (fun h => a h.2)]

theorem headSafe {t : Mapping} {x : Job} {xs : List Job} (s : safe t (x :: xs)) :
    fresh t x.tag ∧ safe (rename t x) xs := by
  obtain ⟨unique,free⟩ := s
  rw [List.map_cons,List.nodup_cons] at unique
  refine ⟨free _ (.head _),unique.2,?_⟩
  intro p hp
  obtain ⟨bound,away⟩ := free p (.tail _ hp)
  refine ⟨bound,fun r => ?_⟩
  rw [mapping]
  split
  · exact fun h => unique.1 (h.symm ▸ hp)
  · exact away r

theorem pushed {t : Layout} {rf : RF} {m : Machine} {x : Job}
    (ok : correct t rf m) (room : fresh t.tags x.tag) (same : linked m rf x) :
    correct (push t x) rf (arch m x) := by
  obtain ⟨small,distinct,rep⟩ := ok
  refine ⟨fun r => ?_,fun r s => ?_,fun r => ?_⟩
  · change rename t.tags x r < 100
    rw [mapping]
    split
    · exact room.1
    · exact small r
  · change rename t.tags x r = rename t.tags x s → _
    rw [mapping,mapping]
    split <;> split
    · intro _
      exact (by assumption : r ≠ 0 ∧ d x.op.word = r).2.symm.trans
        (by assumption : s ≠ 0 ∧ d x.op.word = s).2
    · exact fun h => False.elim (room.2 s h.symm)
    · exact fun h => False.elim (room.2 r h)
    · exact distinct r s
  · dsimp only [push,arch,commitWord,event,Registers.write]
    rw [mapping]
    split
    · rename_i h
      intro done
      have nz : d x.op.word ≠ 0 := fun e => h.1 (h.2.symm.trans e)
      rw [if_neg nz]
      unfold linked at same
      rw [done] at same
      exact same
    · exact rep r

-- Passing an unretired prefix computes the actual input tags and
-- readiness for the next instruction. Earlier jobs may still be busy.
theorem prefixOK (u : Layout) (rf : RF) (m : Machine) (xs ys : List Job)
    (ok : correct u rf m) (s : safe u.tags (xs ++ ys)) (p : pending rf m (xs ++ ys)) :
    correct (xs.foldl push u) rf (xs.foldl arch m) ∧ safe (xs.foldl push u).tags ys := by
  induction xs generalizing u m with
  | nil => exact ⟨ok,s⟩
  | cons x xs ih =>
    obtain ⟨room,tail⟩ := headSafe s
    exact ih (push u x) (arch m x) (pushed ok room p.1) tail p.2

def available (u : Layout) (x : Job) := u.hot (a x.op.word) ∧ u.hot (b x.op.word)
def execute (u : Layout) (rf : RF) (x : Job) :=
  wb ⟨u.tags,x.tag,rf⟩ x.op

theorem result {u : Layout} {rf : RF} {m : Machine} {x : Job}
    (ok : correct u rf m) (room : fresh u.tags x.tag) (live : available u x) :
    execute u rf x = portOf m x := by
  let imagined : Machine := {m with reg := fun r => rf (u.tags r)}
  have aligned : Aligned ⟨u.tags,x.tag,rf⟩ imagined :=
    ⟨fun r => ⟨ok.1 r,rfl⟩,ok.2.1,room.2,room.1⟩
  unfold execute
  rw [writes_ok aligned]
  dsimp only [portOf,value,Mixed.alu,imagined]
  rw [ok.2.2 _ live.1, ok.2.2 _ live.2]

structure Core where
  committed : Mapping
  rf : RF
  pc : Data
  order : Nat

def startCore (m : Machine) : Core := ⟨(initial m).map,(initial m).rf,m.pc,0⟩

def before (q : Core) (xs : List Job) : Layout := xs.foldl push (released q.committed)
def issueAt (q : Core) (xs : List Job) (j : Job) :=
  {j with phase := Phase.issued (execute (before q xs) q.rf j)}

def bank (q : Core) (x : Job) : BankState := ⟨q.committed,x.tag,q.rf⟩
def output (q : Core) (x : Job) :=
  seen (bank q x) x.op q.pc q.order q.rf
def commit (q : Core) (x : Job) : Core :=
  {q with committed := rename q.committed x,pc := q.pc + 4,order := q.order + 1}

-- The three argument lists for arbitrary issue and writeback identify
-- the selected job by its position in the current reorder window. A
-- squash keeps a prefix, cancelling even issued and completed jobs.
inductive Edge (prog : Image) : Core → List Job → Option RVFI.Event → Core → List Job → Prop
  | idle (q xs) : Edge prog q xs none q xs
  | append (q xs i p) (room : fresh q.committed p) (unused : p ∉ xs.map Job.tag) :
      Edge prog q xs none q (xs ++ [⟨i,p,.waiting⟩])
  | squash (q xs ys) : Edge prog q (xs ++ ys) none q xs
  | issue (q xs x ys) (waits : x.phase = .waiting) (live : available (before q xs) x) :
      Edge prog q (xs ++ x :: ys) none q (xs ++ issueAt q xs x :: ys)
  | replay (q xs x ys p) (flight : x.phase = .issued p) :
      Edge prog q (xs ++ x :: ys) none q (xs ++ {x with phase := .waiting} :: ys)
  | writeback (q xs x ys p) (flight : x.phase = .issued p) :
      Edge prog q (xs ++ x :: ys) none {q with rf := physical q.rf p}
        (xs ++ {x with phase := .done} :: ys)
  | retire (q x ys) (ready : x.phase = .done)
      (fetch : Sequence.lookup prog q.pc = some x.op.word) (legal : Mixed.legal x.op.word) :
      Edge prog q (x :: ys) (output q x) (commit q x) ys

structure Invariant (q : Core) (xs : List Job) (m : Machine) : Prop where
  pc : q.pc = m.pc
  released_ok : correct (released q.committed) q.rf m
  separate : safe q.committed xs
  results : pending q.rf m xs

theorem init (m : Machine) : Invariant (startCore m) [] m := by
  have a := (reset_ok m (initial m).map).2
  exact ⟨rfl,⟨fun r => (a.rep r).1,a.distinct,fun r _ => (a.rep r).2⟩, by simp [safe],trivial⟩

theorem disjoint {t : Mapping} {xs ys : List Job} {x : Job}
    (s : safe t (xs ++ x :: ys)) :
    fresh t x.tag ∧ x.tag ∉ xs.map Job.tag ∧ x.tag ∉ ys.map Job.tag := by
  unfold safe at s
  rw [List.map_append,List.map_cons,List.nodup_append,List.nodup_cons] at s
  exact ⟨s.2 _ (List.mem_append.mpr (.inr (.head _))),
    fun h => s.1.2.2 _ h _ (.head _) rfl,s.1.2.1.1⟩

theorem preserve {rf : RF} {m : Machine} {xs : List Job} {p : Cell}
    (ok : pending rf m xs) (apart : p ∉ xs.map Job.tag) (v : Data) :
    pending (physical rf (1,p,v)) m xs := by
  induction xs generalizing m with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨?_,ih ok.2 (fun h => apart (.tail _ h))⟩
    have first := ok.1
    unfold linked at first ⊢
    cases h : x.phase <;> rw [h] at first
    · trivial
    · exact first
    · rw [Operands.store_ok]
      have diff : p ≠ x.tag := fun e => apart (e.symm ▸ List.Mem.head _)
      exact (if_neg (fun k => diff k.2)).trans first

theorem written {q : Core} {xs ys : List Job} {x : Job} {m : Machine} {p : Port}
    (ok : Invariant q (xs ++ x :: ys) m) (flight : x.phase = .issued p) :
    Invariant {q with rf := physical q.rf p} (xs ++ {x with phase := .done} :: ys) m := by
  obtain ⟨room,left,right⟩ := disjoint ok.separate
  obtain ⟨pre,j,post⟩ := (split _ _ _ _).mp ok.results
  unfold linked at j
  rw [flight] at j
  change p = (1,x.tag,value (xs.foldl arch m) x) at j
  subst p
  refine ⟨ok.pc,?_,?_,(split _ _ _ _).mpr ⟨preserve pre left _,?_,preserve post right _⟩⟩
  · obtain ⟨small,distinct,rep⟩ := ok.released_ok
    refine ⟨small,distinct,fun r live => ?_⟩
    dsimp only [released]
    rw [Operands.store_ok]
    exact (if_neg (fun h => room.2 r h.2.symm)).trans (rep r live)
  · simpa only [safe,List.map_append,List.map_cons] using ok.separate
  · dsimp only [linked,value]
    rw [Operands.store_ok]
    exact if_pos ⟨rfl,rfl⟩

theorem issued {q : Core} {xs ys : List Job} {x : Job} {m : Machine}
    (ok : Invariant q (xs ++ x :: ys) m) (live : available (before q xs) x) :
    Invariant q (xs ++ issueAt q xs x :: ys) m := by
  obtain ⟨rep,rest⟩ := prefixOK _ _ _ xs _ ok.released_ok ok.separate ok.results
  obtain ⟨pre,_,post⟩ := (split _ _ _ _).mp ok.results
  refine ⟨ok.pc,ok.released_ok,?_,(split _ _ _ _).mpr
    ⟨pre,result rep (headSafe rest).1 live,post⟩⟩
  simpa only [safe,List.map_append,List.map_cons,issueAt] using ok.separate

theorem retired {q : Core} {x : Job} {ys : List Job} {m : Machine}
    (ok : Invariant q (x :: ys) m) (ready : x.phase = .done) :
    ∃ ev, output q x = some ev ∧ Attempt m q.order x.op.word (some ev) ∧
      Invariant (commit q x) ys (commitWord m ev) := by
  obtain ⟨room,tail⟩ := headSafe ok.separate
  have aligns : Aligned (bank q x) m :=
    ⟨fun r => ⟨ok.released_ok.1 r,ok.released_ok.2.2 r trivial⟩,
      ok.released_ok.2.1,room.2,room.1⟩
  have tag := ok.results.1
  unfold linked at tag
  rw [ready] at tag
  have file : physical q.rf (wb (bank q x) x.op) = q.rf := by
    rw [Operands.store_ok,writes_ok aligns]
    funext k
    unfold update
    split
    · rename_i h
      exact tag.symm.trans (congrArg q.rf h.2)
    · rfl
  obtain ⟨emit,attempt,_⟩ := BoomReach.step aligns q.order x.op
  rw [writes_ok aligns] at attempt
  let ev := event q.order m.pc x.op.word (d x.op.word) (value m x)
  refine ⟨ev,?_,attempt,?_,?_,tail,ok.results.2⟩
  · unfold output
    rw [ok.pc]
    unfold sample at emit
    change seen (bank q x) x.op m.pc q.order (physical q.rf (wb (bank q x) x.op)) = _ at emit
    rw [file,writes_ok aligns] at emit
    exact emit
  · exact congrArg (· + 4) ok.pc
  · obtain ⟨small,distinct,rep⟩ := pushed ok.released_ok room ok.results.1
    refine ⟨small,distinct,fun r _ => rep r ?_⟩
    dsimp only [push,released]
    split
    · exact ready
    · trivial

-- The scheduler may discard any suffix, including ports that have
-- already written the physical file. Previously readied live mappings
-- and all remaining jobs must still describe their own data.
inductive Progress (prog : Image) (q : Core) (m : Machine) (q' : Core) (xs' : List Job) :
    Option RVFI.Event → Prop
  | quiet : q'.order = q.order → Invariant q' xs' m → Progress prog q m q' xs' none
  | visible {ev w} : q'.order = q.order + 1 →
      Sequence.lookup prog m.pc = some w → Mixed.legal w → Attempt m q.order w (some ev) →
      Invariant q' xs' (commitWord m ev) → Progress prog q m q' xs' (some ev)

theorem advance {prog : Image} {q q' : Core} {xs xs' : List Job} {out : Option RVFI.Event}
    {m : Machine} (ok : Invariant q xs m) (edge : Edge prog q xs out q' xs') :
    Progress prog q m q' xs' out := by
  cases edge with
  | idle => exact .quiet rfl ok
  | issue _ _ _ _ live => exact .quiet rfl (issued ok live)
  | writeback _ _ _ _ flight => exact .quiet rfl (written ok flight)
  | replay xs x ys p flight =>
    obtain ⟨pre,_,post⟩ := (split _ _ _ _).mp ok.results
    refine .quiet rfl ⟨ok.pc,ok.released_ok,?_,(split _ _ _ _).mpr ⟨pre,trivial,post⟩⟩
    simpa only [safe,List.map_append,List.map_cons] using ok.separate
  | squash xs ys =>
    refine .quiet rfl ⟨ok.pc,ok.released_ok,?_,((split _ _ _ _).mp ok.results).1⟩
    have h := ok.separate
    unfold safe at h
    rw [List.map_append,List.nodup_append] at h
    exact ⟨h.1.1,fun _ k => h.2 _ (List.mem_append.mpr (.inl k))⟩
  | append xs i p room unused =>
    refine .quiet rfl ⟨ok.pc,ok.released_ok,?_,(split _ _ _ _).mpr ⟨ok.results,trivial,trivial⟩⟩
    unfold safe
    rw [List.map_append,List.nodup_append]
    refine ⟨⟨ok.separate.1,by simp,?_⟩,?_⟩
    · intro k hk l hl
      simp only [List.map_cons,List.map_nil,List.mem_singleton] at hl
      subst l
      exact fun h => unused (h ▸ hk)
    · intro k hk
      rcases List.mem_append.mp hk with prev|last
      · exact ok.separate.2 k prev
      simp only [List.map_cons,List.map_nil,List.mem_singleton] at last
      exact last.symm ▸ room
  | retire x ys ready fetch legal =>
    obtain ⟨ev,emit,attempt,next⟩ := retired ok ready
    rw [emit]
    exact .visible rfl (ok.pc ▸ fetch) legal attempt next

-- Each list entry is one scheduler action. Discarding a suffix cannot
-- affect earlier observations, regardless of how many ports it issued.
inductive Path (prog : Image) : Core → List Job → List (Option RVFI.Event) → Core → List Job → Prop
  | stop (q xs) : Path prog q xs [] q xs
  | tick {q xs e u ys es z zs} : Edge prog q xs e u ys →
      Path prog u ys es z zs → Path prog q xs (e :: es) z zs

theorem historyOf {prog : Image} {q z : Core} {xs zs : List Job} {es : List (Option RVFI.Event)}
    {m : Machine} (path : Path prog q xs es z zs) (ok : Invariant q xs m) :
    z.order = q.order + (es.filterMap id).length ∧
    ∃ last, History prog m q.order ((es.filterMap id).map some) last ∧ Invariant z zs last := by
  induction path generalizing m with
  | stop => exact ⟨rfl,m,.stop _ _,ok⟩
  | @tick q xs e u ys es z zs edge _ ih =>
    have h := advance ok edge
    cases h with
    | quiet same next =>
      obtain ⟨len,last,history,final⟩ := ih next
      rw [same] at len history
      exact ⟨len,last,history,final⟩
    | @visible ev w inc fetch legal attempt next =>
      obtain ⟨len,last,history,final⟩ := ih next
      rw [inc] at len history
      refine ⟨?_,last,.retire fetch legal attempt history,final⟩
      change z.order = q.order + (ev :: es.filterMap id).length
      rw [List.length_cons]
      omega

theorem refines {prog : Image} {q z : Core} {xs zs : List Job} {es : List (Option RVFI.Event)}
    {m : Machine} {s : State} (path : Path prog q xs es z zs) (ok : Invariant q xs m)
    (initialState : StateOK m s) :
    let visible := es.filterMap id
    z.order = q.order + visible.length ∧
    visible.map RVFI.Event.order = List.range' q.order visible.length ∧
    ∃ t last, run prog visible.length s = .ok () t ∧ StateOK last t ∧
      Invariant z zs last ∧ z.pc = last.pc ∧ ∀ r, z.rf (z.committed r) = last.reg r := by
  obtain ⟨len,last,hist,final⟩ := historyOf path ok
  obtain ⟨ranks,t,ran,done⟩ := hist.refines initialState
  have visible : ((es.filterMap id).map some).filterMap id = es.filterMap id := by
    rw [List.filterMap_map]
    exact List.filterMap_some
  rw [visible] at ranks ran
  exact ⟨len,ranks,t,last,ran,done,final,final.pc,fun r => final.released_ok.2.2 r trivial⟩

theorem fromReset {prog : Image} {z : Core} {zs : List Job} {es : List (Option RVFI.Event)}
    (m : Machine) (zero : m.reg 0 = 0) (path : Path prog (startCore m) [] es z zs) :
    let visible := es.filterMap id
    z.order = visible.length ∧
    visible.map RVFI.Event.order = List.range' 0 visible.length ∧
    ∃ t last, run prog visible.length (setupState m) = .ok () t ∧ StateOK last t ∧
      Invariant z zs last ∧ z.pc = last.pc ∧ ∀ r, z.rf (z.committed r) = last.reg r := by
  simpa only [startCore,Nat.zero_add] using refines path (init m) (setupState_ok m zero)

end SailBridge.Retirement.Schedule
