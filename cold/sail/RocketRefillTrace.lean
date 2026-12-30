import RocketRefill

/-! Construct one joint history for the Rocket metadata and data RAMs.
Each of four GrantData transfers may be delayed for any finite time. -/
noncomputable section
namespace SailBridge.RocketRefill
open RocketFresh
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

structure Block (a : Addr) (w : Way) (k : Sector) where
  prior : List Cycle
  last : Cycle
  stalled : ∀ u ∈ prior, ¬fire u (control a k u)
  other : ∀ u ∈ prior, ∀ l, writes u.arb.store (cell a w l) = false
  finish : fire last (control a k last)

abbrev Burst (a : Addr) (w : Way) := ∀ k : Sector, Block a w k

variable {a : Addr} {w : Way} {k : Sector}

def clocks (b : Block a w k) := b.prior ++ [b.last]

-- The physical counter and grantInProgress register rejoin the next
-- block's inputs even at the transition back from sector three to idle.
theorem counter (b : Block a w k) :
    (∀ u ∈ b.prior, (control a k u).count = count k ∧
      (control a k u).active = active k ∧ (control a k u).publish = 0) ∧
    (control a k b.last).count = count (k+1) ∧
    (control a k b.last).active = active (k+1) ∧
    ((control a k b.last).publish = 1 ↔ k = 3) := by
  have fin := (accepted a k b.last).2.2.2.2.1 b.finish
  refine ⟨?_,fin.1,fin.2.1,fin.2.2.2⟩
  intro u h
  have wait := (accepted a k u).2.2.2.2.2 (b.stalled u h)
  exact ⟨wait.1,wait.2.1,wait.2.2.1⟩

def requests (b : Block a w k) (d : Beat) := (clocks b).map (dataPort a w k d)
def tags (b : Block a w k) := (clocks b).map (metaPort a w k)
def selectByte (d : Beat) (a : Addr) (l : Lane) :=
  (d >>> (half a ++ l ++ 0#3)).extractLsb' 0 8

private theorem unchanged {α β : Type} (step : α → β → α) (s : α) (xs : List β)
    (id : ∀ x ∈ xs, step s x = s) : xs.foldl step s = s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,id _ (.head _)]
    exact ih fun y hy => id y (.tail _ hy)

theorem dataBlock (b : Block a w k) (d : Beat) (l : Lane) (s : Byte) :
    latest (cell a w l) (requests b d) s =
      if chosen a = k then selectByte d a l else s := by
  have last := writesBeat a w k d b.last l b.finish
  simp only [latest,requests,clocks,List.map_append,List.map_cons,List.map_nil,
    List.foldl_append,List.foldl_cons,List.foldl_nil,last.1,last.2]
  split
  · rfl
  · rename_i ne
    apply unchanged
    intro p hp
    obtain ⟨u,h,rfl⟩ := List.mem_map.mp hp
    simp only [stalled a w k d u l (b.stalled u h) (b.other u h l) ne,Bool.false_eq_true,if_false]

theorem tagBlock (b : Block a w k) (v : Way) (s : Entry) :
    (tags b).foldl (tagWrite (a.extractLsb' 6 6) v) s =
      if k = 3 ∧ w = v then installed a else s := by
  have waits : (b.prior.map (metaPort a w k)).foldl (tagWrite (a.extractLsb' 6 6) v) s = s := by
    apply unchanged
    intro p hp
    obtain ⟨u,h,rfl⟩ := List.mem_map.mp hp
    rw [metaWrite,if_neg (fun t => b.stalled _ h t.1)]
  simp only [tags,clocks,List.map_append,List.map_cons,List.map_nil,List.foldl_append,List.foldl_cons,
    List.foldl_nil,waits,metaWrite]
  split
  · rename_i h
    rw [if_pos h.2]
  · rename_i h
    rw [if_neg (fun t => h ⟨b.finish,t⟩)]

def packets (b : Burst a w) (d : Sector → Beat) :=
  requests (b 0) (d 0) ++ requests (b 1) (d 1) ++ requests (b 2) (d 2) ++ requests (b 3) (d 3)

def updates (b : Burst a w) := tags (b 0) ++ tags (b 1) ++ tags (b 2) ++ tags (b 3)

theorem transferred (b : Burst a w) (d : Sector → Beat) (l : Lane) (old : Byte) :
    latest (cell a w l) (packets b d) old = selectByte (d (chosen a)) a l := by
  have combine (x y : List Request) :
      latest (cell a w l) (x ++ y) old = latest (cell a w l) y (latest (cell a w l) x old) :=
    List.foldl_append
  rw [packets,combine,combine,combine,dataBlock,dataBlock,dataBlock,dataBlock]
  have ways : chosen a = 0 ∨ chosen a = 1 ∨ chosen a = 2 ∨ chosen a = 3 := by
    generalize chosen a = t
    bv_decide -enums
  rcases ways with h|h|h|h <;> simp [h]

def miss (s : Meta) (a : Addr) (later : Access) :=
  RocketFreshViews.tagMatches (a.extractLsb' 12 20) (observe s a later) = 0

-- The physical tag miss before acquisition and the actual publication
-- write imply the one-hot hit. No assumption on the initial SRAM words.
theorem unique (b : Burst a w) (s : Meta) (later : Access) (absent : miss s a later) :
    Unique s (updates b) a w := by
  unfold miss at absent
  rw [sampledTag] at absent
  intro v
  have h := matchWay (a.extractLsb' 12 20) (s.mem (63#6 - a.extractLsb' 6 6)) v
  rw [absent] at h
  have clear : ¬matchWord (metadata s (a.extractLsb' 6 6) v) (a.extractLsb' 12 20) := by
    intro eq
    have no := h.mpr eq
    simp [enables] at no
  simp only [updates,List.foldl_append,tagBlock]
  by_cases eq : w = v
  · simp [eq,installed,matchWord]; bv_decide -structures -enums
  · simp [eq,clear]

structure Inspect where
  cache : Cache
  initial : Meta
  previous : Access
  data : Beat
  next : Request
  later : Access
  select : S1

def build (b : Burst a w) (d : Sector → Beat) (p : Inspect) : History :=
  ⟨p.cache,packets b d,p.initial,updates b,p.data,p.next,p.later,p.select⟩

theorem delivered (b : Burst a w) (d : Sector → Beat) (p : Inspect) (l : Lane)
    (absent : miss p.initial a p.previous) (normal : p.select.accepted &&& p.select.uncached = 0)
    (aligned : a.extractLsb' 0 3 = 0) :
    byteAt (result (build b d p) a) l = selectByte (d (chosen a)) a l := by
  rw [fresh (build b d p) a w l (unique b p.initial p.previous absent) normal aligned]
  exact transferred b d l (pick p.cache (cell a w l))


theorem port (x y : BitVec 64) (a : Addr) (l : Lane) :
    (half a = 0 → selectByte (y ++ x) a l = byteAt x l) ∧
    (half a = 1 → selectByte (y ++ x) a l = byteAt y l) := by
  dsimp only [selectByte,byteAt,half,Beat,Addr,Lane,Half,Word,Byte]
  bv_decide -structures -enums -fixedInt -andFlattening -embeddedConstraintSubst

theorem ext (x y : BitVec 64) (same : ∀ l, byteAt x l = byteAt y l) : x = y := by
  have a := same 0
  have b := same 1
  have c := same 2
  have d := same 3
  have e := same 4
  have f := same 5
  have g := same 6
  have h := same 7
  simp only [byteAt,Word,Lane,Byte] at a b c d e f g h
  bv_decide -structures -enums -fixedInt -andFlattening -embeddedConstraintSubst


-- Recover the counter inputs for every request by running the actual
-- two register transitions, starting at the previous block's outputs.
def countStep (a : Addr) (q : Byte × Half) (u : Cycle) :=
  let (v,op,p,n,_,denied,_,_) := drive u.valid u.old 0 0
  let (_,_,c,g,_,_,_,_,_) := RocketRefillViews.grant 0 v op p n denied
    u.eReady u.release u.block u.s1 0 a q.1 q.2 u.arb.store.valid
  (c,g)

def phase (k : Sector) := (count k, active k)

theorem reached (b : Block a w k) :
    (∀ pre u post, clocks b = pre ++ u :: post →
      pre.foldl (countStep a) (phase k) = phase k) ∧
    (clocks b).foldl (countStep a) (phase k) = phase (k+1) := by
  have stable (xs : List Cycle) (h : xs <+: b.prior) :
      xs.foldl (countStep a) (phase k) = phase k := by
    apply unchanged
    intro u hu
    have eq := (counter b).1 u (h.subset hu)
    exact Prod.ext eq.1 eq.2.1
  constructor
  · intro pre u post e
    apply stable
    have pref : pre <+: clocks b := ⟨u::post,e.symm⟩
    have le : pre.length ≤ b.prior.length := by
      have len := congrArg List.length e
      simp only [clocks,List.length_append,List.length_cons,List.length_nil] at len
      omega
    rcases List.prefix_or_prefix_of_prefix pref (List.prefix_append b.prior [b.last]) with h|h
    · exact h
    · rw [h.eq_of_length (Nat.le_antisymm h.length_le le)]
      exact List.prefix_refl _
  · rw [clocks,List.foldl_append,stable _ (List.prefix_refl _),List.foldl_cons,List.foldl_nil]
    exact Prod.ext (counter b).2.1 (counter b).2.2.1

theorem closed (b : Burst a w) :
    (clocks (b 0) ++ clocks (b 1) ++ clocks (b 2) ++ clocks (b 3)).foldl
      (countStep a) (phase 0) = phase 0 := by
  rw [List.foldl_append,List.foldl_append,List.foldl_append,(reached (b 0)).2]
  change (clocks (b 3)).foldl _ ((clocks (b 2)).foldl _ ((clocks (b 1)).foldl _ (phase 1))) = _
  rw [(reached (b 1)).2]
  change (clocks (b 3)).foldl _ ((clocks (b 2)).foldl _ (phase 2)) = _
  rw [(reached (b 2)).2]
  exact (reached (b 3)).2


-- Exhibit a legal burst for any wait count at each position. Hold
-- GrantData on the first pause and withhold the later D offers.
def exampleCycle (u : Cycle) (v e : Half) :=
  {u with valid := v, eReady := e, release := 0,
          arb := {u.arb with store := {u.arb.store with valid := 0}}}

def delayed (a : Addr) (w : Way) (u : Cycle) (n : Sector → Nat) : Burst a w := fun k =>
  let pause := exampleCycle u (BitVec.ofBool (k == 0)) 0
  let go := exampleCycle u 1 1
  { prior := List.replicate (n k) pause
    last := go
    stalled := by
      intro x h
      have eq := (List.mem_replicate.mp h).2
      subst x
      rw [(accepted a k pause).1]
      simp only [pause,exampleCycle]
      bv_decide -structures -enums
    other := by
      intro x h l
      have eq := (List.mem_replicate.mp h).2
      subst x
      simp [writes,pause,exampleCycle]
    finish := by
      rw [(accepted a k go).1]
      simp [go,exampleCycle] }

theorem earlyWrite (a : Addr) (u : Cycle) :
    let x := exampleCycle u 1 0
    let b := control a 0 x
    b.ready = 0 ∧ b.write = 1 ∧ b.insert = 1 ∧ b.publish = 0 ∧ b.count = 0 := by
  simp only [control,exampleCycle,payload,RocketRefillViews.grant,count,active]
  bv_decide -structures -enums

end SailBridge.RocketRefill
