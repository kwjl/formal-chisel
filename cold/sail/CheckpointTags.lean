import Checkpoint

/-! BranchMaskGenerationLogic chooses tags, RenameMapTable stores checkpoints.
The allocator receives a decode packet and the accepted branch bits.
We model transport of the accepted tag to the corresponding rename request. -/
noncomputable section
namespace SailBridge.Retirement.Checkpoint
open RetireHW Operands CheckpointViews
set_option maxRecDepth 25000
set_option maxHeartbeats 5000000

abbrev Slots := BitVec 16
abbrev busy (mask : Slots) (tag : Tag) := (mask >>> tag).extractLsb' 0 1 = 1

structure Alloc where
  a : Tag
  b : Tag
  c : Tag
  ma : Slots
  mb : Slots
  mc : Slots
  fa : Bit
  fb : Bit
  fc : Bit
  next : Slots

def allocate (mask : Slots) (x y z a b c : Bit) (resolve : Slots) : Alloc :=
  let (ta,tb,tc,ma,mb,mc,fa,fb,fc,next) := allocatorHW 0 mask x y z a b c resolve 0 0 0
  ⟨ta,tb,tc,ma,mb,mc,fa,fb,fc,next⟩

def fires (branch valid full : Bit) := valid = 1 → branch = 1 ∧ full = 0

theorem allocated (mask : Slots) (x y z a b c : Bit) (resolve : Slots) :
    let r := allocate mask x y z a b c resolve
    fires x a r.fa → fires y b r.fb → fires z c r.fc →
    (a = 1 → ¬ busy mask r.a ∧ (b = 1 → r.a ≠ r.b) ∧ (c = 1 → r.a ≠ r.c)) ∧
    (b = 1 → ¬ busy mask r.b ∧ (c = 1 → r.b ≠ r.c)) ∧
    (c = 1 → ¬ busy mask r.c) := by
  simp only [allocate,allocatorHW,fires,busy,Tag,Bit,Slots]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem tracked (mask : Slots) (x y z a b c : Bit) (resolve : Slots) (tag : Tag) :
    let r := allocate mask x y z a b c resolve
    fires x a r.fa → fires y b r.fb → fires z c r.fc →
    (busy r.next tag ↔ ¬ busy resolve tag ∧
      (busy mask tag ∨ a = 1 ∧ tag = r.a ∨ b = 1 ∧ tag = r.b ∨ c = 1 ∧ tag = r.c)) := by
  simp only [allocate,allocatorHW,fires,busy,Tag,Bit,Slots]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

-- A stream of younger decode requests. Only lane zero is used below.
-- When all tags are live the pending branch stalls the whole request.
structure Request where
  branch : Bit
  write : Bit
  rd : Reg
  p : Cell
  resolved : Slots

def accepts (mask : Slots) (branch : Bit) : Bit :=
  if branch = 1 ∧ mask = 0xffff then 0 else 1

def fire (mask : Slots) (branch : Bit) := branch &&& accepts mask branch

def one (mask : Slots) (branch : Bit) (resolved : Slots) :=
  allocate mask branch 0 0 (fire mask branch) 0 0 resolved

theorem admitted (mask : Slots) (branch : Bit) (resolved : Slots) :
    let r := one mask branch resolved
    (accepts mask branch = 1 ↔ r.fa = 0) ∧ fires branch (fire mask branch) r.fa := by
  simp only [one,allocate,allocatorHW,fires,fire,accepts,Bit,Slots]
  bv_decide

def transport (mask : Slots) (d : Request) : Input :=
  let r := one mask d.branch d.resolved
  let lane : Lane := ⟨fire mask d.branch,r.a,accepts mask d.branch &&& d.write,d.rd,d.p⟩
  ⟨lane,0,0,0,0,0,0⟩

def issue (mask : Slots) : List Request → List Input
  | [] => []
  | d :: ds => transport mask d :: issue (one mask d.branch d.resolved).next ds

theorem retains (mask : Slots) (tag : Tag) (busyNow : busy mask tag) (d : Request)
    (untouched : ¬ busy d.resolved tag) :
    ¬ hits (transport mask d).lane tag ∧ busy (one mask d.branch d.resolved).next tag := by
  have ok := (admitted mask d.branch d.resolved).2
  have idle (v : Bit) : fires 0 0 v := by simp [fires]
  have fresh := (allocated mask d.branch 0 0 _ 0 0 d.resolved ok (idle _) (idle _)).1
  have track := tracked mask d.branch 0 0 _ 0 0 d.resolved tag ok (idle _) (idle _)
  refine ⟨fun alias => ?_, track.mpr ⟨untouched,.inl busyNow⟩⟩
  apply (fresh alias.1).1
  have eq : (one mask d.branch d.resolved).a = tag := alias.2
  change busy mask (one mask d.branch d.resolved).a
  rw [eq]
  exact busyNow

theorem safeIssued (mask : Slots) (tag : Tag) (busyNow : busy mask tag) (ds : List Request)
    (safe : ∀ d ∈ ds, ¬ busy d.resolved tag) :
    ∀ i ∈ issue mask ds, ¬ hits i.lane tag := by
  induction ds generalizing mask with
  | nil => simp [issue]
  | cons d ds ih =>
    obtain ⟨disjoint,live⟩ := retains mask tag busyNow d (safe _ (.head _))
    intro i h
    rcases List.mem_cons.mp h with rfl|tail
    · exact disjoint
    · exact ih _ live (fun j hj => safe _ (.tail _ hj)) i tail

def first (mask : Slots) := one mask 1 0

theorem selected (mask : Slots) (room : mask ≠ 0xffff) :
    fire mask 1 = 1 ∧ ¬busy mask (first mask).a ∧ busy (first mask).next (first mask).a := by
  simp only [fire,first,one,allocate,allocatorHW,accepts,busy,Tag,Bit,Slots] at *
  bv_decide

theorem protectedTag (m c : Map) (s : Snapshots) (mask : Slots) (room : mask ≠ 0xffff)
    (ds : List Request) (pending : ∀ d ∈ ds, ¬ busy d.resolved (first mask).a) :
    let t := first mask
    let xs := issue t.next ds
    let seq := mark t.a :: (xs ++ [flush t.a])
    edges ⟨m,c,s⟩ seq ∧ (path ⟨m,c,s⟩ seq).m = m := by
  exact recover m c s _ _ (safeIssued _ _ (selected mask room).2.2 ds pending)


-- A joint reset edge clears the allocator and maps. Snapshot flops
-- without reset stay arbitrary. A newly selected branch overwrites
-- its own bank before any recovery can read that bank.
def base (s : Snapshots) : State :=
  ⟨fun r => r.zeroExtend 7,fun r => r.zeroExtend 7,s⟩

def resetPins (q : State) (mask : Slots) :=
  let (_,_,_,_,_,_,_,_,_,next) := allocatorHW 1 mask 0 0 0 0 0 0 0 0 0 0
  next = 0 ∧ spec q.m q.c q.s 1 0 0 0 0 0 0 = image (base q.s).m ∧
    start q.c = image (base q.s).c ∧
    ∀ t, capture q.m q.s off off off t = image ((base q.s).s t)

theorem resetEdge (q : State) (mask : Slots) : resetPins q mask := by
  refine ⟨?_,specReset _ _ _,start_ok _,?_⟩
  · dsimp only [allocatorHW]
    bv_decide
  · intro t
    rw [capture_ok]
    simp [save,hits,off,base]

theorem cold (q : State) (mask : Slots) (ds : List Request) :
    let younger := ds.map fun d => {d with resolved := 0}
    let t := first 0
    let seq := mark t.a :: (issue t.next younger ++ [flush t.a])
    resetPins q mask ∧ edges (base q.s) seq ∧
      (path (base q.s) seq).m = (fun r => r.zeroExtend 7) := by
  refine ⟨resetEdge q mask,protectedTag _ _ _ 0 (by decide) _ ?_⟩
  intro d h
  obtain ⟨d',_,rfl⟩ := List.mem_map.mp h
  dsimp only
  decide


-- Each of the three BoomCore paths runs from the allocator output
-- and decoder branch fields through RenameStage into the map table.
-- The three typed translations must agree before transferHW is emitted.
structure Payload where
  tag : Tag
  kind : BitVec 4
  sfb : Bit
  valid : Bit

def latch (q d : Payload) (kill ready dispatch reset : Bit) : Payload × Bit × Tag :=
  let (t,k,s,v,b,r) :=
    transferHW d.tag d.kind d.sfb kill ready dispatch reset d.valid q.tag q.kind q.sfb q.valid
  (⟨t,k,s,r⟩,v,b)

def needsTag (q : Payload) :=
  ((1 ≤ q.kind ∧ q.kind ≤ 6) ∧ q.sfb = 0) ∨ q.kind = 8

theorem transfer (q d : Payload) (kill ready dispatch reset : Bit) :
    let (n,v,b) := latch q d kill ready dispatch reset
    (v = 1 ↔ dispatch = 1 ∧ needsTag q) ∧ b = q.tag ∧
    (n.valid = 1 ↔ reset = 0 ∧ kill = 0 ∧
      ((ready = 1 ∧ d.valid = 1) ∨ (ready = 0 ∧ dispatch = 0 ∧ q.valid = 1))) ∧
    (kill = 0 ∧ ready = 1 → (n.tag,n.kind,n.sfb) = (d.tag,d.kind,d.sfb)) ∧
    (¬(kill = 0 ∧ ready = 1) → (n.tag,n.kind,n.sfb) = (q.tag,q.kind,q.sfb)) := by
  simp only [latch,transferHW,needsTag,Tag,Bit,Prod.mk.injEq]
  bv_decide

def waitCycles (q : Payload) (arrivals : List Payload) :=
  arrivals.foldl (fun p d => (latch p d 0 0 0 0).1) q

theorem delayed (q d : Payload) (accepted : d.valid = 1) (branch : needsTag d)
    (dispatch : Bit) (arrivals : List Payload) (later : Payload) (ready : Bit) :
    let held := waitCycles (latch q d 0 1 dispatch 0).1 arrivals
    held.valid = 1 ∧ (latch held later 0 ready 1 0).2 = (1,d.tag) := by
  have entered : (latch q d 0 1 dispatch 0).1 = d := by
    cases d
    simp only [latch,transferHW,Payload.mk.injEq,Tag,Bit] at *
    bv_decide
  have keep (p b : Payload) : (latch p b 0 0 0 0).1 = p := by
    cases p
    simp only [latch,transferHW,Payload.mk.injEq,Tag,Bit]
    bv_decide
  have noChange : waitCycles d arrivals = d := by
    induction arrivals with
    | nil => rfl
    | cons x xs ih =>
      unfold waitCycles
      rw [List.foldl_cons,keep]
      exact ih
  rw [entered,noChange]
  obtain ⟨live,tag,_⟩ := transfer d later 0 ready 1 0
  exact ⟨accepted,Prod.ext (live.mpr ⟨rfl,branch⟩) tag⟩


-- Use the actual arriving tag bits to name the checkpoint, with all
-- other payload latches and all held decode values unconstrained.
theorem delivered (m c : Map) (s : Snapshots) (mask : Slots) (room : mask ≠ 0xffff)
    (q : Payload) (kind : BitVec 4) (sfb : Bit)
    (branch : needsTag ⟨(first mask).a,kind,sfb,1⟩)
    (dispatch : Bit) (arrivals : List Payload) (later : Payload) (ready : Bit)
    (ds : List Request) (pending : ∀ d ∈ ds, ¬ busy d.resolved (first mask).a) :
    let t := first mask
    let d : Payload := ⟨t.a,kind,sfb,1⟩
    let held := waitCycles (latch q d 0 1 dispatch 0).1 arrivals
    let (v,b) := (latch held later 0 ready 1 0).2
    let markIn : Input := ⟨⟨v,b,0,0,0⟩,0,0,0,0,0,0⟩
    let seq := markIn :: (issue t.next ds ++ [flush t.a])
    held.valid = 1 ∧ edges ⟨m,c,s⟩ seq ∧ (path ⟨m,c,s⟩ seq).m = m := by
  obtain ⟨live,port⟩ := delayed q _ rfl branch dispatch arrivals later ready
  refine ⟨live,?_⟩
  rw [congrArg Prod.fst port,congrArg Prod.snd port]
  exact protectedTag m c s mask room ds pending

end SailBridge.Retirement.Checkpoint
