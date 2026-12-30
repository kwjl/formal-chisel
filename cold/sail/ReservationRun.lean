import ReservationClocks

/-! Derive the order witness for every finite cut of one clock stream.
A location can be in transit, replicated, or invalid. Only a byte that
is still usable may be a source for a read or for a later transfer. -/
noncomputable section
namespace SailBridge.ReservationNet
open NativeSystem.FabricRTL (Network)
open AtomOrder (Event)
open AtomStage AtomSchedule
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def word (p : Input) :=
  RVFI.extend ((p.data.extractLsb' 0 64) >>> (p.addr.extractLsb' 0 3 ++ 0#3)) p.size (!(p.sign.getLsbD 0))

theorem extract (p : Input) (q : AtomCounter.State)
    (aligned : Sequence.aligned (p.addr.zeroExtend 64) p.size = true) (read : p.cmd ≠ 7) :
    (stage true q p).data = word p := by
  simp only [stage,if_true,AtomStageViews.boom,AtomStageViews.latch,word,RVFI.extend,
    Sequence.aligned] at *
  bv_decide

-- These restrictions apply to pins, independently of the returned
-- word, the reservation result or the event history.
def format (p : Input) :=
  p.cmd ≠ 0 → p.cmd ≠ 1 →
    p.size = 3 ∨ (p.size = 2 ∧ (p.cmd = 7 ∨ p.sign = 1))

theorem opcode : ∀ cmd : BitVec 5, kind cmd = .lr → cmd = 6 := by decide

theorem supported : ∀ cmd : BitVec 5, (match kind cmd with
    | .amo f => decide (cmd ≠ 0 ∧ cmd ≠ 1 ∧ cmd ≠ 7 ∧ (SailAtom.operation f != .AMOCAS) = true)
    | _ => true) = true := by decide

theorem sign (p : Input) (fmt : format p) (a : p.cmd ≠ 0) (b : p.cmd ≠ 1) (c : p.cmd ≠ 7) :
    (p.size == 2 || p.size == 3) = true ∧
    (RVFI.extend (word p) p.size false == word p) = true := by
  have width := fmt a b
  clear fmt
  simp only [word,RVFI.extend]
  bv_decide

-- Even on arbitrary replay, miss and nack inputs, an accepted
-- ordinary read or atomic hit routed for reply does return valid.
theorem validReply (p : Input) (s : AtomCounter.State)
    (accept : fire true s p) (cmd : ordinary p.cmd = true) (read : p.cmd ≠ 1)
    (route : p.respond = 1 ∧ p.hit = 1) :
    (stage true s p).reply = 1 := by
  simp only [ordinary,List.contains_cons,List.contains_nil,Bool.or_false,fire,
    AtomCounter.accepted,stage,if_true,AtomStageViews.boom,AtomStageViews.latch] at *
  bv_decide

variable {z : Network} {q : Files} {slot : Slots} (bus : Bus z q slot)

def sampleAt (n : Nat) := (bus.req n).map (observe boom (q n) (bus.i n))

def events : Nat → List Event
  | 0 => []
  | n+1 => events n ++ (sampleAt bus n).toList

def ranks : Nat → Ranks
  | 0 => fun _ => 0
  | n+1 => match sampleAt bus n with
    | none => ranks n
    | some e => mark (ranks n) e

def image (init : RVWMO.RAM) (n : Nat) :=
  ((events bus n).map AtomOrder.effect).foldl RVWMO.update init

-- Obligations at the physical copy/forward muxes. A byte need not
-- exist anywhere until used. A store invalidates stale sources, but
-- may be installed in any number of locations (including zero).
structure Service (init : RVWMO.RAM) where
  Loc : Type
  cell : Nat → Loc → Nat → Option Memory.Byte
  initial : ∀ l x v, cell 0 l x = some v → v = init x
  transfer : ∀ n l x v, cell (n+1) l x = some v →
    let copied := ∃ old, cell n old x = some v
    match sampleAt bus n with
    | none => copied
    | some e => if RVWMO.covers (AtomOrder.effect e) x then v = RVWMO.octet (AtomOrder.effect e) x
        else copied
  lane : ∀ n e, sampleAt bus n = some e → AtomOrder.reads e = true →
    ∀ k, k < width e.size →
      ∃ l, cell n l (e.addr.toNat + k) = some (Memory.byte (word (bus.i n e.hart)) k)
  fresh : ∀ n e, sampleAt bus n = some e → ranks bus n e.hart ≤ e.rank
  fields : ∀ n e, sampleAt bus n = some e → format (bus.i n e.hart)
  aligned : ∀ n e, sampleAt bus n = some e → Sequence.aligned e.addr e.size = true

variable {init : RVWMO.RAM} (svc : Service bus init)
include svc

theorem lineage (n : Nat) (l : svc.Loc) (x v) (src : svc.cell n l x = some v) :
    v = image bus init n x := by
  induction n generalizing l with
  | zero => exact svc.initial l x v src
  | succ n ih =>
    have link := svc.transfer n l x v src
    cases h : sampleAt bus n with
    | none =>
      simp only [h] at link
      obtain ⟨old,fromOld⟩ := link
      simpa [image,events,h] using ih old fromOld
    | some e =>
      simp only [h] at link
      simp only [image,events,h,Option.toList_some,List.map_append,List.map_cons,List.map_nil,
        List.foldl_append,List.foldl_cons,List.foldl_nil,RVWMO.update]
      split at link
      next yes => rw [if_pos yes]; exact link
      next no =>
        obtain ⟨old,fromOld⟩ := link
        rw [if_neg no]
        exact ih old fromOld

theorem delivered {n e} (take : sampleAt bus n = some e) (rd : AtomOrder.reads e = true) :
    e.result = word (bus.i n e.hart) := by
  have aligned := svc.aligned n e take
  obtain ⟨t,_,rfl⟩ := Option.map_eq_some_iff.mp take
  let p := bus.i n t.hart
  have sc : p.cmd ≠ 7 := by
    intro eq
    change (match kind p.cmd with | .load | .lr | .amo _ => true | _ => false) = true at rd
    rw [eq] at rd
    contradiction
  have store : p.cmd ≠ 1 := by
    intro eq
    change (match kind p.cmd with | .load | .lr | .amo _ => true | _ => false) = true at rd
    rw [eq] at rd
    contradiction
  change (if p.cmd = 1 then 0 else (stage true (q n t.hart) p).data) = word p
  rw [if_neg store]
  exact extract p _ aligned sc

omit svc in
theorem eventShape (b : Tiles) (state : File) (i : Inputs) (t : Ticket)
    (fmt : format (i t.hart))
    (data : AtomOrder.reads (observe b state i t) = true →
      (observe b state i t).result = word (i t.hart)) :
    AtomOrder.well (observe b state i t) = true := by
  let p := i t.hart
  let r := observe b state i t
  change format p at fmt
  change AtomOrder.reads r = true → r.result = word p at data
  change AtomOrder.well r = true
  cases k : r.kind with
  | store => simp [AtomOrder.well,k]
  | load => simp [AtomOrder.well,k]
  | lr =>
    have a : p.cmd = 6 := opcode p.cmd k
    have good := sign p fmt (by rw [a]; decide) (by rw [a]; decide) (by rw [a]; decide)
    simp only [AtomOrder.well,k,Bool.and_eq_true,data (by simp [AtomOrder.reads,k])]
    exact good
  | sc =>
    have a : p.cmd = 7 := (scCommand p.cmd).mp k
    have wide := fmt (by rw [a]; decide) (by rw [a]; decide)
    simp only [AtomOrder.well,k,Bool.or_eq_true,beq_iff_eq]
    change p.size = 2 ∨ p.size = 3
    exact wide.elim Or.inr (fun h => Or.inl h.1)
  | amo f =>
    have op := supported p.cmd
    simp only [show kind p.cmd = .amo f from k,decide_eq_true_eq] at op
    obtain ⟨a,b,c,ok⟩ := op
    have good := sign p fmt a b c
    simp only [AtomOrder.well,k,Bool.and_eq_true,data (by simp [AtomOrder.reads,k])]
    exact ⟨good,ok⟩

theorem shape {n e} (take : sampleAt bus n = some e) : AtomOrder.well e = true := by
  have fmt := svc.fields n e take
  have data := delivered bus svc take
  obtain ⟨t,_,rfl⟩ := Option.map_eq_some_iff.mp take
  exact eventShape boom (q n) (bus.i n) t fmt data

omit svc in
theorem replies {n e} (take : sampleAt bus n = some e) (needed : e.kind ≠ .store) :
    (stage true (q n e.hart) (bus.i n e.hart)).reply = 1 := by
  obtain ⟨t,yes,rfl⟩ := Option.map_eq_some_iff.mp take
  apply validReply _ _ ((bus.selected n t.hart).mpr ⟨t,yes,rfl⟩) (bus.profile n t yes) _ (bus.route n t yes)
  intro wr
  apply needed
  change kind (bus.i n t.hart).cmd = .store
  rw [wr]
  rfl

theorem response {n e} (take : sampleAt bus n = some e) (rd : AtomOrder.reads e = true) :
    RVWMO.test (image bus init n) (AtomOrder.sample e) = true := by
  simp only [RVWMO.test,AtomOrder.sample,AtomOrder.effect,svc.aligned n e take,
    Bool.true_and,Bool.false_or,List.all_eq_true,List.mem_range,beq_iff_eq]
  intro k lt
  obtain ⟨l,src⟩ := svc.lane n e take rd k lt
  rw [delivered bus svc take rd]
  exact lineage bus svc n l _ _ src

theorem path (n : Nat) :
    Path boom slot init (q n) (image bus init n) (ranks bus n) (events bus n) := by
  induction n with
  | zero => exact .reset _ bus.reset
  | succ n ih =>
    have link := connected (edge bus n)
    change Link boom slot (q n) _ (sampleAt bus n) _ at link
    rw [bus.clock]
    cases h : sampleAt bus n with
    | none =>
      rw [h] at link
      simpa [image,ranks,events,h] using ih.stall link
    | some e =>
      rw [h] at link
      simpa [image,ranks,events,h] using ih.issue link (svc.fresh n e h) (shape bus svc h)
        (svc.aligned n e h) (response bus svc h)

theorem order (n : Nat) : AtomOrder.check Event.rank init (events bus n) = true :=
  AtomSchedule.order (path bus svc n)

omit svc in
theorem length (n : Nat) : (events bus n).length ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    cases h : sampleAt bus n <;> simp [events,h] <;> omega

omit svc in
theorem stable (n k : Nat) : ∃ tail, events bus (n+k) = events bus n ++ tail := by
  induction k with
  | zero => exact ⟨[],by simp⟩
  | succ k ih =>
    obtain ⟨xs,eq⟩ := ih
    exact ⟨xs ++ (sampleAt bus (n+k)).toList,by rw [Nat.add_succ,events,eq,List.append_assoc]⟩

-- The predecessor set is fixed once the event occurs. This property
-- allows a stream with no events at all, unlike retirement progress.
omit svc in
theorem predecessors {n e} (take : sampleAt bus n = some e) :
    ∃ pre : List Event, pre.length ≤ n ∧
      ∀ k, ∃ post, events bus (n+1+k) = pre ++ e :: post := by
  refine ⟨events bus n,length bus n,fun k => ?_⟩
  obtain ⟨post,eq⟩ := stable bus (n+1) k
  exact ⟨post,by rw [eq,events,take]; simp⟩

variable {n k : Nat} {e f : Event} {pre post : List Event}

theorem program (cut : events bus n = pre ++ e :: post) (later : f ∈ post) (same : e.hart = f.hart) :
    e.rank < f.rank := by
  rcases AtomOrder.order (order bus svc n) cut later same with lt | ⟨lt,_,_,eq⟩
  · exact lt
  omega

theorem bytes (cut : events bus n = pre ++ e :: post) (read : AtomOrder.reads e = true)
    (lt : k < width e.size) :
    RVWMO.Candidate init (pre.map AtomOrder.effect) (AtomOrder.sample e) (post.map AtomOrder.effect)
      (e.addr.toNat + k) (Memory.byte e.result k) :=
  AtomOrder.loadValue (order bus svc n) cut read k lt

open LeanRV64D LeanRV64D.Functions Memory Memory.Scalar
open AtomOrder (state)

theorem amo {fn} (cut : events bus n = pre ++ e :: post) (op : e.kind = .amo fn) (s : State)
    {rs1 rs2 rd aq rl pb}
    (port : SailAtom.AMOPort (state init (events bus n) pre s) rs1 rs2 rd e.addr e.operand e.size
      (SailAtom.operation fn) aq rl pb) :
    execute_AMO (SailAtom.operation fn) aq rl rs2 rs1 (width e.size) rd (state init (events bus n) pre s) =
      commit rd e.result (state init (events bus n) (pre ++ [e]) s) :=
  AtomOrder.amo (order bus svc n) cut op s port

theorem lr (cut : events bus n = pre ++ e :: post) (op : e.kind = .lr) (s : State)
    {rs1 rd aq rl} (port : SailAtom.LRPort (state init (events bus n) pre s) rs1 e.addr e.size aq rl) :
    execute_LOADRES aq rl rs1 (width e.size) rd (state init (events bus n) pre s) =
      commit rd e.result (state init (events bus n) (pre ++ [e]) s) :=
  AtomOrder.lr (order bus svc n) cut op s port

theorem sc (take : sampleAt bus n = some e) (op : e.kind = .sc) (s : State)
    {rs1 rs2 rd aq rl}
    (port : SailAtom.SCBus (state init (events bus (n+1)) (events bus n) s)
      rs1 rs2 e.addr e.operand e.size aq rl) :
    let es := events bus (n+1)
    (SailAtom.storeWith (lookup (q n) e) aq rl rs2 rs1 (width e.size) rd (state init es (events bus n) s) =
      commit rd e.result (state init es es s)) ∧
    (hit (q n) e = true → ∃ a r mid, AtomOrder.Pair init (events bus n) e a r mid) := by
  have link := connected (edge bus n)
  change Link boom slot (q n) _ (sampleAt bus n) _ at link
  rw [take] at link
  rw [events,take,Option.toList_some] at port ⊢
  exact AtomSchedule.conditional (path bus svc n) link op (svc.fresh n e take)
    (svc.aligned n e take) s port

end SailBridge.ReservationNet
