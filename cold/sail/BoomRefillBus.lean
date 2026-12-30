import BoomRefill

/-! Safety of the actual observed D transfer. Starting from a successful
D beat, recover the particular memory issue and response clocks. No
fairness or service bound is used, even for AXI. -/
noncomputable section
namespace SailBridge.BoomRefill
open NativeSystem FabricRTL
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

def past (s : Slot) (k : BitVec 2) :=
  s.state_q = 7 ∨ ((s.state_q = 5 ∨ s.state_q = 6) ∧ k < s.beat_q ∧ s.beat_q ≤ s.last_q)

theorem once (s : Slot) (p : Pins) (k : BitVec 2) (ok : Legal s p) (run : p.reset = 0) :
    (past s k → ¬Sent s p k) ∧
    ((past s k ∨ (Sent s p k ∧ s.beat_q ≤ s.last_q)) →
      (tick s p).state_q ≠ 0 → past (tick s p) k) := by
  unfold Legal at ok
  unfold past Sent DFire tick slotHW
  slot_decide

def Live (z : Network) (h : Client) (j : Id) (a d : Nat) :=
  ∀ n, a < n → n ≤ d → (z.x h n j).state_q ≠ 0


-- Recover the exact lifetime of a response slot from the reset
-- transition. No producer may allocate the slot while it is occupied.
theorem allocate (s : Slot) (p : Pins) (ok : Legal s p) (run : p.reset = 0) :
    (s.state_q = 0 → (tick s p).state_q ≠ 0 → Fresh p) ∧
    (Fresh p → s.state_q = 0) := by
  unfold Legal at ok
  unfold Fresh tick slotHW
  slot_decide

theorem epoch (z : Network) (h : Client) (j : Id) (d : Nat) (k : BitVec 2)
    (sent : Sent (z.x h d j) (z.u h d j) k) :
    ∃ a < d, Fresh (z.u h a j) ∧ Live z h j a d ∧
      ∀ n, a < n → n ≤ d → ¬Fresh (z.u h n j) := by
  have tr := scheduled z h j
  have owner (r : Nat) (active : (z.x h r j).state_q ≠ 0) :
      ∃ a < r, Fresh (z.u h a j) ∧ Live z h j a r := by
    induction r with
    | zero => exact False.elim (active tr.start)
    | succ r ih =>
      by_cases free : (z.x h r j).state_q = 0
      · have step := active
        rw [tr.clock] at step
        refine ⟨r,by omega,(allocate _ _ (tr.legal r) (tr.run r)).1 free step,?_⟩
        intro n lo hi
        have : n = r+1 := by omega
        subst n; exact active
      · obtain ⟨a,lt,f,held⟩ := ih free
        refine ⟨a,by omega,f,?_⟩
        intro n lo hi
        by_cases eq : n = r+1
        · subst n; exact active
        exact held n lo (by omega)
  have active : (z.x h d j).state_q ≠ 0 := by
    rcases (tr.legal d).2.2.1 sent.1.1 with e|e <;> simp [e]
  obtain ⟨a,lt,f,held⟩ := owner d active
  exact ⟨a,lt,f,held,fun r lo hi g => held r lo hi ((allocate _ _ (tr.legal r) (tr.run r)).2 g)⟩

theorem liveOfLast (z : Network) (h : Client) (j : Id) (a d : Nat) (k : BitVec 2)
    (sent : Sent (z.x h d j) (z.u h d j) k) (lt : a < d) (first : Fresh (z.u h a j))
    (last : ∀ n, a < n → n ≤ d → ¬Fresh (z.u h n j)) : Live z h j a d := by
  obtain ⟨b,bd,fb,held,endb⟩ := epoch z h j d k sent
  by_cases lo : a < b
  · exact False.elim (last b lo (by omega) fb)
  by_cases hi : b < a
  · exact False.elim (endb a hi (by omega) first)
  have e : a = b := by omega
  subst b
  exact held

theorem notEarlier (z : Network) (h : Client) (j : Id) (a d : Nat) (k : BitVec 2)
    (live : Live z h j a d) (sent : Sent (z.x h d j) (z.u h d j) k)
    (n : Nat) (lo : a < n) (hi : n < d) (buf : Buffered (z.x h n j) k) :
    ¬Sent (z.x h n j) (z.u h n j) k := by
  intro other
  have tr := scheduled z h j
  have law (r : Nat) := once _ _ k (tr.legal r) (tr.run r)
  have advance (r : Nat) (l : n ≤ r) (u : r < d)
      (arrived : past (z.x h r j) k ∨ (Sent (z.x h r j) (z.u h r j) k ∧
        (z.x h r j).beat_q ≤ (z.x h r j).last_q)) :
      past (z.x h (r+1) j) k := by
    have active := live (r+1) (by omega) u
    rw [tr.clock] at active ⊢
    exact (law r).2 arrived active
  have after (r : Nat) (l : n+1 ≤ r) (u : r ≤ d) : past (z.x h r j) k := by
    induction l with
    | refl => exact advance n (Nat.le_refl _) hi (.inr ⟨other,buf.1.2.2.2.2⟩)
    | @step r hr ih => exact advance r (Nat.le_of_succ_le hr) u (.inl (ih (by omega)))
  exact (law d).1 (after d hi (Nat.le_refl _)) sent

-- For the first matching reply, an L2 hit must already have replied
-- on the next edge. On a miss, if the ID is still held then another
-- ID cannot produce the same tag. Therefore this clock releases it.
theorem first (z : Network) (x : Cache.Trace) (bus : z.ram = x.axi)
    (wire : Coupled z) (slave : Slave x)
    (h : Client) (j : Id) (t n : Nat) (lt : t < n)
    (fire : Fire (z.u h t j)) (ram : Cache.InRAM (x.c t).addr) (rd : (x.c t).mask = 0)
    (wait : ∀ k, t < k → k < n → (z.x h k j).state_q = 4 ∧ ¬Returned (z.u h k j))
    (got : Returned (z.u h n j)) (ok : AXI.Responses.resp_error (x.mux n) (x.port n) = false) :
    AXI.Responses.resp_data (x.mux n) (x.port n) = x.ram t (Cache.sector (x.c t).addr) := by
  have good := isolated z x bus wire slave
  have c := z.command h t j fire
  have reply := z.response h
  have back := wire.returned h
  rw [bus] at c reply back
  obtain ⟨valid,ready,tag⟩ := c
  change (x.port t).valid = true at valid
  change (x.port t).ready = true at ready
  change (x.port t).tag = j.setWidth 4 at tag
  have early (k : Nat) (lo : t < k) (hi : k < n)
      (v : AXI.Responses.resp_valid (x.mux k) (x.port k))
      (r : AXI.Responses.resp_tag (x.mux k) (x.port k) = (x.port t).tag) : False :=
    (wait k lo hi).2 (reply k j (wait k lo hi).1 v (r.trans tag))
  cases miss : (x.port t).mem_valid with
  | false =>
    have go := ready
    simp [(x.link t).ready] at go
    have v : (x.c t).valid = 1 := by simp [(x.link t).valid, valid, go.2]
    have hit : (Cache.ports (x.cache t) (x.c t)).memValid = 0 := by
      rw [(x.link t).mem, decide_eq_false_iff_not] at miss
      have off (b : BitVec 1) (no : ¬b = 1) : b = 0 := by bv_decide
      exact off _ miss
    obtain ⟨yes,rt,data,_⟩ := x.local_latest good t ram v rd hit
    have same : t+1 = n := by
      by_cases diff : t+1 < n
      · exact False.elim (early _ (by omega) diff yes rt)
      omega
    subst n
    exact data
  | true =>
    have push := (Cache.command (x.link t)).mpr (by simp [AXI.Responses.store, x.run, valid, ready, miss])
    let idx := AXI.Memory.slot (x.mem t) (x.i t)
    have sent : AXI.Memory.startID (x.mem t) (x.i t) idx := by simp [AXI.Memory.startID, idx, push]
    have held (k : Nat) (lo : t < k) (hi : k < n) :
        AXI.Memory.releaseID (x.mem k) (x.i k) idx = false := by
      induction k using Nat.strongRecOn with
      | ind k ih =>
        cases rel : AXI.Memory.releaseID (x.mem k) (x.i k) idx with
        | false => rfl
        | true =>
          obtain ⟨v,rt,_⟩ := x.retirement good t k idx lo sent
            (fun r l u => ih r u l (by omega)) rel
          exact False.elim (early _ lo hi v rt)
    have rel : AXI.Memory.releaseID (x.mem n) (x.i n) idx = true := by
      cases eq : AXI.Memory.releaseID (x.mem n) (x.i n) idx with
      | true => rfl
      | false =>
        have none (k : Nat) (l : t < k) (u : k < n+1) :
            AXI.Memory.releaseID (x.mem k) (x.i k) idx = false := by
          by_cases same : k = n
          · subst k; exact eq
          exact held k l (by omega)
        obtain ⟨v,r⟩ := back n j got
        exact False.elim (no_early_response z x bus wire t (n+1) idx (by omega) sent none n lt
          (by omega) v (r.trans tag.symm))
    exact (x.miss_latest good t n idx lt sent held rel rd).2.2 ok

theorem observed (z : Network) (x : Cache.Trace) (bus : z.ram = x.axi)
    (wire : Coupled z) (slave : Slave x) (h : Client) (j : Id)
    (a d : Nat) (k : BitVec 2) (order : a < d)
    (req : ReadRequest (z.u h a j) k)
    (ram : Cache.InRAM ((z.u h a j).addr + (k.setWidth 32 <<< 4)))
    (live : Live z h j a d) (sent : Sent (z.x h d j) (z.u h d j) k)
    (ok : (z.x h d j).denied_q = 0) :
    ∃ t n, a < t ∧ t < n ∧ n < d ∧ Fire (z.u h t j) ∧
      (z.x h t j).beat_q = k ∧ Returned (z.u h n j) ∧
      (∀ i, t < i → i < n → ¬Returned (z.u h i j)) ∧
      delivered (z.x h d j) (z.result d j k) =
        x.ram t (Cache.sector ((z.u h a j).addr + (k.setWidth 32 <<< 4))) := by
  let base := (z.u h a j).addr
  have tr := scheduled z h j
  have done := (tr.legal d).2.2.1 sent.1.1
  let seek (m : Nat) := Seek (z.x h m j) base k
  let issue (m : Nat) := Fire (z.u h m j) ∧ (z.x h m j).beat_q = k
  have law (m : Nat) := seek_step _ _ base k (tr.legal m) (tr.run m)
  have initial : seek (a+1) := by
    unfold seek
    rw [tr.clock]
    exact (law a).1 req
  have advance (m : Nat) (_ : a+1 ≤ m) (_ : m < d) (p : seek m) (no : ¬(seek m ∧ issue m)) :
      seek (m+1) := by
    unfold seek
    rw [tr.clock]
    exact ((law m).2 p).2 (fun ⟨v,ready,sel,beat⟩ => no ⟨p,⟨v,ready,sel⟩,beat⟩)
  have finish : ¬seek d := by
    intro p
    rcases p.2.2.2.2.2.2.2 with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩ <;> rw [e] at done <;> contradiction
  obtain ⟨t,lo,hi,s,fire,beat⟩ := event_before order seek (fun m => seek m ∧ issue m)
    initial advance finish
  obtain ⟨addr,ev,wr,op,resp,okBeat,_⟩ := s
  have loc := z.address h t j fire
  rw [bus] at loc
  have location := (x.link t).addr.trans (loc.trans (beat_address _).symm)
  rw [beat_address,addr,beat] at location
  have target : Cache.InRAM (x.c t).addr := by rw [location]; exact ram
  have rd : (x.c t).mask = 0 := by
    have a := (z.out h t j fire).2.1
    rw [bus] at a
    have mask (s : Slot) (c : Beat × BitVec 16) (r : s.write_op_q = 0) :
        (outgoing s c).2.2.1 = 0 := by unfold outgoing sectorHW; bv_decide
    exact (x.link t).mask.trans (a.trans (mask _ _ wr))
  have step (n : Nat) := buffer_step _ _ k (tr.legal n) (tr.run n)
  let waiting (m : Nat) := Pending (z.x h m j) k ∧
    ∀ i, t < i → i < m → (z.x h i j).state_q = 4 ∧ ¬Returned (z.u h i j)
  have start : waiting (t+1) := by
    refine ⟨?_,fun _ _ _ => by omega⟩
    rw [tr.clock,← beat]
    exact (step t).1 ⟨ev,wr,op,resp,okBeat⟩ fire
  have skip (m : Nat) (_ : t+1 ≤ m) (_ : m < d) (p : waiting m)
      (no : ¬(waiting m ∧ Returned (z.u h m j))) : waiting (m+1) := by
    have stall : ¬Returned (z.u h m j) := fun e => no ⟨p,e⟩
    refine ⟨?_,?_⟩
    · rw [tr.clock]
      exact ((step m).2.1 p.1).1 stall
    · intro r l u
      by_cases eq : r = m
      · subst r; exact ⟨p.1.2.2,stall⟩
      exact p.2 r l (by omega)
  have stop : ¬waiting d := by
    intro p
    rw [p.1.2.2] at done
    contradiction
  obtain ⟨n,gt,nd,wait,reply⟩ := event_before hi waiting (fun m => waiting m ∧ Returned (z.u h m j))
    start skip stop
  have pending := wait.1
  have captured := ((step n).2.1 pending).2 reply
  rw [← tr.clock] at captured
  let P (m : Nat) := Buffered (z.x h m j) k ∧
    ((z.x h m j).denied_q = 0 → z.result m j k = x.ram t (Cache.sector (x.c t).addr))
  have fresh : P (n+1) := by
    refine ⟨captured.1,fun clean => ?_⟩
    have yes := captured.2 clean
    rw [z.error h n j,bus] at yes
    have err : AXI.Responses.resp_error (x.mux n) (x.port n) = false := by
      have off (b : Bool) (h : BitVec.ofBool b = 0) : b = false := by cases b <;> simp_all
      exact off _ yes
    have data := first z x bus wire slave h j t n gt fire target rd wait.2 reply err
    have store := z.resultClock h n j k
    rw [bus] at store
    change _ = saved _ _ _ (AXI.Responses.resp_data (x.mux n) (x.port n)) _ at store
    rw [store, saved, if_pos ⟨pending.2.2,pending.2.1⟩, (sector_io _ _ _ _ _ 1).1,
      if_pos ⟨reply.1,reply.2,pending.1.2.1⟩,data]
  have stable (m : Nat) (lower : n+1 ≤ m) (upper : m ≤ d) : P m := by
    induction lower with
    | refl => exact fresh
    | @step r above ih =>
      have old := ih (by omega)
      obtain ⟨_,different,next⟩ := (step r).2.2 old.1
      have good := next (notEarlier _ _ _ _ _ _ live sent r (Nat.lt_trans lo (Nat.lt_trans gt above)) upper old.1)
      rw [← tr.clock] at good
      refine ⟨good.1,fun clear => ?_⟩
      rw [z.resultClock h r j k,saved,if_neg (fun eq => different eq.1 eq.2)]
      exact old.2 (good.2 clear)
  have p := stable d nd (Nat.le_refl _)
  refine ⟨t,n,lo,gt,nd,fire,beat,reply,fun i l u => (wait.2 i l u).2,?_⟩
  rw [delivered, (sector_io _ _ 0 0 0 1).2.2.2.2.1, if_pos ⟨p.1.1.2.2.2.1,ok⟩]
  rw [← location]
  exact p.2 ok

end SailBridge.BoomRefill
