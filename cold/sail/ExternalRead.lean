import External

/-! An executable two-beat response engine. Each AR edge samples
the physical image and reserves an independent response buffer.
Any occupied ID can supply the next beat, or the port may idle. -/
namespace SailBridge.External
open NativeSystem AXI AXI.Memory FabricRTL
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

structure Block where
  data : Beat
  upper : Bool

def advance : Option Block → Option Block
  | some ⟨v,false⟩ => some ⟨v,true⟩
  | _ => none

def accept (s : AXI.Memory.State) (i : AXI.Memory.Inputs) (j : ID) :=
  popR s i && (j == ar s i)

def bank (x : Cache.Trace) : Nat → ID → Option Block
  | 0 => fun _ => none
  | t+1 =>
    let s := x.mem t
    let i := x.i t
    fun j =>
      if accept s i j then some ⟨backing x t (Cache.sector (io_ar_bits_addr s i)),false⟩
      else if takeR s i j then advance (bank x t j)
      else bank x t j

def word (v : Beat) (hi : Bool) :=
  if hi then v.extractLsb' 64 64 else v.extractLsb' 0 64

structure R where
  valid : Bool := false
  id : BitVec 4 := 0
  last : Bool := false
  data : BitVec 64 := 0
  resp : BitVec 2 := 0

def respond (q : ID → Option Block) (schedule : Option ID) : R :=
  match schedule with
  | none => {}
  | some j =>
    match q j with
    | none => {}
    | some p => ⟨true,j.setWidth 4,p.upper,word p.data p.upper,0⟩

def pins (i : AXI.Memory.Inputs) : R :=
  ⟨i.io_r_valid,i.io_r_bits_id,i.io_r_bits_last,i.io_r_bits_data,i.io_r_bits_resp⟩

-- The host may select any of the eight IDs, including no ID.
def Wired (x : Cache.Trace) (schedule : Nat → Option ID) :=
  ∀ t, pins (x.i t) = respond (bank x t) (schedule t)

theorem serve {x : Cache.Trace} {schedule : Nat → Option ID} (wire : Wired x schedule)
    {j : ID} {t : Nat} {v : Beat} {hi : Bool}
    (read : takeR (x.mem t) (x.i t) j) (p : bank x t j = some ⟨v,hi⟩) :
    (x.i t).io_r_bits_last = hi ∧ (x.i t).io_r_bits_resp.getLsbD 1 = false ∧
    (x.i t).io_r_bits_data = word v hi := by
  have h := wire t
  have valid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp read).1).1
  have id := (read_guard _ _ _ read).1
  simp only [pins,valid,id,respond] at h
  split at h
  · exact Bool.noConfusion (congrArg R.valid h)
  rename_i k _
  split at h
  · exact Bool.noConfusion (congrArg R.valid h)
  rename_i b m
  simp only [R.mk.injEq] at h
  have same : j = k := by
    have index := h.2.1
    unfold ID at *
    bv_decide
  subst k
  rw [p] at m
  cases m
  exact ⟨h.2.2.1,by rw [h.2.2.2.2]; rfl,h.2.2.2.1⟩

def quiet (x : Cache.Trace) (j : ID) (a n : Nat) :=
  ∀ t, a < t → t < n → takeR (x.mem t) (x.i t) j = false

def low (x : Cache.Trace) (v : Beat) (j : ID) (a l : Nat) :=
  a < l ∧ quiet x j a l ∧ takeR (x.mem l) (x.i l) j ∧
  (x.i l).io_r_bits_last = false ∧ (x.i l).io_r_bits_resp.getLsbD 1 = false ∧
  (x.i l).io_r_bits_data = word v false

def pair (x : Cache.Trace) (v : Beat) (j : ID) (a n : Nat) :=
  ∃ l h, a < l ∧ l < h ∧ h < n ∧ quiet x j a l ∧
        takeR (x.mem l) (x.i l) j ∧ (x.i l).io_r_bits_last = false ∧
        (x.i l).io_r_bits_resp.getLsbD 1 = false ∧ quiet x j l h ∧
        takeR (x.mem h) (x.i h) j ∧ (x.i h).io_r_bits_last ∧
        (x.i h).io_r_bits_resp.getLsbD 1 = false ∧
        ((x.i h).io_r_bits_data ++ (x.i l).io_r_bits_data : BitVec 128) = v

def phase (x : Cache.Trace) (v : Beat) (j : ID) (a n : Nat) :=
  pair x v j a n ∨
  (testBit (x.mem n).done j = false ∧
   ((testBit (x.mem n).addr_sent j = false ∧ quiet x j a n) ∨
    (testBit (x.mem n).addr_sent j ∧
     ((bank x n j = some ⟨v,false⟩ ∧ quiet x j a n) ∨
      (bank x n j = some ⟨v,true⟩ ∧ ∃ l < n, low x v j a l ∧ quiet x j l n)))))

theorem waitMore {x : Cache.Trace} {j : ID} {a n : Nat} (h : quiet x j a n)
    (no : takeR (x.mem n) (x.i n) j = false) : quiet x j a (n+1) := by
  intro r lo hi
  by_cases e : r = n
  · subst r; exact no
  exact h r lo (by omega)

theorem sent (x : Cache.Trace) (n : Nat) (j : ID)
    (live : testBit (x.mem n).live j) (rd : testBit (x.mem n).writing j = false) :
    testBit (x.mem (n+1)).addr_sent j =
      (accept (x.mem n) (x.i n) j || testBit (x.mem n).addr_sent j) ∧
    (accept (x.mem n) (x.i n) j → testBit (x.mem n).addr_sent j = false) := by
  have heads := selected_heads (x.i n) (reachable_rings (x.memReached n))
  have awNo : (popA (x.mem n) (x.i n) && (j == aw (x.mem n) (x.i n))) = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    simp [popA] at bad
    have h := (heads.2.1 bad.1.1).kind
    rw [← bad.2,rd] at h
    contradiction
  constructor
  · have next := marks_step (x.mem n) _ j false (x.running n)
    simp only [marked,awNo,Bool.or_false,no_reuse _ (x.i n) _ live] at next
    rw [x.memStep]
    simpa [accept] using next
  · intro h
    simp [accept,popR] at h
    rw [h.2]
    exact (heads.1 h.1.1).unsent

theorem nextPhase (x : Cache.Trace) {schedule : Nat → Option ID} (wire : Wired x schedule)
    {v : Beat} {j : ID} {a n : Nat} (lt : a < n) (prev : phase x v j a n)
    (live : testBit (x.mem n).live j) (rd : testBit (x.mem n).writing j = false)
    (value : accept (x.mem n) (x.i n) j →
      backing x n (Cache.sector (io_ar_bits_addr (x.mem n) (x.i n))) = v) :
    phase x v j a (n+1) := by
  rcases prev with ⟨l,h,al,lh,hn,r⟩|⟨d,state⟩
  · exact .inl ⟨l,h,al,lh,by omega,r⟩
  obtain ⟨next,unique⟩ := sent x n j live rd
  have nb : takeB (x.mem n) (x.i n) j = false :=
    Bool.eq_false_iff.mpr fun b => Bool.noConfusion (rd.symm.trans (write_guard _ _ _ b).2.2.1)
  have step (stop : (takeR (x.mem n) (x.i n) j && (x.i n).io_r_bits_last) = false) :
      testBit (x.mem (n+1)).done j = false := by
    rw [x.memStep,done_step _ _ _ (x.running n),nb,d,stop]
    simp
  rcases state with ⟨no,w⟩|⟨yes,state⟩
  · have stall : takeR (x.mem n) (x.i n) j = false :=
      Bool.eq_false_iff.mpr fun r => Bool.noConfusion (no.symm.trans (read_guard _ _ _ r).2.2.2.1)
    refine .inr ⟨step (by simp [stall]),?_⟩
    cases go : accept (x.mem n) (x.i n) j with
    | false => exact .inl ⟨by simp [next,go,no],waitMore w stall⟩
    | true =>
      refine .inr ⟨by simp [next,go],.inl ⟨?_,waitMore w stall⟩⟩
      rw [bank]
      simp [go,value go]
  have hold : accept (x.mem n) (x.i n) j = false :=
    Bool.eq_false_iff.mpr fun r => Bool.noConfusion ((unique r).symm.trans yes)
  have issued : testBit (x.mem (n+1)).addr_sent j := by simp [next,yes]
  cases take : takeR (x.mem n) (x.i n) j with
  | false =>
    have same : bank x (n+1) j = bank x n j := by rw [bank]; simp [hold,take]
    refine .inr ⟨step (by simp [take]),.inr ⟨issued,?_⟩⟩
    rw [same]
    rcases state with ⟨p,w⟩|⟨p,l,ln,old,w⟩
    · exact .inl ⟨p,waitMore w take⟩
    exact .inr ⟨p,l,by omega,old,waitMore w take⟩
  | true =>
    rcases state with ⟨p,w⟩|⟨p,l,ln,old,w⟩
    · obtain ⟨last,ok,data⟩ := serve wire take p
      refine .inr ⟨step (by simp [last]),.inr ⟨issued,.inr ⟨?_,n,by omega,
        ⟨lt,w,take,last,ok,data⟩,by intro r l h; omega⟩⟩⟩
      rw [bank]
      simp [hold,take,p,advance]
    obtain ⟨last,ok,data⟩ := serve wire take p
    obtain ⟨al,first,fire,cont,rl,lo⟩ := old
    refine .inl ⟨l,n,al,ln,by omega,first,fire,cont,rl,w,take,last,ok,?_⟩
    rw [data,lo]
    have join (z : BitVec 128) : (word z true ++ word z false : BitVec 128) = z := by
      simp only [word,↓reduceIte,Bool.false_eq_true]; bv_decide
    exact join v

-- Induct until release, keeping the external and manager memories
-- equal for this read. Other sectors can change on every cycle.
theorem readEpoch (z : Network) (x : Cache.Trace) (bus : z.ram = x.axi) (wire : Coupled z)
    {schedule : Nat → Option ID} (dev : Wired x schedule)
    (a t : Nat) (j : ID) (lt : a < t) (go : startID (x.mem a) (x.i a) j)
    (keep : ∀ n, a < n → n < t → releaseID (x.mem n) (x.i n) j = false)
    (read : (x.i a).io_wmask = 0) :
    let k := Cache.sector (x.i a).io_address
    testBit (x.mem t).writing j = false ∧ (∀ l, ¬dirty (x.mem t) k l) ∧
      x.ram t k = x.ram a k ∧ phase x (x.ram a k) j a t := by
  let k := Cache.sector (x.i a).io_address
  dsimp only
  induction lt with
  | refl =>
    have issue : incoming x a k := ⟨(Bool.and_eq_true_iff.mp go).1,rfl⟩
    have first := queued_new (reachable_rings (x.memReached a)) (reachable_safe (x.memReached a))
      (x.running a) false false issue.1 (by rw [read]; rfl)
    rw [← x.memStep] at first
    have slotEq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp go).2
    rw [← slotEq] at first
    refine ⟨first.kind,?_,?_,.inr ⟨first.waiting,.inl ⟨first.unsent,?_⟩⟩⟩
    · intro l q
      rcases (dirtyNext x a k l).mp q with new|⟨old,_⟩
      · exact new.2.1 read
      exact free z x bus wire issue l old.1 old.2.2.2
    · rw [x.ramStep,Cache.commit,if_neg]
      exact fun h => ((Cache.accepted_write (x.link a)).mp h.1).2 read
    intro n lo hi; omega
  | @step n an ih =>
    have prior : ∀ m, a < m → m < n → releaseID (x.mem m) (x.i m) j = false :=
      fun m lo hi => keep m lo (by omega)
    obtain ⟨rd,clear,equal,stage⟩ := ih prior
    obtain ⟨live,loc,_⟩ := driven x an go prior
    have idle : ¬incoming x n k := fun c => free z x bus wire c j live loc
    refine ⟨?_,?_,?_,nextPhase x dev an stage live rd ?_⟩
    · rw [x.memStep,writing_step _ _ _ (x.running n),no_reuse _ _ _ live,if_neg (by decide)]
      exact rd
    · intro l q
      rcases (dirtyNext x n k l).mp q with new|⟨old,_⟩
      · exact idle ⟨(Bool.and_eq_true_iff.mp new.1).1,new.2.2⟩
      exact clear l old
    · rw [x.ramStep,Cache.commit,if_neg _]
      · exact equal
      intro h
      have same := h.2
      rw [(x.link n).addr,← (x.link n).address] at same
      exact idle ⟨((Cache.accepted_write (x.link n)).mp h.1).1,same.symm⟩
    intro yes
    have key : Cache.sector (io_ar_bits_addr (x.mem n) (x.i n)) = k := by
      have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp yes).2
      rw [io_ar_bits_addr,← eq,loc]
      have ext (y : BitVec 28) : Cache.sector (y ++ 0#4) = y := by
        unfold Cache.sector; bv_decide
      exact ext _
    rw [key,(balanced z x bus wire n k).clear clear]
    exact equal

theorem slave (z : Network) (x : Cache.Trace) (bus : z.ram = x.axi) (wire : Coupled z)
    {schedule : Nat → Option ID} (dev : Wired x schedule) : Slave x := by
  intro a t j lt go keep rel _ read
  have final := release_guard _ _ _ (reachable_safe (x.memReached t)) rel
  rcases (readEpoch z x bus wire dev a t j lt go keep read).2.2.2 with ok|⟨pending,_⟩
  · exact ok
  rw [final] at pending
  contradiction

theorem compliant (z : Network) (x : Cache.Trace) (bus : z.ram = x.axi) (wire : Coupled z)
    {schedule : Nat → Option ID} (dev : Wired x schedule) : x.ResponsesOK :=
  isolated z x bus wire (slave z x bus wire dev)

open LeanRV64D BoomFresh BoomRefill in
theorem install (sys : System) (wire : Coupled sys.net)
    {schedule : Nat → Option ID} (dev : Wired sys.l2 schedule)
    (l : Line) (lo : l.addr.extractLsb' 32 8 = 0)
    (data : Refill.K → Beat) (r : Request sys l data) (f : Fill l data)
    (s : SailBridge.State) (initial : Mirrors s (BoomRefill.key l) (sys.l2.ram 0 (BoomRefill.key l))) :
    ∃ t n, BoomRefill.Match sys l data r f s t n :=
  fromManager sys wire (slave sys.net sys.l2 rfl wire dev) l lo data r f s initial

end SailBridge.External
