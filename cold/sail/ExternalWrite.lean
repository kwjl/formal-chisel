import ExternalRead

/-! Relate a backing update to the accepted AW and independent W transfers
of its own ID epoch. W has no external ID, so follow the RTL write cursor. -/
namespace SailBridge.External
open NativeSystem AXI AXI.Memory FabricRTL
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

def firstW (x : Cache.Trace) (n : Nat) :=
  io_w_valid (x.mem n) (x.i n) ∧ (x.i n).io_w_ready ∧ (x.mem n).second = false

theorem firstBeat (x : Cache.Trace) (t : Nat) (second : (x.mem t).second) :
    io_w_valid (x.mem t) (x.i t) ∧
    ∃ l < t, firstW x l ∧
      ∀ r, l ≤ r → r ≤ t → w (x.mem r) (x.i r) = w (x.mem t) (x.i t) ∧
        io_w_valid (x.mem r) (x.i r) := by
  induction t with
  | zero =>
    obtain ⟨s,i,r,init⟩ := x.memInit
    simp [init,step_second,r] at second
  | succ t ih =>
    have flip := (cursors (x.mem t) _ (x.running t)).2.2.2
    rw [x.memStep,flip] at second
    have old : io_w_valid (x.mem t) (x.i t) := by
      split at second
      · rename_i h
        exact (Bool.and_eq_true_iff.mp h).1
      exact (ih second).1
    have still : popW (x.mem t) (x.i t) = false := by
      split at second
      · simp [popW,show (x.mem t).second = false by simpa using second]
      rename_i h
      simp [popW,Bool.eq_false_iff.mpr h]
    have pair := write_pair (x.i t) (x.i (t+1)) (x.memReached t) old (x.running _) still
    dsimp only at pair
    rw [← x.memStep] at pair
    obtain ⟨new,eq,_⟩ := pair
    refine ⟨new,?_⟩
    split at second
    · rename_i h
      refine ⟨t,by omega,⟨old,(Bool.and_eq_true_iff.mp h).2,by simpa using second⟩,?_⟩
      intro r lo hi
      rcases show r = t ∨ r = t+1 by omega with e|e
      · subst r; exact ⟨eq.symm,old⟩
      subst r; exact ⟨rfl,new⟩
    obtain ⟨_,l,lt,first,span⟩ := ih second
    refine ⟨l,by omega,first,?_⟩
    intro r lo hi
    by_cases e : r = t+1
    · subst r; exact ⟨rfl,new⟩
    obtain ⟨id,valid⟩ := span r lo (by omega)
    exact ⟨id.trans eq.symm,valid⟩

theorem mark (x : Cache.Trace) {a t : Nat} {j : ID} (go : startID (x.mem a) (x.i a) j)
    (lt : a < t) (d : Bool)
    (done : testBit (if d then (x.mem t).data_sent else (x.mem t).addr_sent) j) :
    ∃ n, a < n ∧ n < t ∧ marked (x.mem n) (x.i n) d j := by
  induction lt with
  | refl =>
    have step := marks_step (x.mem a) _ j d (x.running a)
    dsimp only at step
    rw [← x.memStep] at step
    rw [step] at done
    have head := selected_heads (x.i a) (reachable_rings (x.memReached a))
    have free := allocate_guard _ _ _ go
    have stop {k : ID} {wr data} (h : Memory.Pending (x.mem a) wr data k) (id : j = k) : False := by
      rw [id,h.live] at free; contradiction
    cases d
    · simp [marked,go,popR,popA] at done
      rcases done with r|w
      · exact False.elim (stop (head.1 r.1.1) r.2)
      exact False.elim (stop (head.2.1 w.1.1) w.2)
    simp [marked,go,popW] at done
    exact False.elim (stop (head.2.2 done.1.1.1) done.2)
  | @step n lo ih =>
    have step := marks_step (x.mem n) _ j d (x.running n)
    dsimp only at step
    rw [← x.memStep] at step
    rw [step] at done
    rcases Bool.or_eq_true_iff.mp done with hit|wait
    · exact ⟨n,lo,by omega,hit⟩
    obtain ⟨m,l,h,yes⟩ := ih (Bool.and_eq_true_iff.mp wait).2
    exact ⟨m,l,by omega,yes⟩

theorem retained (x : Cache.Trace) {a t : Nat} {j : ID}
    (_lt : a < t) (go : startID (x.mem a) (x.i a) j)
    (keep : ∀ n, a < n → n < t → releaseID (x.mem n) (x.i n) j = false)
    (n : Nat) (lo : a < n) (hi : n ≤ t) :
    (x.mem n).sector j = (x.mem t).sector j ∧
    (x.mem n).payload j = (x.mem t).payload j ∧
    (x.mem n).mask j = (x.mem t).mask j ∧
    testBit (x.mem n).writing j = testBit (x.mem t).writing j := by
  have hist := x.held j n t hi (fun m l u => keep m (by omega) u)
  have live := (driven x lo go (fun m l u => keep _ l (by omega))).1
  obtain ⟨addr,data,mask⟩ := stable_payload hist live
  refine ⟨addr.symm,data.symm,mask.symm,?_⟩
  clear addr data mask _lt hist
  induction hi with
  | refl => rfl
  | @step r le ih =>
    change n ≤ r at le
    have active := (driven x (show a < r by omega) go (fun m l u => keep _ l (by omega))).1
    rw [x.memStep,writing_step _ _ _ (x.running r),no_reuse _ _ _ active,if_neg (by decide)]
    exact ih (fun m l u => keep _ l (by omega))

def payload (x : Cache.Trace) (n : Nat) := io_w_bits_data (x.mem n) (x.i n)
def enables (x : Cache.Trace) (n : Nat) := io_w_bits_strb (x.mem n) (x.i n)

theorem busWrite (x : Cache.Trace) (t : Nat) (j : ID) (commit : takeB (x.mem t) (x.i t) j) :
    ∃ a p l h, startID (x.mem a) (x.i a) j ∧ a < p ∧ p < t ∧ a < l ∧ l < h ∧ h < t ∧
      popA (x.mem p) (x.i p) ∧ io_aw_bits_id (x.mem p) (x.i p) = j.setWidth 4 ∧
      io_aw_bits_addr (x.mem p) (x.i p) = ((x.mem t).sector j ++ 0#4) ∧
      firstW x l ∧ popW (x.mem h) (x.i h) ∧
      (payload x h ++ payload x l : BitVec 128) = (x.mem t).payload j ∧
      (enables x h ++ enables x l : BitVec 16) = (x.mem t).mask j := by
  obtain ⟨_,live,wr,addr,data,_⟩ := write_guard _ _ _ commit
  obtain ⟨a,lt,go,keep⟩ := x.origin t j live
  obtain ⟨p,ap,pt,awHit⟩ := mark x go lt false addr
  obtain ⟨h,ah,ht,wHit⟩ := mark x go lt true data
  have stable := retained x lt go keep
  have aw : popA (x.mem p) (x.i p) ∧ j = aw (x.mem p) (x.i p) := by
    simp [marked] at awHit
    rcases awHit with ar|aw
    · have bad := (selected_heads (x.i p) (reachable_rings (x.memReached p))).1
        (Bool.and_eq_true_iff.mp ar.1).1
      have c := bad.kind
      rw [← ar.2,(stable p ap (Nat.le_of_lt pt)).2.2.2,wr] at c
      contradiction
    exact aw
  simp [marked] at wHit
  have high := (Bool.and_eq_true_iff.mp wHit.1).2
  obtain ⟨_,l,lh,first,span⟩ := firstBeat x h high
  have al : a < l := by
    apply Nat.lt_of_not_le; intro bad
    obtain ⟨who,valid⟩ := span a (by omega) (by omega)
    have owned := ((selected_heads (x.i a) (reachable_rings (x.memReached a))).2.2 valid).live
    rw [who,← wHit.2,allocate_guard _ _ _ go] at owned
    contradiction
  refine ⟨a,p,l,h,go,ap,pt,al,lh,ht,aw.1,?_,?_,first,wHit.1,?_⟩
  · rw [io_aw_bits_id,← aw.2]
  · rw [io_aw_bits_addr,← aw.2,(stable p ap (Nat.le_of_lt pt)).1]
  have low := (span l (Nat.le_refl _) (Nat.le_of_lt lh)).1.trans wHit.2.symm
  have lq := stable l al (by omega)
  have hq := stable h ah (Nat.le_of_lt ht)
  simp only [payload,enables,io_w_bits_data,io_w_bits_strb,high,first.2.2,low,← wHit.2,
    ↓reduceIte,Bool.false_eq_true,lq.2.1,lq.2.2.1,hq.2.1,hq.2.2.1]
  bv_decide

-- A sector change is explained entirely by the external pins.
theorem written (x : Cache.Trace) (t : Nat) (k : Key)
    (changed : backing x (t+1) k ≠ backing x t k) :
    ∃ p l h, p < t ∧ l < h ∧ h < t ∧ popA (x.mem p) (x.i p) ∧
      (x.i t).io_b_valid ∧ (x.i t).io_b_bits_id = io_aw_bits_id (x.mem p) (x.i p) ∧
      io_aw_bits_addr (x.mem p) (x.i p) = (k ++ 0#4) ∧
      firstW x l ∧ popW (x.mem h) (x.i h) ∧
      backing x (t+1) k = Cache.merge (backing x t k)
        (payload x h ++ payload x l) (enables x h ++ enables x l) := by
  obtain ⟨j,d,commit,step⟩ := (flush x t k).resolve_left changed
  obtain ⟨_,p,l,h,_,_,pt,_,lh,ht,aw,id,addr,lo,hi,data,mask⟩ := busWrite x t j commit
  refine ⟨p,l,h,pt,lh,ht,aw,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp commit).1).1,
    (write_guard _ _ _ commit).1.trans id.symm,?_,lo,hi,?_⟩
  · rw [addr,d.2.2.2]
  rw [data,mask]
  exact step

end SailBridge.External
