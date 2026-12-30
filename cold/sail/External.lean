import BoomRefillPath

/-! Physical memory carries an update on an accepted B response. The
manager's reference image instead updates at allocation. Show equivalent
read results by tracking outstanding updates separately at every sector. -/
namespace SailBridge.External
open NativeSystem AXI AXI.Memory FabricRTL
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

abbrev Key := BitVec 28
abbrev Beat := BitVec 128

def incoming (x : Cache.Trace) (t : Nat) (k : Key) :=
  push (x.mem t) (x.i t) ∧ Cache.sector (x.i t).io_address = k

def issued (x : Cache.Trace) (t : Nat) (k : Key) (j : ID) :=
  startID (x.mem t) (x.i t) j ∧ (x.i t).io_wmask ≠ 0 ∧ Cache.sector (x.i t).io_address = k

def dirty (s : AXI.Memory.State) (k : Key) (j : ID) :=
  testBit s.live j ∧ testBit s.writing j ∧ testBit s.done j = false ∧ s.sector j = k

def applyWrite (s : AXI.Memory.State) (j : ID) (v : Beat) :=
  Cache.merge v (s.payload j) (s.mask j)

-- The physical RAM needs no clocks or values from x.ram after reset.
def backing (x : Cache.Trace) : Nat → Cache.RAM
  | 0 => x.ram 0
  | t+1 =>
    let s := x.mem t
    let i := x.i t
    let j := b s i
    fun k => if takeB s i j ∧ s.sector j = k
      then applyWrite s j (backing x t k) else backing x t k

theorem driven (x : Cache.Trace) {a t : Nat} {j : ID} (lt : a < t)
    (go : startID (x.mem a) (x.i a) j)
    (keep : ∀ n, a < n → n < t → releaseID (x.mem n) (x.i n) j = false) :
    testBit (x.mem t).live j ∧ (x.mem t).sector j = Cache.sector (x.i a).io_address ∧
    ((x.i a).io_wmask ≠ 0 → (x.mem t).payload j = (x.i a).io_wdata ∧ (x.mem t).mask j = (x.i a).io_wmask) := by
  have path := x.held j (a+1) t lt keep
  rw [x.memStep] at path
  have live := (tag_captured _ _ _ (reachable_safe (x.memReached a)) (x.running a) go).1
  obtain ⟨sx,px,mx⟩ := stable_payload path live
  refine ⟨(stable_tag path live).1,?_⟩
  rw [sx,px,mx]
  simp [startID] at go
  constructor
  · simp [step_sector,putMem,go.1,go.2,x.running,Cache.sector]
  intro write
  change (x.i a).io_wmask ≠ 0#16 at write
  simp [step_payload,step_mask,putMem,go.1,go.2,x.running,write]

theorem free (z : Network) (x : Cache.Trace) (bus : z.ram = x.axi) (wire : Coupled z)
    {t : Nat} {k : Key} (go : incoming x t k) (j : ID) :
    testBit (x.mem t).live j → (x.mem t).sector j ≠ k := by
  intro live eq
  obtain ⟨a,lt,start,keep⟩ := x.origin t j live
  have loc := (driven x lt start keep).2.1
  have fire := (Cache.command (x.link t)).mp go.1
  simp [AXI.Responses.store] at fire
  have apart := (noninterference z x bus wire a t j lt start keep fire.1.1.2 fire.1.2).2
  have same := go.2.trans (eq.symm.trans loc)
  rw [(x.link t).address,(x.link a).address] at same
  apply apart
  unfold Cache.sector at same
  unfold line
  bv_decide

theorem fields (x : Cache.Trace) (t : Nat) (j : ID)
    (live : testBit (x.mem t).live j) (hold : releaseID (x.mem t) (x.i t) j = false) :
    (x.mem (t+1)).sector j = (x.mem t).sector j ∧
    (x.mem (t+1)).payload j = (x.mem t).payload j ∧
    (x.mem (t+1)).mask j = (x.mem t).mask j := by
  rw [x.memStep]
  exact stable_payload (.next _ _ _ (.refl _) (x.running t) hold) live

theorem dirtyNext (x : Cache.Trace) (t : Nat) (k : Key) (j : ID) :
    dirty (x.mem (t+1)) k j ↔ issued x t k j ∨
      (dirty (x.mem t) k j ∧ takeB (x.mem t) (x.i t) j = false) := by
  have hs := reachable_safe (x.memReached t)
  have change := x.running t
  have new := x.memStep t
  cases alloc : startID (x.mem t) (x.i t) j with
  | true =>
    have av := allocate_guard _ _ _ alloc
    have fresh := driven x (Nat.lt_succ_self t) alloc (by intros; omega)
    have done : testBit (x.mem t).done j = false := by
      exact Bool.eq_false_iff.mpr fun d => Bool.noConfusion (av.symm.trans (hs.owned j d))
    have nb : takeB (x.mem t) (x.i t) j = false :=
      Bool.eq_false_iff.mpr fun b => Bool.noConfusion (av.symm.trans (write_guard _ _ _ b).2.1)
    have nr : takeR (x.mem t) (x.i t) j = false :=
      Bool.eq_false_iff.mpr fun r => Bool.noConfusion (av.symm.trans (read_guard _ _ _ r).2.1)
    simp only [dirty,issued,fresh.1,fresh.2.1]
    simp [new,done_step _ _ _ change,writing_step _ _ _ change,
      alloc,av,nb,nr,done, show releaseID (x.mem t) (x.i t) j = false from
        Bool.eq_false_iff.mpr fun e => Bool.noConfusion (done.symm.trans (release_guard _ _ _ hs e))]
  | false =>
    by_cases ready : testBit (x.mem t).live j ∧ testBit (x.mem t).writing j ∧
        testBit (x.mem t).done j = false
    · have no := not_released (i := x.i t) hs ready.2.2
      have nr : takeR (x.mem t) (x.i t) j = false := by
        apply Bool.eq_false_iff.mpr
        intro e
        have bad := (read_guard _ _ _ e).2.2.1
        simp [ready.2.1] at bad
      have same := (fields x t j ready.1 no).1
      simp only [dirty,issued,same]
      simp [new,live_step _ _ _ change,done_step _ _ _ change,writing_step _ _ _ change,
        ready.1,ready.2.1,ready.2.2,alloc,nr,no,and_comm]
    · simp only [dirty,issued,new,live_step _ _ _ change,done_step _ _ _ change,
        writing_step _ _ _ change,alloc]
      revert ready
      generalize testBit (x.mem t).live j = l
      generalize testBit (x.mem t).writing j = wr
      generalize testBit (x.mem t).done j = d
      cases l <;> cases wr <;> cases d <;> simp
      cases releaseID (x.mem t) (x.i t) j <;> simp

theorem flush (x : Cache.Trace) (t : Nat) (k : Key) :
    backing x (t+1) k = backing x t k ∨
    ∃ j, dirty (x.mem t) k j ∧ takeB (x.mem t) (x.i t) j ∧
      backing x (t+1) k = applyWrite (x.mem t) j (backing x t k) := by
  rw [backing]
  dsimp only
  split
  · rename_i ok
    obtain ⟨_,live,write,_,_,d⟩ := write_guard _ _ _ ok.1
    exact .inr ⟨_,⟨live,write,by simpa using d,ok.2⟩,ok.1,rfl⟩
  · exact .inl rfl

theorem pushed (x : Cache.Trace) (t : Nat) (k : Key) (j : ID) (go : issued x t k j) :
    x.ram (t+1) k = applyWrite (x.mem (t+1)) j (x.ram t k) := by
  have store := (Cache.accepted_write (x.link t)).mpr ⟨(Bool.and_eq_true_iff.mp go.1).1,go.2.1⟩
  have key : k = Cache.sector (x.c t).addr := by rw [(x.link t).addr,← (x.link t).address,go.2.2]
  obtain ⟨p,m⟩ := (driven x (Nat.lt_succ_self t) go.1 (by intros; omega)).2.2 go.2.1
  rw [x.ramStep,Cache.commit,if_pos ⟨store,key⟩,applyWrite,p,m,(x.link t).writeData,
    (x.link t).writeMask,(x.link t).mask]

structure Ledger (x : Cache.Trace) (t : Nat) (k : Key) : Prop where
  clear : (∀ j, ¬dirty (x.mem t) k j) → backing x t k = x.ram t k
  queued : ∀ j, dirty (x.mem t) k j →
    x.ram t k = applyWrite (x.mem t) j (backing x t k) ∧
      ∀ l, dirty (x.mem t) k l → l = j

theorem balanced (z : Network) (x : Cache.Trace) (bus : z.ram = x.axi) (wire : Coupled z)
    (t : Nat) (k : Key) : Ledger x t k := by
  induction t with
  | zero =>
    refine ⟨fun _ => rfl,?_⟩
    obtain ⟨m,i,rst,init⟩ := x.memInit
    simp [dirty,init,step_live,rst,putBit,testBit]
  | succ t ih =>
    by_cases write : ∃ j, issued x t k j
    · obtain ⟨j,yes⟩ := write
      have go : incoming x t k := ⟨(Bool.and_eq_true_iff.mp yes.1).1,yes.2.2⟩
      have no (l) : ¬dirty (x.mem t) k l := fun d => free z x bus wire go l d.1 d.2.2.2
      have eq : backing x (t+1) k = backing x t k := by
        rcases flush x t k with ok|⟨l,d,_⟩
        · exact ok
        exact False.elim (no l d)
      have same (l) (d : dirty (x.mem (t+1)) k l) : l = j := by
        rcases (dirtyNext x t k l).mp d with new|old
        · exact (beq_iff_eq.mp (Bool.and_eq_true_iff.mp new.1).2).trans
            (beq_iff_eq.mp (Bool.and_eq_true_iff.mp yes.1).2).symm
        exact False.elim (no l old.1)
      refine ⟨fun h => False.elim (h j ((dirtyNext x t k j).mpr (.inl yes))),?_⟩
      intro l d
      rw [same l d,eq,ih.clear no]
      exact ⟨pushed x t k j yes,same⟩
    have cont (j) := (dirtyNext x t k j).trans (or_iff_right (fun g => write ⟨j,g⟩))
    have stall : x.ram (t+1) k = x.ram t k := by
      rw [x.ramStep,Cache.commit]
      apply if_neg
      rintro ⟨st,loc⟩
      obtain ⟨yes,nz⟩ := (Cache.accepted_write (x.link t)).mp st
      rw [(x.link t).addr,← (x.link t).address] at loc
      exact write ⟨slot (x.mem t) (x.i t),⟨by simp [startID,yes],nz,loc.symm⟩⟩
    constructor
    · intro clear
      rw [stall]
      by_cases held : ∃ j, dirty (x.mem t) k j
      · obtain ⟨j,d⟩ := held
        have taken : takeB (x.mem t) (x.i t) j = true :=
          by cases r : takeB (x.mem t) (x.i t) j with
          | true => rfl
          | false => exact False.elim (clear j ((cont j).mpr ⟨d,r⟩))
        have idx := beq_iff_eq.mp (Bool.and_eq_true_iff.mp taken).2
        rw [backing]
        dsimp only
        rw [← idx,if_pos ⟨taken,d.2.2.2⟩]
        exact (ih.queued j d).1.symm
      rcases flush x t k with ok|⟨l,d,_⟩
      · exact ok.trans (ih.clear (fun j dj => held ⟨j,dj⟩))
      exact False.elim (held ⟨l,d⟩)
    · intro j d
      obtain ⟨old,wait⟩ := (cont j).mp d
      obtain ⟨data,unique⟩ := ih.queued j old
      have eq : backing x (t+1) k = backing x t k := by
        rcases flush x t k with ok|⟨l,dl,e,_⟩
        · exact ok
        rw [unique l dl,wait] at e
        contradiction
      obtain ⟨_,p,m⟩ := fields x t j old.1 (not_released (i := x.i t)
        (reachable_safe (x.memReached t)) old.2.2.1)
      exact ⟨by rw [stall,data,eq,applyWrite,applyWrite,p,m],
        fun l dl => unique l ((cont l).mp dl).1⟩

end SailBridge.External
