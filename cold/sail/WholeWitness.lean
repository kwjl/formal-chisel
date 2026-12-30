import WholeHistory
import ClockControl

/-! A nonempty clock trace. No input retirement packet or physical
register data for the instruction is supplied. -/
namespace SailBridge.Whole.Witness
open IntegerHW RetireHW Retirement Sequence
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def no : WindowRTL.Port := ⟨0,0⟩
def record : RobReach.Meta := ⟨0,0,0,0,0,1,32,1⟩
def raw (start : Bool) : RobReach.Input :=
  ⟨(fun j => select j (BitVec.ofBool start) 0 0),fun _ => 0,fun _ => 0,fun _ => record,
    0,0,0,0,fun _ => 0,fun _ => 0,0,no,no,no,no,no,no,no,no,no,no⟩

def seed : RobReach.Snapshot :=
  let z : Recent := ⟨0,0,0⟩
  ⟨0,0,0,0,⟨0,0,0,0,0,0,0⟩,fun _ => 0,fun _ => 0,
    ⟨fun _ => 0,0,0,fun _ => ⟨z,z,z⟩⟩⟩

def admitOne : Issue.Env :=
  {first := {valid := 1,alu := 1,rob := 0,dst := 32,src := 0,rhs := 1}}

def pc : Data := 0x80000000
def op : Word := 0x00100093
def u : Stream :=
  let br : WindowRTL.Branch := ⟨0,0,0⟩
  let ex : BoomExtra := ⟨0,0,0,0,0,0,0,0,0⟩
  ⟨seed,raw false,cache (Issue.step (cache (Issue.step (cache (Issue.step {} {reset := 1})) {})) {}),fun _ => 0,fun n =>
    ⟨raw (n == 0),fun _ => ⟨pc,op⟩,if n = 0 then admitOne else {},
      fun _ => ⟨op,ex,fun _ => (0,0),0⟩,⟨br,br,br,0⟩,(0,0,0),(0,0,0)⟩⟩

theorem execute :
    (grant u 0 .third).valid = 0 ∧
    (grant u 1 .third).valid = 1 ∧ (grant u 1 .third).dst = 32 ∧
    file u 1 32 = 0 ∧ file u 2 32 = 1 ∧
    (notice u 1 .third).valid = 0 ∧
    (notice u 2 .third).valid = 1 ∧ (notice u 2 .third).idx = 0 := by
  native_decide

-- The translated large, non-executable busy equations stay in the
-- proof. Validate a candidate word with the proved bitwise comparison.
def busy (t : Nat) (j : Lane) : Word :=
  if t = 1 ∨ t = 2 then select j 1 0 0 else 0

def saved (f : Lane → Word) :=
  let a := f .first
  let b := f .second
  let c := f .third
  fun j => select j a b c

theorem saved_eq (f : Lane → Word) : saved f = f := by
  funext j; cases j <;> rfl

def step (q : RobReach.Snapshot) (i : RobReach.Input) (rst : Bit) (t : Nat) : RobReach.Snapshot :=
  let p := RobReach.ptr q i rst
  ⟨p.head,p.tail,p.part,RobReach.stateStep q i rst,RobReach.lockStep q.ctrl i.thrown,
    saved (fun j => RobReach.tickValid j (RobReach.ctl q i rst) (RobReach.leaving q i j)
      (i.enq j) (q.valid j)),busy t,RobReach.store q.file p i.enq i.ops q.tail⟩

def checked (q : RobReach.Snapshot) (i : RobReach.Input) (t : Nat) : Bool :=
  let test := fun j => ClockReplay.compareBank j (RobReach.pins q i j) (q.busy j) (busy t j)
  test .first && test .second && test .third

theorem correct (q : RobReach.Snapshot) (i : RobReach.Input) (rst : Bit) (t : Nat)
    (h : checked q i t = true) : step q i rst t = RobReach.edge rst q i := by
  simp only [checked,Bool.and_eq_true] at h
  have ok (j : Lane) : ClockReplay.compareBank j (RobReach.pins q i j) (q.busy j) (busy t j) = true := by
    cases j
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  have eq : busy t = fun j => WindowRTL.tick j (RobReach.pins q i j) (q.busy j) := by
    funext j
    apply BitVec.eq_of_getLsbD_eq
    intro n hn
    have k := ClockReplay.checkedBank _ _ _ _ (ok j) (BitVec.ofNat 5 n)
    have index : (0#27 ++ BitVec.ofNat 5 n).toNat = n := by
      rw [BitVec.toNat_append,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn]
      simp
    simpa [bit,index] using k
  unfold step RobReach.edge
  rw [saved_eq,eq]

def q : Nat → RobReach.Snapshot
  | 0 => step seed (raw false) 1 0
  | t+1 => step (q t) (raw (t == 0)) 0 (t+1)

def view (t : Nat) := RobReach.observe (q t) (raw (t == 0))

theorem reached (t : Nat) (ht : t ≤ 3) : state u t = q t := by
  induction t with
  | zero =>
    exact (correct seed (raw false) 1 0 (by native_decide)).symm
  | succ t ih =>
    have check : ∀ i : Fin 3, checked (q i) (input u i) (i.val+1) = true := by native_decide
    rw [clock,ih (by omega)]
    exact (correct (q t) (input u t) 0 (t+1) (check ⟨t,by omega⟩)).symm

theorem retired (t : Nat) (ht : t ≤ 3) :
    (slot (rob u t) .first).2 = (if t = 3 then 1 else 0) ∧
    (slot (rob u t) .second).2 = 0 ∧ (slot (rob u t) .third).2 = 0 := by
  have mask : ∀ i : Fin 4,
      (slot (view i) .first).2 = (if i.val = 3 then 1 else 0) ∧
      (slot (view i) .second).2 = 0 ∧ (slot (view i) .third).2 = 0 := by native_decide
  unfold rob
  rw [reached t ht]
  exact mask ⟨t,by omega⟩

theorem winner (t : Nat) (ht : t ≤ 3) (j : Lane) (g : (grant u t j).valid = 1) :
    t = 1 ∧ j = .third := by
  have grants : ∀ i : Fin 4, (grant u i .first).valid = 0 ∧ (grant u i .second).valid = 0 ∧
      (grant u i .third).valid = (if i.val = 1 then 1 else 0) := by native_decide
  have h := grants ⟨t,by omega⟩
  cases j
  · rw [h.1] at g; contradiction
  · rw [h.2.1] at g; contradiction
  · rw [h.2.2] at g
    split at g
    · exact ⟨by assumption,rfl⟩
    · contradiction

theorem writer (t : Nat) (ht : t ≤ 3) (j : Lane)
    (w : (WindowRTL.writePort (output u t) j).1 = 1) :
    t = 1 ∧ (WindowRTL.writePort (output u t) j).2.1 = 32 := by
  let r := output u t
  have a := RetireHW.writes r.x.alu r.y.alu r.z.alu j
  have same : select j r.x.alu r.y.alu r.z.alu = (unit u t (file u t) j).alu := by
    cases j <;> rfl
  have v := (a.1.mp w).1
  rw [same] at v
  have gate (x y : Bit) (h : x &&& y = 1) : y = 1 := by bv_decide
  let g := grant u t j
  let e := (u.cycle t).exec j
  have yes : (grant u t j).valid = 1 :=
    gate (fromFile j e.env e.word (sources g e (file u t)) g.dst).valid _ v
  obtain ⟨rfl,rfl⟩ := winner t ht j yes
  exact ⟨rfl,by native_decide⟩

theorem safe (t : Nat) (ht : t ≤ 3) (p : Cell) (ok : t ≠ 1 ∨ p ≠ 32) :
    Retirement.survives p (ports u t) := by
  have miss (j : Lane) (w : (WindowRTL.writePort (output u t) j).1 = 1) :
      (WindowRTL.writePort (output u t) j).2.1 ≠ p := by
    obtain ⟨a,b⟩ := writer t ht j w
    exact fun e => ok.elim (· a) (· (e.symm.trans b))
  intro w hw
  simp only [ports,Whole.writes,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl
  · change (0#1) = 1 → _
    intro h; contradiction
  · exact miss .first
  · exact miss .second
  · exact miss .third
  · change (0#1) = 1 → _
    intro h; contradiction

theorem visible : fire u 3 .first := (retired 3 (by decide)).1

theorem allocatedAtZero : born u 3 .first = 0 := by
  have a := (classify visible).2.1
  change BitVec.ofBool (born u 3 .first == 0) = 1 at a
  by_cases h : born u 3 .first = 0
  · exact h
  rw [show (born u 3 .first == 0) = false by simp [h]] at a
  contradiction

theorem validInstruction : Guard [op] u (start pc) 3 .first := by
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · change Mixed.legal 0x00100093
    simp only [Mixed.legal,valid,validI,validW]
    decide
  · change (32#7) < 100
    decide
  · intro s _ _
    unfold foreign WindowRTL.external
    simp only [RobReach.pins,input]
    have noHit (i : WindowRTL.Id) : ¬WindowRTL.hit no i := fun k => (by decide : (0#1) ≠ 1) k.1
    simp only [u,raw,noHit,or_self,not_false_eq_true]
  · intro s l _ early h
    obtain ⟨rfl,rfl⟩ := winner s (by omega) l (won h).1
    have tags : (grant u 1 .third).src = 0 ∧ (grant u 1 .third).rhs = 1 := by native_decide
    refine ⟨by rw [allocatedAtZero]; decide,rfl,execute.2.2.1,tags.1,tags.2,?_,?_,?_,?_⟩
    · intro t _ lt
      rw [tags.1]
      exact safe t (by omega) _ (.inr (by decide))
    · intro t _ lt
      rw [tags.2]
      exact safe t (by omega) _ (.inr (by decide))
    · change Retirement.survives 32 [(0,0,0)]
      intro w hw
      rw [List.mem_singleton] at hw
      subst w
      intro h
      contradiction
    · intro t lo hi
      exact safe t (by omega) _ (.inl (by omega))

theorem guarded : domain [op] u 0 (start pc) (frames 4) := by
  have idle (t n : Nat) (ht : t < 3)
      (next : domain [op] u (t+1) (start pc) (frames n)) :
      domain [op] u t (start pc) (frames (n+1)) := by
    obtain ⟨f,s,d⟩ := retired t (by omega)
    rw [if_neg (Nat.ne_of_lt ht)] at f
    rw [frames]
    simp only [domain,fire,after,f,s,d,show (0 : Bit) ≠ 1 by decide,if_false,
      false_implies,true_and]
    refine ⟨fun r => safe t (by omega) _ (.inr ?_),next⟩
    change r.zeroExtend 7 ≠ (32#7)
    bv_decide
  apply idle 0 3 (by decide)
  apply idle 1 2 (by decide)
  apply idle 2 1 (by decide)
  obtain ⟨_,s,d⟩ := retired 3 (by decide)
  rw [frames]
  simp only [domain,fire,after,show (slot (rob u 3) .first).2 = 1 from visible,
    s,d,show (0 : Bit) ≠ 1 by decide,if_false,if_true,false_implies,true_implies,
    true_and,frames,and_true]
  exact ⟨validInstruction,fun _ => safe 3 (by decide) _ (.inl (by decide))⟩

theorem resultValue (t : Nat) (lo : 2 ≤ t) (hi : t ≤ 4) : file u t 32 = 1 := by
  rw [stable (u := u) (p := 32) lo (fun n low high =>
    safe n (by omega) _ (.inl (by omega)))]
  exact execute.2.2.2.2.1

theorem packet : sample u 3 (start pc) .first = some (event 0 pc op 1 1) := by
  rw [eventAt visible validInstruction]
  change some (event 0 pc op 1 (file u 3 32)) = _
  rw [resultValue 3 (by decide) (by decide)]

theorem finalCursor :
    (scan u 0 (start pc) (frames 4)).cursor = transfer (start pc) 1 32 := by
  have idle (t n : Nat) (ht : t < 3) :
      (scan u t (start pc) (frames (n+1))).cursor =
        (scan u (t+1) (start pc) (frames n)).cursor := by
    obtain ⟨f,s,d⟩ := retired t (by omega)
    rw [if_neg (Nat.ne_of_lt ht)] at f
    rw [frames]
    simp only [scan,cons,after,f,s,d,show (0 : Bit) ≠ 1 by decide,if_false]
  rw [idle 0 3 (by decide),idle 1 2 (by decide),idle 2 1 (by decide)]
  obtain ⟨_,s,d⟩ := retired 3 (by decide)
  simp only [frames,scan,cons,after,show (slot (rob u 3) .first).2 = 1 from visible,
    s,d,show (0 : Bit) ≠ 1 by decide,if_false,if_true]
  rw [move,info visible validInstruction]
  rfl

theorem count : (scan u 0 (start pc) (frames 4)).cursor.n = 1 := by
  rw [finalCursor]
  rfl

theorem one :
    let out := scan u 0 (start pc) (frames 4)
    let s := setupState (boot u pc)
    out.events.map RVFI.Event.order = [0] ∧
    ∃ last result, Sequence.run [op] 1 s = .ok () result ∧ StateOK last result ∧
      result.mem = s.mem ∧ out.cursor.pc = last.pc ∧ last.pc = pc + 4 ∧ last.reg 1 = 1 ∧
      ∀ r, file u 4 (out.cursor.tags r) = last.reg r := by
  obtain ⟨len,order,done⟩ := fromReset (u := u) rfl guarded
  rw [← len,count] at order done
  obtain ⟨last,result,ran,ok,mem,ip,regs⟩ := done
  refine ⟨order,last,result,ran,ok,mem,ip,?_,?_,regs⟩
  · rw [← ip,finalCursor]
    rfl
  · rw [← regs 1,finalCursor]
    exact resultValue 4 (by decide) (by decide)

end SailBridge.Whole.Witness
