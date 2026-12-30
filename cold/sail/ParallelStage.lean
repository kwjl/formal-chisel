import ReservationRun

/-! Collect every firing S2 port on each clock. The ordinal assigned
to an event is its local issue clock, independent of retirement time. -/
noncomputable section
namespace SailBridge.Parallel
open AtomStage AtomSchedule AtomOrder
open ReservationNet (word format)
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

structure Chip where
  harts : Nat
  b : Tiles
  q : Nat → File
  i : Nat → Inputs
  arg : Nat → Nat → BitVec 64
  probe : Nat → Nat → AtomStage.Probe
  pending : Nat → Nat → Bool
  reset : ∀ h, ¬AtomCounter.valid (q 0 h)
  clock : ∀ n, q (n+1) = tick b (q n) (pins b (q n) (i n))

namespace Chip
variable (c : Chip) {n h : Nat}

def event (n h : Nat) := observe c.b (c.q n) (c.i n) ⟨h,n,n,c.arg n h⟩

def takes (n h : Nat) :=
  AtomCounter.accepted (c.b h) (stage (c.b h) (c.q n h) (c.i n h)).bus == 1

def row (n : Nat) := ((List.range c.harts).filter (c.takes n)).map (c.event n)

def issued : Nat → List Event
  | 0 => []
  | n+1 => issued n ++ c.row n

def Active (n h : Nat) := h < c.harts ∧ fire (c.b h) (c.q n h) (c.i n h)

theorem members {e} : e ∈ c.row n ↔ ∃ h, c.Active n h ∧ c.event n h = e := by
  simp [row,Active,fire,takes,List.mem_map]

theorem distinct (n) : ((c.row n).map Event.hart).Nodup := by
  rw [row,List.map_map]
  change (List.map id ((List.range c.harts).filter (c.takes n))).Nodup
  rw [List.map_id]
  exact List.nodup_range.filter _

theorem stamp {e} (mem : e ∈ c.row n) : e.rank = n ∧ e.clock = n := by
  obtain ⟨h,_,rfl⟩ := c.members.mp mem
  exact ⟨rfl,rfl⟩

theorem bounded (n) : (c.issued n).length ≤ n * c.harts := by
  induction n with
  | zero => simp [issued]
  | succ n ih =>
    have := List.length_filter_le (c.takes n) (List.range c.harts)
    rw [List.length_range] at this
    rw [issued,List.length_append,row,List.length_map,Nat.succ_mul]
    omega

theorem before {e} (mem : e ∈ c.issued n) : e.rank < n := by
  induction n with
  | zero => simp [issued] at mem
  | succ n ih =>
    rw [issued,List.mem_append] at mem
    rcases mem with m|m
    · exact Nat.lt_succ_of_lt (ih m)
    · rw [(c.stamp m).1]; omega

-- The pin restrictions are local. No rank, serial order, response
-- equality, per-edge issue count or positive SC result is an input.
structure PinsOK : Prop where
  ordinary : ∀ n h, c.Active n h → AtomStage.ordinary (c.i n h).cmd = true
  fields : ∀ n h, c.Active n h → format (c.i n h)
  aligned : ∀ n h, c.Active n h →
    Sequence.aligned ((c.i n h).addr.zeroExtend 64) (c.i n h).size = true
  route : ∀ n h, c.Active n h → c.b h = true → (c.i n h).respond = 1 ∧ (c.i n h).hit = 1

theorem rocketData (s : AtomCounter.State) (p : Input)
    (ok : Sequence.aligned (p.addr.zeroExtend 64) p.size = true) (read : p.cmd ≠ 7) :
    (stage false s p).data = word p := by
  simp only [stage,Bool.false_eq_true,if_false,AtomStageViews.rocket,word,RVFI.extend,
    Sequence.aligned] at *
  bv_decide

theorem rocketValid (s : AtomCounter.State) (p : Input) (yes : fire false s p) :
    (stage false s p).reply = 1 := by
  simp only [fire,AtomCounter.accepted,stage,Bool.false_eq_true,if_false,AtomStageViews.rocket] at *
  bv_decide

variable {c} (ok : c.PinsOK)
include ok

theorem reply (take : c.Active n h) (need : (c.event n h).kind ≠ .store) :
    (stage (c.b h) (c.q n h) (c.i n h)).reply = 1 := by
  have a := take.2
  cases k : c.b h <;> rw [k] at a
  · exact rocketValid _ _ a
  apply ReservationNet.validReply _ _ a (ok.ordinary _ _ take) _ (ok.route _ _ take k)
  intro wr
  apply need
  change kind (c.i n h).cmd = .store
  rw [wr]
  rfl

theorem data (take : c.Active n h) (rd : reads (c.event n h) = true) :
    (c.event n h).result = word (c.i n h) := by
  have neg (cmd : (c.i n h).cmd = 1 ∨ (c.i n h).cmd = 7) : False := by
    change (match kind (c.i n h).cmd with | .load | .lr | .amo _ => true | _ => false) = true at rd
    rcases cmd with t|t <;> rw [t] at rd <;> contradiction
  have read := fun eq => neg (.inr eq)
  simp only [event,observe,if_neg (fun eq => neg (.inl eq))]
  cases c.b h
  · exact rocketData _ _ (ok.aligned _ _ take) read
  · exact ReservationNet.extract _ _ (ok.aligned _ _ take) read

theorem scResult (take : c.Active n h) (op : (c.event n h).kind = .sc) :
    let e := c.event n h
    e.result = if hit (c.q n) e then 0 else 1 := by
  have cmd : (c.i n h).cmd = 7 := (scCommand _).mp op
  have v := (result _ _ _ take.2 cmd (ok.route _ _ take)).2
  have fail := AtomCounter.decision (c.b h) (c.q n h) (pins c.b (c.q n) (c.i n) h)
  have yes : AtomCounter.sc (c.b h) (pins c.b (c.q n) (c.i n) h) = 1 := (decoder _ _ _ take.2).2.2.mpr cmd
  rw [and_iff_right yes] at fail
  intro e
  have addr : line e = AtomCounter.block (pins c.b (c.q n) (c.i n) h) := sameLine c.b (c.q n) (c.i n) ⟨h,n,n,c.arg n h⟩
  change (if (c.i n h).cmd = 1 then 0 else (stage (c.b h) (c.q n h) (c.i n h)).data) = _
  rw [if_neg (by rw [cmd]; decide),v]
  unfold hit
  rw [addr]
  simp only [show e.hart = h from rfl,decide_eq_true_eq]
  change (AtomCounter.step _ _ (pins c.b (c.q n) (c.i n) h)).2.zeroExtend 64 = _
  split
  next live =>
    have no := mt fail.mp (fun miss => miss live)
    bv_decide
  next miss =>
    rw [fail.mpr miss]
    rfl

end Chip
end SailBridge.Parallel
