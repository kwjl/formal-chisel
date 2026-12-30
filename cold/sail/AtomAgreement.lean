import AtomCounter
import AtomWitness

/-! Relate the reconstructed private DCache state to the reservation
derived from the global order at every SC of the issuing hart. -/
namespace SailBridge.AtomAgreement
open AtomTrace AtomOrder AtomCounter
set_option maxRecDepth 12000

def matchesPin (boom : Bool) (e : Event) (o : Observation) :=
  e.clock == o.t + (if boom then 3 else 0) && e.addr.toNat == o.p.addr.toNat &&
  accepted boom o.p == 1 && AtomCounter.sc boom o.p == 1 && e.result.toNat == o.fail.toNat

def links (boom : Bool) (xs : List Observation) (es : List Event) :=
  es.all fun e => e.kind != .sc || (e.hart == 0 && xs.any (matchesPin boom e))

def audit (image : Sequence.Image) (boom : Bool) (pins p q : String) :=
  match (pins.splitOn "\n").mapM parse, collect image p q with
  | some xs, some es => links boom xs (global es)
  | _, _ => false

def Agrees (boom : Bool) (xs : List Observation) (es : List Event) : Prop :=
  ∀ pre e post, es = pre ++ e :: post → e.kind = .sc →
    e.hart = 0 ∧ ∃ left o right, xs = left ++ o :: right ∧
      matchesPin boom e o = true ∧ o.q = run boom initial left ∧
      (held e pre.reverse = true ↔ AtomCounter.valid o.q ∧ o.q.line = block o.p) ∧
      (held e pre.reverse = true →
        ∃ earlier r rest, left = earlier ++ r :: rest ∧ accepted boom r.p = 1 ∧
          AtomCounter.lr boom r.p = 1 ∧ block r.p = block o.p ∧ rest.length ≤ 75 ∧
          ∀ f ∈ rest, f.p.d = 0)

theorem consistent {es boom xs} (w : Witness es) (ok : replay boom initial 25 xs = true)
    (legalPins : ∀ o ∈ xs, legal boom o.p = true) (linked : links boom xs es = true) :
    Agrees boom xs es := by
  intro pre e post cut sc
  have hit := List.all_eq_true.mp linked e (by rw [cut]; simp)
  simp only [sc,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at hit
  obtain ⟨zero,o,mem,matchSC⟩ := hit
  obtain ⟨left,right,splitAt⟩ := List.append_of_mem mem
  obtain ⟨stateAt,_,out⟩ := reachable ok splitAt
  have same := matchSC
  simp only [matchesPin,Bool.and_eq_true,beq_iff_eq] at same
  have value := same.2
  rw [w.reservation _ _ _ cut sc] at value
  have failed := (decision boom o.q o.p).trans (and_iff_right same.1.2)
  rw [← out] at failed
  have successAt (h : held e pre.reverse = true) : o.fail = 0 := by
    rw [if_pos h] at value
    exact BitVec.eq_of_toNat_eq value.symm
  refine ⟨zero,left,o,right,splitAt,matchSC,stateAt,⟨?_,?_⟩,fun h =>
    AtomCounter.success ok legalPins splitAt same.1.2 (successAt h)⟩
  · intro win
    apply Classical.byContradiction
    intro dead
    exact absurd (failed.mpr dead) (by rw [successAt win]; decide)
  · intro live
    apply Classical.byContradiction
    intro missing
    rw [if_neg missing] at value
    exact failed.mp (BitVec.eq_of_toNat_eq value.symm) live

def Refines (image : Sequence.Image) (boom : Bool) (pins p q : String) :=
    ∃ es xs, collect image p q = some es ∧ (pins.splitOn "\n").mapM parse = some xs ∧
      Witness (global es) ∧ Agrees boom xs (global es)

theorem sound {image boom pins p q}
    (order : AtomTrace.Refines image p q)
    (hardware : AtomCounter.Refines boom 0 pins p)
    (assoc : audit image boom pins p q = true) :
    Refines image boom pins p q := by
  obtain ⟨es,events,_,w⟩ := order
  obtain ⟨xs,_,sampled,_,_,ok,legalPins,_⟩ := hardware
  unfold audit at assoc
  rw [sampled,events] at assoc
  exact ⟨es,xs,events,sampled,w,consistent w ok legalPins assoc⟩

end SailBridge.AtomAgreement
