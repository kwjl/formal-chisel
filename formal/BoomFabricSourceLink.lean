import BoomFabricSource

namespace BoomFabricSource
deriving instance DecidableEq for CIRCTSSA.Kind
deriving instance DecidableEq for CIRCTSSA.Node
open CIRCTSSA BoomFabric BoomFabric.SourceGraph
open Private.Next (prior)
set_option maxHeartbeats 16000000
set_option maxRecDepth 26000

-- Ordered shared SSA interface. The six old values occupy the last
-- register slots; valid/ready and memory responses are internal wires.
def pins (v : Array Nat) : Env
  | .reset => v[34]!
  | .valid => v[31314]!
  | .ready => v[45438]!
  | .error => v[88771]!
  | .mem_valid => v[31411]!
  | .address => v[31367]!
  | .wmask => v[31392]!
  | .rdata => v[88755]!
  | .tag => v[86602]!
  | .mem_resp_valid => v[31273]!
  | .mem_resp_tag => v[31253]!
  | .mem_resp_error => v[31264]!
  | .mem_resp_data => v[31270]!
  | .local_valid => v[1263]!
  | .local_tag => v[1262]!
  | .local_error => v[1261]!
  | .local_data => v[1260]!
  | .reading => v[1264]!
  | .sector => v[1265]!
  | .mem_resp_ready => v[31277]!

def observe (v : Array Nat) : Outputs :=
  ⟨v[31315]!,v[31277]!,v[40676]!,v[40670]!,v[40677]!,v[43855]!,v[31285]!,v[31257]!⟩

def commit (v : Array Nat) : Registers :=
  ⟨v[88757]!,v[88775]!,v[88777]!,v[88782]!,v[88801]!,v[88808]!⟩

def active (e : Env) : Registers :=
  ⟨e .local_data,e .local_error,e .local_tag,e .local_valid,e .reading,e .sector⟩

def bank (q : Nat → Nat) : Registers :=
  ⟨q 1225 % 2^128,q 1226 % 2^1,q 1227 % 2^4,q 1228 % 2^1,q 1229 % 2^16,q 1230 % 2^448⟩

-- The old values really come from the same slots overwritten by install.
theorem sampled (q u : Nat → Nat) : active (pins (all raw source q u)) = bank q := by
  have read := current raw source q u
  simp only [active, pins, bank,
    read 1260 1225 128 rfl (by decide) (by decide +kernel),
    read 1261 1226 1 rfl (by decide) (by decide +kernel),
    read 1262 1227 4 rfl (by decide) (by decide +kernel),
    read 1263 1228 1 rfl (by decide) (by decide +kernel),
    read 1264 1229 16 rfl (by decide) (by decide +kernel),
    read 1265 1230 448 rfl (by decide) (by decide +kernel)]

structure Live (v : Array Nat) : Prop where
  atNode : ∀ i o, raw.node i = o → 1266 ≤ i → i < 88809 →
    v[i]! = denote (raw.graph source).widths (v.extract 0 i) o
  bound : ∀ i w, raw.sizes.read 19 i = w → i < 88809 → v[i]! < 2^w

theorem live (q u : Nat → Nat) : Live (all raw source q u) where
  atNode := by
    intro i o eq lo hi
    rw [← eq]
    exact SourceGraph.eval _ _ _ _ i lo hi
  bound := by
    intro i w eq hi
    rw [← eq]
    exact bounded good q u i hi

theorem bit (h : Live v) (i : Nat) (eq : raw.sizes.read 19 i = 1) (hi : i < 88809) :
    v[i]! = 0 ∨ v[i]! = 1 := by
  have := h.bound _ _ eq hi
  omega

theorem controls {v : Array Nat} (h : Live v) :
    let rst := v[34]! != 0
    let fire := (v[31314]! != 0) && (v[45438]! != 0)
    let mem := v[31411]! != 0
    let take := !rst && fire && !mem
    let issue := !rst && fire && mem
    v[86665]! = (rst || take).toNat ∧
    v[86670]! = (!take).toNat ∧
    v[88773]! = take.toNat ∧
    v[88782]! = take.toNat ∧
    v[88786]! = (!rst && !issue).toNat ∧
    v[86663]! = issue.toNat ∧ v[86667]! = take.toNat := by
  have n31274 := h.atNode 31274 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have n31275 := h.atNode 31275 ⟨.xor,1,34,31274,0⟩ (by decide +kernel) (by decide) (by decide)
  have n86658 := h.atNode 86658 ⟨.and,1,31314,45438,0⟩ (by decide +kernel) (by decide) (by decide)
  have n86659 := h.atNode 86659 ⟨.xor,1,86658,31274,0⟩ (by decide +kernel) (by decide) (by decide)
  have n86660 := h.atNode 86660 ⟨.and,1,31275,86659,0⟩ (by decide +kernel) (by decide) (by decide)
  have n86661 := h.atNode 86661 ⟨.xor,1,86660,31274,0⟩ (by decide +kernel) (by decide) (by decide)
  have n86662 := h.atNode 86662 ⟨.and,1,86658,31275,0⟩ (by decide +kernel) (by decide) (by decide)
  have n86663 := h.atNode 86663 ⟨.and,1,31411,86662,0⟩ (by decide +kernel) (by decide) (by decide)
  have n86664 := h.atNode 86664 ⟨.xor,1,86663,31274,0⟩ (by decide +kernel) (by decide) (by decide)
  have n86665 := h.atNode 86665 ⟨.and,1,86661,86664,0⟩ (by decide +kernel) (by decide) (by decide)
  have n86666 := h.atNode 86666 ⟨.xor,1,31411,31274,0⟩ (by decide +kernel) (by decide) (by decide)
  have n86667 := h.atNode 86667 ⟨.and,1,86662,86666,0⟩ (by decide +kernel) (by decide) (by decide)
  have n86668 := h.atNode 86668 ⟨.xor,1,86667,31274,0⟩ (by decide +kernel) (by decide) (by decide)
  have n86669 := h.atNode 86669 ⟨.or,1,86660,86663,0⟩ (by decide +kernel) (by decide) (by decide)
  have n86670 := h.atNode 86670 ⟨.or,1,86669,86668,0⟩ (by decide +kernel) (by decide) (by decide)
  have n88772 := h.atNode 88772 ⟨.and,1,86661,86664,0⟩ (by decide +kernel) (by decide) (by decide)
  have n88773 := h.atNode 88773 ⟨.and,1,88772,86667,0⟩ (by decide +kernel) (by decide) (by decide)
  have n88778 := h.atNode 88778 ⟨.or,1,86660,86663,0⟩ (by decide +kernel) (by decide) (by decide)
  have n88779 := h.atNode 88779 ⟨.or,1,88778,86667,0⟩ (by decide +kernel) (by decide) (by decide)
  have n88780 := h.atNode 88780 ⟨.and,1,88779,31314,0⟩ (by decide +kernel) (by decide) (by decide)
  have n88781 := h.atNode 88781 ⟨.and,1,88780,45438,0⟩ (by decide +kernel) (by decide) (by decide)
  have n88782 := h.atNode 88782 ⟨.and,1,88781,86666,0⟩ (by decide +kernel) (by decide) (by decide)
  have n88783 := h.atNode 88783 ⟨.or,1,86663,86668,0⟩ (by decide +kernel) (by decide) (by decide)
  have n88784 := h.atNode 88784 ⟨.and,1,86661,88783,0⟩ (by decide +kernel) (by decide) (by decide)
  have n88785 := h.atNode 88785 ⟨.xor,1,88784,31274,0⟩ (by decide +kernel) (by decide) (by decide)
  have n88786 := h.atNode 88786 ⟨.or,1,88785,86660,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at n31274 n31275 n86658 n86659 n86660 n86661 n86662 n86663 n86664 n86665 n86666 n86667 n86668 n86669 n86670 n88772 n88773 n88778 n88779 n88780 n88781 n88782 n88783 n88784 n88785 n88786
  simp only [n31274, n31275, n86658, n86659, n86660, n86661, n86662, n86663, n86664, n86665, n86666, n86667, n86668, n86669, n86670, n88772, n88773, n88778, n88779, n88780, n88781, n88782, n88783, n88784, n88785, n88786]
  rcases bit h 34 rfl (by decide) with e|e <;>
    rcases bit h 31314 rfl (by decide) with f|f <;>
    rcases bit h 45438 rfl (by decide) with g|g <;>
    rcases bit h 31411 rfl (by decide) with j|j <;>
    rw [e,f,g,j] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem registers {v : Array Nat} (h : Live v) :
    commit v = responses.next (pins v) := by
  have n31220 := h.atNode 31220 ⟨.constant,4,15,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have n31256 := h.atNode 31256 ⟨.constant,4,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have n31279 := h.atNode 31279 ⟨.constant,12,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have n86671 := h.atNode 86671 ⟨.constant,128,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have n88756 := h.atNode 88756 ⟨.mux,128,86670,86671,88755⟩ (by decide +kernel) (by decide) (by decide)
  have n88757 := h.atNode 88757 ⟨.mux,128,86665,88756,1260⟩ (by decide +kernel) (by decide) (by decide)
  have n88774 := h.atNode 88774 ⟨.and,1,88773,88771,0⟩ (by decide +kernel) (by decide) (by decide)
  have n88775 := h.atNode 88775 ⟨.mux,1,86665,88774,1261⟩ (by decide +kernel) (by decide) (by decide)
  have n88776 := h.atNode 88776 ⟨.mux,4,86670,31256,86602⟩ (by decide +kernel) (by decide) (by decide)
  have n88777 := h.atNode 88777 ⟨.mux,4,86665,88776,1262⟩ (by decide +kernel) (by decide) (by decide)
  have n88787 := h.atNode 88787 ⟨.constant,16,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have n88788 := h.atNode 88788 ⟨.concat,16,31279,86602,4⟩ (by decide +kernel) (by decide) (by decide)
  have n88789 := h.atNode 88789 ⟨.shl,16,88787,88788,0⟩ (by decide +kernel) (by decide) (by decide)
  have n88790 := h.atNode 88790 ⟨.constant,16,65535,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have n88791 := h.atNode 88791 ⟨.xor,16,88789,88790,0⟩ (by decide +kernel) (by decide) (by decide)
  have n88792 := h.atNode 88792 ⟨.and,16,1264,88791,0⟩ (by decide +kernel) (by decide) (by decide)
  have n88793 := h.atNode 88793 ⟨.constant,15,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have n88794 := h.atNode 88794 ⟨.constant,16,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have n88795 := h.atNode 88795 ⟨.eq,1,31392,88794,16⟩ (by decide +kernel) (by decide) (by decide)
  have n88796 := h.atNode 88796 ⟨.concat,16,88793,88795,1⟩ (by decide +kernel) (by decide) (by decide)
  have n88797 := h.atNode 88797 ⟨.shl,16,88796,88788,0⟩ (by decide +kernel) (by decide) (by decide)
  have n88798 := h.atNode 88798 ⟨.or,16,88792,88797,0⟩ (by decide +kernel) (by decide) (by decide)
  have n88799 := h.atNode 88799 ⟨.mux,16,86667,1264,88794⟩ (by decide +kernel) (by decide) (by decide)
  have n88800 := h.atNode 88800 ⟨.mux,16,86663,88798,88799⟩ (by decide +kernel) (by decide) (by decide)
  have n88801 := h.atNode 88801 ⟨.mux,16,88786,1264,88800⟩ (by decide +kernel) (by decide) (by decide)
  have n88802 := h.atNode 88802 ⟨.sub,4,31220,86602,0⟩ (by decide +kernel) (by decide) (by decide)
  have n88803 := h.atNode 88803 ⟨.extract,28,31367,4,0⟩ (by decide +kernel) (by decide) (by decide)
  have n88804 := h.atNode 88804 ⟨.arrayInject,448,1265,88802,88803⟩ (by decide +kernel) (by decide) (by decide)
  have n88805 := h.atNode 88805 ⟨.constant,448,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have n88806 := h.atNode 88806 ⟨.mux,448,86667,1265,88805⟩ (by decide +kernel) (by decide) (by decide)
  have n88807 := h.atNode 88807 ⟨.mux,448,86663,88804,88806⟩ (by decide +kernel) (by decide) (by decide)
  have n88808 := h.atNode 88808 ⟨.mux,448,88786,1265,88807⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at n31220 n31256 n31279 n86671 n88756 n88757 n88774 n88775 n88776 n88777 n88787 n88788 n88789 n88790 n88791 n88792 n88793 n88794 n88795 n88796 n88797 n88798 n88799 n88800 n88801 n88802 n88803 n88804 n88805 n88806 n88807 n88808
  obtain ⟨h65,h70,h73,h82,h86,h63,h67⟩ := controls h
  have ht := h.bound 86602 4 (by decide +kernel) (by decide)
  have le : 15 ≥ v[86602]! := by omega
  have lt : v[86602]! < 16 := ht
  have hw : (raw.graph source).widths[88803]! = 28 :=
    (width _ _ _ (by decide +kernel)).trans (by decide +kernel)
  simp only [commit, Module.next, responses, Test.eval, pins, setReading, Memory.inject,
    h65,h70,h73,h82,h86,h63,h67,hw, n31220, n31256, n31279, n86671, n88756, n88757, n88774, n88775, n88776, n88777, n88787, n88788, n88789, n88790, n88791, n88792, n88793, n88794, n88795, n88796, n88797, n88798, n88799, n88800, n88801, n88802, n88803, n88804, n88805, n88806, n88807, n88808]
  simp only [Nat.zero_mul, Nat.zero_or, Nat.one_mul, Nat.add_zero, if_neg (Nat.not_le.mpr lt),
    if_neg (Nat.not_lt.mpr le)]
  rcases bit h 34 (by decide +kernel) (by decide) with e|e <;>
    rcases bit h 31314 (by decide +kernel) (by decide) with f|f <;>
    rcases bit h 45438 (by decide +kernel) (by decide) with g|g <;>
    rcases bit h 31411 (by decide +kernel) (by decide) with j|j <;>
    rw [e,f,g,j] <;> simp
  · exact h.bound 88771 1 (by decide +kernel) (by decide)
  · have range : 2 ^ v[86602]! < 65536 := Nat.pow_lt_pow_right (by decide : 1 < 2) lt
    rw [if_pos lt, if_pos lt, Nat.mod_eq_of_lt range]
    cases v[31392]! == 0 <;> simp [Nat.mod_eq_of_lt range]

theorem outputs {v : Array Nat} (h : Live v) :
    observe v = responses.outputs (pins v) := by
  have n31220 := h.atNode 31220 ⟨.constant,4,15,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have n31254 := h.atNode 31254 ⟨.sub,4,31220,31253,0⟩ (by decide +kernel) (by decide) (by decide)
  have n31255 := h.atNode 31255 ⟨.arrayGet,28,1265,31254,0⟩ (by decide +kernel) (by decide) (by decide)
  have n31256 := h.atNode 31256 ⟨.constant,4,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have n31257 := h.atNode 31257 ⟨.concat,32,31255,31256,4⟩ (by decide +kernel) (by decide) (by decide)
  have n31274 := h.atNode 31274 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have n31275 := h.atNode 31275 ⟨.xor,1,34,31274,0⟩ (by decide +kernel) (by decide) (by decide)
  have n31276 := h.atNode 31276 ⟨.xor,1,1263,31274,0⟩ (by decide +kernel) (by decide) (by decide)
  have n31277 := h.atNode 31277 ⟨.and,1,31275,31276,0⟩ (by decide +kernel) (by decide) (by decide)
  have n31278 := h.atNode 31278 ⟨.xor,1,31264,31274,0⟩ (by decide +kernel) (by decide) (by decide)
  have n31279 := h.atNode 31279 ⟨.constant,12,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have n31280 := h.atNode 31280 ⟨.concat,16,31279,31253,4⟩ (by decide +kernel) (by decide) (by decide)
  have n31281 := h.atNode 31281 ⟨.shru,16,1264,31280,0⟩ (by decide +kernel) (by decide) (by decide)
  have n31282 := h.atNode 31282 ⟨.extract,1,31281,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have n31283 := h.atNode 31283 ⟨.and,1,31273,31277,0⟩ (by decide +kernel) (by decide) (by decide)
  have n31284 := h.atNode 31284 ⟨.and,1,31283,31278,0⟩ (by decide +kernel) (by decide) (by decide)
  have n31285 := h.atNode 31285 ⟨.and,1,31284,31282,0⟩ (by decide +kernel) (by decide) (by decide)
  have n31315 := h.atNode 31315 ⟨.and,1,1263,31273,0⟩ (by decide +kernel) (by decide) (by decide)
  have n40670 := h.atNode 40670 ⟨.mux,1,1263,1261,31264⟩ (by decide +kernel) (by decide) (by decide)
  have n40675 := h.atNode 40675 ⟨.or,1,1263,31273,0⟩ (by decide +kernel) (by decide) (by decide)
  have n40676 := h.atNode 40676 ⟨.and,1,31275,40675,0⟩ (by decide +kernel) (by decide) (by decide)
  have n40677 := h.atNode 40677 ⟨.mux,4,1263,1262,31253⟩ (by decide +kernel) (by decide) (by decide)
  have n43855 := h.atNode 43855 ⟨.mux,128,1263,1260,31270⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at n31220 n31254 n31255 n31256 n31257 n31274 n31275 n31276 n31277 n31278 n31279 n31280 n31281 n31282 n31283 n31284 n31285 n31315 n40670 n40675 n40676 n40677 n43855
  have ht := h.bound 31253 4 (by decide +kernel) (by decide)
  have le : 15 ≥ v[31253]! := by omega
  have lt : v[31253]! < 16 := ht
  have pos : (15-v[31253]!) * 28 < 448 := by omega
  have hw : (raw.graph source).widths[1265]! = 448 :=
    (width _ _ _ (by decide +kernel)).trans (by decide +kernel)
  simp only [observe, Module.outputs, responses, Mux.eval, Test.eval, pins, hw, n31220, n31254, n31255, n31256, n31257, n31274, n31275, n31276, n31277, n31278, n31279, n31280, n31281, n31282, n31283, n31284, n31285, n31315, n40670, n40675, n40676, n40677, n43855]
  simp only [Nat.zero_mul, Nat.zero_or, Nat.or_zero, Nat.add_zero, if_pos lt, if_pos pos,
    if_neg (Nat.not_lt.mpr le), slice, Nat.div_one, Nat.pow_zero]
  have b : v[1264]! / 2 ^ v[31253]! % 2 = 0 ∨ v[1264]! / 2 ^ v[31253]! % 2 = 1 := by omega
  rcases bit h 34 (by decide +kernel) (by decide) with e|e <;>
    rcases bit h 1263 (by decide +kernel) (by decide) with f|f <;>
    rcases bit h 31273 (by decide +kernel) (by decide) with g|g <;>
    rcases bit h 31264 (by decide +kernel) (by decide) with j|j <;>
    rcases b with k|k <;>
    simp [e,f,g,j,k,lt]

theorem keep (v : Array Nat) (i x : Nat) (h : v[i]! = x) :
    v.setIfInBounds i x = v := by
  subst x
  apply Array.ext (by simp)
  intro j _ hj
  by_cases e : i = j
  · subst i; simp [hj]
  · exact Array.getElem_setIfInBounds_ne hj e

-- Replace the six D inputs, keeping exactly the other next registers
-- and the current cycle's sampled outputs. This overlay therefore affects
-- the next cycle of the existing 64-hart feedback machine.
def install (s : Array Nat) (r : Registers) :=
  let a := s.setIfInBounds 1225 r.data
  let a := a.setIfInBounds 1226 r.error
  let a := a.setIfInBounds 1227 r.tag
  let a := a.setIfInBounds 1228 r.valid
  let a := a.setIfInBounds 1229 r.reading
  a.setIfInBounds 1230 r.sectors

def patch (m : Module) (base : Feedback.Shared) (v : Array Nat → BitVec 1 → (Nat → Nat) → Array Nat) :
    Feedback.Shared := fun q rst u =>
  let result := base q rst u
  (result.1, install result.2 (m.next (pins (v q rst u))))

theorem patch_eq (base : Feedback.Shared) (v : Array Nat → BitVec 1 → (Nat → Nat) → Array Nat)
    (agree : ∀ q rst u, install (base q rst u).2 (responses.next (pins (v q rst u))) = (base q rst u).2) :
    patch responses base v = base := by
  funext q rst u
  simp only [patch,agree]

def edge (g : Raw) (d : FabricReset.Cert.Source) (m : Module) : Feedback.Shared :=
  patch m (Feedback.source (g.graph d)) fun q rst u =>
    all g d (fun j => q.getD j 0) (FabricReset.drive resetIndex rst u)

theorem overlay (v s : Array Nat) (hv : Live v)
    (save : ∀ j n, j < 1231 → slot raw source j = n → s[j]! = v[n]!) :
    install s (responses.next (pins v)) = s := by
  rw [← registers hv]
  unfold install commit
  simp only
  rw [keep _ _ _ (save 1225 88757 (by decide) (by decide +kernel)),
      keep _ _ _ (save 1226 88775 (by decide) (by decide +kernel)),
      keep _ _ _ (save 1227 88777 (by decide) (by decide +kernel)),
      keep _ _ _ (save 1228 88782 (by decide) (by decide +kernel)),
      keep _ _ _ (save 1229 88801 (by decide) (by decide +kernel)),
      keep _ _ _ (save 1230 88808 (by decide) (by decide +kernel))]

theorem installed (q u : Nat → Nat) :
    let s := run (raw.graph source)
      (FabricReset.pack (raw.graph source).state q)
      (FabricReset.pack (raw.graph source).inputs u)
    install s.2 (responses.next (pins (all raw source q u))) = s.2 := by
  intro s
  have save (j n : Nat) (hj : j < 1231) (hp : slot raw source j = n) :
      s.2[j]! = (all raw source q u)[n]! := by
    subst n
    exact successor raw source (FabricReset.pack (raw.graph source).state q)
        (FabricReset.pack (raw.graph source).inputs u) j hj
  exact overlay (all raw source q u) s.2 (live q u) save

set_option maxHeartbeats 500000
theorem generic (g : Raw) (d : FabricReset.Cert.Source)
    (agree : ∀ q u,
      let s := run (g.graph d)
        (FabricReset.pack (g.graph d).state q) (FabricReset.pack (g.graph d).inputs u)
      install s.2 (responses.next (pins (all g d q u))) = s.2) :
    edge g d responses = Feedback.source (g.graph d) :=
  patch_eq (Feedback.source (g.graph d))
    (fun q rst u => all g d (fun j => q.getD j 0) (FabricReset.drive resetIndex rst u))
    fun q rst u => agree (fun j => q.getD j 0) (FabricReset.drive resetIndex rst u)

theorem edgeEq : edge raw source responses = Feedback.source Images.sharedHW :=
  generic raw source installed

noncomputable def controller (src : BoomSRAM.Bytes) : Option Feedback.Shared :=
  if src = responses.render then some (edge raw source responses) else none

theorem selected (src : BoomSRAM.Bytes) (ok : src = responses.render) :
    controller src = some (SV.controller (SV.emit Images.sharedHW)) := by
  unfold controller
  rewrite [if_pos ok]
  exact congrArg some (edgeEq.trans (SV.controllerEq Images.sharedHW).symm)

theorem nativeEq :
    controller native = some (SV.controller (SV.emit Images.sharedHW)) :=
  selected native hwBytes

theorem referenceEq :
    controller reference = some (SV.controller (SV.emit Images.sharedRef)) := by
  have eq : Images.sharedHW = Images.sharedRef := rfl
  exact (selected reference refBytes).trans
    (congrArg (fun g => some (SV.controller (SV.emit g))) eq)

def Certified : Prop :=
  native = responses.render ∧ reference = responses.render ∧
  controller native = some (SV.controller (SV.emit Images.sharedHW)) ∧
  controller reference = some (SV.controller (SV.emit Images.sharedRef)) ∧
  ∀ q u, let v := all raw source q u
         active (pins v) = bank q ∧
         execute native (pins v) = some (observe v,commit v) ∧
         execute reference (pins v) = some (observe v,commit v)

theorem coupled {v : Array Nat} (ok : Live v) (b : BoomSRAM.Bytes) (bytes : b = responses.render) :
    execute b (pins v) = some (observe v,commit v) := by
  rw [execute, if_pos bytes,outputs ok,registers ok]

theorem checked : Certified := by
  refine ⟨hwBytes,refBytes,nativeEq,referenceEq,?_⟩
  intro q u v
  have ok : Live v := live q u
  exact ⟨sampled q u,coupled ok _ hwBytes,coupled ok _ refBytes⟩

end BoomFabricSource
