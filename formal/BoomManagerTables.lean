import BoomManager

/- Structural certificates for the repeated edge networks. Only row
   numbers vary between instances. Every row, width and predecessor
   test below is checked against the imported graph in the kernel. -/
namespace BoomManager
open CIRCTSSA BoomFabric BoomFabric.SourceGraph
open BoomFabricSource (Live)
open Private.Next (prior)
set_option maxHeartbeats 32000000
set_option maxRecDepth 30000
set_option synthInstance.maxSize 4096

structure Update where
  field : Field
  lane : Nat
  driver : Nat
  next : Array Nat → Nat
  valid : Bool
  agree : valid = true → ∀ v, Live v → v[driver]! = next v

def Update.pos (t : Update) := index t.field t.lane
def Update.accepts (t : Update) : Bool :=
  t.valid && t.pos < 1231 && slot raw source t.pos == t.driver &&
    raw.sizes.read 19 (35 + t.pos) == t.field.cell.width

theorem signal {v : Array Nat} (h : Live v) (i : Nat) (eq : raw.sizes.read 19 i = 1)
    (hi : i < 88809) : v[i]! = (flag v i).toNat :=
  BoomBus.bistable _ (BoomFabricSource.bit h _ eq hi)

structure ResetBit where
  f : Field
  lane : Nat
  x : Nat
  n1 : Nat
  n2 : Nat
  n3 : Nat

namespace ResetBit

def check (t : ResetBit) := decide (
    t.f.cell.mode = .copy ∧
    t.f.cell.width = 1 ∧
    raw.sizes.read 19 34 = 1 ∧
    34 < 88809 ∧
    raw.sizes.read 19 t.x = 1 ∧
    t.x < 88809 ∧
    raw.sizes.read 19 t.x = t.f.cell.width ∧
    t.x < 88809 ∧
    1266 ≤ t.n3 ∧
    t.n3 < 88809 ∧
    raw.node t.n3 = ⟨.constant,1,1,0,0⟩ ∧
    1266 ≤ t.n2 ∧
    t.n2 < 88809 ∧
    raw.node t.n2 = ⟨.xor,1,34,t.n3,0⟩ ∧
    34 < t.n2 ∧
    t.n3 < t.n2 ∧
    1266 ≤ t.n1 ∧
    t.n1 < 88809 ∧
    raw.node t.n1 = ⟨.and,1,t.n2,t.x,0⟩ ∧
    t.n2 < t.n1 ∧
    t.x < t.n1)

def toUpdate (t : ResetBit) : Update :=
  ⟨t.f,t.lane,t.n1,fun v => step t.f t.lane v false false v[t.x]! 0,check t,by
    intro valid v h
    unfold check at valid
    rw [decide_eq_true_eq] at valid
    obtain ⟨md,width,b0,l0,b1,l1,_sxx,_hxx,lo0,hi0,m0,lo1,hi1,m1,_p1_0,_p1_1,lo2,hi2,m2,_p2_0,_p2_1⟩ := valid
    have b0x := signal h 34 b0 l0
    have b1x := signal h t.x b1 l1
    have z0 := h.atNode t.n3 _ m0 lo0 hi0
    have z1 := h.atNode t.n2 _ m1 lo1 hi1
    have z2 := h.atNode t.n1 _ m2 lo2 hi2
    simp (disch := assumption) only [denote, prior] at z0 z1 z2
    simp only [step, normalize, md, Mode.edge, z0, z1, z2, b0x, b1x]
    cases flag v 34 <;> cases flag v t.x <;> rfl⟩

end ResetBit

structure ResetWord where
  f : Field
  lane : Nat
  x : Nat
  n1 : Nat
  n2 : Nat
  n3 : Nat
  n4 : Nat

namespace ResetWord

def check (t : ResetWord) := decide (
    t.f.cell.mode = .copy ∧
    raw.sizes.read 19 34 = 1 ∧
    34 < 88809 ∧
    raw.sizes.read 19 t.x = t.f.cell.width ∧
    t.x < 88809 ∧
    1266 ≤ t.n3 ∧
    t.n3 < 88809 ∧
    raw.node t.n3 = ⟨.constant,1,1,0,0⟩ ∧
    1266 ≤ t.n2 ∧
    t.n2 < 88809 ∧
    raw.node t.n2 = ⟨.xor,1,34,t.n3,0⟩ ∧
    34 < t.n2 ∧
    t.n3 < t.n2 ∧
    1266 ≤ t.n4 ∧
    t.n4 < 88809 ∧
    raw.node t.n4 = ⟨.constant,t.f.cell.width,0,0,0⟩ ∧
    1266 ≤ t.n1 ∧
    t.n1 < 88809 ∧
    raw.node t.n1 = ⟨.mux,t.f.cell.width,t.n2,t.x,t.n4⟩ ∧
    t.n2 < t.n1 ∧
    t.x < t.n1 ∧
    t.n4 < t.n1)

def toUpdate (t : ResetWord) : Update :=
  ⟨t.f,t.lane,t.n1,fun v => step t.f t.lane v false false v[t.x]! 0,check t,by
    intro valid v h
    unfold check at valid
    rw [decide_eq_true_eq] at valid
    obtain ⟨md,b0,l0,_sxx,_hxx,lo0,hi0,m0,lo1,hi1,m1,_p1_0,_p1_1,lo2,hi2,m2,lo3,hi3,m3,_p3_0,_p3_1,_p3_2⟩ := valid
    have b0x := signal h 34 b0 l0
    have z0 := h.atNode t.n3 _ m0 lo0 hi0
    have z1 := h.atNode t.n2 _ m1 lo1 hi1
    have z2 := h.atNode t.n4 _ m2 lo2 hi2
    have z3 := h.atNode t.n1 _ m3 lo3 hi3
    simp (disch := assumption) only [denote, prior] at z0 z1 z2 z3
    simp only [step, normalize, md, Mode.edge, z0, z1, z2, z3, b0x]
    cases flag v 34 <;> rfl⟩

end ResetWord

structure Load where
  f : Field
  lane : Nat
  a : Nat
  x : Nat
  n2 : Nat
  n3 : Nat
  n4 : Nat
  n5 : Nat
  n6 : Nat
  n7 : Nat
  n8 : Nat

namespace Load

def check (t : Load) := decide (
    t.f.cell.mode = .load ∧
    raw.sizes.read 19 34 = 1 ∧
    34 < 88809 ∧
    raw.sizes.read 19 t.a = 1 ∧
    t.a < 88809 ∧
    raw.sizes.read 19 t.x = t.f.cell.width ∧
    t.x < 88809 ∧
    1266 ≤ t.n3 ∧
    t.n3 < 88809 ∧
    raw.node t.n3 = ⟨.or,1,34,t.a,0⟩ ∧
    34 < t.n3 ∧
    t.a < t.n3 ∧
    1266 ≤ t.n7 ∧
    t.n7 < 88809 ∧
    raw.node t.n7 = ⟨.constant,1,1,0,0⟩ ∧
    1266 ≤ t.n6 ∧
    t.n6 < 88809 ∧
    raw.node t.n6 = ⟨.xor,1,t.a,t.n7,0⟩ ∧
    t.a < t.n6 ∧
    t.n7 < t.n6 ∧
    1266 ≤ t.n5 ∧
    t.n5 < 88809 ∧
    raw.node t.n5 = ⟨.or,1,34,t.n6,0⟩ ∧
    34 < t.n5 ∧
    t.n6 < t.n5 ∧
    1266 ≤ t.n8 ∧
    t.n8 < 88809 ∧
    raw.node t.n8 = ⟨.constant,t.f.cell.width,0,0,0⟩ ∧
    1266 ≤ t.n4 ∧
    t.n4 < 88809 ∧
    raw.node t.n4 = ⟨.mux,t.f.cell.width,t.n5,t.n8,t.x⟩ ∧
    t.n5 < t.n4 ∧
    t.n8 < t.n4 ∧
    t.x < t.n4 ∧
    1266 ≤ t.n2 ∧
    t.n2 < 88809 ∧
    raw.node t.n2 = ⟨.mux,t.f.cell.width,t.n3,t.n4,(35 + index t.f t.lane)⟩ ∧
    t.n3 < t.n2 ∧
    t.n4 < t.n2 ∧
    (35 + index t.f t.lane) < t.n2)

def toUpdate (t : Load) : Update :=
  ⟨t.f,t.lane,t.n2,fun v => step t.f t.lane v (flag v t.a) false v[t.x]! 0,check t,by
    intro valid v h
    unfold check at valid
    rw [decide_eq_true_eq] at valid
    obtain ⟨md,b0,l0,b1,l1,_sxx,_hxx,lo0,hi0,m0,_p0_0,_p0_1,lo1,hi1,m1,lo2,hi2,m2,_p2_0,_p2_1,lo3,hi3,m3,_p3_0,_p3_1,lo4,hi4,m4,lo5,hi5,m5,_p5_0,_p5_1,_p5_2,lo6,hi6,m6,_p6_0,_p6_1,_p6_2⟩ := valid
    have b0x := signal h 34 b0 l0
    have b1x := signal h t.a b1 l1
    have z0 := h.atNode t.n3 _ m0 lo0 hi0
    have z1 := h.atNode t.n7 _ m1 lo1 hi1
    have z2 := h.atNode t.n6 _ m2 lo2 hi2
    have z3 := h.atNode t.n5 _ m3 lo3 hi3
    have z4 := h.atNode t.n8 _ m4 lo4 hi4
    have z5 := h.atNode t.n4 _ m5 lo5 hi5
    have z6 := h.atNode t.n2 _ m6 lo6 hi6
    simp (disch := assumption) only [denote, prior] at z0 z1 z2 z3 z4 z5 z6
    simp only [step, normalize, md, Mode.edge, z0, z1, z2, z3, z4, z5, z6, b0x, b1x]
    cases flag v 34 <;> cases flag v t.a <;> rfl⟩

end Load

structure Reserve where
  f : Field
  lane : Nat
  a : Nat
  x : Nat
  n2 : Nat
  n3 : Nat
  n4 : Nat
  n5 : Nat
  n6 : Nat
  n7 : Nat
  n8 : Nat

namespace Reserve

def check (t : Reserve) := decide (
    t.f.cell.mode = .load ∧
    raw.sizes.read 19 34 = 1 ∧
    34 < 88809 ∧
    raw.sizes.read 19 t.a = 1 ∧
    t.a < 88809 ∧
    raw.sizes.read 19 t.x = t.f.cell.width ∧
    t.x < 88809 ∧
    1266 ≤ t.n3 ∧
    t.n3 < 88809 ∧
    raw.node t.n3 = ⟨.or,1,34,t.a,0⟩ ∧
    34 < t.n3 ∧
    t.a < t.n3 ∧
    1266 ≤ t.n6 ∧
    t.n6 < 88809 ∧
    raw.node t.n6 = ⟨.constant,1,1,0,0⟩ ∧
    1266 ≤ t.n5 ∧
    t.n5 < 88809 ∧
    raw.node t.n5 = ⟨.xor,1,34,t.n6,0⟩ ∧
    34 < t.n5 ∧
    t.n6 < t.n5 ∧
    1266 ≤ t.n7 ∧
    t.n7 < 88809 ∧
    raw.node t.n7 = ⟨.mux,t.f.cell.width,t.a,t.x,(35 + index t.f t.lane)⟩ ∧
    t.a < t.n7 ∧
    t.x < t.n7 ∧
    (35 + index t.f t.lane) < t.n7 ∧
    1266 ≤ t.n8 ∧
    t.n8 < 88809 ∧
    raw.node t.n8 = ⟨.constant,t.f.cell.width,0,0,0⟩ ∧
    1266 ≤ t.n4 ∧
    t.n4 < 88809 ∧
    raw.node t.n4 = ⟨.mux,t.f.cell.width,t.n5,t.n7,t.n8⟩ ∧
    t.n5 < t.n4 ∧
    t.n7 < t.n4 ∧
    t.n8 < t.n4 ∧
    1266 ≤ t.n2 ∧
    t.n2 < 88809 ∧
    raw.node t.n2 = ⟨.mux,t.f.cell.width,t.n3,t.n4,(35 + index t.f t.lane)⟩ ∧
    t.n3 < t.n2 ∧
    t.n4 < t.n2 ∧
    (35 + index t.f t.lane) < t.n2)

def toUpdate (t : Reserve) : Update :=
  ⟨t.f,t.lane,t.n2,fun v => step t.f t.lane v (flag v t.a) false v[t.x]! 0,check t,by
    intro valid v h
    unfold check at valid
    rw [decide_eq_true_eq] at valid
    obtain ⟨md,b0,l0,b1,l1,_sxx,_hxx,lo0,hi0,m0,_p0_0,_p0_1,lo1,hi1,m1,lo2,hi2,m2,_p2_0,_p2_1,lo3,hi3,m3,_p3_0,_p3_1,_p3_2,lo4,hi4,m4,lo5,hi5,m5,_p5_0,_p5_1,_p5_2,lo6,hi6,m6,_p6_0,_p6_1,_p6_2⟩ := valid
    have b0x := signal h 34 b0 l0
    have b1x := signal h t.a b1 l1
    have z0 := h.atNode t.n3 _ m0 lo0 hi0
    have z1 := h.atNode t.n6 _ m1 lo1 hi1
    have z2 := h.atNode t.n5 _ m2 lo2 hi2
    have z3 := h.atNode t.n7 _ m3 lo3 hi3
    have z4 := h.atNode t.n8 _ m4 lo4 hi4
    have z5 := h.atNode t.n4 _ m5 lo5 hi5
    have z6 := h.atNode t.n2 _ m6 lo6 hi6
    simp (disch := assumption) only [denote, prior] at z0 z1 z2 z3 z4 z5 z6
    simp only [step, normalize, md, Mode.edge, z0, z1, z2, z3, z4, z5, z6, b0x, b1x]
    cases flag v 34 <;> cases flag v t.a <;> rfl⟩

end Reserve

structure SetClear where
  f : Field
  lane : Nat
  a : Nat
  b : Nat
  n2 : Nat
  n3 : Nat
  n4 : Nat
  n5 : Nat
  n6 : Nat
  n7 : Nat
  n8 : Nat
  n9 : Nat
  n10 : Nat

namespace SetClear

def check (t : SetClear) := decide (
    t.f.cell.mode = .rise ∧
    raw.sizes.read 19 34 = 1 ∧
    34 < 88809 ∧
    raw.sizes.read 19 t.a = 1 ∧
    t.a < 88809 ∧
    raw.sizes.read 19 t.b = 1 ∧
    t.b < 88809 ∧
    raw.sizes.read 19 (35 + index t.f t.lane) = 1 ∧
    (35 + index t.f t.lane) < 88809 ∧
    1266 ≤ t.n4 ∧
    t.n4 < 88809 ∧
    raw.node t.n4 = ⟨.or,1,34,t.b,0⟩ ∧
    34 < t.n4 ∧
    t.b < t.n4 ∧
    1266 ≤ t.n3 ∧
    t.n3 < 88809 ∧
    raw.node t.n3 = ⟨.or,1,t.n4,t.a,0⟩ ∧
    t.n4 < t.n3 ∧
    t.a < t.n3 ∧
    1266 ≤ t.n8 ∧
    t.n8 < 88809 ∧
    raw.node t.n8 = ⟨.constant,1,1,0,0⟩ ∧
    1266 ≤ t.n7 ∧
    t.n7 < 88809 ∧
    raw.node t.n7 = ⟨.xor,1,34,t.n8,0⟩ ∧
    34 < t.n7 ∧
    t.n8 < t.n7 ∧
    1266 ≤ t.n9 ∧
    t.n9 < 88809 ∧
    raw.node t.n9 = ⟨.xor,1,t.b,t.n8,0⟩ ∧
    t.b < t.n9 ∧
    t.n8 < t.n9 ∧
    1266 ≤ t.n6 ∧
    t.n6 < 88809 ∧
    raw.node t.n6 = ⟨.and,1,t.n7,t.n9,0⟩ ∧
    t.n7 < t.n6 ∧
    t.n9 < t.n6 ∧
    1266 ≤ t.n10 ∧
    t.n10 < 88809 ∧
    raw.node t.n10 = ⟨.or,1,t.a,(35 + index t.f t.lane),0⟩ ∧
    t.a < t.n10 ∧
    (35 + index t.f t.lane) < t.n10 ∧
    1266 ≤ t.n5 ∧
    t.n5 < 88809 ∧
    raw.node t.n5 = ⟨.and,1,t.n6,t.n10,0⟩ ∧
    t.n6 < t.n5 ∧
    t.n10 < t.n5 ∧
    1266 ≤ t.n2 ∧
    t.n2 < 88809 ∧
    raw.node t.n2 = ⟨.mux,1,t.n3,t.n5,(35 + index t.f t.lane)⟩ ∧
    t.n3 < t.n2 ∧
    t.n5 < t.n2 ∧
    (35 + index t.f t.lane) < t.n2)

def toUpdate (t : SetClear) : Update :=
  ⟨t.f,t.lane,t.n2,fun v => step t.f t.lane v (flag v t.a) (flag v t.b) 0 0,check t,by
    intro valid v h
    unfold check at valid
    rw [decide_eq_true_eq] at valid
    obtain ⟨md,b0,l0,b1,l1,b2,l2,b3,l3,lo0,hi0,m0,_p0_0,_p0_1,lo1,hi1,m1,_p1_0,_p1_1,lo2,hi2,m2,lo3,hi3,m3,_p3_0,_p3_1,lo4,hi4,m4,_p4_0,_p4_1,lo5,hi5,m5,_p5_0,_p5_1,lo6,hi6,m6,_p6_0,_p6_1,lo7,hi7,m7,_p7_0,_p7_1,lo8,hi8,m8,_p8_0,_p8_1,_p8_2⟩ := valid
    have b0x := signal h 34 b0 l0
    have b1x := signal h t.a b1 l1
    have b2x := signal h t.b b2 l2
    have b3x := signal h (35 + index t.f t.lane) b3 l3
    have z0 := h.atNode t.n4 _ m0 lo0 hi0
    have z1 := h.atNode t.n3 _ m1 lo1 hi1
    have z2 := h.atNode t.n8 _ m2 lo2 hi2
    have z3 := h.atNode t.n7 _ m3 lo3 hi3
    have z4 := h.atNode t.n9 _ m4 lo4 hi4
    have z5 := h.atNode t.n6 _ m5 lo5 hi5
    have z6 := h.atNode t.n10 _ m6 lo6 hi6
    have z7 := h.atNode t.n5 _ m7 lo7 hi7
    have z8 := h.atNode t.n2 _ m8 lo8 hi8
    simp (disch := assumption) only [denote, prior] at z0 z1 z2 z3 z4 z5 z6 z7 z8
    simp only [step, normalize, md, Mode.edge, z0, z1, z2, z3, z4, z5, z6, z7, z8, b0x, b1x, b2x, b3x]
    cases flag v 34 <;> cases flag v t.a <;> cases flag v t.b <;> cases flag v (35 + index t.f t.lane) <;> rfl⟩

end SetClear

structure ClearSet where
  f : Field
  lane : Nat
  a : Nat
  b : Nat
  n2 : Nat
  n3 : Nat
  n4 : Nat
  n5 : Nat
  n6 : Nat
  n7 : Nat

namespace ClearSet

def check (t : ClearSet) := decide (
    t.f.cell.mode = .fall ∧
    raw.sizes.read 19 34 = 1 ∧
    34 < 88809 ∧
    raw.sizes.read 19 t.a = 1 ∧
    t.a < 88809 ∧
    raw.sizes.read 19 t.b = 1 ∧
    t.b < 88809 ∧
    1266 ≤ t.n4 ∧
    t.n4 < 88809 ∧
    raw.node t.n4 = ⟨.or,1,34,t.b,0⟩ ∧
    34 < t.n4 ∧
    t.b < t.n4 ∧
    1266 ≤ t.n3 ∧
    t.n3 < 88809 ∧
    raw.node t.n3 = ⟨.or,1,t.n4,t.a,0⟩ ∧
    t.n4 < t.n3 ∧
    t.a < t.n3 ∧
    1266 ≤ t.n7 ∧
    t.n7 < 88809 ∧
    raw.node t.n7 = ⟨.constant,1,1,0,0⟩ ∧
    1266 ≤ t.n6 ∧
    t.n6 < 88809 ∧
    raw.node t.n6 = ⟨.xor,1,34,t.n7,0⟩ ∧
    34 < t.n6 ∧
    t.n7 < t.n6 ∧
    1266 ≤ t.n5 ∧
    t.n5 < 88809 ∧
    raw.node t.n5 = ⟨.and,1,t.n6,t.b,0⟩ ∧
    t.n6 < t.n5 ∧
    t.b < t.n5 ∧
    1266 ≤ t.n2 ∧
    t.n2 < 88809 ∧
    raw.node t.n2 = ⟨.mux,1,t.n3,t.n5,(35 + index t.f t.lane)⟩ ∧
    t.n3 < t.n2 ∧
    t.n5 < t.n2 ∧
    (35 + index t.f t.lane) < t.n2)

def toUpdate (t : ClearSet) : Update :=
  ⟨t.f,t.lane,t.n2,fun v => step t.f t.lane v (flag v t.a) (flag v t.b) 0 0,check t,by
    intro valid v h
    unfold check at valid
    rw [decide_eq_true_eq] at valid
    obtain ⟨md,b0,l0,b1,l1,b2,l2,lo0,hi0,m0,_p0_0,_p0_1,lo1,hi1,m1,_p1_0,_p1_1,lo2,hi2,m2,lo3,hi3,m3,_p3_0,_p3_1,lo4,hi4,m4,_p4_0,_p4_1,lo5,hi5,m5,_p5_0,_p5_1,_p5_2⟩ := valid
    have b0x := signal h 34 b0 l0
    have b1x := signal h t.a b1 l1
    have b2x := signal h t.b b2 l2
    have z0 := h.atNode t.n4 _ m0 lo0 hi0
    have z1 := h.atNode t.n3 _ m1 lo1 hi1
    have z2 := h.atNode t.n7 _ m2 lo2 hi2
    have z3 := h.atNode t.n6 _ m3 lo3 hi3
    have z4 := h.atNode t.n5 _ m4 lo4 hi4
    have z5 := h.atNode t.n2 _ m5 lo5 hi5
    simp (disch := assumption) only [denote, prior] at z0 z1 z2 z3 z4 z5
    simp only [step, normalize, md, Mode.edge, z0, z1, z2, z3, z4, z5, b0x, b1x, b2x]
    cases flag v 34 <;> cases flag v t.a <;> cases flag v t.b <;> rfl⟩

end ClearSet

structure Tag where
  f : Field
  lane : Nat
  a : Nat
  b : Nat
  x : Nat
  y : Nat
  n4 : Nat
  n5 : Nat
  n6 : Nat
  n7 : Nat
  n8 : Nat
  n9 : Nat
  n10 : Nat
  n11 : Nat
  n12 : Nat
  n13 : Nat
  n14 : Nat

namespace Tag

def check (t : Tag) := decide (
    t.f.cell.mode = .capture ∧
    raw.sizes.read 19 34 = 1 ∧
    34 < 88809 ∧
    raw.sizes.read 19 t.a = 1 ∧
    t.a < 88809 ∧
    raw.sizes.read 19 t.b = 1 ∧
    t.b < 88809 ∧
    raw.sizes.read 19 t.x = t.f.cell.width ∧
    t.x < 88809 ∧
    raw.sizes.read 19 t.y = t.f.cell.width ∧
    t.y < 88809 ∧
    1266 ≤ t.n7 ∧
    t.n7 < 88809 ∧
    raw.node t.n7 = ⟨.constant,1,1,0,0⟩ ∧
    1266 ≤ t.n6 ∧
    t.n6 < 88809 ∧
    raw.node t.n6 = ⟨.xor,1,34,t.n7,0⟩ ∧
    34 < t.n6 ∧
    t.n7 < t.n6 ∧
    1266 ≤ t.n8 ∧
    t.n8 < 88809 ∧
    raw.node t.n8 = ⟨.xor,1,t.a,t.n7,0⟩ ∧
    t.a < t.n8 ∧
    t.n7 < t.n8 ∧
    1266 ≤ t.n5 ∧
    t.n5 < 88809 ∧
    raw.node t.n5 = ⟨.and,1,t.n6,t.n8,0⟩ ∧
    t.n6 < t.n5 ∧
    t.n8 < t.n5 ∧
    1266 ≤ t.n12 ∧
    t.n12 < 88809 ∧
    raw.node t.n12 = ⟨.and,1,t.a,t.n6,0⟩ ∧
    t.a < t.n12 ∧
    t.n6 < t.n12 ∧
    1266 ≤ t.n11 ∧
    t.n11 < 88809 ∧
    raw.node t.n11 = ⟨.xor,1,t.n12,t.n7,0⟩ ∧
    t.n12 < t.n11 ∧
    t.n7 < t.n11 ∧
    1266 ≤ t.n10 ∧
    t.n10 < 88809 ∧
    raw.node t.n10 = ⟨.or,1,t.n5,t.n11,0⟩ ∧
    t.n5 < t.n10 ∧
    t.n11 < t.n10 ∧
    1266 ≤ t.n13 ∧
    t.n13 < 88809 ∧
    raw.node t.n13 = ⟨.constant,t.f.cell.width,0,0,0⟩ ∧
    1266 ≤ t.n14 ∧
    t.n14 < 88809 ∧
    raw.node t.n14 = ⟨.mux,t.f.cell.width,t.b,t.x,t.y⟩ ∧
    t.b < t.n14 ∧
    t.x < t.n14 ∧
    t.y < t.n14 ∧
    1266 ≤ t.n9 ∧
    t.n9 < 88809 ∧
    raw.node t.n9 = ⟨.mux,t.f.cell.width,t.n10,t.n13,t.n14⟩ ∧
    t.n10 < t.n9 ∧
    t.n13 < t.n9 ∧
    t.n14 < t.n9 ∧
    1266 ≤ t.n4 ∧
    t.n4 < 88809 ∧
    raw.node t.n4 = ⟨.mux,t.f.cell.width,t.n5,(35 + index t.f t.lane),t.n9⟩ ∧
    t.n5 < t.n4 ∧
    (35 + index t.f t.lane) < t.n4 ∧
    t.n9 < t.n4)

def toUpdate (t : Tag) : Update :=
  ⟨t.f,t.lane,t.n4,fun v => step t.f t.lane v (flag v t.a) (flag v t.b) v[t.x]! v[t.y]!,check t,by
    intro valid v h
    unfold check at valid
    rw [decide_eq_true_eq] at valid
    obtain ⟨md,b0,l0,b1,l1,b2,l2,_sxx,_hxx,_sxy,_hxy,lo0,hi0,m0,lo1,hi1,m1,_p1_0,_p1_1,lo2,hi2,m2,_p2_0,_p2_1,lo3,hi3,m3,_p3_0,_p3_1,lo4,hi4,m4,_p4_0,_p4_1,lo5,hi5,m5,_p5_0,_p5_1,lo6,hi6,m6,_p6_0,_p6_1,lo7,hi7,m7,lo8,hi8,m8,_p8_0,_p8_1,_p8_2,lo9,hi9,m9,_p9_0,_p9_1,_p9_2,lo10,hi10,m10,_p10_0,_p10_1,_p10_2⟩ := valid
    have b0x := signal h 34 b0 l0
    have b1x := signal h t.a b1 l1
    have b2x := signal h t.b b2 l2
    have z0 := h.atNode t.n7 _ m0 lo0 hi0
    have z1 := h.atNode t.n6 _ m1 lo1 hi1
    have z2 := h.atNode t.n8 _ m2 lo2 hi2
    have z3 := h.atNode t.n5 _ m3 lo3 hi3
    have z4 := h.atNode t.n12 _ m4 lo4 hi4
    have z5 := h.atNode t.n11 _ m5 lo5 hi5
    have z6 := h.atNode t.n10 _ m6 lo6 hi6
    have z7 := h.atNode t.n13 _ m7 lo7 hi7
    have z8 := h.atNode t.n14 _ m8 lo8 hi8
    have z9 := h.atNode t.n9 _ m9 lo9 hi9
    have z10 := h.atNode t.n4 _ m10 lo10 hi10
    simp (disch := assumption) only [denote, prior] at z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10
    simp only [step, normalize, md, Mode.edge, z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, b0x, b1x, b2x]
    cases flag v 34 <;> cases flag v t.a <;> cases flag v t.b <;> rfl⟩

end Tag

-- Consecutive ranges in the flattened register ABI. Within each
-- family lane is the ordinal in the exported instance order.

def group388 : List Update := [
  ResetBit.toUpdate ⟨.acked_q,0,41233,41234,31213,31212⟩,
  ResetBit.toUpdate ⟨.acquire_q,0,41253,41254,31213,31212⟩,
  ResetWord.toUpdate ⟨.atomic_op_q,0,41262,41263,31213,31212,1380⟩,
  ResetWord.toUpdate ⟨.base_q,0,41264,41266,31213,31212,41265⟩,
  ResetWord.toUpdate ⟨.beat_q,0,41284,41286,31213,31212,41285⟩,
  ResetBit.toUpdate ⟨.denied_q,0,41356,41357,31213,31212⟩,
  ResetBit.toUpdate ⟨.eviction_q,0,41358,41359,31213,31212⟩,
  ResetBit.toUpdate ⟨.exclusive_q,0,41563,41564,31213,31212⟩,
  Load.toUpdate ⟨.hart_q,0,41569,40874,41574,41570,41573,41572,41571,31212,1380⟩,
  ResetWord.toUpdate ⟨.invalidates_q,0,43771,43772,31213,31212,28671⟩,
  ResetWord.toUpdate ⟨.last_q,0,43788,43789,31213,31212,41285⟩,
  ResetWord.toUpdate ⟨.mask_q,0,43832,43834,31213,31212,43833⟩,
  ResetWord.toUpdate ⟨.payload_q,0,43960,43962,31213,31212,43961⟩,
  ResetWord.toUpdate ⟨.probes_q,0,45383,45384,31213,31212,28671⟩,
  ResetWord.toUpdate ⟨.response_q,0,45395,45396,31213,31212,38962⟩,
  ResetWord.toUpdate ⟨.size_q,0,45397,45399,31213,31212,45398⟩,
  Tag.toUpdate ⟨.source_q,0,45408,28395,45415,45416,45419,45410,45401,45400,45409,45418,45413,45412,45411,45414,45417⟩,
  ResetWord.toUpdate ⟨.state_q,0,45468,45469,31213,31212,45398⟩,
  ResetBit.toUpdate ⟨.voluntary_q,0,45472,45473,31213,31212⟩,
  ResetBit.toUpdate ⟨.write_op_q,0,45477,45478,31213,31212⟩,
  ResetBit.toUpdate ⟨.acked_q,1,45691,45692,31213,31212⟩,
  ResetBit.toUpdate ⟨.acquire_q,1,45705,45706,31213,31212⟩,
  ResetWord.toUpdate ⟨.atomic_op_q,1,45707,45708,31213,31212,1380⟩,
  ResetWord.toUpdate ⟨.base_q,1,45709,45710,31213,31212,41265⟩,
  ResetWord.toUpdate ⟨.beat_q,1,45728,45729,31213,31212,41285⟩,
  ResetBit.toUpdate ⟨.denied_q,1,45744,45745,31213,31212⟩,
  ResetBit.toUpdate ⟨.eviction_q,1,45746,45747,31213,31212⟩,
  ResetBit.toUpdate ⟨.exclusive_q,1,45754,45755,31213,31212⟩,
  Load.toUpdate ⟨.hart_q,1,45760,40874,45765,45761,45764,45763,45762,31212,1380⟩,
  ResetWord.toUpdate ⟨.invalidates_q,1,47367,47368,31213,31212,28671⟩,
  ResetWord.toUpdate ⟨.last_q,1,47384,47385,31213,31212,41285⟩,
  ResetWord.toUpdate ⟨.mask_q,1,47422,47423,31213,31212,43833⟩,
  ResetWord.toUpdate ⟨.payload_q,1,47445,47446,31213,31212,43961⟩,
  ResetWord.toUpdate ⟨.probes_q,1,48661,48662,31213,31212,28671⟩,
  ResetWord.toUpdate ⟨.response_q,1,48673,48674,31213,31212,38962⟩,
  ResetWord.toUpdate ⟨.size_q,1,48675,48676,31213,31212,45398⟩,
  Tag.toUpdate ⟨.source_q,1,48685,28395,45415,45416,48694,48687,48678,48677,48686,48693,48690,48689,48688,48691,48692⟩,
  ResetWord.toUpdate ⟨.state_q,1,48740,48741,31213,31212,45398⟩,
  ResetBit.toUpdate ⟨.voluntary_q,1,48744,48745,31213,31212⟩,
  ResetBit.toUpdate ⟨.write_op_q,1,48749,48750,31213,31212⟩,
  ResetBit.toUpdate ⟨.acked_q,2,48963,48964,31213,31212⟩,
  ResetBit.toUpdate ⟨.acquire_q,2,48977,48978,31213,31212⟩,
  ResetWord.toUpdate ⟨.atomic_op_q,2,48979,48980,31213,31212,1380⟩,
  ResetWord.toUpdate ⟨.base_q,2,48981,48982,31213,31212,41265⟩,
  ResetWord.toUpdate ⟨.beat_q,2,49000,49001,31213,31212,41285⟩,
  ResetBit.toUpdate ⟨.denied_q,2,49016,49017,31213,31212⟩,
  ResetBit.toUpdate ⟨.eviction_q,2,49018,49019,31213,31212⟩,
  ResetBit.toUpdate ⟨.exclusive_q,2,49026,49027,31213,31212⟩,
  Load.toUpdate ⟨.hart_q,2,49032,40874,49037,49033,49036,49035,49034,31212,1380⟩,
  ResetWord.toUpdate ⟨.invalidates_q,2,50639,50640,31213,31212,28671⟩,
  ResetWord.toUpdate ⟨.last_q,2,50656,50657,31213,31212,41285⟩,
  ResetWord.toUpdate ⟨.mask_q,2,50694,50695,31213,31212,43833⟩,
  ResetWord.toUpdate ⟨.payload_q,2,50717,50718,31213,31212,43961⟩,
  ResetWord.toUpdate ⟨.probes_q,2,51933,51934,31213,31212,28671⟩,
  ResetWord.toUpdate ⟨.response_q,2,51945,51946,31213,31212,38962⟩,
  ResetWord.toUpdate ⟨.size_q,2,51947,51948,31213,31212,45398⟩]
theorem group388Valid : group388.all Update.accepts = true := by decide +kernel

def group444 : List Update := [
  Tag.toUpdate ⟨.source_q,2,51957,28395,45415,45416,51966,51959,51950,51949,51958,51965,51962,51961,51960,51963,51964⟩,
  ResetWord.toUpdate ⟨.state_q,2,52012,52013,31213,31212,45398⟩,
  ResetBit.toUpdate ⟨.voluntary_q,2,52016,52017,31213,31212⟩,
  ResetBit.toUpdate ⟨.write_op_q,2,52021,52022,31213,31212⟩,
  ResetBit.toUpdate ⟨.acked_q,3,52235,52236,31213,31212⟩,
  ResetBit.toUpdate ⟨.acquire_q,3,52249,52250,31213,31212⟩,
  ResetWord.toUpdate ⟨.atomic_op_q,3,52251,52252,31213,31212,1380⟩,
  ResetWord.toUpdate ⟨.base_q,3,52253,52254,31213,31212,41265⟩,
  ResetWord.toUpdate ⟨.beat_q,3,52272,52273,31213,31212,41285⟩,
  ResetBit.toUpdate ⟨.denied_q,3,52288,52289,31213,31212⟩,
  ResetBit.toUpdate ⟨.eviction_q,3,52290,52291,31213,31212⟩,
  ResetBit.toUpdate ⟨.exclusive_q,3,52298,52299,31213,31212⟩,
  Load.toUpdate ⟨.hart_q,3,52304,40874,52309,52305,52308,52307,52306,31212,1380⟩,
  ResetWord.toUpdate ⟨.invalidates_q,3,53911,53912,31213,31212,28671⟩,
  ResetWord.toUpdate ⟨.last_q,3,53928,53929,31213,31212,41285⟩,
  ResetWord.toUpdate ⟨.mask_q,3,53966,53967,31213,31212,43833⟩,
  ResetWord.toUpdate ⟨.payload_q,3,53989,53990,31213,31212,43961⟩,
  ResetWord.toUpdate ⟨.probes_q,3,55205,55206,31213,31212,28671⟩,
  ResetWord.toUpdate ⟨.response_q,3,55217,55218,31213,31212,38962⟩,
  ResetWord.toUpdate ⟨.size_q,3,55219,55220,31213,31212,45398⟩,
  Tag.toUpdate ⟨.source_q,3,55229,28395,45415,45416,55238,55231,55222,55221,55230,55237,55234,55233,55232,55235,55236⟩,
  ResetWord.toUpdate ⟨.state_q,3,55284,55285,31213,31212,45398⟩,
  ResetBit.toUpdate ⟨.voluntary_q,3,55288,55289,31213,31212⟩,
  ResetBit.toUpdate ⟨.write_op_q,3,55293,55294,31213,31212⟩,
  ResetBit.toUpdate ⟨.acked_q,4,55507,55508,31213,31212⟩,
  ResetBit.toUpdate ⟨.acquire_q,4,55521,55522,31213,31212⟩,
  ResetWord.toUpdate ⟨.atomic_op_q,4,55523,55524,31213,31212,1380⟩,
  ResetWord.toUpdate ⟨.base_q,4,55525,55526,31213,31212,41265⟩,
  ResetWord.toUpdate ⟨.beat_q,4,55544,55545,31213,31212,41285⟩,
  ResetBit.toUpdate ⟨.denied_q,4,55560,55561,31213,31212⟩,
  ResetBit.toUpdate ⟨.eviction_q,4,55562,55563,31213,31212⟩,
  ResetBit.toUpdate ⟨.exclusive_q,4,55570,55571,31213,31212⟩,
  Load.toUpdate ⟨.hart_q,4,55576,40874,55581,55577,55580,55579,55578,31212,1380⟩,
  ResetWord.toUpdate ⟨.invalidates_q,4,57183,57184,31213,31212,28671⟩,
  ResetWord.toUpdate ⟨.last_q,4,57200,57201,31213,31212,41285⟩,
  ResetWord.toUpdate ⟨.mask_q,4,57238,57239,31213,31212,43833⟩,
  ResetWord.toUpdate ⟨.payload_q,4,57261,57262,31213,31212,43961⟩,
  ResetWord.toUpdate ⟨.probes_q,4,58477,58478,31213,31212,28671⟩,
  ResetWord.toUpdate ⟨.response_q,4,58489,58490,31213,31212,38962⟩,
  ResetWord.toUpdate ⟨.size_q,4,58491,58492,31213,31212,45398⟩,
  Tag.toUpdate ⟨.source_q,4,58501,28395,45415,45416,58510,58503,58494,58493,58502,58509,58506,58505,58504,58507,58508⟩,
  ResetWord.toUpdate ⟨.state_q,4,58556,58557,31213,31212,45398⟩,
  ResetBit.toUpdate ⟨.voluntary_q,4,58560,58561,31213,31212⟩,
  ResetBit.toUpdate ⟨.write_op_q,4,58565,58566,31213,31212⟩,
  ResetBit.toUpdate ⟨.acked_q,5,58779,58780,31213,31212⟩,
  ResetBit.toUpdate ⟨.acquire_q,5,58793,58794,31213,31212⟩,
  ResetWord.toUpdate ⟨.atomic_op_q,5,58795,58796,31213,31212,1380⟩,
  ResetWord.toUpdate ⟨.base_q,5,58797,58798,31213,31212,41265⟩,
  ResetWord.toUpdate ⟨.beat_q,5,58816,58817,31213,31212,41285⟩,
  ResetBit.toUpdate ⟨.denied_q,5,58832,58833,31213,31212⟩,
  ResetBit.toUpdate ⟨.eviction_q,5,58834,58835,31213,31212⟩,
  ResetBit.toUpdate ⟨.exclusive_q,5,58842,58843,31213,31212⟩,
  Load.toUpdate ⟨.hart_q,5,58848,40874,58853,58849,58852,58851,58850,31212,1380⟩,
  ResetWord.toUpdate ⟨.invalidates_q,5,60455,60456,31213,31212,28671⟩,
  ResetWord.toUpdate ⟨.last_q,5,60472,60473,31213,31212,41285⟩,
  ResetWord.toUpdate ⟨.mask_q,5,60510,60511,31213,31212,43833⟩]
theorem group444Valid : group444.all Update.accepts = true := by decide +kernel

def group500 : List Update := [
  ResetWord.toUpdate ⟨.payload_q,5,60533,60534,31213,31212,43961⟩,
  ResetWord.toUpdate ⟨.probes_q,5,61749,61750,31213,31212,28671⟩,
  ResetWord.toUpdate ⟨.response_q,5,61761,61762,31213,31212,38962⟩,
  ResetWord.toUpdate ⟨.size_q,5,61763,61764,31213,31212,45398⟩,
  Tag.toUpdate ⟨.source_q,5,61773,28395,45415,45416,61782,61775,61766,61765,61774,61781,61778,61777,61776,61779,61780⟩,
  ResetWord.toUpdate ⟨.state_q,5,61828,61829,31213,31212,45398⟩,
  ResetBit.toUpdate ⟨.voluntary_q,5,61832,61833,31213,31212⟩,
  ResetBit.toUpdate ⟨.write_op_q,5,61837,61838,31213,31212⟩,
  ResetBit.toUpdate ⟨.acked_q,6,62051,62052,31213,31212⟩,
  ResetBit.toUpdate ⟨.acquire_q,6,62065,62066,31213,31212⟩,
  ResetWord.toUpdate ⟨.atomic_op_q,6,62067,62068,31213,31212,1380⟩,
  ResetWord.toUpdate ⟨.base_q,6,62069,62070,31213,31212,41265⟩,
  ResetWord.toUpdate ⟨.beat_q,6,62088,62089,31213,31212,41285⟩,
  ResetBit.toUpdate ⟨.denied_q,6,62104,62105,31213,31212⟩,
  ResetBit.toUpdate ⟨.eviction_q,6,62106,62107,31213,31212⟩,
  ResetBit.toUpdate ⟨.exclusive_q,6,62114,62115,31213,31212⟩,
  Load.toUpdate ⟨.hart_q,6,62120,40874,62125,62121,62124,62123,62122,31212,1380⟩,
  ResetWord.toUpdate ⟨.invalidates_q,6,63727,63728,31213,31212,28671⟩,
  ResetWord.toUpdate ⟨.last_q,6,63744,63745,31213,31212,41285⟩,
  ResetWord.toUpdate ⟨.mask_q,6,63782,63783,31213,31212,43833⟩,
  ResetWord.toUpdate ⟨.payload_q,6,63805,63806,31213,31212,43961⟩,
  ResetWord.toUpdate ⟨.probes_q,6,65021,65022,31213,31212,28671⟩,
  ResetWord.toUpdate ⟨.response_q,6,65033,65034,31213,31212,38962⟩,
  ResetWord.toUpdate ⟨.size_q,6,65035,65036,31213,31212,45398⟩,
  Tag.toUpdate ⟨.source_q,6,65045,28395,45415,45416,65054,65047,65038,65037,65046,65053,65050,65049,65048,65051,65052⟩,
  ResetWord.toUpdate ⟨.state_q,6,65100,65101,31213,31212,45398⟩,
  ResetBit.toUpdate ⟨.voluntary_q,6,65104,65105,31213,31212⟩,
  ResetBit.toUpdate ⟨.write_op_q,6,65109,65110,31213,31212⟩,
  ResetBit.toUpdate ⟨.acked_q,7,65322,65323,31213,31212⟩,
  ResetBit.toUpdate ⟨.acquire_q,7,65336,65337,31213,31212⟩,
  ResetWord.toUpdate ⟨.atomic_op_q,7,65338,65339,31213,31212,1380⟩,
  ResetWord.toUpdate ⟨.base_q,7,65340,65341,31213,31212,41265⟩,
  ResetWord.toUpdate ⟨.beat_q,7,65359,65360,31213,31212,41285⟩,
  ResetBit.toUpdate ⟨.denied_q,7,65375,65376,31213,31212⟩,
  ResetBit.toUpdate ⟨.eviction_q,7,65377,65378,31213,31212⟩,
  ResetBit.toUpdate ⟨.exclusive_q,7,65385,65386,31213,31212⟩,
  Load.toUpdate ⟨.hart_q,7,65391,40874,65396,65392,65395,65394,65393,31212,1380⟩,
  ResetWord.toUpdate ⟨.invalidates_q,7,66998,66999,31213,31212,28671⟩,
  ResetWord.toUpdate ⟨.last_q,7,67015,67016,31213,31212,41285⟩,
  ResetWord.toUpdate ⟨.mask_q,7,67053,67054,31213,31212,43833⟩,
  ResetWord.toUpdate ⟨.payload_q,7,67076,67077,31213,31212,43961⟩,
  ResetWord.toUpdate ⟨.probes_q,7,68292,68293,31213,31212,28671⟩,
  ResetWord.toUpdate ⟨.response_q,7,68304,68305,31213,31212,38962⟩,
  ResetWord.toUpdate ⟨.size_q,7,68306,68307,31213,31212,45398⟩,
  Tag.toUpdate ⟨.source_q,7,68316,28395,45415,45416,68325,68318,68309,68308,68317,68324,68321,68320,68319,68322,68323⟩,
  ResetWord.toUpdate ⟨.state_q,7,68371,68372,31213,31212,45398⟩,
  ResetBit.toUpdate ⟨.voluntary_q,7,68375,68376,31213,31212⟩,
  ResetBit.toUpdate ⟨.write_op_q,7,68380,68381,31213,31212⟩]
theorem group500Valid : group500.all Update.accepts = true := by decide +kernel

def group559 : List Update := [
  ClearSet.toUpdate ⟨.reservations_q,0,68542,68528,68547,68544,68543,68546,68545,68519⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,0,68528,43857,68552,68548,68551,68545,68519,68549,68550⟩,
  Load.toUpdate ⟨.reserved_size_q,0,68528,43852,68557,68548,68556,68554,68553,68519,68555⟩,
  ClearSet.toUpdate ⟨.reservations_q,1,68580,68566,68585,68582,68581,68584,68583,68558⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,1,68566,43857,68590,68586,68589,68583,68558,68587,68588⟩,
  Load.toUpdate ⟨.reserved_size_q,1,68566,43852,68595,68586,68594,68592,68591,68558,68593⟩,
  ClearSet.toUpdate ⟨.reservations_q,2,68618,68604,68623,68620,68619,68622,68621,68596⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,2,68604,43857,68628,68624,68627,68621,68596,68625,68626⟩,
  Load.toUpdate ⟨.reserved_size_q,2,68604,43852,68633,68624,68632,68630,68629,68596,68631⟩,
  ClearSet.toUpdate ⟨.reservations_q,3,68656,68642,68661,68658,68657,68660,68659,68634⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,3,68642,43857,68666,68662,68665,68659,68634,68663,68664⟩,
  Load.toUpdate ⟨.reserved_size_q,3,68642,43852,68671,68662,68670,68668,68667,68634,68669⟩,
  ClearSet.toUpdate ⟨.reservations_q,4,68694,68680,68699,68696,68695,68698,68697,68672⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,4,68680,43857,68704,68700,68703,68697,68672,68701,68702⟩,
  Load.toUpdate ⟨.reserved_size_q,4,68680,43852,68709,68700,68708,68706,68705,68672,68707⟩,
  ClearSet.toUpdate ⟨.reservations_q,5,68732,68718,68737,68734,68733,68736,68735,68710⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,5,68718,43857,68742,68738,68741,68735,68710,68739,68740⟩,
  Load.toUpdate ⟨.reserved_size_q,5,68718,43852,68747,68738,68746,68744,68743,68710,68745⟩,
  ClearSet.toUpdate ⟨.reservations_q,6,68770,68756,68775,68772,68771,68774,68773,68748⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,6,68756,43857,68780,68776,68779,68773,68748,68777,68778⟩,
  Load.toUpdate ⟨.reserved_size_q,6,68756,43852,68785,68776,68784,68782,68781,68748,68783⟩,
  ClearSet.toUpdate ⟨.reservations_q,7,68808,68794,68813,68810,68809,68812,68811,68786⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,7,68794,43857,68818,68814,68817,68811,68786,68815,68816⟩,
  Load.toUpdate ⟨.reserved_size_q,7,68794,43852,68823,68814,68822,68820,68819,68786,68821⟩,
  ClearSet.toUpdate ⟨.reservations_q,8,68846,68832,68851,68848,68847,68850,68849,68824⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,8,68832,43857,68856,68852,68855,68849,68824,68853,68854⟩,
  Load.toUpdate ⟨.reserved_size_q,8,68832,43852,68861,68852,68860,68858,68857,68824,68859⟩,
  ClearSet.toUpdate ⟨.reservations_q,9,68884,68870,68889,68886,68885,68888,68887,68862⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,9,68870,43857,68894,68890,68893,68887,68862,68891,68892⟩,
  Load.toUpdate ⟨.reserved_size_q,9,68870,43852,68899,68890,68898,68896,68895,68862,68897⟩,
  ClearSet.toUpdate ⟨.reservations_q,10,68922,68908,68927,68924,68923,68926,68925,68900⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,10,68908,43857,68932,68928,68931,68925,68900,68929,68930⟩,
  Load.toUpdate ⟨.reserved_size_q,10,68908,43852,68937,68928,68936,68934,68933,68900,68935⟩,
  ClearSet.toUpdate ⟨.reservations_q,11,68960,68946,68965,68962,68961,68964,68963,68938⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,11,68946,43857,68970,68966,68969,68963,68938,68967,68968⟩,
  Load.toUpdate ⟨.reserved_size_q,11,68946,43852,68975,68966,68974,68972,68971,68938,68973⟩,
  ClearSet.toUpdate ⟨.reservations_q,12,68998,68984,69003,69000,68999,69002,69001,68976⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,12,68984,43857,69008,69004,69007,69001,68976,69005,69006⟩,
  Load.toUpdate ⟨.reserved_size_q,12,68984,43852,69013,69004,69012,69010,69009,68976,69011⟩,
  ClearSet.toUpdate ⟨.reservations_q,13,69036,69022,69041,69038,69037,69040,69039,69014⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,13,69022,43857,69046,69042,69045,69039,69014,69043,69044⟩,
  Load.toUpdate ⟨.reserved_size_q,13,69022,43852,69051,69042,69050,69048,69047,69014,69049⟩,
  ClearSet.toUpdate ⟨.reservations_q,14,69074,69060,69079,69076,69075,69078,69077,69052⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,14,69060,43857,69084,69080,69083,69077,69052,69081,69082⟩,
  Load.toUpdate ⟨.reserved_size_q,14,69060,43852,69089,69080,69088,69086,69085,69052,69087⟩,
  ClearSet.toUpdate ⟨.reservations_q,15,69112,69098,69117,69114,69113,69116,69115,69090⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,15,69098,43857,69122,69118,69121,69115,69090,69119,69120⟩,
  Load.toUpdate ⟨.reserved_size_q,15,69098,43852,69127,69118,69126,69124,69123,69090,69125⟩,
  ClearSet.toUpdate ⟨.reservations_q,16,69150,69136,69155,69152,69151,69154,69153,69128⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,16,69136,43857,69160,69156,69159,69153,69128,69157,69158⟩,
  Load.toUpdate ⟨.reserved_size_q,16,69136,43852,69165,69156,69164,69162,69161,69128,69163⟩,
  ClearSet.toUpdate ⟨.reservations_q,17,69188,69174,69193,69190,69189,69192,69191,69166⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,17,69174,43857,69198,69194,69197,69191,69166,69195,69196⟩,
  Load.toUpdate ⟨.reserved_size_q,17,69174,43852,69203,69194,69202,69200,69199,69166,69201⟩,
  ClearSet.toUpdate ⟨.reservations_q,18,69226,69212,69231,69228,69227,69230,69229,69204⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,18,69212,43857,69236,69232,69235,69229,69204,69233,69234⟩]
theorem group559Valid : group559.all Update.accepts = true := by decide +kernel

def group615 : List Update := [
  Load.toUpdate ⟨.reserved_size_q,18,69212,43852,69241,69232,69240,69238,69237,69204,69239⟩,
  ClearSet.toUpdate ⟨.reservations_q,19,69264,69250,69269,69266,69265,69268,69267,69242⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,19,69250,43857,69274,69270,69273,69267,69242,69271,69272⟩,
  Load.toUpdate ⟨.reserved_size_q,19,69250,43852,69279,69270,69278,69276,69275,69242,69277⟩,
  ClearSet.toUpdate ⟨.reservations_q,20,69302,69288,69307,69304,69303,69306,69305,69280⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,20,69288,43857,69312,69308,69311,69305,69280,69309,69310⟩,
  Load.toUpdate ⟨.reserved_size_q,20,69288,43852,69317,69308,69316,69314,69313,69280,69315⟩,
  ClearSet.toUpdate ⟨.reservations_q,21,69340,69326,69345,69342,69341,69344,69343,69318⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,21,69326,43857,69350,69346,69349,69343,69318,69347,69348⟩,
  Load.toUpdate ⟨.reserved_size_q,21,69326,43852,69355,69346,69354,69352,69351,69318,69353⟩,
  ClearSet.toUpdate ⟨.reservations_q,22,69378,69364,69383,69380,69379,69382,69381,69356⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,22,69364,43857,69388,69384,69387,69381,69356,69385,69386⟩,
  Load.toUpdate ⟨.reserved_size_q,22,69364,43852,69393,69384,69392,69390,69389,69356,69391⟩,
  ClearSet.toUpdate ⟨.reservations_q,23,69416,69402,69421,69418,69417,69420,69419,69394⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,23,69402,43857,69426,69422,69425,69419,69394,69423,69424⟩,
  Load.toUpdate ⟨.reserved_size_q,23,69402,43852,69431,69422,69430,69428,69427,69394,69429⟩,
  ClearSet.toUpdate ⟨.reservations_q,24,69454,69440,69459,69456,69455,69458,69457,69432⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,24,69440,43857,69464,69460,69463,69457,69432,69461,69462⟩,
  Load.toUpdate ⟨.reserved_size_q,24,69440,43852,69469,69460,69468,69466,69465,69432,69467⟩,
  ClearSet.toUpdate ⟨.reservations_q,25,69492,69478,69497,69494,69493,69496,69495,69470⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,25,69478,43857,69502,69498,69501,69495,69470,69499,69500⟩,
  Load.toUpdate ⟨.reserved_size_q,25,69478,43852,69507,69498,69506,69504,69503,69470,69505⟩,
  ClearSet.toUpdate ⟨.reservations_q,26,69530,69516,69535,69532,69531,69534,69533,69508⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,26,69516,43857,69540,69536,69539,69533,69508,69537,69538⟩,
  Load.toUpdate ⟨.reserved_size_q,26,69516,43852,69545,69536,69544,69542,69541,69508,69543⟩,
  ClearSet.toUpdate ⟨.reservations_q,27,69568,69554,69573,69570,69569,69572,69571,69546⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,27,69554,43857,69578,69574,69577,69571,69546,69575,69576⟩,
  Load.toUpdate ⟨.reserved_size_q,27,69554,43852,69583,69574,69582,69580,69579,69546,69581⟩,
  ClearSet.toUpdate ⟨.reservations_q,28,69606,69592,69611,69608,69607,69610,69609,69584⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,28,69592,43857,69616,69612,69615,69609,69584,69613,69614⟩,
  Load.toUpdate ⟨.reserved_size_q,28,69592,43852,69621,69612,69620,69618,69617,69584,69619⟩,
  ClearSet.toUpdate ⟨.reservations_q,29,69644,69630,69649,69646,69645,69648,69647,69622⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,29,69630,43857,69654,69650,69653,69647,69622,69651,69652⟩,
  Load.toUpdate ⟨.reserved_size_q,29,69630,43852,69659,69650,69658,69656,69655,69622,69657⟩,
  ClearSet.toUpdate ⟨.reservations_q,30,69682,69668,69687,69684,69683,69686,69685,69660⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,30,69668,43857,69692,69688,69691,69685,69660,69689,69690⟩,
  Load.toUpdate ⟨.reserved_size_q,30,69668,43852,69697,69688,69696,69694,69693,69660,69695⟩,
  ClearSet.toUpdate ⟨.reservations_q,31,69720,69706,69725,69722,69721,69724,69723,69698⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,31,69706,43857,69730,69726,69729,69723,69698,69727,69728⟩,
  Load.toUpdate ⟨.reserved_size_q,31,69706,43852,69735,69726,69734,69732,69731,69698,69733⟩,
  ClearSet.toUpdate ⟨.reservations_q,32,69758,69744,69763,69760,69759,69762,69761,69736⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,32,69744,43857,69768,69764,69767,69761,69736,69765,69766⟩,
  Load.toUpdate ⟨.reserved_size_q,32,69744,43852,69773,69764,69772,69770,69769,69736,69771⟩,
  ClearSet.toUpdate ⟨.reservations_q,33,69796,69782,69801,69798,69797,69800,69799,69774⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,33,69782,43857,69806,69802,69805,69799,69774,69803,69804⟩,
  Load.toUpdate ⟨.reserved_size_q,33,69782,43852,69811,69802,69810,69808,69807,69774,69809⟩,
  ClearSet.toUpdate ⟨.reservations_q,34,69834,69820,69839,69836,69835,69838,69837,69812⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,34,69820,43857,69844,69840,69843,69837,69812,69841,69842⟩,
  Load.toUpdate ⟨.reserved_size_q,34,69820,43852,69849,69840,69848,69846,69845,69812,69847⟩,
  ClearSet.toUpdate ⟨.reservations_q,35,69872,69858,69877,69874,69873,69876,69875,69850⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,35,69858,43857,69882,69878,69881,69875,69850,69879,69880⟩,
  Load.toUpdate ⟨.reserved_size_q,35,69858,43852,69887,69878,69886,69884,69883,69850,69885⟩,
  ClearSet.toUpdate ⟨.reservations_q,36,69910,69896,69915,69912,69911,69914,69913,69888⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,36,69896,43857,69920,69916,69919,69913,69888,69917,69918⟩,
  Load.toUpdate ⟨.reserved_size_q,36,69896,43852,69925,69916,69924,69922,69921,69888,69923⟩,
  ClearSet.toUpdate ⟨.reservations_q,37,69948,69934,69953,69950,69949,69952,69951,69926⟩]
theorem group615Valid : group615.all Update.accepts = true := by decide +kernel

def group671 : List Update := [
  Reserve.toUpdate ⟨.reserved_addr_q,37,69934,43857,69958,69954,69957,69951,69926,69955,69956⟩,
  Load.toUpdate ⟨.reserved_size_q,37,69934,43852,69963,69954,69962,69960,69959,69926,69961⟩,
  ClearSet.toUpdate ⟨.reservations_q,38,69986,69972,69991,69988,69987,69990,69989,69964⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,38,69972,43857,69996,69992,69995,69989,69964,69993,69994⟩,
  Load.toUpdate ⟨.reserved_size_q,38,69972,43852,70001,69992,70000,69998,69997,69964,69999⟩,
  ClearSet.toUpdate ⟨.reservations_q,39,70024,70010,70029,70026,70025,70028,70027,70002⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,39,70010,43857,70034,70030,70033,70027,70002,70031,70032⟩,
  Load.toUpdate ⟨.reserved_size_q,39,70010,43852,70039,70030,70038,70036,70035,70002,70037⟩,
  ClearSet.toUpdate ⟨.reservations_q,40,70062,70048,70067,70064,70063,70066,70065,70040⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,40,70048,43857,70072,70068,70071,70065,70040,70069,70070⟩,
  Load.toUpdate ⟨.reserved_size_q,40,70048,43852,70077,70068,70076,70074,70073,70040,70075⟩,
  ClearSet.toUpdate ⟨.reservations_q,41,70100,70086,70105,70102,70101,70104,70103,70078⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,41,70086,43857,70110,70106,70109,70103,70078,70107,70108⟩,
  Load.toUpdate ⟨.reserved_size_q,41,70086,43852,70115,70106,70114,70112,70111,70078,70113⟩,
  ClearSet.toUpdate ⟨.reservations_q,42,70138,70124,70143,70140,70139,70142,70141,70116⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,42,70124,43857,70148,70144,70147,70141,70116,70145,70146⟩,
  Load.toUpdate ⟨.reserved_size_q,42,70124,43852,70153,70144,70152,70150,70149,70116,70151⟩,
  ClearSet.toUpdate ⟨.reservations_q,43,70176,70162,70181,70178,70177,70180,70179,70154⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,43,70162,43857,70186,70182,70185,70179,70154,70183,70184⟩,
  Load.toUpdate ⟨.reserved_size_q,43,70162,43852,70191,70182,70190,70188,70187,70154,70189⟩,
  ClearSet.toUpdate ⟨.reservations_q,44,70214,70200,70219,70216,70215,70218,70217,70192⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,44,70200,43857,70224,70220,70223,70217,70192,70221,70222⟩,
  Load.toUpdate ⟨.reserved_size_q,44,70200,43852,70229,70220,70228,70226,70225,70192,70227⟩,
  ClearSet.toUpdate ⟨.reservations_q,45,70252,70238,70257,70254,70253,70256,70255,70230⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,45,70238,43857,70262,70258,70261,70255,70230,70259,70260⟩,
  Load.toUpdate ⟨.reserved_size_q,45,70238,43852,70267,70258,70266,70264,70263,70230,70265⟩,
  ClearSet.toUpdate ⟨.reservations_q,46,70290,70276,70295,70292,70291,70294,70293,70268⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,46,70276,43857,70300,70296,70299,70293,70268,70297,70298⟩,
  Load.toUpdate ⟨.reserved_size_q,46,70276,43852,70305,70296,70304,70302,70301,70268,70303⟩,
  ClearSet.toUpdate ⟨.reservations_q,47,70328,70314,70333,70330,70329,70332,70331,70306⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,47,70314,43857,70338,70334,70337,70331,70306,70335,70336⟩,
  Load.toUpdate ⟨.reserved_size_q,47,70314,43852,70343,70334,70342,70340,70339,70306,70341⟩,
  ClearSet.toUpdate ⟨.reservations_q,48,70366,70352,70371,70368,70367,70370,70369,70344⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,48,70352,43857,70376,70372,70375,70369,70344,70373,70374⟩,
  Load.toUpdate ⟨.reserved_size_q,48,70352,43852,70381,70372,70380,70378,70377,70344,70379⟩,
  ClearSet.toUpdate ⟨.reservations_q,49,70404,70390,70409,70406,70405,70408,70407,70382⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,49,70390,43857,70414,70410,70413,70407,70382,70411,70412⟩,
  Load.toUpdate ⟨.reserved_size_q,49,70390,43852,70419,70410,70418,70416,70415,70382,70417⟩,
  ClearSet.toUpdate ⟨.reservations_q,50,70442,70428,70447,70444,70443,70446,70445,70420⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,50,70428,43857,70452,70448,70451,70445,70420,70449,70450⟩,
  Load.toUpdate ⟨.reserved_size_q,50,70428,43852,70457,70448,70456,70454,70453,70420,70455⟩,
  ClearSet.toUpdate ⟨.reservations_q,51,70480,70466,70485,70482,70481,70484,70483,70458⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,51,70466,43857,70490,70486,70489,70483,70458,70487,70488⟩,
  Load.toUpdate ⟨.reserved_size_q,51,70466,43852,70495,70486,70494,70492,70491,70458,70493⟩,
  ClearSet.toUpdate ⟨.reservations_q,52,70518,70504,70523,70520,70519,70522,70521,70496⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,52,70504,43857,70528,70524,70527,70521,70496,70525,70526⟩,
  Load.toUpdate ⟨.reserved_size_q,52,70504,43852,70533,70524,70532,70530,70529,70496,70531⟩,
  ClearSet.toUpdate ⟨.reservations_q,53,70556,70542,70561,70558,70557,70560,70559,70534⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,53,70542,43857,70566,70562,70565,70559,70534,70563,70564⟩,
  Load.toUpdate ⟨.reserved_size_q,53,70542,43852,70571,70562,70570,70568,70567,70534,70569⟩,
  ClearSet.toUpdate ⟨.reservations_q,54,70594,70580,70599,70596,70595,70598,70597,70572⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,54,70580,43857,70604,70600,70603,70597,70572,70601,70602⟩,
  Load.toUpdate ⟨.reserved_size_q,54,70580,43852,70609,70600,70608,70606,70605,70572,70607⟩,
  ClearSet.toUpdate ⟨.reservations_q,55,70632,70618,70637,70634,70633,70636,70635,70610⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,55,70618,43857,70642,70638,70641,70635,70610,70639,70640⟩,
  Load.toUpdate ⟨.reserved_size_q,55,70618,43852,70647,70638,70646,70644,70643,70610,70645⟩]
theorem group671Valid : group671.all Update.accepts = true := by decide +kernel

def group727 : List Update := [
  ClearSet.toUpdate ⟨.reservations_q,56,70670,70656,70675,70672,70671,70674,70673,70648⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,56,70656,43857,70680,70676,70679,70673,70648,70677,70678⟩,
  Load.toUpdate ⟨.reserved_size_q,56,70656,43852,70685,70676,70684,70682,70681,70648,70683⟩,
  ClearSet.toUpdate ⟨.reservations_q,57,70708,70694,70713,70710,70709,70712,70711,70686⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,57,70694,43857,70718,70714,70717,70711,70686,70715,70716⟩,
  Load.toUpdate ⟨.reserved_size_q,57,70694,43852,70723,70714,70722,70720,70719,70686,70721⟩,
  ClearSet.toUpdate ⟨.reservations_q,58,70746,70732,70751,70748,70747,70750,70749,70724⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,58,70732,43857,70756,70752,70755,70749,70724,70753,70754⟩,
  Load.toUpdate ⟨.reserved_size_q,58,70732,43852,70761,70752,70760,70758,70757,70724,70759⟩,
  ClearSet.toUpdate ⟨.reservations_q,59,70784,70770,70789,70786,70785,70788,70787,70762⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,59,70770,43857,70794,70790,70793,70787,70762,70791,70792⟩,
  Load.toUpdate ⟨.reserved_size_q,59,70770,43852,70799,70790,70798,70796,70795,70762,70797⟩,
  ClearSet.toUpdate ⟨.reservations_q,60,70822,70808,70827,70824,70823,70826,70825,70800⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,60,70808,43857,70832,70828,70831,70825,70800,70829,70830⟩,
  Load.toUpdate ⟨.reserved_size_q,60,70808,43852,70837,70828,70836,70834,70833,70800,70835⟩,
  ClearSet.toUpdate ⟨.reservations_q,61,70860,70846,70865,70862,70861,70864,70863,70838⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,61,70846,43857,70870,70866,70869,70863,70838,70867,70868⟩,
  Load.toUpdate ⟨.reserved_size_q,61,70846,43852,70875,70866,70874,70872,70871,70838,70873⟩,
  ClearSet.toUpdate ⟨.reservations_q,62,70898,70884,70903,70900,70899,70902,70901,70876⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,62,70884,43857,70908,70904,70907,70901,70876,70905,70906⟩,
  Load.toUpdate ⟨.reserved_size_q,62,70884,43852,70913,70904,70912,70910,70909,70876,70911⟩,
  ClearSet.toUpdate ⟨.reservations_q,63,70936,70922,70941,70938,70937,70940,70939,70914⟩,
  Reserve.toUpdate ⟨.reserved_addr_q,63,70922,43857,70946,70942,70945,70939,70914,70943,70944⟩,
  Load.toUpdate ⟨.reserved_size_q,63,70922,43852,70951,70942,70950,70948,70947,70914,70949⟩]
theorem group727Valid : group727.all Update.accepts = true := by decide +kernel

def group751 : List Update := [
  SetClear.toUpdate ⟨.b_active_q,0,70990,70954,70998,70992,70991,70997,70996,70993,70955,70994,70995⟩,
  ClearSet.toUpdate ⟨.b_sent_q,0,70990,41846,71002,71000,70999,71001,70993,70955⟩,
  Load.toUpdate ⟨.b_slot_q,0,70990,71041,71043,71003,71042,71005,71004,70955,71006⟩,
  SetClear.toUpdate ⟨.d_active_q,0,71087,71053,71094,71089,71088,71093,71092,70993,70955,71090,71091⟩,
  Load.toUpdate ⟨.d_slot_q,0,71087,71131,71133,71095,71132,71097,71096,70955,71006⟩,
  SetClear.toUpdate ⟨.i_active_q,0,71151,43697,71158,71153,71152,71157,71156,70993,70955,71154,71155⟩,
  Load.toUpdate ⟨.i_slot_q,0,71151,71195,71197,71159,71196,71161,71160,70955,71006⟩,
  SetClear.toUpdate ⟨.b_active_q,1,71236,71200,71244,71238,71237,71243,71242,71239,71201,71240,71241⟩,
  ClearSet.toUpdate ⟨.b_sent_q,1,71236,41844,71248,71246,71245,71247,71239,71201⟩,
  Load.toUpdate ⟨.b_slot_q,1,71236,71287,71289,71249,71288,71251,71250,71201,71252⟩,
  SetClear.toUpdate ⟨.d_active_q,1,71326,71292,71333,71328,71327,71332,71331,71239,71201,71329,71330⟩,
  Load.toUpdate ⟨.d_slot_q,1,71326,71370,71372,71334,71371,71336,71335,71201,71252⟩,
  SetClear.toUpdate ⟨.i_active_q,1,71390,43670,71397,71392,71391,71396,71395,71239,71201,71393,71394⟩,
  Load.toUpdate ⟨.i_slot_q,1,71390,71434,71436,71398,71435,71400,71399,71201,71252⟩,
  SetClear.toUpdate ⟨.b_active_q,2,71475,71439,71483,71477,71476,71482,71481,71478,71440,71479,71480⟩,
  ClearSet.toUpdate ⟨.b_sent_q,2,71475,41826,71487,71485,71484,71486,71478,71440⟩,
  Load.toUpdate ⟨.b_slot_q,2,71475,71526,71528,71488,71527,71490,71489,71440,71491⟩,
  SetClear.toUpdate ⟨.d_active_q,2,71565,71531,71572,71567,71566,71571,71570,71478,71440,71568,71569⟩,
  Load.toUpdate ⟨.d_slot_q,2,71565,71609,71611,71573,71610,71575,71574,71440,71491⟩,
  SetClear.toUpdate ⟨.i_active_q,2,71629,43427,71636,71631,71630,71635,71634,71478,71440,71632,71633⟩,
  Load.toUpdate ⟨.i_slot_q,2,71629,71673,71675,71637,71674,71639,71638,71440,71491⟩,
  SetClear.toUpdate ⟨.b_active_q,3,71714,71678,71722,71716,71715,71721,71720,71717,71679,71718,71719⟩,
  ClearSet.toUpdate ⟨.b_sent_q,3,71714,41824,71726,71724,71723,71725,71717,71679⟩,
  Load.toUpdate ⟨.b_slot_q,3,71714,71765,71767,71727,71766,71729,71728,71679,71730⟩,
  SetClear.toUpdate ⟨.d_active_q,3,71804,71770,71811,71806,71805,71810,71809,71717,71679,71807,71808⟩,
  Load.toUpdate ⟨.d_slot_q,3,71804,71848,71850,71812,71849,71814,71813,71679,71730⟩,
  SetClear.toUpdate ⟨.i_active_q,3,71868,43400,71875,71870,71869,71874,71873,71717,71679,71871,71872⟩,
  Load.toUpdate ⟨.i_slot_q,3,71868,71912,71914,71876,71913,71878,71877,71679,71730⟩,
  SetClear.toUpdate ⟨.b_active_q,4,71953,71917,71961,71955,71954,71960,71959,71956,71918,71957,71958⟩,
  ClearSet.toUpdate ⟨.b_sent_q,4,71953,41822,71965,71963,71962,71964,71956,71918⟩,
  Load.toUpdate ⟨.b_slot_q,4,71953,72004,72006,71966,72005,71968,71967,71918,71969⟩,
  SetClear.toUpdate ⟨.d_active_q,4,72043,72009,72050,72045,72044,72049,72048,71956,71918,72046,72047⟩,
  Load.toUpdate ⟨.d_slot_q,4,72043,72087,72089,72051,72088,72053,72052,71918,71969⟩,
  SetClear.toUpdate ⟨.i_active_q,4,72107,43373,72114,72109,72108,72113,72112,71956,71918,72110,72111⟩,
  Load.toUpdate ⟨.i_slot_q,4,72107,72151,72153,72115,72152,72117,72116,71918,71969⟩,
  SetClear.toUpdate ⟨.b_active_q,5,72192,72156,72200,72194,72193,72199,72198,72195,72157,72196,72197⟩,
  ClearSet.toUpdate ⟨.b_sent_q,5,72192,41820,72204,72202,72201,72203,72195,72157⟩,
  Load.toUpdate ⟨.b_slot_q,5,72192,72243,72245,72205,72244,72207,72206,72157,72208⟩,
  SetClear.toUpdate ⟨.d_active_q,5,72282,72248,72289,72284,72283,72288,72287,72195,72157,72285,72286⟩,
  Load.toUpdate ⟨.d_slot_q,5,72282,72326,72328,72290,72327,72292,72291,72157,72208⟩,
  SetClear.toUpdate ⟨.i_active_q,5,72346,43346,72353,72348,72347,72352,72351,72195,72157,72349,72350⟩,
  Load.toUpdate ⟨.i_slot_q,5,72346,72390,72392,72354,72391,72356,72355,72157,72208⟩,
  SetClear.toUpdate ⟨.b_active_q,6,72431,72395,72439,72433,72432,72438,72437,72434,72396,72435,72436⟩,
  ClearSet.toUpdate ⟨.b_sent_q,6,72431,41818,72443,72441,72440,72442,72434,72396⟩,
  Load.toUpdate ⟨.b_slot_q,6,72431,72482,72484,72444,72483,72446,72445,72396,72447⟩,
  SetClear.toUpdate ⟨.d_active_q,6,72521,72487,72528,72523,72522,72527,72526,72434,72396,72524,72525⟩,
  Load.toUpdate ⟨.d_slot_q,6,72521,72565,72567,72529,72566,72531,72530,72396,72447⟩,
  SetClear.toUpdate ⟨.i_active_q,6,72585,43319,72592,72587,72586,72591,72590,72434,72396,72588,72589⟩,
  Load.toUpdate ⟨.i_slot_q,6,72585,72629,72631,72593,72630,72595,72594,72396,72447⟩,
  SetClear.toUpdate ⟨.b_active_q,7,72670,72634,72678,72672,72671,72677,72676,72673,72635,72674,72675⟩,
  ClearSet.toUpdate ⟨.b_sent_q,7,72670,41816,72682,72680,72679,72681,72673,72635⟩,
  Load.toUpdate ⟨.b_slot_q,7,72670,72721,72723,72683,72722,72685,72684,72635,72686⟩,
  SetClear.toUpdate ⟨.d_active_q,7,72760,72726,72767,72762,72761,72766,72765,72673,72635,72763,72764⟩,
  Load.toUpdate ⟨.d_slot_q,7,72760,72804,72806,72768,72805,72770,72769,72635,72686⟩,
  SetClear.toUpdate ⟨.i_active_q,7,72824,43292,72831,72826,72825,72830,72829,72673,72635,72827,72828⟩,
  Load.toUpdate ⟨.i_slot_q,7,72824,72868,72870,72832,72869,72834,72833,72635,72686⟩]
theorem group751Valid : group751.all Update.accepts = true := by decide +kernel

def group807 : List Update := [
  SetClear.toUpdate ⟨.b_active_q,8,72909,72873,72917,72911,72910,72916,72915,72912,72874,72913,72914⟩,
  ClearSet.toUpdate ⟨.b_sent_q,8,72909,41814,72921,72919,72918,72920,72912,72874⟩,
  Load.toUpdate ⟨.b_slot_q,8,72909,72960,72962,72922,72961,72924,72923,72874,72925⟩,
  SetClear.toUpdate ⟨.d_active_q,8,72999,72965,73006,73001,73000,73005,73004,72912,72874,73002,73003⟩,
  Load.toUpdate ⟨.d_slot_q,8,72999,73043,73045,73007,73044,73009,73008,72874,72925⟩,
  SetClear.toUpdate ⟨.i_active_q,8,73063,43265,73070,73065,73064,73069,73068,72912,72874,73066,73067⟩,
  Load.toUpdate ⟨.i_slot_q,8,73063,73107,73109,73071,73108,73073,73072,72874,72925⟩,
  SetClear.toUpdate ⟨.b_active_q,9,73148,73112,73156,73150,73149,73155,73154,73151,73113,73152,73153⟩,
  ClearSet.toUpdate ⟨.b_sent_q,9,73148,41812,73160,73158,73157,73159,73151,73113⟩,
  Load.toUpdate ⟨.b_slot_q,9,73148,73199,73201,73161,73200,73163,73162,73113,73164⟩,
  SetClear.toUpdate ⟨.d_active_q,9,73238,73204,73245,73240,73239,73244,73243,73151,73113,73241,73242⟩,
  Load.toUpdate ⟨.d_slot_q,9,73238,73282,73284,73246,73283,73248,73247,73113,73164⟩,
  SetClear.toUpdate ⟨.i_active_q,9,73302,43238,73309,73304,73303,73308,73307,73151,73113,73305,73306⟩,
  Load.toUpdate ⟨.i_slot_q,9,73302,73346,73348,73310,73347,73312,73311,73113,73164⟩,
  SetClear.toUpdate ⟨.b_active_q,10,73387,73351,73395,73389,73388,73394,73393,73390,73352,73391,73392⟩,
  ClearSet.toUpdate ⟨.b_sent_q,10,73387,41810,73399,73397,73396,73398,73390,73352⟩,
  Load.toUpdate ⟨.b_slot_q,10,73387,73438,73440,73400,73439,73402,73401,73352,73403⟩,
  SetClear.toUpdate ⟨.d_active_q,10,73477,73443,73484,73479,73478,73483,73482,73390,73352,73480,73481⟩,
  Load.toUpdate ⟨.d_slot_q,10,73477,73521,73523,73485,73522,73487,73486,73352,73403⟩,
  SetClear.toUpdate ⟨.i_active_q,10,73541,43211,73548,73543,73542,73547,73546,73390,73352,73544,73545⟩,
  Load.toUpdate ⟨.i_slot_q,10,73541,73585,73587,73549,73586,73551,73550,73352,73403⟩,
  SetClear.toUpdate ⟨.b_active_q,11,73626,73590,73634,73628,73627,73633,73632,73629,73591,73630,73631⟩,
  ClearSet.toUpdate ⟨.b_sent_q,11,73626,41808,73638,73636,73635,73637,73629,73591⟩,
  Load.toUpdate ⟨.b_slot_q,11,73626,73677,73679,73639,73678,73641,73640,73591,73642⟩,
  SetClear.toUpdate ⟨.d_active_q,11,73716,73682,73723,73718,73717,73722,73721,73629,73591,73719,73720⟩,
  Load.toUpdate ⟨.d_slot_q,11,73716,73760,73762,73724,73761,73726,73725,73591,73642⟩,
  SetClear.toUpdate ⟨.i_active_q,11,73780,43184,73787,73782,73781,73786,73785,73629,73591,73783,73784⟩,
  Load.toUpdate ⟨.i_slot_q,11,73780,73824,73826,73788,73825,73790,73789,73591,73642⟩,
  SetClear.toUpdate ⟨.b_active_q,12,73865,73829,73873,73867,73866,73872,73871,73868,73830,73869,73870⟩,
  ClearSet.toUpdate ⟨.b_sent_q,12,73865,41842,73877,73875,73874,73876,73868,73830⟩,
  Load.toUpdate ⟨.b_slot_q,12,73865,73916,73918,73878,73917,73880,73879,73830,73881⟩,
  SetClear.toUpdate ⟨.d_active_q,12,73955,73921,73962,73957,73956,73961,73960,73868,73830,73958,73959⟩,
  Load.toUpdate ⟨.d_slot_q,12,73955,73999,74001,73963,74000,73965,73964,73830,73881⟩,
  SetClear.toUpdate ⟨.i_active_q,12,74019,43643,74026,74021,74020,74025,74024,73868,73830,74022,74023⟩,
  Load.toUpdate ⟨.i_slot_q,12,74019,74063,74065,74027,74064,74029,74028,73830,73881⟩,
  SetClear.toUpdate ⟨.b_active_q,13,74104,74068,74112,74106,74105,74111,74110,74107,74069,74108,74109⟩,
  ClearSet.toUpdate ⟨.b_sent_q,13,74104,41806,74116,74114,74113,74115,74107,74069⟩,
  Load.toUpdate ⟨.b_slot_q,13,74104,74155,74157,74117,74156,74119,74118,74069,74120⟩,
  SetClear.toUpdate ⟨.d_active_q,13,74194,74160,74201,74196,74195,74200,74199,74107,74069,74197,74198⟩,
  Load.toUpdate ⟨.d_slot_q,13,74194,74238,74240,74202,74239,74204,74203,74069,74120⟩,
  SetClear.toUpdate ⟨.i_active_q,13,74258,43157,74265,74260,74259,74264,74263,74107,74069,74261,74262⟩,
  Load.toUpdate ⟨.i_slot_q,13,74258,74302,74304,74266,74303,74268,74267,74069,74120⟩,
  SetClear.toUpdate ⟨.b_active_q,14,74343,74307,74351,74345,74344,74350,74349,74346,74308,74347,74348⟩,
  ClearSet.toUpdate ⟨.b_sent_q,14,74343,41804,74355,74353,74352,74354,74346,74308⟩,
  Load.toUpdate ⟨.b_slot_q,14,74343,74394,74396,74356,74395,74358,74357,74308,74359⟩,
  SetClear.toUpdate ⟨.d_active_q,14,74433,74399,74440,74435,74434,74439,74438,74346,74308,74436,74437⟩,
  Load.toUpdate ⟨.d_slot_q,14,74433,74477,74479,74441,74478,74443,74442,74308,74359⟩,
  SetClear.toUpdate ⟨.i_active_q,14,74497,43130,74504,74499,74498,74503,74502,74346,74308,74500,74501⟩,
  Load.toUpdate ⟨.i_slot_q,14,74497,74541,74543,74505,74542,74507,74506,74308,74359⟩,
  SetClear.toUpdate ⟨.b_active_q,15,74582,74546,74590,74584,74583,74589,74588,74585,74547,74586,74587⟩,
  ClearSet.toUpdate ⟨.b_sent_q,15,74582,41802,74594,74592,74591,74593,74585,74547⟩,
  Load.toUpdate ⟨.b_slot_q,15,74582,74633,74635,74595,74634,74597,74596,74547,74598⟩,
  SetClear.toUpdate ⟨.d_active_q,15,74672,74638,74679,74674,74673,74678,74677,74585,74547,74675,74676⟩,
  Load.toUpdate ⟨.d_slot_q,15,74672,74716,74718,74680,74717,74682,74681,74547,74598⟩,
  SetClear.toUpdate ⟨.i_active_q,15,74736,43103,74743,74738,74737,74742,74741,74585,74547,74739,74740⟩,
  Load.toUpdate ⟨.i_slot_q,15,74736,74780,74782,74744,74781,74746,74745,74547,74598⟩]
theorem group807Valid : group807.all Update.accepts = true := by decide +kernel

def group863 : List Update := [
  SetClear.toUpdate ⟨.b_active_q,16,74821,74785,74829,74823,74822,74828,74827,74824,74786,74825,74826⟩,
  ClearSet.toUpdate ⟨.b_sent_q,16,74821,41800,74833,74831,74830,74832,74824,74786⟩,
  Load.toUpdate ⟨.b_slot_q,16,74821,74872,74874,74834,74873,74836,74835,74786,74837⟩,
  SetClear.toUpdate ⟨.d_active_q,16,74911,74877,74918,74913,74912,74917,74916,74824,74786,74914,74915⟩,
  Load.toUpdate ⟨.d_slot_q,16,74911,74955,74957,74919,74956,74921,74920,74786,74837⟩,
  SetClear.toUpdate ⟨.i_active_q,16,74975,43076,74982,74977,74976,74981,74980,74824,74786,74978,74979⟩,
  Load.toUpdate ⟨.i_slot_q,16,74975,75019,75021,74983,75020,74985,74984,74786,74837⟩,
  SetClear.toUpdate ⟨.b_active_q,17,75060,75024,75068,75062,75061,75067,75066,75063,75025,75064,75065⟩,
  ClearSet.toUpdate ⟨.b_sent_q,17,75060,41798,75072,75070,75069,75071,75063,75025⟩,
  Load.toUpdate ⟨.b_slot_q,17,75060,75111,75113,75073,75112,75075,75074,75025,75076⟩,
  SetClear.toUpdate ⟨.d_active_q,17,75150,75116,75157,75152,75151,75156,75155,75063,75025,75153,75154⟩,
  Load.toUpdate ⟨.d_slot_q,17,75150,75194,75196,75158,75195,75160,75159,75025,75076⟩,
  SetClear.toUpdate ⟨.i_active_q,17,75214,43049,75221,75216,75215,75220,75219,75063,75025,75217,75218⟩,
  Load.toUpdate ⟨.i_slot_q,17,75214,75258,75260,75222,75259,75224,75223,75025,75076⟩,
  SetClear.toUpdate ⟨.b_active_q,18,75299,75263,75307,75301,75300,75306,75305,75302,75264,75303,75304⟩,
  ClearSet.toUpdate ⟨.b_sent_q,18,75299,41796,75311,75309,75308,75310,75302,75264⟩,
  Load.toUpdate ⟨.b_slot_q,18,75299,75350,75352,75312,75351,75314,75313,75264,75315⟩,
  SetClear.toUpdate ⟨.d_active_q,18,75389,75355,75396,75391,75390,75395,75394,75302,75264,75392,75393⟩,
  Load.toUpdate ⟨.d_slot_q,18,75389,75433,75435,75397,75434,75399,75398,75264,75315⟩,
  SetClear.toUpdate ⟨.i_active_q,18,75453,43022,75460,75455,75454,75459,75458,75302,75264,75456,75457⟩,
  Load.toUpdate ⟨.i_slot_q,18,75453,75497,75499,75461,75498,75463,75462,75264,75315⟩,
  SetClear.toUpdate ⟨.b_active_q,19,75538,75502,75546,75540,75539,75545,75544,75541,75503,75542,75543⟩,
  ClearSet.toUpdate ⟨.b_sent_q,19,75538,41794,75550,75548,75547,75549,75541,75503⟩,
  Load.toUpdate ⟨.b_slot_q,19,75538,75589,75591,75551,75590,75553,75552,75503,75554⟩,
  SetClear.toUpdate ⟨.d_active_q,19,75628,75594,75635,75630,75629,75634,75633,75541,75503,75631,75632⟩,
  Load.toUpdate ⟨.d_slot_q,19,75628,75672,75674,75636,75673,75638,75637,75503,75554⟩,
  SetClear.toUpdate ⟨.i_active_q,19,75692,42995,75699,75694,75693,75698,75697,75541,75503,75695,75696⟩,
  Load.toUpdate ⟨.i_slot_q,19,75692,75736,75738,75700,75737,75702,75701,75503,75554⟩,
  SetClear.toUpdate ⟨.b_active_q,20,75777,75741,75785,75779,75778,75784,75783,75780,75742,75781,75782⟩,
  ClearSet.toUpdate ⟨.b_sent_q,20,75777,41792,75789,75787,75786,75788,75780,75742⟩,
  Load.toUpdate ⟨.b_slot_q,20,75777,75828,75830,75790,75829,75792,75791,75742,75793⟩,
  SetClear.toUpdate ⟨.d_active_q,20,75867,75833,75874,75869,75868,75873,75872,75780,75742,75870,75871⟩,
  Load.toUpdate ⟨.d_slot_q,20,75867,75911,75913,75875,75912,75877,75876,75742,75793⟩,
  SetClear.toUpdate ⟨.i_active_q,20,75931,42968,75938,75933,75932,75937,75936,75780,75742,75934,75935⟩,
  Load.toUpdate ⟨.i_slot_q,20,75931,75975,75977,75939,75976,75941,75940,75742,75793⟩,
  SetClear.toUpdate ⟨.b_active_q,21,76016,75980,76024,76018,76017,76023,76022,76019,75981,76020,76021⟩,
  ClearSet.toUpdate ⟨.b_sent_q,21,76016,41790,76028,76026,76025,76027,76019,75981⟩,
  Load.toUpdate ⟨.b_slot_q,21,76016,76067,76069,76029,76068,76031,76030,75981,76032⟩,
  SetClear.toUpdate ⟨.d_active_q,21,76106,76072,76113,76108,76107,76112,76111,76019,75981,76109,76110⟩,
  Load.toUpdate ⟨.d_slot_q,21,76106,76150,76152,76114,76151,76116,76115,75981,76032⟩,
  SetClear.toUpdate ⟨.i_active_q,21,76170,42941,76177,76172,76171,76176,76175,76019,75981,76173,76174⟩,
  Load.toUpdate ⟨.i_slot_q,21,76170,76214,76216,76178,76215,76180,76179,75981,76032⟩,
  SetClear.toUpdate ⟨.b_active_q,22,76255,76219,76263,76257,76256,76262,76261,76258,76220,76259,76260⟩,
  ClearSet.toUpdate ⟨.b_sent_q,22,76255,41788,76267,76265,76264,76266,76258,76220⟩,
  Load.toUpdate ⟨.b_slot_q,22,76255,76306,76308,76268,76307,76270,76269,76220,76271⟩,
  SetClear.toUpdate ⟨.d_active_q,22,76345,76311,76352,76347,76346,76351,76350,76258,76220,76348,76349⟩,
  Load.toUpdate ⟨.d_slot_q,22,76345,76389,76391,76353,76390,76355,76354,76220,76271⟩,
  SetClear.toUpdate ⟨.i_active_q,22,76409,42914,76416,76411,76410,76415,76414,76258,76220,76412,76413⟩,
  Load.toUpdate ⟨.i_slot_q,22,76409,76453,76455,76417,76454,76419,76418,76220,76271⟩,
  SetClear.toUpdate ⟨.b_active_q,23,76494,76458,76502,76496,76495,76501,76500,76497,76459,76498,76499⟩,
  ClearSet.toUpdate ⟨.b_sent_q,23,76494,41840,76506,76504,76503,76505,76497,76459⟩,
  Load.toUpdate ⟨.b_slot_q,23,76494,76545,76547,76507,76546,76509,76508,76459,76510⟩,
  SetClear.toUpdate ⟨.d_active_q,23,76584,76550,76591,76586,76585,76590,76589,76497,76459,76587,76588⟩,
  Load.toUpdate ⟨.d_slot_q,23,76584,76628,76630,76592,76629,76594,76593,76459,76510⟩,
  SetClear.toUpdate ⟨.i_active_q,23,76648,43616,76655,76650,76649,76654,76653,76497,76459,76651,76652⟩,
  Load.toUpdate ⟨.i_slot_q,23,76648,76692,76694,76656,76693,76658,76657,76459,76510⟩]
theorem group863Valid : group863.all Update.accepts = true := by decide +kernel

def group919 : List Update := [
  SetClear.toUpdate ⟨.b_active_q,24,76733,76697,76741,76735,76734,76740,76739,76736,76698,76737,76738⟩,
  ClearSet.toUpdate ⟨.b_sent_q,24,76733,41786,76745,76743,76742,76744,76736,76698⟩,
  Load.toUpdate ⟨.b_slot_q,24,76733,76784,76786,76746,76785,76748,76747,76698,76749⟩,
  SetClear.toUpdate ⟨.d_active_q,24,76823,76789,76830,76825,76824,76829,76828,76736,76698,76826,76827⟩,
  Load.toUpdate ⟨.d_slot_q,24,76823,76867,76869,76831,76868,76833,76832,76698,76749⟩,
  SetClear.toUpdate ⟨.i_active_q,24,76887,42887,76894,76889,76888,76893,76892,76736,76698,76890,76891⟩,
  Load.toUpdate ⟨.i_slot_q,24,76887,76931,76933,76895,76932,76897,76896,76698,76749⟩,
  SetClear.toUpdate ⟨.b_active_q,25,76972,76936,76980,76974,76973,76979,76978,76975,76937,76976,76977⟩,
  ClearSet.toUpdate ⟨.b_sent_q,25,76972,41784,76984,76982,76981,76983,76975,76937⟩,
  Load.toUpdate ⟨.b_slot_q,25,76972,77023,77025,76985,77024,76987,76986,76937,76988⟩,
  SetClear.toUpdate ⟨.d_active_q,25,77062,77028,77069,77064,77063,77068,77067,76975,76937,77065,77066⟩,
  Load.toUpdate ⟨.d_slot_q,25,77062,77106,77108,77070,77107,77072,77071,76937,76988⟩,
  SetClear.toUpdate ⟨.i_active_q,25,77126,42860,77133,77128,77127,77132,77131,76975,76937,77129,77130⟩,
  Load.toUpdate ⟨.i_slot_q,25,77126,77170,77172,77134,77171,77136,77135,76937,76988⟩,
  SetClear.toUpdate ⟨.b_active_q,26,77211,77175,77219,77213,77212,77218,77217,77214,77176,77215,77216⟩,
  ClearSet.toUpdate ⟨.b_sent_q,26,77211,41782,77223,77221,77220,77222,77214,77176⟩,
  Load.toUpdate ⟨.b_slot_q,26,77211,77262,77264,77224,77263,77226,77225,77176,77227⟩,
  SetClear.toUpdate ⟨.d_active_q,26,77301,77267,77308,77303,77302,77307,77306,77214,77176,77304,77305⟩,
  Load.toUpdate ⟨.d_slot_q,26,77301,77345,77347,77309,77346,77311,77310,77176,77227⟩,
  SetClear.toUpdate ⟨.i_active_q,26,77365,42833,77372,77367,77366,77371,77370,77214,77176,77368,77369⟩,
  Load.toUpdate ⟨.i_slot_q,26,77365,77409,77411,77373,77410,77375,77374,77176,77227⟩,
  SetClear.toUpdate ⟨.b_active_q,27,77450,77414,77458,77452,77451,77457,77456,77453,77415,77454,77455⟩,
  ClearSet.toUpdate ⟨.b_sent_q,27,77450,41780,77462,77460,77459,77461,77453,77415⟩,
  Load.toUpdate ⟨.b_slot_q,27,77450,77501,77503,77463,77502,77465,77464,77415,77466⟩,
  SetClear.toUpdate ⟨.d_active_q,27,77540,77506,77547,77542,77541,77546,77545,77453,77415,77543,77544⟩,
  Load.toUpdate ⟨.d_slot_q,27,77540,77584,77586,77548,77585,77550,77549,77415,77466⟩,
  SetClear.toUpdate ⟨.i_active_q,27,77604,42806,77611,77606,77605,77610,77609,77453,77415,77607,77608⟩,
  Load.toUpdate ⟨.i_slot_q,27,77604,77648,77650,77612,77649,77614,77613,77415,77466⟩,
  SetClear.toUpdate ⟨.b_active_q,28,77689,77653,77697,77691,77690,77696,77695,77692,77654,77693,77694⟩,
  ClearSet.toUpdate ⟨.b_sent_q,28,77689,41778,77701,77699,77698,77700,77692,77654⟩,
  Load.toUpdate ⟨.b_slot_q,28,77689,77740,77742,77702,77741,77704,77703,77654,77705⟩,
  SetClear.toUpdate ⟨.d_active_q,28,77779,77745,77786,77781,77780,77785,77784,77692,77654,77782,77783⟩,
  Load.toUpdate ⟨.d_slot_q,28,77779,77823,77825,77787,77824,77789,77788,77654,77705⟩,
  SetClear.toUpdate ⟨.i_active_q,28,77843,42779,77850,77845,77844,77849,77848,77692,77654,77846,77847⟩,
  Load.toUpdate ⟨.i_slot_q,28,77843,77887,77889,77851,77888,77853,77852,77654,77705⟩,
  SetClear.toUpdate ⟨.b_active_q,29,77928,77892,77936,77930,77929,77935,77934,77931,77893,77932,77933⟩,
  ClearSet.toUpdate ⟨.b_sent_q,29,77928,41776,77940,77938,77937,77939,77931,77893⟩,
  Load.toUpdate ⟨.b_slot_q,29,77928,77979,77981,77941,77980,77943,77942,77893,77944⟩,
  SetClear.toUpdate ⟨.d_active_q,29,78018,77984,78025,78020,78019,78024,78023,77931,77893,78021,78022⟩,
  Load.toUpdate ⟨.d_slot_q,29,78018,78062,78064,78026,78063,78028,78027,77893,77944⟩,
  SetClear.toUpdate ⟨.i_active_q,29,78082,42752,78089,78084,78083,78088,78087,77931,77893,78085,78086⟩,
  Load.toUpdate ⟨.i_slot_q,29,78082,78126,78128,78090,78127,78092,78091,77893,77944⟩,
  SetClear.toUpdate ⟨.b_active_q,30,78167,78131,78175,78169,78168,78174,78173,78170,78132,78171,78172⟩,
  ClearSet.toUpdate ⟨.b_sent_q,30,78167,41774,78179,78177,78176,78178,78170,78132⟩,
  Load.toUpdate ⟨.b_slot_q,30,78167,78218,78220,78180,78219,78182,78181,78132,78183⟩,
  SetClear.toUpdate ⟨.d_active_q,30,78257,78223,78264,78259,78258,78263,78262,78170,78132,78260,78261⟩,
  Load.toUpdate ⟨.d_slot_q,30,78257,78301,78303,78265,78302,78267,78266,78132,78183⟩,
  SetClear.toUpdate ⟨.i_active_q,30,78321,42725,78328,78323,78322,78327,78326,78170,78132,78324,78325⟩,
  Load.toUpdate ⟨.i_slot_q,30,78321,78365,78367,78329,78366,78331,78330,78132,78183⟩,
  SetClear.toUpdate ⟨.b_active_q,31,78406,78370,78414,78408,78407,78413,78412,78409,78371,78410,78411⟩,
  ClearSet.toUpdate ⟨.b_sent_q,31,78406,41772,78418,78416,78415,78417,78409,78371⟩,
  Load.toUpdate ⟨.b_slot_q,31,78406,78457,78459,78419,78458,78421,78420,78371,78422⟩,
  SetClear.toUpdate ⟨.d_active_q,31,78496,78462,78503,78498,78497,78502,78501,78409,78371,78499,78500⟩,
  Load.toUpdate ⟨.d_slot_q,31,78496,78540,78542,78504,78541,78506,78505,78371,78422⟩,
  SetClear.toUpdate ⟨.i_active_q,31,78560,42698,78567,78562,78561,78566,78565,78409,78371,78563,78564⟩,
  Load.toUpdate ⟨.i_slot_q,31,78560,78604,78606,78568,78605,78570,78569,78371,78422⟩]
theorem group919Valid : group919.all Update.accepts = true := by decide +kernel

def group975 : List Update := [
  SetClear.toUpdate ⟨.b_active_q,32,78645,78609,78653,78647,78646,78652,78651,78648,78610,78649,78650⟩,
  ClearSet.toUpdate ⟨.b_sent_q,32,78645,41770,78657,78655,78654,78656,78648,78610⟩,
  Load.toUpdate ⟨.b_slot_q,32,78645,78696,78698,78658,78697,78660,78659,78610,78661⟩,
  SetClear.toUpdate ⟨.d_active_q,32,78735,78701,78742,78737,78736,78741,78740,78648,78610,78738,78739⟩,
  Load.toUpdate ⟨.d_slot_q,32,78735,78779,78781,78743,78780,78745,78744,78610,78661⟩,
  SetClear.toUpdate ⟨.i_active_q,32,78799,42671,78806,78801,78800,78805,78804,78648,78610,78802,78803⟩,
  Load.toUpdate ⟨.i_slot_q,32,78799,78843,78845,78807,78844,78809,78808,78610,78661⟩,
  SetClear.toUpdate ⟨.b_active_q,33,78884,78848,78892,78886,78885,78891,78890,78887,78849,78888,78889⟩,
  ClearSet.toUpdate ⟨.b_sent_q,33,78884,41768,78896,78894,78893,78895,78887,78849⟩,
  Load.toUpdate ⟨.b_slot_q,33,78884,78935,78937,78897,78936,78899,78898,78849,78900⟩,
  SetClear.toUpdate ⟨.d_active_q,33,78974,78940,78981,78976,78975,78980,78979,78887,78849,78977,78978⟩,
  Load.toUpdate ⟨.d_slot_q,33,78974,79018,79020,78982,79019,78984,78983,78849,78900⟩,
  SetClear.toUpdate ⟨.i_active_q,33,79038,42644,79045,79040,79039,79044,79043,78887,78849,79041,79042⟩,
  Load.toUpdate ⟨.i_slot_q,33,79038,79082,79084,79046,79083,79048,79047,78849,78900⟩,
  SetClear.toUpdate ⟨.b_active_q,34,79123,79087,79131,79125,79124,79130,79129,79126,79088,79127,79128⟩,
  ClearSet.toUpdate ⟨.b_sent_q,34,79123,41838,79135,79133,79132,79134,79126,79088⟩,
  Load.toUpdate ⟨.b_slot_q,34,79123,79174,79176,79136,79175,79138,79137,79088,79139⟩,
  SetClear.toUpdate ⟨.d_active_q,34,79213,79179,79220,79215,79214,79219,79218,79126,79088,79216,79217⟩,
  Load.toUpdate ⟨.d_slot_q,34,79213,79257,79259,79221,79258,79223,79222,79088,79139⟩,
  SetClear.toUpdate ⟨.i_active_q,34,79277,43589,79284,79279,79278,79283,79282,79126,79088,79280,79281⟩,
  Load.toUpdate ⟨.i_slot_q,34,79277,79321,79323,79285,79322,79287,79286,79088,79139⟩,
  SetClear.toUpdate ⟨.b_active_q,35,79362,79326,79370,79364,79363,79369,79368,79365,79327,79366,79367⟩,
  ClearSet.toUpdate ⟨.b_sent_q,35,79362,41766,79374,79372,79371,79373,79365,79327⟩,
  Load.toUpdate ⟨.b_slot_q,35,79362,79413,79415,79375,79414,79377,79376,79327,79378⟩,
  SetClear.toUpdate ⟨.d_active_q,35,79452,79418,79459,79454,79453,79458,79457,79365,79327,79455,79456⟩,
  Load.toUpdate ⟨.d_slot_q,35,79452,79496,79498,79460,79497,79462,79461,79327,79378⟩,
  SetClear.toUpdate ⟨.i_active_q,35,79516,42617,79523,79518,79517,79522,79521,79365,79327,79519,79520⟩,
  Load.toUpdate ⟨.i_slot_q,35,79516,79560,79562,79524,79561,79526,79525,79327,79378⟩,
  SetClear.toUpdate ⟨.b_active_q,36,79601,79565,79609,79603,79602,79608,79607,79604,79566,79605,79606⟩,
  ClearSet.toUpdate ⟨.b_sent_q,36,79601,41764,79613,79611,79610,79612,79604,79566⟩,
  Load.toUpdate ⟨.b_slot_q,36,79601,79652,79654,79614,79653,79616,79615,79566,79617⟩,
  SetClear.toUpdate ⟨.d_active_q,36,79691,79657,79698,79693,79692,79697,79696,79604,79566,79694,79695⟩,
  Load.toUpdate ⟨.d_slot_q,36,79691,79735,79737,79699,79736,79701,79700,79566,79617⟩,
  SetClear.toUpdate ⟨.i_active_q,36,79755,42590,79762,79757,79756,79761,79760,79604,79566,79758,79759⟩,
  Load.toUpdate ⟨.i_slot_q,36,79755,79799,79801,79763,79800,79765,79764,79566,79617⟩,
  SetClear.toUpdate ⟨.b_active_q,37,79840,79804,79848,79842,79841,79847,79846,79843,79805,79844,79845⟩,
  ClearSet.toUpdate ⟨.b_sent_q,37,79840,41762,79852,79850,79849,79851,79843,79805⟩,
  Load.toUpdate ⟨.b_slot_q,37,79840,79891,79893,79853,79892,79855,79854,79805,79856⟩,
  SetClear.toUpdate ⟨.d_active_q,37,79930,79896,79937,79932,79931,79936,79935,79843,79805,79933,79934⟩,
  Load.toUpdate ⟨.d_slot_q,37,79930,79974,79976,79938,79975,79940,79939,79805,79856⟩,
  SetClear.toUpdate ⟨.i_active_q,37,79994,42563,80001,79996,79995,80000,79999,79843,79805,79997,79998⟩,
  Load.toUpdate ⟨.i_slot_q,37,79994,80038,80040,80002,80039,80004,80003,79805,79856⟩,
  SetClear.toUpdate ⟨.b_active_q,38,80079,80043,80087,80081,80080,80086,80085,80082,80044,80083,80084⟩,
  ClearSet.toUpdate ⟨.b_sent_q,38,80079,41760,80091,80089,80088,80090,80082,80044⟩,
  Load.toUpdate ⟨.b_slot_q,38,80079,80130,80132,80092,80131,80094,80093,80044,80095⟩,
  SetClear.toUpdate ⟨.d_active_q,38,80169,80135,80176,80171,80170,80175,80174,80082,80044,80172,80173⟩,
  Load.toUpdate ⟨.d_slot_q,38,80169,80213,80215,80177,80214,80179,80178,80044,80095⟩,
  SetClear.toUpdate ⟨.i_active_q,38,80233,42536,80240,80235,80234,80239,80238,80082,80044,80236,80237⟩,
  Load.toUpdate ⟨.i_slot_q,38,80233,80277,80279,80241,80278,80243,80242,80044,80095⟩,
  SetClear.toUpdate ⟨.b_active_q,39,80318,80282,80326,80320,80319,80325,80324,80321,80283,80322,80323⟩,
  ClearSet.toUpdate ⟨.b_sent_q,39,80318,41758,80330,80328,80327,80329,80321,80283⟩,
  Load.toUpdate ⟨.b_slot_q,39,80318,80369,80371,80331,80370,80333,80332,80283,80334⟩,
  SetClear.toUpdate ⟨.d_active_q,39,80408,80374,80415,80410,80409,80414,80413,80321,80283,80411,80412⟩,
  Load.toUpdate ⟨.d_slot_q,39,80408,80452,80454,80416,80453,80418,80417,80283,80334⟩,
  SetClear.toUpdate ⟨.i_active_q,39,80472,42509,80479,80474,80473,80478,80477,80321,80283,80475,80476⟩,
  Load.toUpdate ⟨.i_slot_q,39,80472,80516,80518,80480,80517,80482,80481,80283,80334⟩]
theorem group975Valid : group975.all Update.accepts = true := by decide +kernel

def group1031 : List Update := [
  SetClear.toUpdate ⟨.b_active_q,40,80557,80521,80565,80559,80558,80564,80563,80560,80522,80561,80562⟩,
  ClearSet.toUpdate ⟨.b_sent_q,40,80557,41756,80569,80567,80566,80568,80560,80522⟩,
  Load.toUpdate ⟨.b_slot_q,40,80557,80608,80610,80570,80609,80572,80571,80522,80573⟩,
  SetClear.toUpdate ⟨.d_active_q,40,80647,80613,80654,80649,80648,80653,80652,80560,80522,80650,80651⟩,
  Load.toUpdate ⟨.d_slot_q,40,80647,80691,80693,80655,80692,80657,80656,80522,80573⟩,
  SetClear.toUpdate ⟨.i_active_q,40,80711,42482,80718,80713,80712,80717,80716,80560,80522,80714,80715⟩,
  Load.toUpdate ⟨.i_slot_q,40,80711,80755,80757,80719,80756,80721,80720,80522,80573⟩,
  SetClear.toUpdate ⟨.b_active_q,41,80796,80760,80804,80798,80797,80803,80802,80799,80761,80800,80801⟩,
  ClearSet.toUpdate ⟨.b_sent_q,41,80796,41754,80808,80806,80805,80807,80799,80761⟩,
  Load.toUpdate ⟨.b_slot_q,41,80796,80847,80849,80809,80848,80811,80810,80761,80812⟩,
  SetClear.toUpdate ⟨.d_active_q,41,80886,80852,80893,80888,80887,80892,80891,80799,80761,80889,80890⟩,
  Load.toUpdate ⟨.d_slot_q,41,80886,80930,80932,80894,80931,80896,80895,80761,80812⟩,
  SetClear.toUpdate ⟨.i_active_q,41,80950,42455,80957,80952,80951,80956,80955,80799,80761,80953,80954⟩,
  Load.toUpdate ⟨.i_slot_q,41,80950,80994,80996,80958,80995,80960,80959,80761,80812⟩,
  SetClear.toUpdate ⟨.b_active_q,42,81035,80999,81043,81037,81036,81042,81041,81038,81000,81039,81040⟩,
  ClearSet.toUpdate ⟨.b_sent_q,42,81035,41752,81047,81045,81044,81046,81038,81000⟩,
  Load.toUpdate ⟨.b_slot_q,42,81035,81086,81088,81048,81087,81050,81049,81000,81051⟩,
  SetClear.toUpdate ⟨.d_active_q,42,81125,81091,81132,81127,81126,81131,81130,81038,81000,81128,81129⟩,
  Load.toUpdate ⟨.d_slot_q,42,81125,81169,81171,81133,81170,81135,81134,81000,81051⟩,
  SetClear.toUpdate ⟨.i_active_q,42,81189,42428,81196,81191,81190,81195,81194,81038,81000,81192,81193⟩,
  Load.toUpdate ⟨.i_slot_q,42,81189,81233,81235,81197,81234,81199,81198,81000,81051⟩,
  SetClear.toUpdate ⟨.b_active_q,43,81274,81238,81282,81276,81275,81281,81280,81277,81239,81278,81279⟩,
  ClearSet.toUpdate ⟨.b_sent_q,43,81274,41750,81286,81284,81283,81285,81277,81239⟩,
  Load.toUpdate ⟨.b_slot_q,43,81274,81325,81327,81287,81326,81289,81288,81239,81290⟩,
  SetClear.toUpdate ⟨.d_active_q,43,81364,81330,81371,81366,81365,81370,81369,81277,81239,81367,81368⟩,
  Load.toUpdate ⟨.d_slot_q,43,81364,81408,81410,81372,81409,81374,81373,81239,81290⟩,
  SetClear.toUpdate ⟨.i_active_q,43,81428,42401,81435,81430,81429,81434,81433,81277,81239,81431,81432⟩,
  Load.toUpdate ⟨.i_slot_q,43,81428,81472,81474,81436,81473,81438,81437,81239,81290⟩,
  SetClear.toUpdate ⟨.b_active_q,44,81513,81477,81521,81515,81514,81520,81519,81516,81478,81517,81518⟩,
  ClearSet.toUpdate ⟨.b_sent_q,44,81513,41748,81525,81523,81522,81524,81516,81478⟩,
  Load.toUpdate ⟨.b_slot_q,44,81513,81564,81566,81526,81565,81528,81527,81478,81529⟩,
  SetClear.toUpdate ⟨.d_active_q,44,81603,81569,81610,81605,81604,81609,81608,81516,81478,81606,81607⟩,
  Load.toUpdate ⟨.d_slot_q,44,81603,81647,81649,81611,81648,81613,81612,81478,81529⟩,
  SetClear.toUpdate ⟨.i_active_q,44,81667,42374,81674,81669,81668,81673,81672,81516,81478,81670,81671⟩,
  Load.toUpdate ⟨.i_slot_q,44,81667,81711,81713,81675,81712,81677,81676,81478,81529⟩,
  SetClear.toUpdate ⟨.b_active_q,45,81752,81716,81760,81754,81753,81759,81758,81755,81717,81756,81757⟩,
  ClearSet.toUpdate ⟨.b_sent_q,45,81752,41836,81764,81762,81761,81763,81755,81717⟩,
  Load.toUpdate ⟨.b_slot_q,45,81752,81803,81805,81765,81804,81767,81766,81717,81768⟩,
  SetClear.toUpdate ⟨.d_active_q,45,81842,81808,81849,81844,81843,81848,81847,81755,81717,81845,81846⟩,
  Load.toUpdate ⟨.d_slot_q,45,81842,81886,81888,81850,81887,81852,81851,81717,81768⟩,
  SetClear.toUpdate ⟨.i_active_q,45,81906,43562,81913,81908,81907,81912,81911,81755,81717,81909,81910⟩,
  Load.toUpdate ⟨.i_slot_q,45,81906,81950,81952,81914,81951,81916,81915,81717,81768⟩,
  SetClear.toUpdate ⟨.b_active_q,46,81991,81955,81999,81993,81992,81998,81997,81994,81956,81995,81996⟩,
  ClearSet.toUpdate ⟨.b_sent_q,46,81991,41746,82003,82001,82000,82002,81994,81956⟩,
  Load.toUpdate ⟨.b_slot_q,46,81991,82042,82044,82004,82043,82006,82005,81956,82007⟩,
  SetClear.toUpdate ⟨.d_active_q,46,82081,82047,82088,82083,82082,82087,82086,81994,81956,82084,82085⟩,
  Load.toUpdate ⟨.d_slot_q,46,82081,82125,82127,82089,82126,82091,82090,81956,82007⟩,
  SetClear.toUpdate ⟨.i_active_q,46,82145,42347,82152,82147,82146,82151,82150,81994,81956,82148,82149⟩,
  Load.toUpdate ⟨.i_slot_q,46,82145,82189,82191,82153,82190,82155,82154,81956,82007⟩,
  SetClear.toUpdate ⟨.b_active_q,47,82230,82194,82238,82232,82231,82237,82236,82233,82195,82234,82235⟩,
  ClearSet.toUpdate ⟨.b_sent_q,47,82230,41744,82242,82240,82239,82241,82233,82195⟩,
  Load.toUpdate ⟨.b_slot_q,47,82230,82281,82283,82243,82282,82245,82244,82195,82246⟩,
  SetClear.toUpdate ⟨.d_active_q,47,82320,82286,82327,82322,82321,82326,82325,82233,82195,82323,82324⟩,
  Load.toUpdate ⟨.d_slot_q,47,82320,82364,82366,82328,82365,82330,82329,82195,82246⟩,
  SetClear.toUpdate ⟨.i_active_q,47,82384,42320,82391,82386,82385,82390,82389,82233,82195,82387,82388⟩,
  Load.toUpdate ⟨.i_slot_q,47,82384,82428,82430,82392,82429,82394,82393,82195,82246⟩]
theorem group1031Valid : group1031.all Update.accepts = true := by decide +kernel

def group1087 : List Update := [
  SetClear.toUpdate ⟨.b_active_q,48,82469,82433,82477,82471,82470,82476,82475,82472,82434,82473,82474⟩,
  ClearSet.toUpdate ⟨.b_sent_q,48,82469,41742,82481,82479,82478,82480,82472,82434⟩,
  Load.toUpdate ⟨.b_slot_q,48,82469,82520,82522,82482,82521,82484,82483,82434,82485⟩,
  SetClear.toUpdate ⟨.d_active_q,48,82559,82525,82566,82561,82560,82565,82564,82472,82434,82562,82563⟩,
  Load.toUpdate ⟨.d_slot_q,48,82559,82603,82605,82567,82604,82569,82568,82434,82485⟩,
  SetClear.toUpdate ⟨.i_active_q,48,82623,42293,82630,82625,82624,82629,82628,82472,82434,82626,82627⟩,
  Load.toUpdate ⟨.i_slot_q,48,82623,82667,82669,82631,82668,82633,82632,82434,82485⟩,
  SetClear.toUpdate ⟨.b_active_q,49,82708,82672,82716,82710,82709,82715,82714,82711,82673,82712,82713⟩,
  ClearSet.toUpdate ⟨.b_sent_q,49,82708,41740,82720,82718,82717,82719,82711,82673⟩,
  Load.toUpdate ⟨.b_slot_q,49,82708,82759,82761,82721,82760,82723,82722,82673,82724⟩,
  SetClear.toUpdate ⟨.d_active_q,49,82798,82764,82805,82800,82799,82804,82803,82711,82673,82801,82802⟩,
  Load.toUpdate ⟨.d_slot_q,49,82798,82842,82844,82806,82843,82808,82807,82673,82724⟩,
  SetClear.toUpdate ⟨.i_active_q,49,82862,42266,82869,82864,82863,82868,82867,82711,82673,82865,82866⟩,
  Load.toUpdate ⟨.i_slot_q,49,82862,82906,82908,82870,82907,82872,82871,82673,82724⟩,
  SetClear.toUpdate ⟨.b_active_q,50,82947,82911,82955,82949,82948,82954,82953,82950,82912,82951,82952⟩,
  ClearSet.toUpdate ⟨.b_sent_q,50,82947,41738,82959,82957,82956,82958,82950,82912⟩,
  Load.toUpdate ⟨.b_slot_q,50,82947,82998,83000,82960,82999,82962,82961,82912,82963⟩,
  SetClear.toUpdate ⟨.d_active_q,50,83037,83003,83044,83039,83038,83043,83042,82950,82912,83040,83041⟩,
  Load.toUpdate ⟨.d_slot_q,50,83037,83081,83083,83045,83082,83047,83046,82912,82963⟩,
  SetClear.toUpdate ⟨.i_active_q,50,83101,42239,83108,83103,83102,83107,83106,82950,82912,83104,83105⟩,
  Load.toUpdate ⟨.i_slot_q,50,83101,83145,83147,83109,83146,83111,83110,82912,82963⟩,
  SetClear.toUpdate ⟨.b_active_q,51,83186,83150,83194,83188,83187,83193,83192,83189,83151,83190,83191⟩,
  ClearSet.toUpdate ⟨.b_sent_q,51,83186,41736,83198,83196,83195,83197,83189,83151⟩,
  Load.toUpdate ⟨.b_slot_q,51,83186,83237,83239,83199,83238,83201,83200,83151,83202⟩,
  SetClear.toUpdate ⟨.d_active_q,51,83276,83242,83283,83278,83277,83282,83281,83189,83151,83279,83280⟩,
  Load.toUpdate ⟨.d_slot_q,51,83276,83320,83322,83284,83321,83286,83285,83151,83202⟩,
  SetClear.toUpdate ⟨.i_active_q,51,83340,42212,83347,83342,83341,83346,83345,83189,83151,83343,83344⟩,
  Load.toUpdate ⟨.i_slot_q,51,83340,83384,83386,83348,83385,83350,83349,83151,83202⟩,
  SetClear.toUpdate ⟨.b_active_q,52,83425,83389,83433,83427,83426,83432,83431,83428,83390,83429,83430⟩,
  ClearSet.toUpdate ⟨.b_sent_q,52,83425,41734,83437,83435,83434,83436,83428,83390⟩,
  Load.toUpdate ⟨.b_slot_q,52,83425,83476,83478,83438,83477,83440,83439,83390,83441⟩,
  SetClear.toUpdate ⟨.d_active_q,52,83515,83481,83522,83517,83516,83521,83520,83428,83390,83518,83519⟩,
  Load.toUpdate ⟨.d_slot_q,52,83515,83559,83561,83523,83560,83525,83524,83390,83441⟩,
  SetClear.toUpdate ⟨.i_active_q,52,83579,42185,83586,83581,83580,83585,83584,83428,83390,83582,83583⟩,
  Load.toUpdate ⟨.i_slot_q,52,83579,83623,83625,83587,83624,83589,83588,83390,83441⟩,
  SetClear.toUpdate ⟨.b_active_q,53,83664,83628,83672,83666,83665,83671,83670,83667,83629,83668,83669⟩,
  ClearSet.toUpdate ⟨.b_sent_q,53,83664,41732,83676,83674,83673,83675,83667,83629⟩,
  Load.toUpdate ⟨.b_slot_q,53,83664,83715,83717,83677,83716,83679,83678,83629,83680⟩,
  SetClear.toUpdate ⟨.d_active_q,53,83754,83720,83761,83756,83755,83760,83759,83667,83629,83757,83758⟩,
  Load.toUpdate ⟨.d_slot_q,53,83754,83798,83800,83762,83799,83764,83763,83629,83680⟩,
  SetClear.toUpdate ⟨.i_active_q,53,83818,42158,83825,83820,83819,83824,83823,83667,83629,83821,83822⟩,
  Load.toUpdate ⟨.i_slot_q,53,83818,83862,83864,83826,83863,83828,83827,83629,83680⟩,
  SetClear.toUpdate ⟨.b_active_q,54,83903,83867,83911,83905,83904,83910,83909,83906,83868,83907,83908⟩,
  ClearSet.toUpdate ⟨.b_sent_q,54,83903,41730,83915,83913,83912,83914,83906,83868⟩,
  Load.toUpdate ⟨.b_slot_q,54,83903,83954,83956,83916,83955,83918,83917,83868,83919⟩,
  SetClear.toUpdate ⟨.d_active_q,54,83993,83959,84000,83995,83994,83999,83998,83906,83868,83996,83997⟩,
  Load.toUpdate ⟨.d_slot_q,54,83993,84037,84039,84001,84038,84003,84002,83868,83919⟩,
  SetClear.toUpdate ⟨.i_active_q,54,84057,42131,84064,84059,84058,84063,84062,83906,83868,84060,84061⟩,
  Load.toUpdate ⟨.i_slot_q,54,84057,84101,84103,84065,84102,84067,84066,83868,83919⟩,
  SetClear.toUpdate ⟨.b_active_q,55,84142,84106,84150,84144,84143,84149,84148,84145,84107,84146,84147⟩,
  ClearSet.toUpdate ⟨.b_sent_q,55,84142,41728,84154,84152,84151,84153,84145,84107⟩,
  Load.toUpdate ⟨.b_slot_q,55,84142,84193,84195,84155,84194,84157,84156,84107,84158⟩,
  SetClear.toUpdate ⟨.d_active_q,55,84232,84198,84239,84234,84233,84238,84237,84145,84107,84235,84236⟩,
  Load.toUpdate ⟨.d_slot_q,55,84232,84276,84278,84240,84277,84242,84241,84107,84158⟩,
  SetClear.toUpdate ⟨.i_active_q,55,84296,42104,84303,84298,84297,84302,84301,84145,84107,84299,84300⟩,
  Load.toUpdate ⟨.i_slot_q,55,84296,84340,84342,84304,84341,84306,84305,84107,84158⟩]
theorem group1087Valid : group1087.all Update.accepts = true := by decide +kernel

def group1143 : List Update := [
  SetClear.toUpdate ⟨.b_active_q,56,84381,84345,84389,84383,84382,84388,84387,84384,84346,84385,84386⟩,
  ClearSet.toUpdate ⟨.b_sent_q,56,84381,41834,84393,84391,84390,84392,84384,84346⟩,
  Load.toUpdate ⟨.b_slot_q,56,84381,84432,84434,84394,84433,84396,84395,84346,84397⟩,
  SetClear.toUpdate ⟨.d_active_q,56,84471,84437,84478,84473,84472,84477,84476,84384,84346,84474,84475⟩,
  Load.toUpdate ⟨.d_slot_q,56,84471,84515,84517,84479,84516,84481,84480,84346,84397⟩,
  SetClear.toUpdate ⟨.i_active_q,56,84535,43535,84542,84537,84536,84541,84540,84384,84346,84538,84539⟩,
  Load.toUpdate ⟨.i_slot_q,56,84535,84579,84581,84543,84580,84545,84544,84346,84397⟩,
  SetClear.toUpdate ⟨.b_active_q,57,84620,84584,84628,84622,84621,84627,84626,84623,84585,84624,84625⟩,
  ClearSet.toUpdate ⟨.b_sent_q,57,84620,41726,84632,84630,84629,84631,84623,84585⟩,
  Load.toUpdate ⟨.b_slot_q,57,84620,84671,84673,84633,84672,84635,84634,84585,84636⟩,
  SetClear.toUpdate ⟨.d_active_q,57,84710,84676,84717,84712,84711,84716,84715,84623,84585,84713,84714⟩,
  Load.toUpdate ⟨.d_slot_q,57,84710,84754,84756,84718,84755,84720,84719,84585,84636⟩,
  SetClear.toUpdate ⟨.i_active_q,57,84774,42077,84781,84776,84775,84780,84779,84623,84585,84777,84778⟩,
  Load.toUpdate ⟨.i_slot_q,57,84774,84818,84820,84782,84819,84784,84783,84585,84636⟩,
  SetClear.toUpdate ⟨.b_active_q,58,84859,84823,84867,84861,84860,84866,84865,84862,84824,84863,84864⟩,
  ClearSet.toUpdate ⟨.b_sent_q,58,84859,41724,84871,84869,84868,84870,84862,84824⟩,
  Load.toUpdate ⟨.b_slot_q,58,84859,84910,84912,84872,84911,84874,84873,84824,84875⟩,
  SetClear.toUpdate ⟨.d_active_q,58,84949,84915,84956,84951,84950,84955,84954,84862,84824,84952,84953⟩,
  Load.toUpdate ⟨.d_slot_q,58,84949,84993,84995,84957,84994,84959,84958,84824,84875⟩,
  SetClear.toUpdate ⟨.i_active_q,58,85013,42050,85020,85015,85014,85019,85018,84862,84824,85016,85017⟩,
  Load.toUpdate ⟨.i_slot_q,58,85013,85057,85059,85021,85058,85023,85022,84824,84875⟩,
  SetClear.toUpdate ⟨.b_active_q,59,85098,85062,85106,85100,85099,85105,85104,85101,85063,85102,85103⟩,
  ClearSet.toUpdate ⟨.b_sent_q,59,85098,41722,85110,85108,85107,85109,85101,85063⟩,
  Load.toUpdate ⟨.b_slot_q,59,85098,85149,85151,85111,85150,85113,85112,85063,85114⟩,
  SetClear.toUpdate ⟨.d_active_q,59,85188,85154,85195,85190,85189,85194,85193,85101,85063,85191,85192⟩,
  Load.toUpdate ⟨.d_slot_q,59,85188,85232,85234,85196,85233,85198,85197,85063,85114⟩,
  SetClear.toUpdate ⟨.i_active_q,59,85252,42023,85259,85254,85253,85258,85257,85101,85063,85255,85256⟩,
  Load.toUpdate ⟨.i_slot_q,59,85252,85296,85298,85260,85297,85262,85261,85063,85114⟩,
  SetClear.toUpdate ⟨.b_active_q,60,85337,85301,85345,85339,85338,85344,85343,85340,85302,85341,85342⟩,
  ClearSet.toUpdate ⟨.b_sent_q,60,85337,41720,85349,85347,85346,85348,85340,85302⟩,
  Load.toUpdate ⟨.b_slot_q,60,85337,85388,85390,85350,85389,85352,85351,85302,85353⟩,
  SetClear.toUpdate ⟨.d_active_q,60,85427,85393,85434,85429,85428,85433,85432,85340,85302,85430,85431⟩,
  Load.toUpdate ⟨.d_slot_q,60,85427,85471,85473,85435,85472,85437,85436,85302,85353⟩,
  SetClear.toUpdate ⟨.i_active_q,60,85491,41996,85498,85493,85492,85497,85496,85340,85302,85494,85495⟩,
  Load.toUpdate ⟨.i_slot_q,60,85491,85535,85537,85499,85536,85501,85500,85302,85353⟩,
  SetClear.toUpdate ⟨.b_active_q,61,85576,85540,85584,85578,85577,85583,85582,85579,85541,85580,85581⟩,
  ClearSet.toUpdate ⟨.b_sent_q,61,85576,41832,85588,85586,85585,85587,85579,85541⟩,
  Load.toUpdate ⟨.b_slot_q,61,85576,85627,85629,85589,85628,85591,85590,85541,85592⟩,
  SetClear.toUpdate ⟨.d_active_q,61,85666,85632,85673,85668,85667,85672,85671,85579,85541,85669,85670⟩,
  Load.toUpdate ⟨.d_slot_q,61,85666,85710,85712,85674,85711,85676,85675,85541,85592⟩,
  SetClear.toUpdate ⟨.i_active_q,61,85730,43508,85737,85732,85731,85736,85735,85579,85541,85733,85734⟩,
  Load.toUpdate ⟨.i_slot_q,61,85730,85774,85776,85738,85775,85740,85739,85541,85592⟩,
  SetClear.toUpdate ⟨.b_active_q,62,85815,85779,85823,85817,85816,85822,85821,85818,85780,85819,85820⟩,
  ClearSet.toUpdate ⟨.b_sent_q,62,85815,41830,85827,85825,85824,85826,85818,85780⟩,
  Load.toUpdate ⟨.b_slot_q,62,85815,85866,85868,85828,85867,85830,85829,85780,85831⟩,
  SetClear.toUpdate ⟨.d_active_q,62,85905,85871,85912,85907,85906,85911,85910,85818,85780,85908,85909⟩,
  Load.toUpdate ⟨.d_slot_q,62,85905,85949,85951,85913,85950,85915,85914,85780,85831⟩,
  SetClear.toUpdate ⟨.i_active_q,62,85969,43481,85976,85971,85970,85975,85974,85818,85780,85972,85973⟩,
  Load.toUpdate ⟨.i_slot_q,62,85969,86013,86015,85977,86014,85979,85978,85780,85831⟩,
  SetClear.toUpdate ⟨.b_active_q,63,86054,86018,86062,86056,86055,86061,86060,86057,86019,86058,86059⟩,
  ClearSet.toUpdate ⟨.b_sent_q,63,86054,41828,86066,86064,86063,86065,86057,86019⟩,
  Load.toUpdate ⟨.b_slot_q,63,86054,86105,86107,86067,86106,86069,86068,86019,86070⟩,
  SetClear.toUpdate ⟨.d_active_q,63,86144,86110,86151,86146,86145,86150,86149,86057,86019,86147,86148⟩,
  Load.toUpdate ⟨.d_slot_q,63,86144,86188,86190,86152,86189,86154,86153,86019,86070⟩,
  SetClear.toUpdate ⟨.i_active_q,63,86208,43454,86215,86210,86209,86214,86213,86057,86019,86211,86212⟩,
  Load.toUpdate ⟨.i_slot_q,63,86208,86252,86254,86216,86253,86218,86217,86019,86070⟩]
theorem group1143Valid : group1143.all Update.accepts = true := by decide +kernel

end BoomManager
