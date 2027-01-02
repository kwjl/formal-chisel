import BoomManagerTables

/- Singleton edge networks, including indexed writes and the two
   ingress priority masks. Feed all 812 source updates into the actual
   shared transition, preserving outputs and every other state cell. -/
namespace BoomManager
open CIRCTSSA BoomFabric BoomFabric.SourceGraph
open BoomFabricSource (Live)
open Private.Next (prior)
open BoomSRAM (Bytes)
set_option maxHeartbeats 35000000
set_option maxRecDepth 30000

-- Array updates are parameterized by packed width and element width.
-- The directory is descending [63:0]. The result store is ascending
-- [0:31] and consequently requires an index reversal.
def write (total elem old idx value : Nat) :=
  let pos := idx * elem
  if pos < total then old ^^^ ((slice old pos elem ^^^ value) * 2^pos) else old

def mark (old idx : Nat) :=
  let bit := if idx < 64 then (1 * 2^idx) % 2^64 else 0
  (old &&& (bit ^^^ (2^64-1))) ||| bit

def rotateMask (x : Nat) :=
  let ones := 2^64-1
  (x ||| ((x + ones) % 2^64)) ^^^ ones

def dirUpdate (v : Array Nat) :=
  flag v 68387 && flag v 41252 && !flag v 41349

def dirIndex (v : Array Nat) := slice v[41150]! 6 6
def resultIndex (v : Array Nat) :=
  BoomBus.sub 5 31 ((v[43847]! * 2^2) ||| v[86256]!)

def issue (v : Array Nat) := !flag v 34 && flag v 31313

-- A split path rejoins at the reset control of fault_q and result.
theorem released {v : Array Nat} (h : Live v) : v[68436]! = (!flag v 34).toNat := by
  have b34 := signal h 34 (by decide +kernel) (by decide)
  have b41041 := signal h 41041 (by decide +kernel) (by decide)
  have b68428 := signal h 68428 (by decide +kernel) (by decide)
  have z31212 := h.atNode 31212 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31213 := h.atNode 31213 ⟨.xor,1,34,31212,0⟩ (by decide +kernel) (by decide) (by decide)
  have z68429 := h.atNode 68429 ⟨.and,1,41041,31213,0⟩ (by decide +kernel) (by decide) (by decide)
  have z68430 := h.atNode 68430 ⟨.xor,1,41041,31212,0⟩ (by decide +kernel) (by decide) (by decide)
  have z68431 := h.atNode 68431 ⟨.and,1,68430,31213,0⟩ (by decide +kernel) (by decide) (by decide)
  have z68432 := h.atNode 68432 ⟨.or,1,68429,68431,0⟩ (by decide +kernel) (by decide) (by decide)
  have z68433 := h.atNode 68433 ⟨.and,1,68428,68432,0⟩ (by decide +kernel) (by decide) (by decide)
  have z68434 := h.atNode 68434 ⟨.xor,1,68428,31212,0⟩ (by decide +kernel) (by decide) (by decide)
  have z68435 := h.atNode 68435 ⟨.and,1,68434,68432,0⟩ (by decide +kernel) (by decide) (by decide)
  have z68436 := h.atNode 68436 ⟨.or,1,68433,68435,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31212 z31213 z68429 z68430 z68431 z68432 z68433 z68434 z68435 z68436
  simp +instances only [z31212, z31213, z68429, z68430, z68431, z68432, z68433, z68434, z68435, z68436, Mode.edge, BoomBus.bcond, b34, b41041, b68428]
  cases flag v 34 <;> cases flag v 41041 <;> cases flag v 68428 <;> rfl

theorem fullMask (x : Nat) (h : x < 2^64) : (2^64-1) &&& x = x := by
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

def allocated : Update :=
  ⟨.allocated,0,68397,fun v => step .allocated 0 v (dirUpdate v) false (v[583]! ||| v[28398]!) 0,true,by
    intro _ v h
    simp only [step, normalize]
    change v[68397]! = Mode.edge .load (flag v 34) v[583]! (flag v 68387 && flag v 41252 && !flag v 41349) false (v[583]! ||| v[28398]!) 0
    have b34 := signal h 34 (by decide +kernel) (by decide)
    have b68387 := signal h 68387 (by decide +kernel) (by decide)
    have b41252 := signal h 41252 (by decide +kernel) (by decide)
    have b41349 := signal h 41349 (by decide +kernel) (by decide)
    have z68382 := h.atNode 68382 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68383 := h.atNode 68383 ⟨.xor,1,34,68382,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68388 := h.atNode 68388 ⟨.xor,1,41349,68382,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68389 := h.atNode 68389 ⟨.and,1,68387,41252,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68390 := h.atNode 68390 ⟨.and,1,68389,68388,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68391 := h.atNode 68391 ⟨.xor,1,68390,68382,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68392 := h.atNode 68392 ⟨.and,1,68383,68391,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68393 := h.atNode 68393 ⟨.and,1,68390,68383,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68394 := h.atNode 68394 ⟨.or,64,583,28398,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68395 := h.atNode 68395 ⟨.constant,64,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68396 := h.atNode 68396 ⟨.mux,64,68393,68394,68395⟩ (by decide +kernel) (by decide) (by decide)
    have z68397 := h.atNode 68397 ⟨.mux,64,68392,583,68396⟩ (by decide +kernel) (by decide) (by decide)
    simp (disch := decide) only [denote, prior] at z68382 z68383 z68388 z68389 z68390 z68391 z68392 z68393 z68394 z68395 z68396 z68397
    simp +instances only [z68382, z68383, z68388, z68389, z68390, z68391, z68392, z68393, z68394, z68395, z68396, z68397, Mode.edge, BoomBus.bcond, dirUpdate, dirIndex, write, mark, Nat.zero_mul, Nat.zero_or, b34, b68387, b41252, b41349]
    cases flag v 34 <;> cases flag v 68387 <;> cases flag v 41252 <;> cases flag v 41349 <;> rfl
  ⟩

def directory : Update :=
  ⟨.directory,0,68401,fun v => step .directory 0 v (dirUpdate v) false (write 1280 20 v[584]! (dirIndex v) (slice v[41150]! 12 20)) 0,true,by
    intro _ v h
    simp only [step, normalize]
    change v[68401]! = Mode.edge .load (flag v 34) v[584]! (flag v 68387 && flag v 41252 && !flag v 41349) false (write 1280 20 v[584]! (dirIndex v) (slice v[41150]! 12 20)) 0
    have b34 := signal h 34 (by decide +kernel) (by decide)
    have b68387 := signal h 68387 (by decide +kernel) (by decide)
    have b41252 := signal h 41252 (by decide +kernel) (by decide)
    have b41349 := signal h 41349 (by decide +kernel) (by decide)
    have w43973 : (raw.graph source).widths[43973]! = 20 :=
      (width _ _ _ (by decide +kernel)).trans (by decide +kernel)
    have z68382 := h.atNode 68382 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68383 := h.atNode 68383 ⟨.xor,1,34,68382,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68388 := h.atNode 68388 ⟨.xor,1,41349,68382,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68389 := h.atNode 68389 ⟨.and,1,68387,41252,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68390 := h.atNode 68390 ⟨.and,1,68389,68388,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68391 := h.atNode 68391 ⟨.xor,1,68390,68382,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68392 := h.atNode 68392 ⟨.and,1,68383,68391,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68393 := h.atNode 68393 ⟨.and,1,68390,68383,0⟩ (by decide +kernel) (by decide) (by decide)
    have z43968 := h.atNode 43968 ⟨.extract,6,41150,6,0⟩ (by decide +kernel) (by decide) (by decide)
    have z43973 := h.atNode 43973 ⟨.extract,20,41150,12,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68398 := h.atNode 68398 ⟨.arrayInject,1280,584,43968,43973⟩ (by decide +kernel) (by decide) (by decide)
    have z68399 := h.atNode 68399 ⟨.constant,1280,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68400 := h.atNode 68400 ⟨.mux,1280,68393,68398,68399⟩ (by decide +kernel) (by decide) (by decide)
    have z68401 := h.atNode 68401 ⟨.mux,1280,68392,584,68400⟩ (by decide +kernel) (by decide) (by decide)
    simp (disch := decide) only [denote, prior] at z68382 z68383 z68388 z68389 z68390 z68391 z68392 z68393 z43968 z43973 z68398 z68399 z68400 z68401
    simp +instances only [z68382, z68383, z68388, z68389, z68390, z68391, z68392, z68393, z43968, z43973, z68398, z68399, z68400, z68401, w43973, Mode.edge, BoomBus.bcond, dirUpdate, dirIndex, write, mark, Nat.zero_mul, Nat.zero_or, b34, b68387, b41252, b41349]
    cases flag v 34 <;> cases flag v 68387 <;> cases flag v 41252 <;> cases flag v 41349 <;> rfl
  ⟩

def known : Update :=
  ⟨.known,0,68408,fun v => step .known 0 v (dirUpdate v) false (mark v[585]! (dirIndex v)) 0,true,by
    intro _ v h
    simp only [step, normalize]
    change v[68408]! = Mode.edge .load (flag v 34) v[585]! (flag v 68387 && flag v 41252 && !flag v 41349) false (mark v[585]! (dirIndex v)) 0
    have b34 := signal h 34 (by decide +kernel) (by decide)
    have b68387 := signal h 68387 (by decide +kernel) (by decide)
    have b41252 := signal h 41252 (by decide +kernel) (by decide)
    have b41349 := signal h 41349 (by decide +kernel) (by decide)
    have z68382 := h.atNode 68382 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68383 := h.atNode 68383 ⟨.xor,1,34,68382,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68388 := h.atNode 68388 ⟨.xor,1,41349,68382,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68389 := h.atNode 68389 ⟨.and,1,68387,41252,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68390 := h.atNode 68390 ⟨.and,1,68389,68388,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68391 := h.atNode 68391 ⟨.xor,1,68390,68382,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68392 := h.atNode 68392 ⟨.and,1,68383,68391,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68393 := h.atNode 68393 ⟨.and,1,68390,68383,0⟩ (by decide +kernel) (by decide) (by decide)
    have z43967 := h.atNode 43967 ⟨.constant,58,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
    have z43968 := h.atNode 43968 ⟨.extract,6,41150,6,0⟩ (by decide +kernel) (by decide) (by decide)
    have z43969 := h.atNode 43969 ⟨.concat,64,43967,43968,6⟩ (by decide +kernel) (by decide) (by decide)
    have z43976 := h.atNode 43976 ⟨.constant,64,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68395 := h.atNode 68395 ⟨.constant,64,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68402 := h.atNode 68402 ⟨.shl,64,43976,43969,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68403 := h.atNode 68403 ⟨.constant,64,18446744073709551615,0,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68404 := h.atNode 68404 ⟨.xor,64,68402,68403,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68405 := h.atNode 68405 ⟨.and,64,585,68404,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68406 := h.atNode 68406 ⟨.or,64,68405,68402,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68407 := h.atNode 68407 ⟨.mux,64,68393,68406,68395⟩ (by decide +kernel) (by decide) (by decide)
    have z68408 := h.atNode 68408 ⟨.mux,64,68392,585,68407⟩ (by decide +kernel) (by decide) (by decide)
    simp (disch := decide) only [denote, prior] at z68382 z68383 z68388 z68389 z68390 z68391 z68392 z68393 z43967 z43968 z43969 z43976 z68395 z68402 z68403 z68404 z68405 z68406 z68407 z68408
    simp +instances only [z68382, z68383, z68388, z68389, z68390, z68391, z68392, z68393, z43967, z43968, z43969, z43976, z68395, z68402, z68403, z68404, z68405, z68406, z68407, z68408, Mode.edge, BoomBus.bcond, dirUpdate, dirIndex, write, mark, Nat.zero_mul, Nat.zero_or, b34, b68387, b41252, b41349]
    cases flag v 34 <;> cases flag v 68387 <;> cases flag v 41252 <;> cases flag v 41349 <;> rfl
  ⟩

def owner : Update :=
  ⟨.owner,0,68412,fun v => step .owner 0 v (dirUpdate v) false (write 384 6 v[586]! (dirIndex v) v[40874]!) 0,true,by
    intro _ v h
    simp only [step, normalize]
    change v[68412]! = Mode.edge .load (flag v 34) v[586]! (flag v 68387 && flag v 41252 && !flag v 41349) false (write 384 6 v[586]! (dirIndex v) v[40874]!) 0
    have b34 := signal h 34 (by decide +kernel) (by decide)
    have b68387 := signal h 68387 (by decide +kernel) (by decide)
    have b41252 := signal h 41252 (by decide +kernel) (by decide)
    have b41349 := signal h 41349 (by decide +kernel) (by decide)
    have w40874 : (raw.graph source).widths[40874]! = 6 :=
      (width _ _ _ (by decide +kernel)).trans (by decide +kernel)
    have z68382 := h.atNode 68382 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68383 := h.atNode 68383 ⟨.xor,1,34,68382,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68388 := h.atNode 68388 ⟨.xor,1,41349,68382,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68389 := h.atNode 68389 ⟨.and,1,68387,41252,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68390 := h.atNode 68390 ⟨.and,1,68389,68388,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68391 := h.atNode 68391 ⟨.xor,1,68390,68382,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68392 := h.atNode 68392 ⟨.and,1,68383,68391,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68393 := h.atNode 68393 ⟨.and,1,68390,68383,0⟩ (by decide +kernel) (by decide) (by decide)
    have z43968 := h.atNode 43968 ⟨.extract,6,41150,6,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68409 := h.atNode 68409 ⟨.arrayInject,384,586,43968,40874⟩ (by decide +kernel) (by decide) (by decide)
    have z68410 := h.atNode 68410 ⟨.constant,384,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68411 := h.atNode 68411 ⟨.mux,384,68393,68409,68410⟩ (by decide +kernel) (by decide) (by decide)
    have z68412 := h.atNode 68412 ⟨.mux,384,68392,586,68411⟩ (by decide +kernel) (by decide) (by decide)
    simp (disch := decide) only [denote, prior] at z68382 z68383 z68388 z68389 z68390 z68391 z68392 z68393 z43968 z68409 z68410 z68411 z68412
    simp +instances only [z68382, z68383, z68388, z68389, z68390, z68391, z68392, z68393, z43968, z68409, z68410, z68411, z68412, w40874, Mode.edge, BoomBus.bcond, dirUpdate, dirIndex, write, mark, Nat.zero_mul, Nat.zero_or, b34, b68387, b41252, b41349]
    cases flag v 34 <;> cases flag v 68387 <;> cases flag v 41252 <;> cases flag v 41349 <;> rfl
  ⟩

def fault_q : Update :=
  ⟨.fault_q,0,68464,fun v => step .fault_q 0 v (flag v 68438 || flag v 68451 || (flag v 41041 && flag v 68458)) false 0 0,true,by
    intro _ v h
    simp only [step, normalize]
    change v[68464]! = Mode.edge .sticky (flag v 34) v[587]! (flag v 68438 || flag v 68451 || (flag v 41041 && flag v 68458)) false 0 0
    have b34 := signal h 34 (by decide +kernel) (by decide)
    have b68438 := signal h 68438 (by decide +kernel) (by decide)
    have b68451 := signal h 68451 (by decide +kernel) (by decide)
    have b41041 := signal h 41041 (by decide +kernel) (by decide)
    have b68458 := signal h 68458 (by decide +kernel) (by decide)
    have z31212 := h.atNode 31212 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68437 := h.atNode 68437 ⟨.xor,1,68436,31212,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68459 := h.atNode 68459 ⟨.and,1,41041,68458,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68460 := h.atNode 68460 ⟨.or,1,68438,68451,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68461 := h.atNode 68461 ⟨.or,1,68460,68459,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68462 := h.atNode 68462 ⟨.or,1,68437,68461,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68463 := h.atNode 68463 ⟨.and,1,68436,68461,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68464 := h.atNode 68464 ⟨.mux,1,68462,68463,587⟩ (by decide +kernel) (by decide) (by decide)
    simp (disch := decide) only [denote, prior] at z31212 z68437 z68459 z68460 z68461 z68462 z68463 z68464
    simp +instances only [z31212, z68437, z68459, z68460, z68461, z68462, z68463, z68464, released h, Mode.edge, BoomBus.bcond, b34, b68438, b68451, b41041, b68458]
    cases flag v 34 <;> cases flag v 68438 <;> cases flag v 68451 <;> cases flag v 41041 <;> cases flag v 68458 <;> rfl
  ⟩

def a_priority : Update :=
  ⟨.a_priority,0,68484,fun v => step .a_priority 0 v (flag v 41041) (flag v 28395) (rotateMask v[28398]!) 0,true,by
    intro _ v h
    simp only [step, normalize]
    change v[68484]! = Mode.edge .prioA (flag v 34) v[588]! (flag v 41041) (flag v 28395) (rotateMask v[28398]!) 0
    have b34 := signal h 34 (by decide +kernel) (by decide)
    have b41041 := signal h 41041 (by decide +kernel) (by decide)
    have b28395 := signal h 28395 (by decide +kernel) (by decide)
    have z1266 := h.atNode 1266 ⟨.constant,64,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68465 := h.atNode 68465 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68466 := h.atNode 68466 ⟨.xor,1,34,68465,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68467 := h.atNode 68467 ⟨.xor,1,41041,68465,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68468 := h.atNode 68468 ⟨.and,1,68466,68467,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68469 := h.atNode 68469 ⟨.xor,1,68468,68465,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68470 := h.atNode 68470 ⟨.xor,1,28395,68465,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68471 := h.atNode 68471 ⟨.and,1,41041,68466,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68472 := h.atNode 68472 ⟨.and,1,68470,68471,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68473 := h.atNode 68473 ⟨.and,1,28395,68471,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68474 := h.atNode 68474 ⟨.xor,1,68473,68465,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68475 := h.atNode 68475 ⟨.or,1,68472,68474,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68476 := h.atNode 68476 ⟨.and,1,68469,68475,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68477 := h.atNode 68477 ⟨.constant,64,18446744073709551615,0,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68478 := h.atNode 68478 ⟨.add,64,28398,68477,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68479 := h.atNode 68479 ⟨.or,64,28398,68478,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68480 := h.atNode 68480 ⟨.xor,64,68479,68477,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68481 := h.atNode 68481 ⟨.mux,64,68473,1266,68477⟩ (by decide +kernel) (by decide) (by decide)
    have z68482 := h.atNode 68482 ⟨.mux,64,68472,68480,68481⟩ (by decide +kernel) (by decide) (by decide)
    have z68483 := h.atNode 68483 ⟨.mux,64,68468,1266,68482⟩ (by decide +kernel) (by decide) (by decide)
    have z68484 := h.atNode 68484 ⟨.mux,64,68476,68483,588⟩ (by decide +kernel) (by decide) (by decide)
    simp (disch := decide) only [denote, prior] at z1266 z68465 z68466 z68467 z68468 z68469 z68470 z68471 z68472 z68473 z68474 z68475 z68476 z68477 z68478 z68479 z68480 z68481 z68482 z68483 z68484
    simp +instances only [z1266, z68465, z68466, z68467, z68468, z68469, z68470, z68471, z68472, z68473, z68474, z68475, z68476, z68477, z68478, z68479, z68480, z68481, z68482, z68483, z68484, Mode.edge, BoomBus.bcond, rotateMask, b34, b41041, b28395]
    cases flag v 34 <;> cases flag v 41041 <;> cases flag v 28395 <;> rfl
  ⟩

def c_priority : Update :=
  ⟨.c_priority,0,68491,fun v => step .c_priority 0 v (flag v 41041) (flag v 28395) (rotateMask v[28394]!) 0,true,by
    intro _ v h
    simp only [step, normalize]
    change v[68491]! = Mode.edge .prioC (flag v 34) v[589]! (flag v 41041) (flag v 28395) (rotateMask v[28394]!) 0
    have b34 := signal h 34 (by decide +kernel) (by decide)
    have b41041 := signal h 41041 (by decide +kernel) (by decide)
    have b28395 := signal h 28395 (by decide +kernel) (by decide)
    have z68465 := h.atNode 68465 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68466 := h.atNode 68466 ⟨.xor,1,34,68465,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68467 := h.atNode 68467 ⟨.xor,1,41041,68465,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68468 := h.atNode 68468 ⟨.and,1,68466,68467,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68469 := h.atNode 68469 ⟨.xor,1,68468,68465,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68470 := h.atNode 68470 ⟨.xor,1,28395,68465,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68471 := h.atNode 68471 ⟨.and,1,41041,68466,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68472 := h.atNode 68472 ⟨.and,1,68470,68471,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68473 := h.atNode 68473 ⟨.and,1,28395,68471,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68477 := h.atNode 68477 ⟨.constant,64,18446744073709551615,0,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68485 := h.atNode 68485 ⟨.or,1,68468,68472,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68486 := h.atNode 68486 ⟨.replicate,64,68473,1,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68489 := h.atNode 68489 ⟨.and,64,68486,68488,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68490 := h.atNode 68490 ⟨.xor,64,68489,68477,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68491 := h.atNode 68491 ⟨.mux,64,68485,589,68490⟩ (by decide +kernel) (by decide) (by decide)
    simp (disch := decide) only [denote, prior] at z68465 z68466 z68467 z68468 z68469 z68470 z68471 z68472 z68473 z68477 z68485 z68486 z68489 z68490 z68491
    simp +instances only [z68465, z68466, z68467, z68468, z68469, z68470, z68471, z68472, z68473, z68477, z68485, z68486, z68489, z68490, z68491, Mode.edge, BoomBus.bcond, b34, b41041, b28395]
    cases flag v 34 <;> cases flag v 41041 <;> cases flag v 28395 <;> first | rfl | skip
    · change ((2^64-1) &&& v[68488]!) ^^^ (2^64-1) = _
      rw [fullMask _ (h.bound 68488 64 (by decide +kernel) (by decide))]
      have z68487 := h.atNode 68487 ⟨.add,64,28394,68477,0⟩ (by decide +kernel) (by decide) (by decide)
      have z68488 := h.atNode 68488 ⟨.or,64,28394,68487,0⟩ (by decide +kernel) (by decide) (by decide)
      simp (disch := decide) only [denote, prior] at z68487 z68488
      rw [z68488, z68487, z68477]
      rfl
    all_goals
      change (0 &&& v[68488]!) ^^^ (2^64-1) = (2^64-1)
      rw [Nat.zero_and, Nat.zero_xor]
  ⟩

def favor_a : Update :=
  ⟨.favor_a,0,68495,fun v => step .favor_a 0 v (flag v 41041) (flag v 28395) 0 0,true,by
    intro _ v h
    simp only [step, normalize]
    change v[68495]! = Mode.edge .favor (flag v 34) v[590]! (flag v 41041) (flag v 28395) 0 0
    have b34 := signal h 34 (by decide +kernel) (by decide)
    have b41041 := signal h 41041 (by decide +kernel) (by decide)
    have b28395 := signal h 28395 (by decide +kernel) (by decide)
    have z68465 := h.atNode 68465 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68466 := h.atNode 68466 ⟨.xor,1,34,68465,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68467 := h.atNode 68467 ⟨.xor,1,41041,68465,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68468 := h.atNode 68468 ⟨.and,1,68466,68467,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68469 := h.atNode 68469 ⟨.xor,1,68468,68465,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68470 := h.atNode 68470 ⟨.xor,1,28395,68465,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68471 := h.atNode 68471 ⟨.and,1,41041,68466,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68472 := h.atNode 68472 ⟨.and,1,68470,68471,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68473 := h.atNode 68473 ⟨.and,1,28395,68471,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68492 := h.atNode 68492 ⟨.xor,1,68472,68465,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68493 := h.atNode 68493 ⟨.and,1,68469,68492,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68494 := h.atNode 68494 ⟨.and,1,68493,68473,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68495 := h.atNode 68495 ⟨.mux,1,68468,590,68494⟩ (by decide +kernel) (by decide) (by decide)
    simp (disch := decide) only [denote, prior] at z68465 z68466 z68467 z68468 z68469 z68470 z68471 z68472 z68473 z68492 z68493 z68494 z68495
    simp +instances only [z68465, z68466, z68467, z68468, z68469, z68470, z68471, z68472, z68473, z68492, z68493, z68494, z68495, Mode.edge, BoomBus.bcond, b34, b41041, b28395]
    cases flag v 34 <;> cases flag v 41041 <;> cases flag v 28395 <;> rfl
  ⟩

def chosen : Update :=
  ⟨.chosen,0,68506,fun v => step .chosen 0 v (issue v) false v[31359]! 0,true,by
    intro _ v h
    simp only [step, normalize]
    change v[68506]! = Mode.edge .load (flag v 34) v[591]! (!flag v 34 && flag v 31313) false v[31359]! 0
    have b34 := signal h 34 (by decide +kernel) (by decide)
    have b31313 := signal h 31313 (by decide +kernel) (by decide)
    have b45438 := signal h 45438 (by decide +kernel) (by decide)
    have z31286 := h.atNode 31286 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
    have z31287 := h.atNode 31287 ⟨.xor,1,34,31286,0⟩ (by decide +kernel) (by decide) (by decide)
    have z31314 := h.atNode 31314 ⟨.and,1,31287,31313,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68496 := h.atNode 68496 ⟨.xor,1,31314,31286,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68497 := h.atNode 68497 ⟨.and,1,31287,68496,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68498 := h.atNode 68498 ⟨.xor,1,45438,31286,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68499 := h.atNode 68499 ⟨.and,1,31314,68498,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68500 := h.atNode 68500 ⟨.and,1,45438,31314,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68501 := h.atNode 68501 ⟨.or,1,68499,68500,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68502 := h.atNode 68502 ⟨.xor,1,68501,31286,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68503 := h.atNode 68503 ⟨.or,1,68497,68502,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68504 := h.atNode 68504 ⟨.constant,3,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68505 := h.atNode 68505 ⟨.mux,3,68503,68504,31359⟩ (by decide +kernel) (by decide) (by decide)
    have z68506 := h.atNode 68506 ⟨.mux,3,68497,591,68505⟩ (by decide +kernel) (by decide) (by decide)
    simp (disch := decide) only [denote, prior] at z31286 z31287 z31314 z68496 z68497 z68498 z68499 z68500 z68501 z68502 z68503 z68504 z68505 z68506
    simp +instances only [z31286, z31287, z31314, z68496, z68497, z68498, z68499, z68500, z68501, z68502, z68503, z68504, z68505, z68506, Mode.edge, BoomBus.bcond, issue, b34, b31313, b45438]
    cases flag v 34 <;> cases flag v 31313 <;> cases flag v 45438 <;> rfl
  ⟩

def cursor : Update :=
  ⟨.cursor,0,68514,fun v => step .cursor 0 v (issue v) (flag v 45438) v[31359]! 0,true,by
    intro _ v h
    simp only [step, normalize]
    change v[68514]! = Mode.edge .cursor (flag v 34) v[592]! (!flag v 34 && flag v 31313) (flag v 45438) v[31359]! 0
    have b34 := signal h 34 (by decide +kernel) (by decide)
    have b31313 := signal h 31313 (by decide +kernel) (by decide)
    have b45438 := signal h 45438 (by decide +kernel) (by decide)
    have z31286 := h.atNode 31286 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
    have z31287 := h.atNode 31287 ⟨.xor,1,34,31286,0⟩ (by decide +kernel) (by decide) (by decide)
    have z31314 := h.atNode 31314 ⟨.and,1,31287,31313,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68496 := h.atNode 68496 ⟨.xor,1,31314,31286,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68497 := h.atNode 68497 ⟨.and,1,31287,68496,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68498 := h.atNode 68498 ⟨.xor,1,45438,31286,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68499 := h.atNode 68499 ⟨.and,1,31314,68498,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68500 := h.atNode 68500 ⟨.and,1,45438,31314,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68501 := h.atNode 68501 ⟨.or,1,68499,68500,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68504 := h.atNode 68504 ⟨.constant,3,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68507 := h.atNode 68507 ⟨.or,1,68497,68499,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68508 := h.atNode 68508 ⟨.xor,1,68500,31286,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68509 := h.atNode 68509 ⟨.or,1,68497,68499,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68510 := h.atNode 68510 ⟨.or,1,68509,68508,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68511 := h.atNode 68511 ⟨.constant,3,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68512 := h.atNode 68512 ⟨.add,3,31359,68511,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68513 := h.atNode 68513 ⟨.mux,3,68510,68504,68512⟩ (by decide +kernel) (by decide) (by decide)
    have z68514 := h.atNode 68514 ⟨.mux,3,68507,592,68513⟩ (by decide +kernel) (by decide) (by decide)
    simp (disch := decide) only [denote, prior] at z31286 z31287 z31314 z68496 z68497 z68498 z68499 z68500 z68501 z68504 z68507 z68508 z68509 z68510 z68511 z68512 z68513 z68514
    simp +instances only [z31286, z31287, z31314, z68496, z68497, z68498, z68499, z68500, z68501, z68504, z68507, z68508, z68509, z68510, z68511, z68512, z68513, z68514, Mode.edge, BoomBus.bcond, issue, b34, b31313, b45438]
    cases flag v 34 <;> cases flag v 31313 <;> cases flag v 45438 <;> rfl
  ⟩

def mem_busy : Update :=
  ⟨.mem_busy,0,68518,fun v => step .mem_busy 0 v (issue v) (flag v 45438) 0 0,true,by
    intro _ v h
    simp only [step, normalize]
    change v[68518]! = Mode.edge .busy (flag v 34) v[593]! (!flag v 34 && flag v 31313) (flag v 45438) 0 0
    have b34 := signal h 34 (by decide +kernel) (by decide)
    have b31313 := signal h 31313 (by decide +kernel) (by decide)
    have b45438 := signal h 45438 (by decide +kernel) (by decide)
    have z31286 := h.atNode 31286 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
    have z31287 := h.atNode 31287 ⟨.xor,1,34,31286,0⟩ (by decide +kernel) (by decide) (by decide)
    have z31314 := h.atNode 31314 ⟨.and,1,31287,31313,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68496 := h.atNode 68496 ⟨.xor,1,31314,31286,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68497 := h.atNode 68497 ⟨.and,1,31287,68496,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68498 := h.atNode 68498 ⟨.xor,1,45438,31286,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68499 := h.atNode 68499 ⟨.and,1,31314,68498,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68500 := h.atNode 68500 ⟨.and,1,45438,31314,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68501 := h.atNode 68501 ⟨.or,1,68499,68500,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68515 := h.atNode 68515 ⟨.xor,1,68497,31286,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68516 := h.atNode 68516 ⟨.and,1,68515,68501,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68517 := h.atNode 68517 ⟨.and,1,68516,68498,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68518 := h.atNode 68518 ⟨.mux,1,68497,593,68517⟩ (by decide +kernel) (by decide) (by decide)
    simp (disch := decide) only [denote, prior] at z31286 z31287 z31314 z68496 z68497 z68498 z68499 z68500 z68501 z68515 z68516 z68517 z68518
    simp +instances only [z31286, z31287, z31314, z68496, z68497, z68498, z68499, z68500, z68501, z68515, z68516, z68517, z68518, Mode.edge, BoomBus.bcond, issue, b34, b31313, b45438]
    cases flag v 34 <;> cases flag v 31313 <;> cases flag v 45438 <;> rfl
  ⟩

def result : Update :=
  ⟨.result,0,86265,fun v => step .result 0 v (flag v 68428) false (write 4096 128 v[1234]! (resultIndex v) v[43855]!) 0,true,by
    intro _ v h
    simp only [step, normalize]
    change v[86265]! = Mode.edge .load (flag v 34) v[1234]! (flag v 68428) false (write 4096 128 v[1234]! (resultIndex v) v[43855]!) 0
    have b34 := signal h 34 (by decide +kernel) (by decide)
    have b68428 := signal h 68428 (by decide +kernel) (by decide)
    have w86260 : (raw.graph source).widths[86260]! = 128 :=
      (width _ _ _ (by decide +kernel)).trans (by decide +kernel)
    have z31212 := h.atNode 31212 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
    have z29592 := h.atNode 29592 ⟨.constant,5,31,0,0⟩ (by decide +kernel) (by decide) (by decide)
    have z68437 := h.atNode 68437 ⟨.xor,1,68436,31212,0⟩ (by decide +kernel) (by decide) (by decide)
    have z86255 := h.atNode 86255 ⟨.or,1,68437,68428,0⟩ (by decide +kernel) (by decide) (by decide)
    have z86257 := h.atNode 86257 ⟨.concat,5,43847,86256,2⟩ (by decide +kernel) (by decide) (by decide)
    have z86258 := h.atNode 86258 ⟨.sub,5,29592,86257,0⟩ (by decide +kernel) (by decide) (by decide)
    have z86260 := h.atNode 86260 ⟨.mux,128,68428,43855,86259⟩ (by decide +kernel) (by decide) (by decide)
    have z86261 := h.atNode 86261 ⟨.arrayInject,4096,1234,86258,86260⟩ (by decide +kernel) (by decide) (by decide)
    have z86262 := h.atNode 86262 ⟨.mux,4096,68428,86261,1234⟩ (by decide +kernel) (by decide) (by decide)
    have z86263 := h.atNode 86263 ⟨.constant,4096,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
    have z86264 := h.atNode 86264 ⟨.mux,4096,68436,86262,86263⟩ (by decide +kernel) (by decide) (by decide)
    have z86265 := h.atNode 86265 ⟨.mux,4096,86255,86264,1234⟩ (by decide +kernel) (by decide) (by decide)
    simp (disch := decide) only [denote, prior] at z31212 z29592 z68437 z86255 z86257 z86258 z86260 z86261 z86262 z86263 z86264 z86265
    simp +instances only [z31212, z29592, z68437, z86255, z86257, z86258, z86260, z86261, z86262, z86263, z86264, z86265, w86260, released h, Mode.edge, BoomBus.bcond, resultIndex, BoomBus.sub, write, b34, b68428]
    cases flag v 34 <;> cases flag v 68428 <;> rfl
  ⟩

def globals : List Update :=
  [allocated, directory, known, owner, fault_q, a_priority, c_priority, favor_a, chosen, cursor, mem_busy]

theorem globalsValid : globals.all Update.accepts = true := by decide +kernel
theorem resultValid : [result].all Update.accepts = true := by decide +kernel

def program :=
  group388 ++ group444 ++ group500 ++ globals ++
  group559 ++ group615 ++ group671 ++ group727 ++
  group751 ++ group807 ++ group863 ++ group919 ++
  group975 ++ group1031 ++ group1087 ++ group1143 ++ [result]

theorem verified : program.all Update.accepts = true := by
  simp only [program, List.all_append, group388Valid, group444Valid, group500Valid,
    globalsValid, group559Valid, group615Valid, group671Valid, group727Valid,
    group751Valid, group807Valid, group863Valid, group919Valid, group975Valid,
    group1031Valid, group1087Valid, group1143Valid, resultValid, Bool.and_self]

-- Check exact coverage and order, ruling out duplicates and missing lanes.
theorem covered : program.map Update.pos = List.range' 388 812 := by decide +kernel

theorem membership (t : Update) (ht : t ∈ program) :
    t.valid = true ∧ t.pos < 1231 ∧ slot raw source t.pos = t.driver ∧
    raw.sizes.read 19 (35 + t.pos) = t.field.cell.width := by
  have valid := List.all_eq_true.mp verified t ht
  simp only [Update.accepts, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at valid
  exact ⟨valid.1.1.1,valid.1.1.2,valid.1.2,valid.2⟩

theorem sampled (q u : Nat → Nat) (t : Update) (ht : t ∈ program) :
    (all raw source q u)[35 + t.pos]! = q t.pos % 2^t.field.cell.width := by
  obtain ⟨_,pos,_,width⟩ := membership t ht
  exact current raw source q u _ _ _ rfl pos width

def install (v state : Array Nat) (updates : List Update) :=
  updates.foldl (fun s t => s.setIfInBounds t.pos (t.next v)) state

theorem installEq (state v : Array Nat) (ok : Live v)
    (save : ∀ j n, j < 1231 → slot raw source j = n → state[j]! = v[n]!)
    (updates : List Update) (sub : ∀ t ∈ updates, t ∈ program) : install v state updates = state := by
  unfold install
  induction updates with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨accept,pos,pin,_⟩ := membership t (sub t (by simp))
    rw [List.foldl_cons, BoomFabricSource.keep _ _ _
      ((save t.pos t.driver pos pin).trans (t.agree accept v ok))]
    exact ih (fun x hx => sub x (List.mem_cons_of_mem _ hx))

def overlay (s : Array Nat × Array Nat) (v : Array Nat) :=
  (s.1, install v s.2 program)

theorem installed (q u : Nat → Nat) :
    let s := run (raw.graph source)
      (FabricReset.pack (raw.graph source).state q)
      (FabricReset.pack (raw.graph source).inputs u)
    overlay s (all raw source q u) = s := by
  intro s
  have save (j n : Nat) (hj : j < 1231) (hp : slot raw source j = n) :
      s.2[j]! = (all raw source q u)[n]! := by
    subst n
    exact successor raw source (FabricReset.pack (raw.graph source).state q)
        (FabricReset.pack (raw.graph source).inputs u) j hj
  unfold overlay
  rw [installEq _ _ (BoomFabricSource.live q u) save program (fun _ h => h)]

def patch (base : Feedback.Shared) (g : Raw) (d : FabricReset.Cert.Source) : Feedback.Shared :=
  fun q rst u =>
    let v := all g d (fun j => q.getD j 0) (FabricReset.drive resetIndex rst u)
    overlay (base q rst u) v

theorem generic (g : Raw) (d : FabricReset.Cert.Source)
    (agree : ∀ q u,
      let s := run (g.graph d)
        (FabricReset.pack (g.graph d).state q) (FabricReset.pack (g.graph d).inputs u)
      overlay s (all g d q u) = s) :
    patch (Feedback.source (g.graph d)) g d = Feedback.source (g.graph d) := by
  funext q rst u
  exact agree (fun j => q.getD j 0) (FabricReset.drive resetIndex rst u)

theorem patchEq : patch (SV.controller (SV.emit Images.sharedHW)) raw source =
    SV.controller (SV.emit Images.sharedHW) := by
  rw [SV.controllerEq]
  exact generic raw source installed

noncomputable def controller (fabric : Bytes) (base : Option Feedback.Shared) :
    Option Feedback.Shared :=
  if fabric = render Field.cell then base.map (fun c => patch c raw source) else none

theorem nativeEq : controller native (some (SV.controller (SV.emit Images.sharedHW))) =
    some (SV.controller (SV.emit Images.sharedHW)) := by
  simp only [controller, hwBytes, if_true, Option.map_some, patchEq]

theorem referenceEq : controller reference (some (SV.controller (SV.emit Images.sharedRef))) =
    some (SV.controller (SV.emit Images.sharedRef)) := by
  have eq : Images.sharedRef = Images.sharedHW := rfl
  simp only [controller, refBytes, if_true, Option.map_some, eq, patchEq]

def Certified : Prop :=
  native = render Field.cell ∧ reference = render Field.cell ∧
  program.map Update.pos = List.range' 388 812 ∧
  controller native (some (SV.controller (SV.emit Images.sharedHW))) =
    some (SV.controller (SV.emit Images.sharedHW)) ∧
  controller reference (some (SV.controller (SV.emit Images.sharedRef))) =
    some (SV.controller (SV.emit Images.sharedRef)) ∧
  ∀ (q u : Nat → Nat) (t : Update), t ∈ program →
    let v := all raw source q u
    v[35 + t.pos]! = q t.pos % 2^t.field.cell.width ∧
    v[slot raw source t.pos]! = t.next v

theorem checked : Certified := by
  refine ⟨hwBytes,refBytes,covered,nativeEq,referenceEq,?_⟩
  intro q u t ht v
  obtain ⟨accept,_,pin,_⟩ := membership t ht
  rw [pin]
  exact ⟨sampled q u t ht, t.agree accept v (BoomFabricSource.live q u)⟩

end BoomManager
