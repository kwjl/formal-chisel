import BoomBusGates
namespace BoomBus
open CIRCTSSA BoomFabric BoomFabric.SourceGraph
open BoomFabricSource (Live)
open Private.Next (prior)
open BoomSRAM (Bytes)
set_option maxHeartbeats 24000000
set_option maxRecDepth 25000

-- Source-order assignments for all 24 packed registers. Control
-- splits enumerate simultaneous events while payloads stay symbolic.
theorem bcond (b : Bool) (x y : Nat) :
    (if b = true then x else y) = (bif b then x else y) := (Bool.cond_eq_ite _ _ _).symm

theorem wire86423 {v : Array Nat} (h : Live v) : v[86423]! = (next (pins v)).addr_sent := by
  have z86378 := h.atNode 86378 ⟨.or,1,86376,86307,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86379 := h.atNode 86379 ⟨.or,1,86378,86308,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86380 := h.atNode 86380 ⟨.or,1,86379,86377,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86383 := h.atNode 86383 ⟨.constant,8,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31259 := h.atNode 31259 ⟨.constant,5,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86403 := h.atNode 86403 ⟨.concat,8,31259,86402,3⟩ (by decide +kernel) (by decide) (by decide)
  have z86404 := h.atNode 86404 ⟨.shl,8,86383,86403,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31412 := h.atNode 31412 ⟨.constant,8,255,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86405 := h.atNode 86405 ⟨.xor,8,86404,31412,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86406 := h.atNode 86406 ⟨.and,8,1235,86405,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31222 := h.atNode 31222 ⟨.constant,8,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86407 := h.atNode 86407 ⟨.shl,8,31222,86403,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86408 := h.atNode 86408 ⟨.or,8,86406,86407,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86409 := h.atNode 86409 ⟨.mux,8,86377,86408,1235⟩ (by decide +kernel) (by decide) (by decide)
  have z86410 := h.atNode 86410 ⟨.concat,8,31259,31684,3⟩ (by decide +kernel) (by decide) (by decide)
  have z86411 := h.atNode 86411 ⟨.shl,8,86383,86410,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86412 := h.atNode 86412 ⟨.xor,8,86411,31412,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86413 := h.atNode 86413 ⟨.and,8,86409,86412,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86414 := h.atNode 86414 ⟨.or,8,86413,86411,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86415 := h.atNode 86415 ⟨.mux,8,86308,86414,86409⟩ (by decide +kernel) (by decide) (by decide)
  have z86416 := h.atNode 86416 ⟨.concat,8,31259,31703,3⟩ (by decide +kernel) (by decide) (by decide)
  have z86417 := h.atNode 86417 ⟨.shl,8,86383,86416,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86418 := h.atNode 86418 ⟨.xor,8,86417,31412,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86419 := h.atNode 86419 ⟨.and,8,86415,86418,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86420 := h.atNode 86420 ⟨.or,8,86419,86417,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86421 := h.atNode 86421 ⟨.mux,8,86307,86420,86415⟩ (by decide +kernel) (by decide) (by decide)
  have z86422 := h.atNode 86422 ⟨.mux,8,86382,86421,31222⟩ (by decide +kernel) (by decide) (by decide)
  have z86423 := h.atNode 86423 ⟨.mux,8,86380,86422,1235⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86378 z86379 z86380 z86383 z31259 z86403 z86404 z31412 z86405 z86406 z31222 z86407 z86408 z86409 z86410 z86411 z86412 z86413 z86414 z86415 z86416 z86417 z86418 z86419 z86420 z86421 z86422 z86423
  conv =>
    lhs
    simp only [z86378, z86379, z86380, z86383, z31259, z86403, z86404, z31412, z86405, z86406, z31222, z86407, z86408, z86409, z86410, z86411, z86412, z86413, z86414, z86415, z86416, z86417, z86418, z86419, z86420, z86421, z86422, z86423, wire86376 h, wire86307 h, wire86308 h, wire86377 h, wire86382 h, input1235 v, wire86402 h, wire31684 h, wire31703 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, next, assignBit, put, shift]
  try simp only [mux, bcond]
  cases (rst (pins v)) <;> cases (push (pins v)) <;> cases (arFire (pins v)) <;> cases (awFire (pins v)) <;> rfl

theorem wire86429 {v : Array Nat} (h : Live v) : v[86429]! = (next (pins v)).ar_head := by
  have z86424 := h.atNode 86424 ⟨.or,1,86376,86308,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86425 := h.atNode 86425 ⟨.constant,4,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86426 := h.atNode 86426 ⟨.add,4,1236,86425,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86427 := h.atNode 86427 ⟨.mux,4,86308,86426,1236⟩ (by decide +kernel) (by decide) (by decide)
  have z31687 := h.atNode 31687 ⟨.constant,4,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86428 := h.atNode 86428 ⟨.mux,4,86382,86427,31687⟩ (by decide +kernel) (by decide) (by decide)
  have z86429 := h.atNode 86429 ⟨.mux,4,86424,86428,1236⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86424 z86425 z86426 z86427 z31687 z86428 z86429
  conv =>
    lhs
    simp only [z86424, z86425, z86426, z86427, z31687, z86428, z86429, wire86376 h, wire86308 h, wire86382 h, input1236 v]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, next, assignBit, put, shift]
  try simp only [mux, bcond]
  cases (rst (pins v)) <;> cases (arFire (pins v)) <;> rfl

theorem wire86434 {v : Array Nat} (h : Live v) : v[86434]! = (next (pins v)).aw_head := by
  have z86430 := h.atNode 86430 ⟨.or,1,86376,86307,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86425 := h.atNode 86425 ⟨.constant,4,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86431 := h.atNode 86431 ⟨.add,4,1237,86425,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86432 := h.atNode 86432 ⟨.mux,4,86307,86431,1237⟩ (by decide +kernel) (by decide) (by decide)
  have z31687 := h.atNode 31687 ⟨.constant,4,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86433 := h.atNode 86433 ⟨.mux,4,86382,86432,31687⟩ (by decide +kernel) (by decide) (by decide)
  have z86434 := h.atNode 86434 ⟨.mux,4,86430,86433,1237⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86430 z86425 z86431 z86432 z31687 z86433 z86434
  conv =>
    lhs
    simp only [z86430, z86425, z86431, z86432, z31687, z86433, z86434, wire86376 h, wire86307 h, wire86382 h, input1237 v]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, next, assignBit, put, shift]
  try simp only [mux, bcond]
  cases (rst (pins v)) <;> cases (awFire (pins v)) <;> rfl

theorem wire86453 {v : Array Nat} (h : Live v) : v[86453]! = (next (pins v)).data_sent := by
  have z86439 := h.atNode 86439 ⟨.or,1,86376,86438,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86440 := h.atNode 86440 ⟨.or,1,86439,86377,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86383 := h.atNode 86383 ⟨.constant,8,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31259 := h.atNode 31259 ⟨.constant,5,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86403 := h.atNode 86403 ⟨.concat,8,31259,86402,3⟩ (by decide +kernel) (by decide) (by decide)
  have z86404 := h.atNode 86404 ⟨.shl,8,86383,86403,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31412 := h.atNode 31412 ⟨.constant,8,255,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86405 := h.atNode 86405 ⟨.xor,8,86404,31412,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86443 := h.atNode 86443 ⟨.and,8,1238,86405,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31222 := h.atNode 31222 ⟨.constant,8,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86407 := h.atNode 86407 ⟨.shl,8,31222,86403,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86444 := h.atNode 86444 ⟨.or,8,86443,86407,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86445 := h.atNode 86445 ⟨.mux,8,86377,86444,1238⟩ (by decide +kernel) (by decide) (by decide)
  have z86446 := h.atNode 86446 ⟨.concat,8,31259,31715,3⟩ (by decide +kernel) (by decide) (by decide)
  have z86447 := h.atNode 86447 ⟨.shl,8,86383,86446,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86448 := h.atNode 86448 ⟨.xor,8,86447,31412,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86449 := h.atNode 86449 ⟨.and,8,86445,86448,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86450 := h.atNode 86450 ⟨.or,8,86449,86447,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86451 := h.atNode 86451 ⟨.mux,8,86442,86445,86450⟩ (by decide +kernel) (by decide) (by decide)
  have z86452 := h.atNode 86452 ⟨.mux,8,86382,86451,31222⟩ (by decide +kernel) (by decide) (by decide)
  have z86453 := h.atNode 86453 ⟨.mux,8,86440,86452,1238⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86439 z86440 z86383 z31259 z86403 z86404 z31412 z86405 z86443 z31222 z86407 z86444 z86445 z86446 z86447 z86448 z86449 z86450 z86451 z86452 z86453
  conv =>
    lhs
    simp only [z86439, z86440, z86383, z31259, z86403, z86404, z31412, z86405, z86443, z31222, z86407, z86444, z86445, z86446, z86447, z86448, z86449, z86450, z86451, z86452, z86453, wire86376 h, wire86438 h, wire86377 h, wire86382 h, wire86442 h, input1238 v, wire86402 h, wire31715 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, next, assignBit, put, shift, second]
  try simp only [mux, bcond]
  cases (rst (pins v)) <;> cases (wFire (pins v)) <;> cases (pins v .second != 0) <;> cases (push (pins v)) <;> rfl

theorem wire86490 {v : Array Nat} (h : Live v) : v[86490]! = (next (pins v)).done := by
  have z86468 := h.atNode 86468 ⟨.or,1,86455,86456,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86469 := h.atNode 86469 ⟨.or,1,86468,86467,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86383 := h.atNode 86383 ⟨.constant,8,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31259 := h.atNode 31259 ⟨.constant,5,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86290 := h.atNode 86290 ⟨.concat,8,31259,86287,3⟩ (by decide +kernel) (by decide) (by decide)
  have z86472 := h.atNode 86472 ⟨.shl,8,86383,86290,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31412 := h.atNode 31412 ⟨.constant,8,255,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86473 := h.atNode 86473 ⟨.xor,8,86472,31412,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86474 := h.atNode 86474 ⟨.and,8,1239,86473,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86475 := h.atNode 86475 ⟨.or,8,86474,86472,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86476 := h.atNode 86476 ⟨.mux,8,86471,1239,86475⟩ (by decide +kernel) (by decide) (by decide)
  have z86269 := h.atNode 86269 ⟨.concat,8,31259,86266,3⟩ (by decide +kernel) (by decide) (by decide)
  have z86477 := h.atNode 86477 ⟨.shl,8,86383,86269,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86478 := h.atNode 86478 ⟨.xor,8,86477,31412,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86479 := h.atNode 86479 ⟨.and,8,86476,86478,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86480 := h.atNode 86480 ⟨.or,8,86479,86477,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86481 := h.atNode 86481 ⟨.mux,8,86456,86480,86476⟩ (by decide +kernel) (by decide) (by decide)
  have z31260 := h.atNode 31260 ⟨.concat,8,31259,31251,3⟩ (by decide +kernel) (by decide) (by decide)
  have z86482 := h.atNode 86482 ⟨.shl,8,86383,31260,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86483 := h.atNode 86483 ⟨.xor,8,86482,31412,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86484 := h.atNode 86484 ⟨.and,8,86481,86483,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31222 := h.atNode 31222 ⟨.constant,8,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86485 := h.atNode 86485 ⟨.shl,8,31222,31260,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86486 := h.atNode 86486 ⟨.or,8,86484,86485,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86487 := h.atNode 86487 ⟨.mux,8,86373,86481,31222⟩ (by decide +kernel) (by decide) (by decide)
  have z86488 := h.atNode 86488 ⟨.mux,8,86370,86486,86487⟩ (by decide +kernel) (by decide) (by decide)
  have z86489 := h.atNode 86489 ⟨.mux,8,86367,86481,86488⟩ (by decide +kernel) (by decide) (by decide)
  have z86490 := h.atNode 86490 ⟨.mux,8,86469,86489,1239⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86468 z86469 z86383 z31259 z86290 z86472 z31412 z86473 z86474 z86475 z86476 z86269 z86477 z86478 z86479 z86480 z86481 z31260 z86482 z86483 z86484 z31222 z86485 z86486 z86487 z86488 z86489 z86490
  conv =>
    lhs
    simp only [z86468, z86469, z86383, z31259, z86290, z86472, z31412, z86473, z86474, z86475, z86476, z86269, z86477, z86478, z86479, z86480, z86481, z31260, z86482, z86483, z86484, z31222, z86485, z86486, z86487, z86488, z86489, z86490, wire86455 h, wire86456 h, wire86467 h, wire86367 h, wire86471 h, input1239 v, wire86287 h, wire86266 h, wire86370 h, wire31251 h, wire86373 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, next, assignBit, put, shift, pop, respValid]
  try simp only [mux, bcond]
  cases (rst (pins v)) <;> cases (last (pins v)) <;> cases (rBeat (pins v)) <;> cases (bBeat (pins v)) <;> cases (pins v .done != 0) <;> cases (respReady (pins v)) <;> rfl

theorem wire86513 {v : Array Nat} (h : Live v) : v[86513]! = (next (pins v)).failed := by
  have z86495 := h.atNode 86495 ⟨.or,1,86376,86456,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86496 := h.atNode 86496 ⟨.or,1,86495,86494,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86383 := h.atNode 86383 ⟨.constant,8,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31259 := h.atNode 31259 ⟨.constant,5,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86403 := h.atNode 86403 ⟨.concat,8,31259,86402,3⟩ (by decide +kernel) (by decide) (by decide)
  have z86404 := h.atNode 86404 ⟨.shl,8,86383,86403,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31412 := h.atNode 31412 ⟨.constant,8,255,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86405 := h.atNode 86405 ⟨.xor,8,86404,31412,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86499 := h.atNode 86499 ⟨.and,8,1240,86405,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31222 := h.atNode 31222 ⟨.constant,8,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86407 := h.atNode 86407 ⟨.shl,8,31222,86403,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86500 := h.atNode 86500 ⟨.or,8,86499,86407,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86501 := h.atNode 86501 ⟨.mux,8,86377,86500,1240⟩ (by decide +kernel) (by decide) (by decide)
  have z86290 := h.atNode 86290 ⟨.concat,8,31259,86287,3⟩ (by decide +kernel) (by decide) (by decide)
  have z86472 := h.atNode 86472 ⟨.shl,8,86383,86290,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86473 := h.atNode 86473 ⟨.xor,8,86472,31412,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86502 := h.atNode 86502 ⟨.and,8,86501,86473,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86503 := h.atNode 86503 ⟨.or,8,86502,86472,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86504 := h.atNode 86504 ⟨.mux,8,86498,86503,86501⟩ (by decide +kernel) (by decide) (by decide)
  have z86269 := h.atNode 86269 ⟨.concat,8,31259,86266,3⟩ (by decide +kernel) (by decide) (by decide)
  have z86477 := h.atNode 86477 ⟨.shl,8,86383,86269,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86478 := h.atNode 86478 ⟨.xor,8,86477,31412,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86505 := h.atNode 86505 ⟨.and,8,86504,86478,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86506 := h.atNode 86506 ⟨.constant,7,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86507 := h.atNode 86507 ⟨.extract,1,26,1,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86508 := h.atNode 86508 ⟨.concat,8,86506,86507,1⟩ (by decide +kernel) (by decide) (by decide)
  have z86509 := h.atNode 86509 ⟨.shl,8,86508,86269,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86510 := h.atNode 86510 ⟨.or,8,86505,86509,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86511 := h.atNode 86511 ⟨.mux,8,86456,86510,86504⟩ (by decide +kernel) (by decide) (by decide)
  have z86512 := h.atNode 86512 ⟨.mux,8,86382,86511,31222⟩ (by decide +kernel) (by decide) (by decide)
  have z86513 := h.atNode 86513 ⟨.mux,8,86496,86512,1240⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86495 z86496 z86383 z31259 z86403 z86404 z31412 z86405 z86499 z31222 z86407 z86500 z86501 z86290 z86472 z86473 z86502 z86503 z86504 z86269 z86477 z86478 z86505 z86506 z86507 z86508 z86509 z86510 z86511 z86512 z86513
  conv =>
    lhs
    simp only [z86495, z86496, z86383, z31259, z86403, z86404, z31412, z86405, z86499, z31222, z86407, z86500, z86501, z86290, z86472, z86473, z86502, z86503, z86504, z86269, z86477, z86478, z86505, z86506, z86507, z86508, z86509, z86510, z86511, z86512, z86513, wire86376 h, wire86456 h, wire86494 h, wire86382 h, wire86498 h, wire86377 h, input1240 v, wire86402 h, wire86287 h, wire86266 h, input26 v]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, next, assignBit, put, shift]
  try simp only [mux, bcond]
  cases (rst (pins v)) <;> cases (bad (pins v)) <;> cases (rBeat (pins v)) <;> cases (bBeat (pins v)) <;> cases (push (pins v)) <;> rfl

theorem wire86522 {v : Array Nat} (h : Live v) : v[86522]! = (next (pins v)).fault_q := by
  have z86520 := h.atNode 86520 ⟨.or,1,86376,86519,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86521 := h.atNode 86521 ⟨.and,1,86382,86519,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86522 := h.atNode 86522 ⟨.mux,1,86520,86521,1241⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86520 z86521 z86522
  conv =>
    lhs
    simp only [z86520, z86521, z86522, wire86376 h, wire86519 h, wire86382 h, input1241 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, next, assignBit, put, shift]
  try simp only [mux, bcond]
  have old : pins v .fault_q = (pins v .fault_q != 0).toNat := input1241 h
  conv => rhs; arg 3; arg 3; rw [old]
  generalize ((pins v .io_b_valid != 0 && !matchB (pins v)) || ((pins v .io_r_valid != 0) && (!matchR (pins v) || malformed (pins v)))) = why
  cases (rst (pins v)) <;> cases why <;> rfl

theorem wire86526 {v : Array Nat} (h : Live v) : v[86526]! = (next (pins v)).held := by
  have z86523 := h.atNode 86523 ⟨.or,1,86367,86370,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86374 := h.atNode 86374 ⟨.xor,1,86373,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86524 := h.atNode 86524 ⟨.or,1,86523,86374,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31222 := h.atNode 31222 ⟨.constant,8,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86525 := h.atNode 86525 ⟨.mux,8,86524,31222,31231⟩ (by decide +kernel) (by decide) (by decide)
  have z86526 := h.atNode 86526 ⟨.mux,8,86367,1242,86525⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86523 z31216 z86374 z86524 z31222 z86525 z86526
  conv =>
    lhs
    simp only [z86523, z31216, z86374, z86524, z31222, z86525, z86526, wire86367 h, input1242 v, wire86370 h, wire86373 h, wire31231 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, next, assignBit, put, shift, pop, respValid]
  try simp only [mux, bcond]
  cases (rst (pins v)) <;> cases (pins v .done != 0) <;> cases (respReady (pins v)) <;> rfl

theorem wire86534 {v : Array Nat} (h : Live v) : v[86534]! = (next (pins v)).high_data := by
  have w28 : (raw.graph source).widths[28]! = 64 :=
    (width _ _ _ (by decide +kernel)).trans (by decide +kernel)
  have z86528 := h.atNode 86528 ⟨.or,1,86376,86527,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31221 := h.atNode 31221 ⟨.constant,3,7,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86529 := h.atNode 86529 ⟨.sub,3,31221,86287,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86530 := h.atNode 86530 ⟨.arrayInject,512,1243,86529,28⟩ (by decide +kernel) (by decide) (by decide)
  have z86531 := h.atNode 86531 ⟨.mux,512,86527,86530,1243⟩ (by decide +kernel) (by decide) (by decide)
  have z86532 := h.atNode 86532 ⟨.constant,512,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86533 := h.atNode 86533 ⟨.mux,512,86382,86531,86532⟩ (by decide +kernel) (by decide) (by decide)
  have z86534 := h.atNode 86534 ⟨.mux,512,86528,86533,1243⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86528 z31221 z86529 z86530 z86531 z86532 z86533 z86534
  conv =>
    lhs
    simp only [z86528, z31221, z86529, z86530, z86531, z86532, z86533, z86534, w28, wire86376 h, wire86527 h, wire86382 h, input1243 v, wire86287 h, input28 v]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, next, assignBit, put, shift]
  try simp only [mux, bcond]
  cases (rst (pins v)) <;> cases (upper (pins v)) <;> cases (rBeat (pins v)) <;> rfl

theorem wire86544 {v : Array Nat} (h : Live v) : v[86544]! = (next (pins v)).live := by
  have z86535 := h.atNode 86535 ⟨.or,1,86455,86377,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86383 := h.atNode 86383 ⟨.constant,8,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31259 := h.atNode 31259 ⟨.constant,5,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86403 := h.atNode 86403 ⟨.concat,8,31259,86402,3⟩ (by decide +kernel) (by decide) (by decide)
  have z86404 := h.atNode 86404 ⟨.shl,8,86383,86403,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31412 := h.atNode 31412 ⟨.constant,8,255,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86405 := h.atNode 86405 ⟨.xor,8,86404,31412,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86536 := h.atNode 86536 ⟨.and,8,1244,86405,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86537 := h.atNode 86537 ⟨.or,8,86536,86404,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86538 := h.atNode 86538 ⟨.mux,8,86377,86537,1244⟩ (by decide +kernel) (by decide) (by decide)
  have z31260 := h.atNode 31260 ⟨.concat,8,31259,31251,3⟩ (by decide +kernel) (by decide) (by decide)
  have z86482 := h.atNode 86482 ⟨.shl,8,86383,31260,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86483 := h.atNode 86483 ⟨.xor,8,86482,31412,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86539 := h.atNode 86539 ⟨.and,8,86538,86483,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31222 := h.atNode 31222 ⟨.constant,8,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86485 := h.atNode 86485 ⟨.shl,8,31222,31260,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86540 := h.atNode 86540 ⟨.or,8,86539,86485,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86541 := h.atNode 86541 ⟨.mux,8,86373,86538,31222⟩ (by decide +kernel) (by decide) (by decide)
  have z86542 := h.atNode 86542 ⟨.mux,8,86370,86540,86541⟩ (by decide +kernel) (by decide) (by decide)
  have z86543 := h.atNode 86543 ⟨.mux,8,86367,86538,86542⟩ (by decide +kernel) (by decide) (by decide)
  have z86544 := h.atNode 86544 ⟨.mux,8,86535,86543,1244⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86535 z86383 z31259 z86403 z86404 z31412 z86405 z86536 z86537 z86538 z31260 z86482 z86483 z86539 z31222 z86485 z86540 z86541 z86542 z86543 z86544
  conv =>
    lhs
    simp only [z86535, z86383, z31259, z86403, z86404, z31412, z86405, z86536, z86537, z86538, z31260, z86482, z86483, z86539, z31222, z86485, z86540, z86541, z86542, z86543, z86544, wire86455 h, wire86377 h, wire86367 h, input1244 v, wire86402 h, wire86370 h, wire31251 h, wire86373 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, next, assignBit, put, shift, pop, respValid]
  try simp only [mux, bcond]
  cases (rst (pins v)) <;> cases (push (pins v)) <;> cases (pins v .done != 0) <;> cases (respReady (pins v)) <;> rfl

theorem wire86552 {v : Array Nat} (h : Live v) : v[86552]! = (next (pins v)).low_data := by
  have w28 : (raw.graph source).widths[28]! = 64 :=
    (width _ _ _ (by decide +kernel)).trans (by decide +kernel)
  have z86546 := h.atNode 86546 ⟨.or,1,86376,86545,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31221 := h.atNode 31221 ⟨.constant,3,7,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86529 := h.atNode 86529 ⟨.sub,3,31221,86287,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86549 := h.atNode 86549 ⟨.arrayInject,512,1245,86529,28⟩ (by decide +kernel) (by decide) (by decide)
  have z86550 := h.atNode 86550 ⟨.mux,512,86548,1245,86549⟩ (by decide +kernel) (by decide) (by decide)
  have z86532 := h.atNode 86532 ⟨.constant,512,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86551 := h.atNode 86551 ⟨.mux,512,86382,86550,86532⟩ (by decide +kernel) (by decide) (by decide)
  have z86552 := h.atNode 86552 ⟨.mux,512,86546,86551,1245⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86546 z31221 z86529 z86549 z86550 z86532 z86551 z86552
  conv =>
    lhs
    simp only [z86546, z31221, z86529, z86549, z86550, z86532, z86551, z86552, w28, wire86376 h, wire86545 h, wire86382 h, wire86548 h, input1245 v, wire86287 h, input28 v]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, next, assignBit, put, shift]
  try simp only [mux, bcond]
  cases (rst (pins v)) <;> cases (upper (pins v)) <;> cases (rBeat (pins v)) <;> rfl

theorem wire86563 {v : Array Nat} (h : Live v) : v[86563]! = (next (pins v)).mask := by
  have w31392 : (raw.graph source).widths[31392]! = 16 :=
    (width _ _ _ (by decide +kernel)).trans (by decide +kernel)
  have z86555 := h.atNode 86555 ⟨.or,1,86376,86554,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31221 := h.atNode 31221 ⟨.constant,3,7,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86558 := h.atNode 86558 ⟨.sub,3,31221,86402,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86559 := h.atNode 86559 ⟨.arrayInject,128,1246,86558,31392⟩ (by decide +kernel) (by decide) (by decide)
  have z86560 := h.atNode 86560 ⟨.mux,128,86557,1246,86559⟩ (by decide +kernel) (by decide) (by decide)
  have z86561 := h.atNode 86561 ⟨.constant,128,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86562 := h.atNode 86562 ⟨.mux,128,86382,86560,86561⟩ (by decide +kernel) (by decide) (by decide)
  have z86563 := h.atNode 86563 ⟨.mux,128,86555,86562,1246⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86555 z31221 z86558 z86559 z86560 z86561 z86562 z86563
  conv =>
    lhs
    simp only [z86555, z31221, z86558, z86559, z86560, z86561, z86562, z86563, w31392, wire86376 h, wire86554 h, wire86382 h, wire86557 h, input1246 v, wire86402 h, input31392 v]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, next, assignBit, put, shift]
  try simp only [mux, bcond]
  cases (rst (pins v)) <;> cases (write (pins v)) <;> cases (push (pins v)) <;> rfl

theorem wire86568 {v : Array Nat} (h : Live v) : v[86568]! = (next (pins v)).payload := by
  have w32219 : (raw.graph source).widths[32219]! = 128 :=
    (width _ _ _ (by decide +kernel)).trans (by decide +kernel)
  have z86555 := h.atNode 86555 ⟨.or,1,86376,86554,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31221 := h.atNode 31221 ⟨.constant,3,7,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86558 := h.atNode 86558 ⟨.sub,3,31221,86402,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86564 := h.atNode 86564 ⟨.arrayInject,1024,1247,86558,32219⟩ (by decide +kernel) (by decide) (by decide)
  have z86565 := h.atNode 86565 ⟨.mux,1024,86557,1247,86564⟩ (by decide +kernel) (by decide) (by decide)
  have z86566 := h.atNode 86566 ⟨.constant,1024,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86567 := h.atNode 86567 ⟨.mux,1024,86382,86565,86566⟩ (by decide +kernel) (by decide) (by decide)
  have z86568 := h.atNode 86568 ⟨.mux,1024,86555,86567,1247⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86555 z31221 z86558 z86564 z86565 z86566 z86567 z86568
  conv =>
    lhs
    simp only [z86555, z31221, z86558, z86564, z86565, z86566, z86567, z86568, w32219, wire86376 h, wire86554 h, wire86382 h, wire86557 h, input1247 v, wire86402 h, input32219 v]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, next, assignBit, put, shift]
  try simp only [mux, bcond]
  cases (rst (pins v)) <;> cases (write (pins v)) <;> cases (push (pins v)) <;> rfl

theorem wire86575 {v : Array Nat} (h : Live v) : v[86575]! = (next (pins v)).priority_mask := by
  have z31222 := h.atNode 31222 ⟨.constant,8,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31412 := h.atNode 31412 ⟨.constant,8,255,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86569 := h.atNode 86569 ⟨.add,8,31231,31412,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86570 := h.atNode 86570 ⟨.or,8,31231,86569,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86571 := h.atNode 86571 ⟨.xor,8,86570,31412,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86572 := h.atNode 86572 ⟨.mux,8,86373,31222,31412⟩ (by decide +kernel) (by decide) (by decide)
  have z86573 := h.atNode 86573 ⟨.mux,8,86370,86571,86572⟩ (by decide +kernel) (by decide) (by decide)
  have z86574 := h.atNode 86574 ⟨.mux,8,86367,31222,86573⟩ (by decide +kernel) (by decide) (by decide)
  have z86575 := h.atNode 86575 ⟨.mux,8,86455,86574,1248⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31222 z31412 z86569 z86570 z86571 z86572 z86573 z86574 z86575
  conv =>
    lhs
    simp only [z31222, z31412, z86569, z86570, z86571, z86572, z86573, z86574, z86575, wire86455 h, wire86367 h, wire86370 h, wire31231 h, wire86373 h, input1248 v]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, next, assignBit, put, shift]
  try simp only [mux, bcond]
  simp only [pop, respValid]
  cases (rst (pins v)) <;> cases (pins v .done != 0) <;> cases (respReady (pins v)) <;> rfl

theorem wire86580 {v : Array Nat} (h : Live v) : v[86580]! = (next (pins v)).read_tail := by
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86313 := h.atNode 86313 ⟨.xor,1,86310,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86314 := h.atNode 86314 ⟨.and,1,86313,86311,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86576 := h.atNode 86576 ⟨.or,1,86376,86314,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86425 := h.atNode 86425 ⟨.constant,4,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86577 := h.atNode 86577 ⟨.add,4,1249,86425,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86578 := h.atNode 86578 ⟨.mux,4,86314,86577,1249⟩ (by decide +kernel) (by decide) (by decide)
  have z31687 := h.atNode 31687 ⟨.constant,4,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86579 := h.atNode 86579 ⟨.mux,4,86382,86578,31687⟩ (by decide +kernel) (by decide) (by decide)
  have z86580 := h.atNode 86580 ⟨.mux,4,86576,86579,1249⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31216 z86313 z86314 z86576 z86425 z86577 z86578 z31687 z86579 z86580
  conv =>
    lhs
    simp only [z31216, z86313, z86314, z86576, z86425, z86577, z86578, z31687, z86579, z86580, wire86376 h, wire86310 h, wire86311 h, wire86382 h, input1249 v]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, next, assignBit, put, shift]
  try simp only [mux, bcond]
  cases (rst (pins v)) <;> cases (write (pins v)) <;> cases (push (pins v)) <;> rfl

theorem wire86587 {v : Array Nat} (h : Live v) : v[86587]! = (next (pins v)).reads := by
  have w86402 : (raw.graph source).widths[86402]! = 3 :=
    (width _ _ _ (by decide +kernel)).trans (by decide +kernel)
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86313 := h.atNode 86313 ⟨.xor,1,86310,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86314 := h.atNode 86314 ⟨.and,1,86313,86311,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86576 := h.atNode 86576 ⟨.or,1,86376,86314,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31221 := h.atNode 31221 ⟨.constant,3,7,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86581 := h.atNode 86581 ⟨.extract,3,1249,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86582 := h.atNode 86582 ⟨.sub,3,31221,86581,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86583 := h.atNode 86583 ⟨.arrayInject,24,1250,86582,86402⟩ (by decide +kernel) (by decide) (by decide)
  have z86584 := h.atNode 86584 ⟨.mux,24,86314,86583,1250⟩ (by decide +kernel) (by decide) (by decide)
  have z86585 := h.atNode 86585 ⟨.constant,24,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86586 := h.atNode 86586 ⟨.mux,24,86382,86584,86585⟩ (by decide +kernel) (by decide) (by decide)
  have z86587 := h.atNode 86587 ⟨.mux,24,86576,86586,1250⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31216 z86313 z86314 z86576 z31221 z86581 z86582 z86583 z86584 z86585 z86586 z86587
  conv =>
    lhs
    simp only [z31216, z86313, z86314, z86576, z31221, z86581, z86582, z86583, z86584, z86585, z86586, z86587, w86402, wire86376 h, wire86310 h, wire86311 h, wire86382 h, input1250 v, input1249 v, wire86402 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, next, assignBit, put, shift]
  try simp only [mux, bcond]
  cases (rst (pins v)) <;> cases (write (pins v)) <;> cases (push (pins v)) <;> rfl

theorem wire86593 {v : Array Nat} (h : Live v) : v[86593]! = (next (pins v)).second := by
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86329 := h.atNode 86329 ⟨.xor,1,1251,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86435 := h.atNode 86435 ⟨.and,1,86306,86329,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86588 := h.atNode 86588 ⟨.or,1,86376,86435,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86437 := h.atNode 86437 ⟨.and,1,1251,86306,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86589 := h.atNode 86589 ⟨.or,1,86588,86437,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86590 := h.atNode 86590 ⟨.xor,1,86437,1251,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86591 := h.atNode 86591 ⟨.mux,1,86435,86329,86590⟩ (by decide +kernel) (by decide) (by decide)
  have z86592 := h.atNode 86592 ⟨.and,1,86382,86591,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86593 := h.atNode 86593 ⟨.mux,1,86589,86592,1251⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31216 z86329 z86435 z86588 z86437 z86589 z86590 z86591 z86592 z86593
  conv =>
    lhs
    simp only [z31216, z86329, z86435, z86588, z86437, z86589, z86590, z86591, z86592, z86593, wire86376 h, wire86306 h, input1251 h, wire86382 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, next, assignBit, put, shift, second, bxor]
  try simp only [mux, bcond]
  have old : pins v .second = (pins v .second != 0).toNat := input1251 h
  conv => rhs; arg 3; arg 3; rw [old]
  cases (rst (pins v)) <;> cases (wFire (pins v)) <;> cases (pins v .second != 0) <;> rfl

theorem wire86600 {v : Array Nat} (h : Live v) : v[86600]! = (next (pins v)).sector := by
  have w86595 : (raw.graph source).widths[86595]! = 28 :=
    (width _ _ _ (by decide +kernel)).trans (by decide +kernel)
  have z86594 := h.atNode 86594 ⟨.or,1,86376,86377,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31221 := h.atNode 31221 ⟨.constant,3,7,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86558 := h.atNode 86558 ⟨.sub,3,31221,86402,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86595 := h.atNode 86595 ⟨.extract,28,31367,4,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86596 := h.atNode 86596 ⟨.arrayInject,224,1252,86558,86595⟩ (by decide +kernel) (by decide) (by decide)
  have z86597 := h.atNode 86597 ⟨.mux,224,86377,86596,1252⟩ (by decide +kernel) (by decide) (by decide)
  have z86598 := h.atNode 86598 ⟨.constant,224,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86599 := h.atNode 86599 ⟨.mux,224,86382,86597,86598⟩ (by decide +kernel) (by decide) (by decide)
  have z86600 := h.atNode 86600 ⟨.mux,224,86594,86599,1252⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86594 z31221 z86558 z86595 z86596 z86597 z86598 z86599 z86600
  conv =>
    lhs
    simp only [z86594, z31221, z86558, z86595, z86596, z86597, z86598, z86599, z86600, w86595, wire86376 h, wire86377 h, wire86382 h, input1252 v, wire86402 h, input31367 v]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, next, assignBit, put, shift]
  try simp only [mux, bcond]
  cases (rst (pins v)) <;> cases (push (pins v)) <;> rfl

theorem wire86607 {v : Array Nat} (h : Live v) : v[86607]! = (next (pins v)).tag := by
  have w86602 : (raw.graph source).widths[86602]! = 4 :=
    (width _ _ _ (by decide +kernel)).trans (by decide +kernel)
  have z86594 := h.atNode 86594 ⟨.or,1,86376,86377,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31221 := h.atNode 31221 ⟨.constant,3,7,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86558 := h.atNode 86558 ⟨.sub,3,31221,86402,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86603 := h.atNode 86603 ⟨.arrayInject,32,1253,86558,86602⟩ (by decide +kernel) (by decide) (by decide)
  have z86604 := h.atNode 86604 ⟨.mux,32,86377,86603,1253⟩ (by decide +kernel) (by decide) (by decide)
  have z86605 := h.atNode 86605 ⟨.constant,32,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86606 := h.atNode 86606 ⟨.mux,32,86382,86604,86605⟩ (by decide +kernel) (by decide) (by decide)
  have z86607 := h.atNode 86607 ⟨.mux,32,86594,86606,1253⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86594 z31221 z86558 z86603 z86604 z86605 z86606 z86607
  conv =>
    lhs
    simp only [z86594, z31221, z86558, z86603, z86604, z86605, z86606, z86607, w86602, wire86376 h, wire86377 h, wire86382 h, input1253 v, wire86402 h, input86602 v]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, next, assignBit, put, shift]
  try simp only [mux, bcond]
  cases (rst (pins v)) <;> cases (push (pins v)) <;> rfl

theorem wire86618 {v : Array Nat} (h : Live v) : v[86618]! = (next (pins v)).upper := by
  have z86608 := h.atNode 86608 ⟨.or,1,86376,86464,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86609 := h.atNode 86609 ⟨.or,1,86608,86466,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86610 := h.atNode 86610 ⟨.or,1,86609,86377,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86383 := h.atNode 86383 ⟨.constant,8,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31259 := h.atNode 31259 ⟨.constant,5,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86403 := h.atNode 86403 ⟨.concat,8,31259,86402,3⟩ (by decide +kernel) (by decide) (by decide)
  have z86404 := h.atNode 86404 ⟨.shl,8,86383,86403,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31412 := h.atNode 31412 ⟨.constant,8,255,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86405 := h.atNode 86405 ⟨.xor,8,86404,31412,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86611 := h.atNode 86611 ⟨.and,8,1254,86405,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31222 := h.atNode 31222 ⟨.constant,8,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86407 := h.atNode 86407 ⟨.shl,8,31222,86403,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86612 := h.atNode 86612 ⟨.or,8,86611,86407,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86613 := h.atNode 86613 ⟨.mux,8,86377,86612,1254⟩ (by decide +kernel) (by decide) (by decide)
  have z86290 := h.atNode 86290 ⟨.concat,8,31259,86287,3⟩ (by decide +kernel) (by decide) (by decide)
  have z86472 := h.atNode 86472 ⟨.shl,8,86383,86290,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86473 := h.atNode 86473 ⟨.xor,8,86472,31412,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86614 := h.atNode 86614 ⟨.and,8,86613,86473,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86615 := h.atNode 86615 ⟨.or,8,86614,86472,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86616 := h.atNode 86616 ⟨.mux,8,86497,86615,86613⟩ (by decide +kernel) (by decide) (by decide)
  have z86617 := h.atNode 86617 ⟨.mux,8,86382,86616,31222⟩ (by decide +kernel) (by decide) (by decide)
  have z86618 := h.atNode 86618 ⟨.mux,8,86610,86617,1254⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86608 z86609 z86610 z86383 z31259 z86403 z86404 z31412 z86405 z86611 z31222 z86407 z86612 z86613 z86290 z86472 z86473 z86614 z86615 z86616 z86617 z86618
  conv =>
    lhs
    simp only [z86608, z86609, z86610, z86383, z31259, z86403, z86404, z31412, z86405, z86611, z31222, z86407, z86612, z86613, z86290, z86472, z86473, z86614, z86615, z86616, z86617, z86618, wire86376 h, wire86464 h, wire86466 h, wire86377 h, wire86382 h, wire86497 h, input1254 v, wire86402 h, wire86287 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, next, assignBit, put, shift]
  try simp only [mux, bcond]
  cases (rst (pins v)) <;> cases (last (pins v)) <;> cases (rBeat (pins v)) <;> cases (push (pins v)) <;> rfl

theorem wire86623 {v : Array Nat} (h : Live v) : v[86623]! = (next (pins v)).w_head := by
  have z86619 := h.atNode 86619 ⟨.or,1,86376,86438,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86425 := h.atNode 86425 ⟨.constant,4,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86620 := h.atNode 86620 ⟨.add,4,1255,86425,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86621 := h.atNode 86621 ⟨.mux,4,86442,1255,86620⟩ (by decide +kernel) (by decide) (by decide)
  have z31687 := h.atNode 31687 ⟨.constant,4,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86622 := h.atNode 86622 ⟨.mux,4,86382,86621,31687⟩ (by decide +kernel) (by decide) (by decide)
  have z86623 := h.atNode 86623 ⟨.mux,4,86619,86622,1255⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86619 z86425 z86620 z86621 z31687 z86622 z86623
  conv =>
    lhs
    simp only [z86619, z86425, z86620, z86621, z31687, z86622, z86623, wire86376 h, wire86438 h, wire86382 h, wire86442 h, input1255 v]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, next, assignBit, put, shift]
  try simp only [mux, bcond]
  simp only [second]
  cases (rst (pins v)) <;> cases (wFire (pins v)) <;> cases (pins v .second != 0) <;> rfl

theorem wire86627 {v : Array Nat} (h : Live v) : v[86627]! = (next (pins v)).write_tail := by
  have z86555 := h.atNode 86555 ⟨.or,1,86376,86554,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86425 := h.atNode 86425 ⟨.constant,4,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86624 := h.atNode 86624 ⟨.add,4,1256,86425,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86625 := h.atNode 86625 ⟨.mux,4,86557,1256,86624⟩ (by decide +kernel) (by decide) (by decide)
  have z31687 := h.atNode 31687 ⟨.constant,4,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86626 := h.atNode 86626 ⟨.mux,4,86382,86625,31687⟩ (by decide +kernel) (by decide) (by decide)
  have z86627 := h.atNode 86627 ⟨.mux,4,86555,86626,1256⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86555 z86425 z86624 z86625 z31687 z86626 z86627
  conv =>
    lhs
    simp only [z86555, z86425, z86624, z86625, z31687, z86626, z86627, wire86376 h, wire86554 h, wire86382 h, wire86557 h, input1256 v]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, next, assignBit, put, shift]
  try simp only [mux, bcond]
  cases (rst (pins v)) <;> cases (write (pins v)) <;> cases (push (pins v)) <;> rfl

theorem wire86633 {v : Array Nat} (h : Live v) : v[86633]! = (next (pins v)).writes := by
  have w86402 : (raw.graph source).widths[86402]! = 3 :=
    (width _ _ _ (by decide +kernel)).trans (by decide +kernel)
  have z86555 := h.atNode 86555 ⟨.or,1,86376,86554,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31221 := h.atNode 31221 ⟨.constant,3,7,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86628 := h.atNode 86628 ⟨.extract,3,1256,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86629 := h.atNode 86629 ⟨.sub,3,31221,86628,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86630 := h.atNode 86630 ⟨.arrayInject,24,1257,86629,86402⟩ (by decide +kernel) (by decide) (by decide)
  have z86631 := h.atNode 86631 ⟨.mux,24,86557,1257,86630⟩ (by decide +kernel) (by decide) (by decide)
  have z86585 := h.atNode 86585 ⟨.constant,24,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86632 := h.atNode 86632 ⟨.mux,24,86382,86631,86585⟩ (by decide +kernel) (by decide) (by decide)
  have z86633 := h.atNode 86633 ⟨.mux,24,86555,86632,1257⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86555 z31221 z86628 z86629 z86630 z86631 z86585 z86632 z86633
  conv =>
    lhs
    simp only [z86555, z31221, z86628, z86629, z86630, z86631, z86585, z86632, z86633, w86402, wire86376 h, wire86554 h, wire86382 h, wire86557 h, input1257 v, input1256 v, wire86402 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, next, assignBit, put, shift]
  try simp only [mux, bcond]
  cases (rst (pins v)) <;> cases (write (pins v)) <;> cases (push (pins v)) <;> rfl

theorem wire86640 {v : Array Nat} (h : Live v) : v[86640]! = (next (pins v)).writing := by
  have z86594 := h.atNode 86594 ⟨.or,1,86376,86377,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86383 := h.atNode 86383 ⟨.constant,8,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31259 := h.atNode 31259 ⟨.constant,5,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86403 := h.atNode 86403 ⟨.concat,8,31259,86402,3⟩ (by decide +kernel) (by decide) (by decide)
  have z86404 := h.atNode 86404 ⟨.shl,8,86383,86403,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31412 := h.atNode 31412 ⟨.constant,8,255,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86405 := h.atNode 86405 ⟨.xor,8,86404,31412,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86634 := h.atNode 86634 ⟨.and,8,1258,86405,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86506 := h.atNode 86506 ⟨.constant,7,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86635 := h.atNode 86635 ⟨.concat,8,86506,86310,1⟩ (by decide +kernel) (by decide) (by decide)
  have z86636 := h.atNode 86636 ⟨.shl,8,86635,86403,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86637 := h.atNode 86637 ⟨.or,8,86634,86636,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86638 := h.atNode 86638 ⟨.mux,8,86377,86637,1258⟩ (by decide +kernel) (by decide) (by decide)
  have z31222 := h.atNode 31222 ⟨.constant,8,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86639 := h.atNode 86639 ⟨.mux,8,86382,86638,31222⟩ (by decide +kernel) (by decide) (by decide)
  have z86640 := h.atNode 86640 ⟨.mux,8,86594,86639,1258⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86594 z86383 z31259 z86403 z86404 z31412 z86405 z86634 z86506 z86635 z86636 z86637 z86638 z31222 z86639 z86640
  conv =>
    lhs
    simp only [z86594, z86383, z31259, z86403, z86404, z31412, z86405, z86634, z86506, z86635, z86636, z86637, z86638, z31222, z86639, z86640, wire86376 h, wire86377 h, wire86382 h, input1258 v, wire86402 h, wire86310 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, next, assignBit, put, shift]
  try simp only [mux, bcond]
  cases (rst (pins v)) <;> cases (push (pins v)) <;> rfl


def observe (v : Array Nat) : Outputs :=
  ⟨v[31414]!,v[31273]!,v[31253]!,v[31270]!,
   v[31264]!,v[31218]!,v[31689]!,v[31694]!,
   v[31700]!,v[31707]!,v[31709]!,v[31711]!,
   v[31217]!,v[31217]!,v[31721]!,v[31722]!,
   v[31727]!,v[31729]!⟩
def commit (v : Array Nat) : Registers :=
  ⟨v[86423]!,v[86429]!,v[86434]!,v[86453]!,
   v[86490]!,v[86513]!,v[86522]!,v[86526]!,
   v[86534]!,v[86544]!,v[86552]!,v[86563]!,
   v[86568]!,v[86575]!,v[86580]!,v[86587]!,
   v[86593]!,v[86600]!,v[86607]!,v[86618]!,
   v[86623]!,v[86627]!,v[86633]!,v[86640]!⟩
def active (p : Env) : Registers :=
  ⟨p .addr_sent,p .ar_head,p .aw_head,p .data_sent,
   p .done,p .failed,p .fault_q,p .held,
   p .high_data,p .live,p .low_data,p .mask,
   p .payload,p .priority_mask,p .read_tail,p .reads,
   p .second,p .sector,p .tag,p .upper,
   p .w_head,p .write_tail,p .writes,p .writing⟩
def bank (q : Nat → Nat) : Registers :=
  ⟨q 1200 % 2^8,q 1201 % 2^4,q 1202 % 2^4,q 1203 % 2^8,
   q 1204 % 2^8,q 1205 % 2^8,q 1206 % 2^1,q 1207 % 2^8,
   q 1208 % 2^512,q 1209 % 2^8,q 1210 % 2^512,q 1211 % 2^128,
   q 1212 % 2^1024,q 1213 % 2^8,q 1214 % 2^4,q 1215 % 2^24,
   q 1216 % 2^1,q 1217 % 2^224,q 1218 % 2^32,q 1219 % 2^8,
   q 1220 % 2^4,q 1221 % 2^4,q 1222 % 2^24,q 1223 % 2^8⟩

theorem sampled (q u : Nat → Nat) : active (pins (all raw source q u)) = bank q := by
  have read := current raw source q u
  simp only [active, pins, bank,
    read 1235 1200 8 rfl (by decide) (by decide +kernel),
    read 1236 1201 4 rfl (by decide) (by decide +kernel),
    read 1237 1202 4 rfl (by decide) (by decide +kernel),
    read 1238 1203 8 rfl (by decide) (by decide +kernel),
    read 1239 1204 8 rfl (by decide) (by decide +kernel),
    read 1240 1205 8 rfl (by decide) (by decide +kernel),
    read 1241 1206 1 rfl (by decide) (by decide +kernel),
    read 1242 1207 8 rfl (by decide) (by decide +kernel),
    read 1243 1208 512 rfl (by decide) (by decide +kernel),
    read 1244 1209 8 rfl (by decide) (by decide +kernel),
    read 1245 1210 512 rfl (by decide) (by decide +kernel),
    read 1246 1211 128 rfl (by decide) (by decide +kernel),
    read 1247 1212 1024 rfl (by decide) (by decide +kernel),
    read 1248 1213 8 rfl (by decide) (by decide +kernel),
    read 1249 1214 4 rfl (by decide) (by decide +kernel),
    read 1250 1215 24 rfl (by decide) (by decide +kernel),
    read 1251 1216 1 rfl (by decide) (by decide +kernel),
    read 1252 1217 224 rfl (by decide) (by decide +kernel),
    read 1253 1218 32 rfl (by decide) (by decide +kernel),
    read 1254 1219 8 rfl (by decide) (by decide +kernel),
    read 1255 1220 4 rfl (by decide) (by decide +kernel),
    read 1256 1221 4 rfl (by decide) (by decide +kernel),
    read 1257 1222 24 rfl (by decide) (by decide +kernel),
    read 1258 1223 8 rfl (by decide) (by decide +kernel)]

theorem outputsEq {v : Array Nat} (h : Live v) : observe v = outputs (pins v) := by
  unfold observe
  rw [wire31414 h, wire31273 h, wire31253 h, wire31270 h,
    wire31264 h, wire31218 h, wire31689 h, wire31694 h,
    wire31700 h, wire31707 h, wire31709 h, wire31711 h,
    wire31217 h, wire31721 h, wire31722 h, wire31727 h,
    wire31729 h]
  rfl

theorem registers {v : Array Nat} (h : Live v) : commit v = next (pins v) := by
  unfold commit
  rw [wire86423 h, wire86429 h, wire86434 h, wire86453 h,
    wire86490 h, wire86513 h, wire86522 h, wire86526 h,
    wire86534 h, wire86544 h, wire86552 h, wire86563 h,
    wire86568 h, wire86575 h, wire86580 h, wire86587 h,
    wire86593 h, wire86600 h, wire86607 h, wire86618 h,
    wire86623 h, wire86627 h, wire86633 h, wire86640 h]

-- Install the directly computed master outputs and register updates
-- in the shared edge. The rest of the controller uses the same wires.
theorem yieldAt (g : Raw) (d : FabricReset.Cert.Source) (s u : Array Nat) (j : Nat)
    (hj : j < d.outs.size) :
    (run (g.graph d) s u).1[j]! = (wires g d s u)[g.pins.read 17 j]! := by
  have bound : j < d.outs.size + d.regs := by omega
  simp only [run, wires, getElem!_def, Array.getElem?_extract,
    List.size_toArray, List.length_map, Nat.min_self, List.getElem?_toArray, List.getElem?_map,
    show (g.graph d).outputs = d.outs from rfl,
    show (g.graph d).yields = List.ofFn (n := (d.outs.size + d.regs)) (fun i => g.pins.read 17 i.val) from rfl,
    List.length_ofFn, List.getElem?_ofFn, dif_pos bound, Option.map_some]
  simp [hj, bound]

def ports (s : Array Nat) (x : Outputs) :=
  let s := s.setIfInBounds 24 x.io_ar_bits_addr
  let s := s.setIfInBounds 27 x.io_ar_bits_id
  let s := s.setIfInBounds 33 x.io_ar_valid
  let s := s.setIfInBounds 34 x.io_aw_bits_addr
  let s := s.setIfInBounds 37 x.io_aw_bits_id
  let s := s.setIfInBounds 43 x.io_aw_valid
  let s := s.setIfInBounds 44 x.io_b_ready
  let s := s.setIfInBounds 45 x.io_r_ready
  let s := s.setIfInBounds 46 x.io_w_bits_data
  let s := s.setIfInBounds 47 x.io_w_bits_last
  let s := s.setIfInBounds 48 x.io_w_bits_strb
  let s := s.setIfInBounds 49 x.io_w_valid
  s

theorem portsEq (v s : Array Nat) (h : Live v)
    (save : ∀ j n, j < 53 → raw.pins.read 17 j = n → s[j]! = v[n]!) :
    ports s (outputs (pins v)) = s := by
  rw [← outputsEq h]
  unfold ports observe
  simp only
  rw [BoomFabricSource.keep _ _ _ (save 24 31689 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 27 31694 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 33 31700 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 34 31707 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 37 31709 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 43 31711 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 44 31217 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 45 31217 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 46 31721 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 47 31722 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 48 31727 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 49 31729 (by decide) (by decide +kernel))]

def install (s : Array Nat) (x : Registers) :=
  let s := s.setIfInBounds 1200 x.addr_sent
  let s := s.setIfInBounds 1201 x.ar_head
  let s := s.setIfInBounds 1202 x.aw_head
  let s := s.setIfInBounds 1203 x.data_sent
  let s := s.setIfInBounds 1204 x.done
  let s := s.setIfInBounds 1205 x.failed
  let s := s.setIfInBounds 1206 x.fault_q
  let s := s.setIfInBounds 1207 x.held
  let s := s.setIfInBounds 1208 x.high_data
  let s := s.setIfInBounds 1209 x.live
  let s := s.setIfInBounds 1210 x.low_data
  let s := s.setIfInBounds 1211 x.mask
  let s := s.setIfInBounds 1212 x.payload
  let s := s.setIfInBounds 1213 x.priority_mask
  let s := s.setIfInBounds 1214 x.read_tail
  let s := s.setIfInBounds 1215 x.reads
  let s := s.setIfInBounds 1216 x.second
  let s := s.setIfInBounds 1217 x.sector
  let s := s.setIfInBounds 1218 x.tag
  let s := s.setIfInBounds 1219 x.upper
  let s := s.setIfInBounds 1220 x.w_head
  let s := s.setIfInBounds 1221 x.write_tail
  let s := s.setIfInBounds 1222 x.writes
  let s := s.setIfInBounds 1223 x.writing
  s

theorem installEq (v s : Array Nat) (h : Live v)
    (save : ∀ j n, j < 1231 → SourceGraph.slot raw source j = n → s[j]! = v[n]!) :
    install s (next (pins v)) = s := by
  rw [← registers h]
  unfold install commit
  simp only
  rw [BoomFabricSource.keep _ _ _ (save 1200 86423 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 1201 86429 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 1202 86434 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 1203 86453 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 1204 86490 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 1205 86513 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 1206 86522 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 1207 86526 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 1208 86534 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 1209 86544 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 1210 86552 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 1211 86563 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 1212 86568 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 1213 86575 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 1214 86580 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 1215 86587 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 1216 86593 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 1217 86600 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 1218 86607 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 1219 86618 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 1220 86623 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 1221 86627 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 1222 86633 (by decide) (by decide +kernel)),
      BoomFabricSource.keep _ _ _ (save 1223 86640 (by decide) (by decide +kernel))]


def overlay (a : Array Nat × Array Nat) (p : Env) :=
  (ports a.1 (outputs p), install a.2 (next p))

theorem overlayEq (s : Array Nat × Array Nat) (v : Array Nat) (ok : Live v)
    (outs : ∀ j n, j < 53 → raw.pins.read 17 j = n → s.1[j]! = v[n]!)
    (save : ∀ j n, j < 1231 → SourceGraph.slot raw source j = n → s.2[j]! = v[n]!) :
    overlay s (pins v) = s := by
  unfold overlay
  rw [portsEq v _ ok outs, installEq v _ ok save]

theorem installed (q u : Nat → Nat) :
    let s := run (raw.graph source)
      (FabricReset.pack (raw.graph source).state q)
      (FabricReset.pack (raw.graph source).inputs u)
    overlay s (pins (all raw source q u)) = s := by
  intro s
  have save (j n : Nat) (hj : j < 1231) (hp : SourceGraph.slot raw source j = n) :
      s.2[j]! = (all raw source q u)[n]! := by
    subst n
    exact successor raw source (FabricReset.pack (raw.graph source).state q)
        (FabricReset.pack (raw.graph source).inputs u) j hj
  have outs (j n : Nat) (hj : j < 53) (hp : raw.pins.read 17 j = n) :
      s.1[j]! = (all raw source q u)[n]! := by
    subst n
    exact yieldAt raw source (FabricReset.pack (raw.graph source).state q)
        (FabricReset.pack (raw.graph source).inputs u) j hj
  exact overlayEq s _ (BoomFabricSource.live q u) outs save

def patch (base : Feedback.Shared) (g : Raw) (d : FabricReset.Cert.Source) : Feedback.Shared :=
  fun q rst u =>
    let v := all g d (fun j => q.getD j 0) (FabricReset.drive resetIndex rst u)
    overlay (base q rst u) (pins v ∘ direct)

theorem generic (g : Raw) (d : FabricReset.Cert.Source)
    (agree : ∀ q u,
      let s := run (g.graph d)
        (FabricReset.pack (g.graph d).state q) (FabricReset.pack (g.graph d).inputs u)
      overlay s (pins (all g d q u)) = s) :
    patch (Feedback.source (g.graph d)) g d = Feedback.source (g.graph d) := by
  funext q rst u
  exact agree (fun j => q.getD j 0) (FabricReset.drive resetIndex rst u)

theorem patchEq : patch (SV.controller (SV.emit Images.sharedHW)) raw source =
    SV.controller (SV.emit Images.sharedHW) := by
  rw [SV.controllerEq]
  exact generic raw source installed

noncomputable def controller (memory response : Bytes) : Option Feedback.Shared := do
  if memory = render direct then
    let base ← BoomFabricSource.controller response
    return patch base raw source
  else none

theorem nativeEq : controller native BoomFabricSource.native =
    some (SV.controller (SV.emit Images.sharedHW)) := by
  simp only [controller, hwBytes, if_true, BoomFabricSource.nativeEq, bind, Option.bind,
    pure, patchEq]

theorem referenceEq : controller reference BoomFabricSource.reference =
    some (SV.controller (SV.emit Images.sharedRef)) := by
  have eq : Images.sharedRef = Images.sharedHW := rfl
  simp only [controller, refBytes, if_true, BoomFabricSource.referenceEq, bind, Option.bind,
    pure, eq, patchEq]

theorem coupled {v : Array Nat} (ok : Live v) (b : Bytes) (bytes : b = render direct) :
    execute b (pins v) = some (observe v,commit v) := by
  rw [execute, if_pos bytes, outputsEq ok, registers ok]
  rfl

def Certified : Prop :=
  native = render direct ∧ reference = render direct ∧
  controller native BoomFabricSource.native = some (SV.controller (SV.emit Images.sharedHW)) ∧
  controller reference BoomFabricSource.reference = some (SV.controller (SV.emit Images.sharedRef)) ∧
  ∀ q u, let v := all raw source q u
         active (pins v) = bank q ∧
         execute native (pins v) = some (observe v,commit v) ∧
         execute reference (pins v) = some (observe v,commit v)

theorem checked : Certified := by
  refine ⟨hwBytes,refBytes,nativeEq,referenceEq,?_⟩
  intro q u v
  have ok : Live v := BoomFabricSource.live q u
  exact ⟨sampled q u,coupled ok _ hwBytes,coupled ok _ refBytes⟩


end BoomBus
