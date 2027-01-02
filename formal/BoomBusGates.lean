import BoomBusPorts
namespace BoomBus
open CIRCTSSA BoomFabric BoomFabric.SourceGraph
open BoomFabricSource (Live)
open Private.Next (prior)
set_option maxHeartbeats 24000000
set_option maxRecDepth 25000


-- The elaborator pushes guards to the end of each procedural path.
-- Discharge the split-and-rejoin identities independently of data.
theorem reunion (x y : Bool) : (x && y || !x && y) = y := by
  cases x <;> cases y <;> rfl

theorem swapped (x y : Bool) : (!x && y || x && y) = y := by
  cases x <;> cases y <;> rfl

theorem inputLast {v : Array Nat} (h : Live v) : v[30]! = (last (pins v)).toNat :=
  bistable _ (BoomFabricSource.bit h _ (by decide +kernel) (by decide))

theorem inputResp {v : Array Nat} (h : Live v) : v[31277]! = (respReady (pins v)).toNat :=
  bistable _ (BoomFabricSource.bit h _ (by decide +kernel) (by decide))

theorem wire86318 {v : Array Nat} (h : Live v) : v[86318]! = (!rst (pins v)).toNat := by
  have z86312 := h.atNode 86312 ⟨.and,1,86310,86311,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86313 := h.atNode 86313 ⟨.xor,1,86310,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86314 := h.atNode 86314 ⟨.and,1,86313,86311,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86317 := h.atNode 86317 ⟨.or,1,86312,86314,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86315 := h.atNode 86315 ⟨.xor,1,86311,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86316 := h.atNode 86316 ⟨.and,1,86315,31217,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86318 := h.atNode 86318 ⟨.or,1,86317,86316,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86312 z31216 z86313 z86314 z86317 z86315 z86316 z86318
  conv =>
    lhs
    simp only [z86312, z31216, z86313, z86314, z86317, z86315, z86316, z86318, wire86310 h, wire86311 h, wire31217 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]
  simp only [push, ready]
  cases rst (pins v) <;> cases (pins v .io_valid != 0) <;> cases (available (pins v) != 0) <;> rfl

theorem wire86322 {v : Array Nat} (h : Live v) : v[86322]! = (!rst (pins v)).toNat := by
  have z86319 := h.atNode 86319 ⟨.and,1,86308,86318,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86320 := h.atNode 86320 ⟨.xor,1,86308,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86321 := h.atNode 86321 ⟨.and,1,86320,86318,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86322 := h.atNode 86322 ⟨.or,1,86319,86321,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86319 z31216 z86320 z86321 z86322
  conv =>
    lhs
    simp only [z86319, z31216, z86320, z86321, z86322, wire86308 h, wire86318 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]

theorem wire86326 {v : Array Nat} (h : Live v) : v[86326]! = (!rst (pins v)).toNat := by
  have z86323 := h.atNode 86323 ⟨.and,1,86307,86322,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86324 := h.atNode 86324 ⟨.xor,1,86307,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86325 := h.atNode 86325 ⟨.and,1,86324,86322,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86326 := h.atNode 86326 ⟨.or,1,86323,86325,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86323 z31216 z86324 z86325 z86326
  conv =>
    lhs
    simp only [z86323, z31216, z86324, z86325, z86326, wire86307 h, wire86322 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]

theorem wire86334 {v : Array Nat} (h : Live v) : v[86334]! = (!rst (pins v)).toNat := by
  have z86327 := h.atNode 86327 ⟨.and,1,86306,86326,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86328 := h.atNode 86328 ⟨.and,1,1251,86327,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86329 := h.atNode 86329 ⟨.xor,1,1251,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86330 := h.atNode 86330 ⟨.and,1,86329,86327,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86333 := h.atNode 86333 ⟨.or,1,86328,86330,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86331 := h.atNode 86331 ⟨.xor,1,86306,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86332 := h.atNode 86332 ⟨.and,1,86331,86326,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86334 := h.atNode 86334 ⟨.or,1,86333,86332,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86327 z86328 z31216 z86329 z86330 z86333 z86331 z86332 z86334
  conv =>
    lhs
    simp only [z86327, z86328, z31216, z86329, z86330, z86333, z86331, z86332, z86334, input1251 h, wire86306 h, wire86326 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]

theorem wire86358 {v : Array Nat} (h : Live v) : v[86358]! = (!rst (pins v)).toNat := by
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86305 := h.atNode 86305 ⟨.xor,1,86304,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86335 := h.atNode 86335 ⟨.and,1,32,86334,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86336 := h.atNode 86336 ⟨.and,1,86305,86335,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86342 := h.atNode 86342 ⟨.xor,1,86339,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86343 := h.atNode 86343 ⟨.and,1,86304,86335,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86344 := h.atNode 86344 ⟨.and,1,86342,86343,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86345 := h.atNode 86345 ⟨.and,1,86339,86343,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86346 := h.atNode 86346 ⟨.or,1,86344,86345,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86347 := h.atNode 86347 ⟨.and,1,86341,86346,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86348 := h.atNode 86348 ⟨.xor,1,86341,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86349 := h.atNode 86349 ⟨.and,1,86348,86346,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86350 := h.atNode 86350 ⟨.or,1,86347,86349,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86351 := h.atNode 86351 ⟨.and,1,30,86350,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86356 := h.atNode 86356 ⟨.or,1,86336,86351,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86352 := h.atNode 86352 ⟨.xor,1,30,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86353 := h.atNode 86353 ⟨.and,1,86352,86350,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86357 := h.atNode 86357 ⟨.or,1,86356,86353,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86354 := h.atNode 86354 ⟨.xor,1,32,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86355 := h.atNode 86355 ⟨.and,1,86354,86334,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86358 := h.atNode 86358 ⟨.or,1,86357,86355,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31216 z86305 z86335 z86336 z86342 z86343 z86344 z86345 z86346 z86347 z86348 z86349 z86350 z86351 z86356 z86352 z86353 z86357 z86354 z86355 z86358
  conv =>
    lhs
    simp only [z31216, z86305, z86335, z86336, z86342, z86343, z86344, z86345, z86346, z86347, z86348, z86349, z86350, z86351, z86356, z86352, z86353, z86357, z86354, z86355, z86358, wire86304 h, input32 h, wire86334 h, inputLast h, wire86341 h, wire86339 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]
  simp only [Bool.or_assoc] -- normalize the two branches of the read handshake
  cases matchR (pins v) <;> cases (pins v .io_r_valid != 0) <;> cases last (pins v) <;> cases rst (pins v) <;> rfl

theorem wire86365 {v : Array Nat} (h : Live v) : v[86365]! = (!rst (pins v)).toNat := by
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86286 := h.atNode 86286 ⟨.xor,1,86285,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86359 := h.atNode 86359 ⟨.and,1,27,86358,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86360 := h.atNode 86360 ⟨.and,1,86286,86359,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86361 := h.atNode 86361 ⟨.and,1,86285,86359,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86364 := h.atNode 86364 ⟨.or,1,86360,86361,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86362 := h.atNode 86362 ⟨.xor,1,27,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86363 := h.atNode 86363 ⟨.and,1,86362,86358,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86365 := h.atNode 86365 ⟨.or,1,86364,86363,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31216 z86286 z86359 z86360 z86361 z86364 z86362 z86363 z86365
  conv =>
    lhs
    simp only [z31216, z86286, z86359, z86360, z86361, z86364, z86362, z86363, z86365, wire86285 h, input27 h, wire86358 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]

theorem wire86367 {v : Array Nat} (h : Live v) : v[86367]! = (!rst (pins v) && !respValid (pins v)).toNat := by
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86366 := h.atNode 86366 ⟨.xor,1,31273,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86367 := h.atNode 86367 ⟨.and,1,86365,86366,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31216 z86366 z86367
  conv =>
    lhs
    simp only [z31216, z86366, z86367, wire86365 h, wire31273 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]

theorem wire86369 {v : Array Nat} (h : Live v) : v[86369]! = (respValid (pins v)).toNat := by
  have z86369 := h.atNode 86369 ⟨.and,1,31273,86365,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86369
  conv =>
    lhs
    simp only [z86369, wire31273 h, wire86365 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]
  simp only [respValid]
  cases rst (pins v) <;> cases (pins v .done != 0) <;> rfl

theorem wire86370 {v : Array Nat} (h : Live v) : v[86370]! = (pop (pins v)).toNat := by
  have z86370 := h.atNode 86370 ⟨.and,1,31277,86369,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86370
  conv =>
    lhs
    simp only [z86370, inputResp h, wire86369 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]
  rw [Bool.and_comm]
  rfl

theorem wire86373 {v : Array Nat} (h : Live v) : v[86373]! = (respValid (pins v) && !respReady (pins v)).toNat := by
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86372 := h.atNode 86372 ⟨.xor,1,31277,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86373 := h.atNode 86373 ⟨.and,1,86369,86372,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31216 z86372 z86373
  conv =>
    lhs
    simp only [z31216, z86372, z86373, wire86369 h, inputResp h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]

theorem wire86376 {v : Array Nat} (h : Live v) : v[86376]! = (rst (pins v)).toNat := by
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86368 := h.atNode 86368 ⟨.xor,1,86367,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86371 := h.atNode 86371 ⟨.xor,1,86370,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86375 := h.atNode 86375 ⟨.and,1,86368,86371,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86374 := h.atNode 86374 ⟨.xor,1,86373,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86376 := h.atNode 86376 ⟨.and,1,86375,86374,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31216 z86368 z86371 z86375 z86374 z86376
  conv =>
    lhs
    simp only [z31216, z86368, z86371, z86375, z86374, z86376, wire86367 h, wire86370 h, wire86373 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]
  simp only [pop, respValid]
  cases rst (pins v) <;> cases (pins v .done != 0) <;> cases respReady (pins v) <;> rfl

theorem wire86377 {v : Array Nat} (h : Live v) : v[86377]! = (push (pins v)).toNat := by
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86313 := h.atNode 86313 ⟨.xor,1,86310,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86314 := h.atNode 86314 ⟨.and,1,86313,86311,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86312 := h.atNode 86312 ⟨.and,1,86310,86311,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86377 := h.atNode 86377 ⟨.or,1,86314,86312,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31216 z86313 z86314 z86312 z86377
  conv =>
    lhs
    simp only [z31216, z86313, z86314, z86312, z86377, wire86310 h, wire86311 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]

theorem wire86382 {v : Array Nat} (h : Live v) : v[86382]! = (!rst (pins v)).toNat := by
  have z86381 := h.atNode 86381 ⟨.or,1,86367,86370,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86382 := h.atNode 86382 ⟨.or,1,86381,86373,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86381 z86382
  conv =>
    lhs
    simp only [z86381, z86382, wire86367 h, wire86370 h, wire86373 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]
  simp only [pop, respValid]
  cases rst (pins v) <;> cases (pins v .done != 0) <;> cases respReady (pins v) <;> rfl

theorem wire86438 {v : Array Nat} (h : Live v) : v[86438]! = (second (pins v) && wFire (pins v)).toNat := by
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86329 := h.atNode 86329 ⟨.xor,1,1251,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86435 := h.atNode 86435 ⟨.and,1,86306,86329,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86436 := h.atNode 86436 ⟨.xor,1,86435,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86437 := h.atNode 86437 ⟨.and,1,1251,86306,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86438 := h.atNode 86438 ⟨.and,1,86436,86437,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31216 z86329 z86435 z86436 z86437 z86438
  conv =>
    lhs
    simp only [z31216, z86329, z86435, z86436, z86437, z86438, wire86306 h, input1251 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]
  simp only [second]
  cases (pins v .second != 0) <;> cases wFire (pins v) <;> rfl

theorem wire86442 {v : Array Nat} (h : Live v) : v[86442]! = (!(second (pins v) && wFire (pins v))).toNat := by
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86329 := h.atNode 86329 ⟨.xor,1,1251,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86435 := h.atNode 86435 ⟨.and,1,86306,86329,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86437 := h.atNode 86437 ⟨.and,1,1251,86306,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86441 := h.atNode 86441 ⟨.xor,1,86437,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86442 := h.atNode 86442 ⟨.or,1,86435,86441,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31216 z86329 z86435 z86437 z86441 z86442
  conv =>
    lhs
    simp only [z31216, z86329, z86435, z86437, z86441, z86442, wire86306 h, input1251 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]
  simp only [second]
  cases (pins v .second != 0) <;> cases wFire (pins v) <;> rfl

theorem wire86455 {v : Array Nat} (h : Live v) : v[86455]! = (rst (pins v) || pop (pins v)).toNat := by
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86368 := h.atNode 86368 ⟨.xor,1,86367,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86374 := h.atNode 86374 ⟨.xor,1,86373,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86454 := h.atNode 86454 ⟨.or,1,86370,86374,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86455 := h.atNode 86455 ⟨.and,1,86368,86454,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31216 z86368 z86374 z86454 z86455
  conv =>
    lhs
    simp only [z31216, z86368, z86374, z86454, z86455, wire86367 h, wire86370 h, wire86373 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]
  simp only [pop, respValid]
  cases rst (pins v) <;> cases (pins v .done != 0) <;> cases respReady (pins v) <;> rfl

theorem wire86456 {v : Array Nat} (h : Live v) : v[86456]! = (bBeat (pins v)).toNat := by
  have z86456 := h.atNode 86456 ⟨.and,1,86285,27,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86456
  conv =>
    lhs
    simp only [z86456, wire86285 h, input27 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]
  rfl

theorem wire86457 {v : Array Nat} (h : Live v) : v[86457]! = (rBeat (pins v)).toNat := by
  have z86457 := h.atNode 86457 ⟨.and,1,86304,32,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86457
  conv =>
    lhs
    simp only [z86457, wire86304 h, input32 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]
  rfl

theorem wire86460 {v : Array Nat} (h : Live v) : v[86460]! = (rBeat (pins v)).toNat := by
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86342 := h.atNode 86342 ⟨.xor,1,86339,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86458 := h.atNode 86458 ⟨.and,1,86342,86457,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86459 := h.atNode 86459 ⟨.and,1,86339,86457,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86460 := h.atNode 86460 ⟨.or,1,86458,86459,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31216 z86342 z86458 z86459 z86460
  conv =>
    lhs
    simp only [z31216, z86342, z86458, z86459, z86460, wire86339 h, wire86457 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]

theorem wire86463 {v : Array Nat} (h : Live v) : v[86463]! = (rBeat (pins v)).toNat := by
  have z86461 := h.atNode 86461 ⟨.and,1,86341,86460,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86348 := h.atNode 86348 ⟨.xor,1,86341,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86462 := h.atNode 86462 ⟨.and,1,86348,86460,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86463 := h.atNode 86463 ⟨.or,1,86461,86462,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86461 z31216 z86348 z86462 z86463
  conv =>
    lhs
    simp only [z86461, z31216, z86348, z86462, z86463, wire86341 h, wire86460 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]

theorem wire86464 {v : Array Nat} (h : Live v) : v[86464]! = (rBeat (pins v) && !last (pins v)).toNat := by
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86352 := h.atNode 86352 ⟨.xor,1,30,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86464 := h.atNode 86464 ⟨.and,1,86463,86352,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31216 z86352 z86464
  conv =>
    lhs
    simp only [z31216, z86352, z86464, wire86463 h, inputLast h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]

theorem wire86466 {v : Array Nat} (h : Live v) : v[86466]! = (last (pins v) && rBeat (pins v)).toNat := by
  have z86466 := h.atNode 86466 ⟨.and,1,30,86463,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86466
  conv =>
    lhs
    simp only [z86466, inputLast h, wire86463 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]

theorem wire86467 {v : Array Nat} (h : Live v) : v[86467]! = (last (pins v) && rBeat (pins v)).toNat := by
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86465 := h.atNode 86465 ⟨.xor,1,86464,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86467 := h.atNode 86467 ⟨.and,1,86465,86466,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31216 z86465 z86467
  conv =>
    lhs
    simp only [z31216, z86465, z86467, wire86464 h, wire86466 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]
  cases (last (pins v)) <;> cases (rBeat (pins v)) <;> rfl

theorem wire86471 {v : Array Nat} (h : Live v) : v[86471]! = (!(last (pins v) && rBeat (pins v))).toNat := by
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86470 := h.atNode 86470 ⟨.xor,1,86466,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86471 := h.atNode 86471 ⟨.or,1,86464,86470,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31216 z86470 z86471
  conv =>
    lhs
    simp only [z31216, z86470, z86471, wire86464 h, wire86466 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]
  cases (last (pins v)) <;> cases (rBeat (pins v)) <;> rfl

theorem wire86494 {v : Array Nat} (h : Live v) : v[86494]! = (rBeat (pins v) && bad (pins v) || push (pins v)).toNat := by
  have z86491 := h.atNode 86491 ⟨.or,1,86341,86377,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86492 := h.atNode 86492 ⟨.and,1,86466,86341,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86493 := h.atNode 86493 ⟨.or,1,86492,86377,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86494 := h.atNode 86494 ⟨.mux,1,86464,86491,86493⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86491 z86492 z86493 z86494
  conv =>
    lhs
    simp only [z86491, z86492, z86493, z86494, wire86464 h, wire86341 h, wire86377 h, wire86466 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]
  cases (last (pins v)) <;> cases (rBeat (pins v)) <;> cases (bad (pins v)) <;> cases (push (pins v)) <;> rfl

theorem wire86497 {v : Array Nat} (h : Live v) : v[86497]! = (rBeat (pins v)).toNat := by
  have z86497 := h.atNode 86497 ⟨.or,1,86464,86466,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86497
  conv =>
    lhs
    simp only [z86497, wire86464 h, wire86466 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]
  cases (last (pins v)) <;> cases (rBeat (pins v)) <;> rfl

theorem wire86498 {v : Array Nat} (h : Live v) : v[86498]! = (rBeat (pins v) && bad (pins v)).toNat := by
  have z86498 := h.atNode 86498 ⟨.and,1,86497,86341,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86498
  conv =>
    lhs
    simp only [z86498, wire86497 h, wire86341 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]

theorem wire86519 {v : Array Nat} (h : Live v) : v[86519]! = (((pins v) .io_b_valid != 0) && !matchB (pins v) || ((pins v) .io_r_valid != 0) && (!matchR (pins v) || malformed (pins v))).toNat := by
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86514 := h.atNode 86514 ⟨.xor,1,86456,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86515 := h.atNode 86515 ⟨.and,1,86514,27,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86286 := h.atNode 86286 ⟨.xor,1,86285,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86516 := h.atNode 86516 ⟨.and,1,86515,86286,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86305 := h.atNode 86305 ⟨.xor,1,86304,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86517 := h.atNode 86517 ⟨.and,1,32,86305,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86518 := h.atNode 86518 ⟨.mux,1,86497,86340,86517⟩ (by decide +kernel) (by decide) (by decide)
  have z86519 := h.atNode 86519 ⟨.or,1,86516,86518,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31216 z86514 z86515 z86286 z86516 z86305 z86517 z86518 z86519
  conv =>
    lhs
    simp only [z31216, z86514, z86515, z86286, z86516, z86305, z86517, z86518, z86519, wire86456 h, input27 h, wire86285 h, wire86497 h, wire86340 h, input32 h, wire86304 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]
  have fault (a b c d e : Bool) :
      (!(a && b) && b && !a || (if c && d then e else d && !c)) = (b && !a || d && (!c || e)) := by
    revert a b c d e
    decide +kernel
  exact congrArg Bool.toNat (fault (matchB (pins v)) (pins v .io_b_valid != 0) (matchR (pins v)) (pins v .io_r_valid != 0) (malformed (pins v)))

theorem wire86527 {v : Array Nat} (h : Live v) : v[86527]! = (rBeat (pins v) && upper (pins v)).toNat := by
  have z86527 := h.atNode 86527 ⟨.and,1,86497,86339,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86527
  conv =>
    lhs
    simp only [z86527, wire86497 h, wire86339 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]

theorem wire86545 {v : Array Nat} (h : Live v) : v[86545]! = (rBeat (pins v) && !upper (pins v)).toNat := by
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86342 := h.atNode 86342 ⟨.xor,1,86339,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86545 := h.atNode 86545 ⟨.and,1,86497,86342,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31216 z86342 z86545
  conv =>
    lhs
    simp only [z31216, z86342, z86545, wire86497 h, wire86339 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]

theorem wire86548 {v : Array Nat} (h : Live v) : v[86548]! = (!(rBeat (pins v) && !upper (pins v))).toNat := by
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86465 := h.atNode 86465 ⟨.xor,1,86464,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86470 := h.atNode 86470 ⟨.xor,1,86466,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86547 := h.atNode 86547 ⟨.and,1,86465,86470,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86548 := h.atNode 86548 ⟨.or,1,86547,86339,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31216 z86465 z86470 z86547 z86548
  conv =>
    lhs
    simp only [z31216, z86465, z86470, z86547, z86548, wire86464 h, wire86466 h, wire86339 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]
  cases (last (pins v)) <;> cases (rBeat (pins v)) <;> cases (upper (pins v)) <;> rfl

theorem wire86554 {v : Array Nat} (h : Live v) : v[86554]! = (write (pins v) && push (pins v)).toNat := by
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86313 := h.atNode 86313 ⟨.xor,1,86310,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86314 := h.atNode 86314 ⟨.and,1,86313,86311,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86553 := h.atNode 86553 ⟨.xor,1,86314,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86312 := h.atNode 86312 ⟨.and,1,86310,86311,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86554 := h.atNode 86554 ⟨.and,1,86553,86312,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31216 z86313 z86314 z86553 z86312 z86554
  conv =>
    lhs
    simp only [z31216, z86313, z86314, z86553, z86312, z86554, wire86310 h, wire86311 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]
  cases (write (pins v)) <;> cases (push (pins v)) <;> rfl

theorem wire86557 {v : Array Nat} (h : Live v) : v[86557]! = (!(write (pins v) && push (pins v))).toNat := by
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86313 := h.atNode 86313 ⟨.xor,1,86310,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86314 := h.atNode 86314 ⟨.and,1,86313,86311,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86312 := h.atNode 86312 ⟨.and,1,86310,86311,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86556 := h.atNode 86556 ⟨.xor,1,86312,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86557 := h.atNode 86557 ⟨.or,1,86314,86556,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31216 z86313 z86314 z86312 z86556 z86557
  conv =>
    lhs
    simp only [z31216, z86313, z86314, z86312, z86556, z86557, wire86310 h, wire86311 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, reunion, swapped, Bool.not_not, muxB]
  cases (write (pins v)) <;> cases (push (pins v)) <;> rfl


end BoomBus
