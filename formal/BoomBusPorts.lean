import BoomBus
namespace BoomBus
open CIRCTSSA BoomFabric BoomFabric.SourceGraph
open BoomFabricSource (Live)
open Private.Next (prior)
set_option maxHeartbeats 24000000
set_option maxRecDepth 25000

theorem bistable (a : Nat) (ha : a = 0 ∨ a = 1) : a = (a != 0).toNat := by
  rcases ha with rfl|rfl <;> rfl
theorem band (a b : Bool) : a.toNat &&& b.toNat = (a && b).toNat := by cases a <;> cases b <;> rfl
theorem bor (a b : Bool) : a.toNat ||| b.toNat = (a || b).toNat := by cases a <;> cases b <;> rfl
theorem bxor (a b : Bool) : a.toNat ^^^ b.toNat = (a ^^ b).toNat := by cases a <;> cases b <;> rfl
theorem inv (a : Bool) : a.toNat ^^^ 1 = (!a).toNat := by cases a <;> rfl
theorem mux (a : Bool) (x y : Nat) :
    (if a.toNat = 0 then y else x) = if a then x else y := by cases a <;> rfl
theorem muxB (a b c : Bool) :
    (if a then b.toNat else c.toNat) = (if a then b else c).toNat := by cases a <;> rfl
theorem packed (x i : Nat) :
    slice (if i < 8 then x / 2^i else 0) 0 1 = (atBit x i).toNat := by
  apply bistable
  unfold slice
  omega
theorem resultBit (x : Nat) :
    slice x 1 1 = (slice x 1 1 != 0).toNat := by
  apply bistable
  unfold slice
  omega

theorem choice (d m : Nat) (hd : d < 256) :
    ((((d &&& m) == 0).toNat * ((2^8 - 1)/(2^1-1))) ||| m) &&& d =
    (if (d &&& m) != 0 then (d &&& m) else d) := by
  rw [Nat.and_or_distrib_right, Nat.and_comm m]
  cases h : (d &&& m) == 0
  · simp [bne, h]
  · have e := beq_iff_eq.mp h
    simp only [bne, e]
    change (255 &&& d ||| 0) = d
    rw [Nat.or_zero, Nat.and_comm]
    exact (Nat.and_two_pow_sub_one_eq_mod d 8).trans (Nat.mod_eq_of_lt hd)

-- The low bit of the one-hot mask can be discarded before encoding.
def truncated (a : Nat) := slice a 1 7 &&& slice (neg a) 1 7
def decoded (x : Nat) :=
  let step := fun i prev => if slice x (i-1) 1 = 0 then prev else i
  step 7 (step 6 (step 5 (step 4 (step 3 (step 2 (slice x 0 1))))))
theorem decoder : ∀ x : Fin 256, decoded (truncated (x.val ^^^ 255)) =
    indexOf (low (x.val ^^^ 255)) := by decide +kernel
theorem room : ∀ x : Fin 256, (x.val != 255) = ((x.val ^^^ 255) != 0) := by decide +kernel

def pins (v : Array Nat) : Env
  | .addr_sent => v[1235]!
  | .ar_head => v[1236]!
  | .aw_head => v[1237]!
  | .data_sent => v[1238]!
  | .done => v[1239]!
  | .failed => v[1240]!
  | .fault_q => v[1241]!
  | .held => v[1242]!
  | .high_data => v[1243]!
  | .live => v[1244]!
  | .low_data => v[1245]!
  | .mask => v[1246]!
  | .payload => v[1247]!
  | .priority_mask => v[1248]!
  | .read_tail => v[1249]!
  | .reads => v[1250]!
  | .second => v[1251]!
  | .sector => v[1252]!
  | .tag => v[1253]!
  | .upper => v[1254]!
  | .w_head => v[1255]!
  | .write_tail => v[1256]!
  | .writes => v[1257]!
  | .writing => v[1258]!
  | .reset => v[34]!
  | .io_valid => v[31411]!
  | .io_address => v[31367]!
  | .io_wdata => v[32219]!
  | .io_wmask => v[31392]!
  | .io_tag => v[86602]!
  | .io_resp_ready => v[31277]!
  | .io_ar_ready => v[23]!
  | .io_aw_ready => v[24]!
  | .io_b_bits_id => v[25]!
  | .io_b_bits_resp => v[26]!
  | .io_b_valid => v[27]!
  | .io_r_bits_data => v[28]!
  | .io_r_bits_id => v[29]!
  | .io_r_bits_last => v[30]!
  | .io_r_bits_resp => v[31]!
  | .io_r_valid => v[32]!
  | .io_w_ready => v[33]!

theorem input1235 (v : Array Nat) : v[1235]! = pins v .addr_sent := rfl
theorem input1236 (v : Array Nat) : v[1236]! = pins v .ar_head := rfl
theorem input1237 (v : Array Nat) : v[1237]! = pins v .aw_head := rfl
theorem input1238 (v : Array Nat) : v[1238]! = pins v .data_sent := rfl
theorem input1239 (v : Array Nat) : v[1239]! = pins v .done := rfl
theorem input1240 (v : Array Nat) : v[1240]! = pins v .failed := rfl
theorem input1241 {v : Array Nat} (h : Live v) : v[1241]! = (pins v .fault_q != 0).toNat :=
  bistable _ (BoomFabricSource.bit h _ (by decide +kernel) (by decide))
theorem input1242 (v : Array Nat) : v[1242]! = pins v .held := rfl
theorem input1243 (v : Array Nat) : v[1243]! = pins v .high_data := rfl
theorem input1244 (v : Array Nat) : v[1244]! = pins v .live := rfl
theorem input1245 (v : Array Nat) : v[1245]! = pins v .low_data := rfl
theorem input1246 (v : Array Nat) : v[1246]! = pins v .mask := rfl
theorem input1247 (v : Array Nat) : v[1247]! = pins v .payload := rfl
theorem input1248 (v : Array Nat) : v[1248]! = pins v .priority_mask := rfl
theorem input1249 (v : Array Nat) : v[1249]! = pins v .read_tail := rfl
theorem input1250 (v : Array Nat) : v[1250]! = pins v .reads := rfl
theorem input1251 {v : Array Nat} (h : Live v) : v[1251]! = (pins v .second != 0).toNat :=
  bistable _ (BoomFabricSource.bit h _ (by decide +kernel) (by decide))
theorem input1252 (v : Array Nat) : v[1252]! = pins v .sector := rfl
theorem input1253 (v : Array Nat) : v[1253]! = pins v .tag := rfl
theorem input1254 (v : Array Nat) : v[1254]! = pins v .upper := rfl
theorem input1255 (v : Array Nat) : v[1255]! = pins v .w_head := rfl
theorem input1256 (v : Array Nat) : v[1256]! = pins v .write_tail := rfl
theorem input1257 (v : Array Nat) : v[1257]! = pins v .writes := rfl
theorem input1258 (v : Array Nat) : v[1258]! = pins v .writing := rfl
theorem input34 {v : Array Nat} (h : Live v) : v[34]! = (pins v .reset != 0).toNat :=
  bistable _ (BoomFabricSource.bit h _ (by decide +kernel) (by decide))
theorem input31411 {v : Array Nat} (h : Live v) : v[31411]! = (pins v .io_valid != 0).toNat :=
  bistable _ (BoomFabricSource.bit h _ (by decide +kernel) (by decide))
theorem input31367 (v : Array Nat) : v[31367]! = pins v .io_address := rfl
theorem input32219 (v : Array Nat) : v[32219]! = pins v .io_wdata := rfl
theorem input31392 (v : Array Nat) : v[31392]! = pins v .io_wmask := rfl
theorem input86602 (v : Array Nat) : v[86602]! = pins v .io_tag := rfl
theorem input31277 {v : Array Nat} (h : Live v) : v[31277]! = (pins v .io_resp_ready != 0).toNat :=
  bistable _ (BoomFabricSource.bit h _ (by decide +kernel) (by decide))
theorem input23 {v : Array Nat} (h : Live v) : v[23]! = (pins v .io_ar_ready != 0).toNat :=
  bistable _ (BoomFabricSource.bit h _ (by decide +kernel) (by decide))
theorem input24 {v : Array Nat} (h : Live v) : v[24]! = (pins v .io_aw_ready != 0).toNat :=
  bistable _ (BoomFabricSource.bit h _ (by decide +kernel) (by decide))
theorem input25 (v : Array Nat) : v[25]! = pins v .io_b_bits_id := rfl
theorem input26 (v : Array Nat) : v[26]! = pins v .io_b_bits_resp := rfl
theorem input27 {v : Array Nat} (h : Live v) : v[27]! = (pins v .io_b_valid != 0).toNat :=
  bistable _ (BoomFabricSource.bit h _ (by decide +kernel) (by decide))
theorem input28 (v : Array Nat) : v[28]! = pins v .io_r_bits_data := rfl
theorem input29 (v : Array Nat) : v[29]! = pins v .io_r_bits_id := rfl
theorem input30 (v : Array Nat) : v[30]! = pins v .io_r_bits_last := rfl
theorem input31 (v : Array Nat) : v[31]! = pins v .io_r_bits_resp := rfl
theorem input32 {v : Array Nat} (h : Live v) : v[32]! = (pins v .io_r_valid != 0).toNat :=
  bistable _ (BoomFabricSource.bit h _ (by decide +kernel) (by decide))
theorem input33 {v : Array Nat} (h : Live v) : v[33]! = (pins v .io_w_ready != 0).toNat :=
  bistable _ (BoomFabricSource.bit h _ (by decide +kernel) (by decide))

theorem wire31217 {v : Array Nat} (h : Live v) : v[31217]! = (!rst (pins v)).toNat := by
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31217 := h.atNode 31217 ⟨.xor,1,34,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31216 z31217
  conv =>
    lhs
    simp only [z31216, z31217, input34 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
  rfl

theorem wire31218 {v : Array Nat} (h : Live v) : v[31218]! = (outputs (pins v)).fault := by
  have z31218 := h.atNode 31218 ⟨.and,1,31217,1241,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31218
  conv =>
    lhs
    simp only [z31218, wire31217 h, input1241 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
  rfl

theorem wire31414 {v : Array Nat} (h : Live v) : v[31414]! = (ready (pins v)).toNat := by
  have z31412 := h.atNode 31412 ⟨.constant,8,255,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31413 := h.atNode 31413 ⟨.ne,1,1244,31412,8⟩ (by decide +kernel) (by decide) (by decide)
  have z31414 := h.atNode 31414 ⟨.and,1,31217,31413,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31412 z31413 z31414
  conv =>
    lhs
    simp only [z31412, z31413, z31414, wire31217 h, input1244 v]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
  exact congrArg (fun g : Bool => (!rst (pins v) && g).toNat) (room ⟨pins v .live, h.bound 1244 8 (by decide +kernel) (by decide)⟩)

theorem wire31273 {v : Array Nat} (h : Live v) : v[31273]! = (respValid (pins v)).toNat := by
  have z31222 := h.atNode 31222 ⟨.constant,8,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31272 := h.atNode 31272 ⟨.ne,1,1239,31222,8⟩ (by decide +kernel) (by decide) (by decide)
  have z31273 := h.atNode 31273 ⟨.and,1,31217,31272,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31222 z31272 z31273
  conv =>
    lhs
    simp only [z31222, z31272, z31273, wire31217 h, input1239 v]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
  rfl

theorem wire31231 {v : Array Nat} (h : Live v) : v[31231]! = winner (pins v) := by
  have z31222 := h.atNode 31222 ⟨.constant,8,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31223 := h.atNode 31223 ⟨.ne,1,1242,31222,8⟩ (by decide +kernel) (by decide) (by decide)
  have z31224 := h.atNode 31224 ⟨.and,8,1239,1248,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31225 := h.atNode 31225 ⟨.eq,1,31224,31222,8⟩ (by decide +kernel) (by decide) (by decide)
  have z31226 := h.atNode 31226 ⟨.replicate,8,31225,1,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31227 := h.atNode 31227 ⟨.or,8,31226,1248,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31228 := h.atNode 31228 ⟨.and,8,31227,1239,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31229 := h.atNode 31229 ⟨.sub,8,31222,31228,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31230 := h.atNode 31230 ⟨.and,8,31228,31229,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31231 := h.atNode 31231 ⟨.mux,8,31223,1242,31230⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31222 z31223 z31224 z31225 z31226 z31227 z31228 z31229 z31230 z31231
  conv =>
    lhs
    simp only [z31222, z31223, z31224, z31225, z31226, z31227, z31228, z31229, z31230, z31231, input1242 v, input1239 v, input1248 v]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
  rw [choice _ _ (show pins v .done < 256 from h.bound 1239 8 (by decide +kernel) (by decide))]
  rfl

theorem wire31251 {v : Array Nat} (h : Live v) : v[31251]! = ret (pins v) := by
  have z31232 := h.atNode 31232 ⟨.extract,1,31231,7,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31221 := h.atNode 31221 ⟨.constant,3,7,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31233 := h.atNode 31233 ⟨.extract,1,31231,6,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31234 := h.atNode 31234 ⟨.constant,3,6,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31235 := h.atNode 31235 ⟨.extract,1,31231,5,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31236 := h.atNode 31236 ⟨.constant,3,5,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31237 := h.atNode 31237 ⟨.extract,1,31231,4,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31238 := h.atNode 31238 ⟨.constant,3,4,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31239 := h.atNode 31239 ⟨.extract,1,31231,3,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31240 := h.atNode 31240 ⟨.constant,3,3,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31241 := h.atNode 31241 ⟨.extract,1,31231,2,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31242 := h.atNode 31242 ⟨.constant,3,2,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31243 := h.atNode 31243 ⟨.constant,2,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31244 := h.atNode 31244 ⟨.extract,1,31231,1,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31245 := h.atNode 31245 ⟨.concat,3,31243,31244,1⟩ (by decide +kernel) (by decide) (by decide)
  have z31246 := h.atNode 31246 ⟨.mux,3,31241,31242,31245⟩ (by decide +kernel) (by decide) (by decide)
  have z31247 := h.atNode 31247 ⟨.mux,3,31239,31240,31246⟩ (by decide +kernel) (by decide) (by decide)
  have z31248 := h.atNode 31248 ⟨.mux,3,31237,31238,31247⟩ (by decide +kernel) (by decide) (by decide)
  have z31249 := h.atNode 31249 ⟨.mux,3,31235,31236,31248⟩ (by decide +kernel) (by decide) (by decide)
  have z31250 := h.atNode 31250 ⟨.mux,3,31233,31234,31249⟩ (by decide +kernel) (by decide) (by decide)
  have z31251 := h.atNode 31251 ⟨.mux,3,31232,31221,31250⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31232 z31221 z31233 z31234 z31235 z31236 z31237 z31238 z31239 z31240 z31241 z31242 z31243 z31244 z31245 z31246 z31247 z31248 z31249 z31250 z31251
  conv =>
    lhs
    simp only [z31232, z31221, z31233, z31234, z31235, z31236, z31237, z31238, z31239, z31240, z31241, z31242, z31243, z31244, z31245, z31246, z31247, z31248, z31249, z31250, z31251, wire31231 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
  rfl

theorem wire86402 {v : Array Nat} (h : Live v) : v[86402]! = slot (pins v) := by
  have z31412 := h.atNode 31412 ⟨.constant,8,255,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86384 := h.atNode 86384 ⟨.xor,8,1244,31412,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86385 := h.atNode 86385 ⟨.extract,7,86384,1,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31222 := h.atNode 31222 ⟨.constant,8,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86386 := h.atNode 86386 ⟨.sub,8,31222,86384,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86387 := h.atNode 86387 ⟨.extract,7,86386,1,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86388 := h.atNode 86388 ⟨.and,7,86385,86387,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86389 := h.atNode 86389 ⟨.extract,1,86388,6,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31221 := h.atNode 31221 ⟨.constant,3,7,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86390 := h.atNode 86390 ⟨.extract,1,86388,5,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31234 := h.atNode 31234 ⟨.constant,3,6,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86391 := h.atNode 86391 ⟨.extract,1,86388,4,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31236 := h.atNode 31236 ⟨.constant,3,5,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86392 := h.atNode 86392 ⟨.extract,1,86388,3,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31238 := h.atNode 31238 ⟨.constant,3,4,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86393 := h.atNode 86393 ⟨.extract,1,86388,2,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31240 := h.atNode 31240 ⟨.constant,3,3,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86394 := h.atNode 86394 ⟨.extract,1,86388,1,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31242 := h.atNode 31242 ⟨.constant,3,2,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31243 := h.atNode 31243 ⟨.constant,2,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86395 := h.atNode 86395 ⟨.extract,1,86388,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86396 := h.atNode 86396 ⟨.concat,3,31243,86395,1⟩ (by decide +kernel) (by decide) (by decide)
  have z86397 := h.atNode 86397 ⟨.mux,3,86394,31242,86396⟩ (by decide +kernel) (by decide) (by decide)
  have z86398 := h.atNode 86398 ⟨.mux,3,86393,31240,86397⟩ (by decide +kernel) (by decide) (by decide)
  have z86399 := h.atNode 86399 ⟨.mux,3,86392,31238,86398⟩ (by decide +kernel) (by decide) (by decide)
  have z86400 := h.atNode 86400 ⟨.mux,3,86391,31236,86399⟩ (by decide +kernel) (by decide) (by decide)
  have z86401 := h.atNode 86401 ⟨.mux,3,86390,31234,86400⟩ (by decide +kernel) (by decide) (by decide)
  have z86402 := h.atNode 86402 ⟨.mux,3,86389,31221,86401⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31412 z86384 z86385 z31222 z86386 z86387 z86388 z86389 z31221 z86390 z31234 z86391 z31236 z86392 z31238 z86393 z31240 z86394 z31242 z31243 z86395 z86396 z86397 z86398 z86399 z86400 z86401 z86402
  conv =>
    lhs
    simp only [z31412, z86384, z86385, z31222, z86386, z86387, z86388, z86389, z31221, z86390, z31234, z86391, z31236, z86392, z31238, z86393, z31240, z86394, z31242, z31243, z86395, z86396, z86397, z86398, z86399, z86400, z86401, z86402, input1244 v]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
  exact decoder ⟨pins v .live, h.bound 1244 8 (by decide +kernel) (by decide)⟩

theorem wire31684 {v : Array Nat} (h : Live v) : v[31684]! = ar (pins v) := by
  have w1250 : (raw.graph source).widths[1250]! = 24 :=
    (width _ _ _ (by decide +kernel)).trans (by decide +kernel)
  have z31221 := h.atNode 31221 ⟨.constant,3,7,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31682 := h.atNode 31682 ⟨.extract,3,1236,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31683 := h.atNode 31683 ⟨.sub,3,31221,31682,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31684 := h.atNode 31684 ⟨.arrayGet,3,1250,31683,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31221 z31682 z31683 z31684
  conv =>
    lhs
    simp only [z31221, z31682, z31683, z31684, w1250, input1250 v, input1236 v]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
  rfl

theorem wire31703 {v : Array Nat} (h : Live v) : v[31703]! = aw (pins v) := by
  have w1257 : (raw.graph source).widths[1257]! = 24 :=
    (width _ _ _ (by decide +kernel)).trans (by decide +kernel)
  have z31221 := h.atNode 31221 ⟨.constant,3,7,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31701 := h.atNode 31701 ⟨.extract,3,1237,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31702 := h.atNode 31702 ⟨.sub,3,31221,31701,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31703 := h.atNode 31703 ⟨.arrayGet,3,1257,31702,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31221 z31701 z31702 z31703
  conv =>
    lhs
    simp only [z31221, z31701, z31702, z31703, w1257, input1257 v, input1237 v]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
  rfl

theorem wire31715 {v : Array Nat} (h : Live v) : v[31715]! = wr (pins v) := by
  have w1257 : (raw.graph source).widths[1257]! = 24 :=
    (width _ _ _ (by decide +kernel)).trans (by decide +kernel)
  have z31221 := h.atNode 31221 ⟨.constant,3,7,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31713 := h.atNode 31713 ⟨.extract,3,1255,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31714 := h.atNode 31714 ⟨.sub,3,31221,31713,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31715 := h.atNode 31715 ⟨.arrayGet,3,1257,31714,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31221 z31713 z31714 z31715
  conv =>
    lhs
    simp only [z31221, z31713, z31714, z31715, w1257, input1257 v, input1255 v]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
  rfl

theorem wire31700 {v : Array Nat} (h : Live v) : v[31700]! = (arValid (pins v)).toNat := by
  have z31699 := h.atNode 31699 ⟨.ne,1,1236,1249,4⟩ (by decide +kernel) (by decide) (by decide)
  have z31700 := h.atNode 31700 ⟨.and,1,31217,31699,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31699 z31700
  conv =>
    lhs
    simp only [z31699, z31700, wire31217 h, input1236 v, input1249 v]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
  rfl

theorem wire31711 {v : Array Nat} (h : Live v) : v[31711]! = (awValid (pins v)).toNat := by
  have z31710 := h.atNode 31710 ⟨.ne,1,1237,1256,4⟩ (by decide +kernel) (by decide) (by decide)
  have z31711 := h.atNode 31711 ⟨.and,1,31217,31710,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31710 z31711
  conv =>
    lhs
    simp only [z31710, z31711, wire31217 h, input1237 v, input1256 v]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
  rfl

theorem wire31729 {v : Array Nat} (h : Live v) : v[31729]! = (wValid (pins v)).toNat := by
  have z31728 := h.atNode 31728 ⟨.ne,1,1255,1256,4⟩ (by decide +kernel) (by decide) (by decide)
  have z31729 := h.atNode 31729 ⟨.and,1,31217,31728,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31728 z31729
  conv =>
    lhs
    simp only [z31728, z31729, wire31217 h, input1255 v, input1256 v]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
  rfl

theorem wire31253 {v : Array Nat} (h : Live v) : v[31253]! = (outputs (pins v)).io_resp_tag := by
  have w1253 : (raw.graph source).widths[1253]! = 32 :=
    (width _ _ _ (by decide +kernel)).trans (by decide +kernel)
  have z31221 := h.atNode 31221 ⟨.constant,3,7,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31252 := h.atNode 31252 ⟨.sub,3,31221,31251,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31253 := h.atNode 31253 ⟨.arrayGet,4,1253,31252,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31221 z31252 z31253
  conv =>
    lhs
    simp only [z31221, z31252, z31253, w1253, input1253 v, wire31251 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
  rfl

theorem wire31270 {v : Array Nat} (h : Live v) : v[31270]! = (outputs (pins v)).io_resp_data := by
  have w1243 : (raw.graph source).widths[1243]! = 512 :=
    (width _ _ _ (by decide +kernel)).trans (by decide +kernel)
  have w1245 : (raw.graph source).widths[1245]! = 512 :=
    (width _ _ _ (by decide +kernel)).trans (by decide +kernel)
  have z31259 := h.atNode 31259 ⟨.constant,5,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31260 := h.atNode 31260 ⟨.concat,8,31259,31251,3⟩ (by decide +kernel) (by decide) (by decide)
  have z31261 := h.atNode 31261 ⟨.shru,8,1258,31260,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31262 := h.atNode 31262 ⟨.extract,1,31261,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31263 := h.atNode 31263 ⟨.shru,8,1240,31260,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31264 := h.atNode 31264 ⟨.extract,1,31263,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31265 := h.atNode 31265 ⟨.or,1,31262,31264,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31266 := h.atNode 31266 ⟨.constant,128,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31221 := h.atNode 31221 ⟨.constant,3,7,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31252 := h.atNode 31252 ⟨.sub,3,31221,31251,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31267 := h.atNode 31267 ⟨.arrayGet,64,1243,31252,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31268 := h.atNode 31268 ⟨.arrayGet,64,1245,31252,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31269 := h.atNode 31269 ⟨.concat,128,31267,31268,64⟩ (by decide +kernel) (by decide) (by decide)
  have z31270 := h.atNode 31270 ⟨.mux,128,31265,31266,31269⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31259 z31260 z31261 z31262 z31263 z31264 z31265 z31266 z31221 z31252 z31267 z31268 z31269 z31270
  conv =>
    lhs
    simp only [z31259, z31260, z31261, z31262, z31263, z31264, z31265, z31266, z31221, z31252, z31267, z31268, z31269, z31270, w1243, w1245, input1258 v, wire31251 h, input1240 v, input1243 v, input1245 v]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, packed]
  rfl

theorem wire31264 {v : Array Nat} (h : Live v) : v[31264]! = (outputs (pins v)).io_resp_error := by
  have z31259 := h.atNode 31259 ⟨.constant,5,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31260 := h.atNode 31260 ⟨.concat,8,31259,31251,3⟩ (by decide +kernel) (by decide) (by decide)
  have z31263 := h.atNode 31263 ⟨.shru,8,1240,31260,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31264 := h.atNode 31264 ⟨.extract,1,31263,0,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31259 z31260 z31263 z31264
  conv =>
    lhs
    simp only [z31259, z31260, z31263, z31264, input1240 v, wire31251 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
  rfl

theorem wire31689 {v : Array Nat} (h : Live v) : v[31689]! = (outputs (pins v)).io_ar_bits_addr := by
  have w1252 : (raw.graph source).widths[1252]! = 224 :=
    (width _ _ _ (by decide +kernel)).trans (by decide +kernel)
  have z31681 := h.atNode 31681 ⟨.constant,32,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31221 := h.atNode 31221 ⟨.constant,3,7,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31685 := h.atNode 31685 ⟨.sub,3,31221,31684,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31686 := h.atNode 31686 ⟨.arrayGet,28,1252,31685,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31687 := h.atNode 31687 ⟨.constant,4,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31688 := h.atNode 31688 ⟨.concat,32,31686,31687,4⟩ (by decide +kernel) (by decide) (by decide)
  have z31689 := h.atNode 31689 ⟨.mux,32,34,31681,31688⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31681 z31221 z31685 z31686 z31687 z31688 z31689
  conv =>
    lhs
    simp only [z31681, z31221, z31685, z31686, z31687, z31688, z31689, w1252, input34 h, input1252 v, wire31684 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
  rfl

theorem wire31694 {v : Array Nat} (h : Live v) : v[31694]! = (outputs (pins v)).io_ar_bits_id := by
  have z31687 := h.atNode 31687 ⟨.constant,4,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31692 := h.atNode 31692 ⟨.constant,1,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31693 := h.atNode 31693 ⟨.concat,4,31692,31684,3⟩ (by decide +kernel) (by decide) (by decide)
  have z31694 := h.atNode 31694 ⟨.mux,4,34,31687,31693⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31687 z31692 z31693 z31694
  conv =>
    lhs
    simp only [z31687, z31692, z31693, z31694, input34 h, wire31684 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
  rfl

theorem wire31707 {v : Array Nat} (h : Live v) : v[31707]! = (outputs (pins v)).io_aw_bits_addr := by
  have w1252 : (raw.graph source).widths[1252]! = 224 :=
    (width _ _ _ (by decide +kernel)).trans (by decide +kernel)
  have z31681 := h.atNode 31681 ⟨.constant,32,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31221 := h.atNode 31221 ⟨.constant,3,7,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31704 := h.atNode 31704 ⟨.sub,3,31221,31703,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31705 := h.atNode 31705 ⟨.arrayGet,28,1252,31704,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31687 := h.atNode 31687 ⟨.constant,4,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31706 := h.atNode 31706 ⟨.concat,32,31705,31687,4⟩ (by decide +kernel) (by decide) (by decide)
  have z31707 := h.atNode 31707 ⟨.mux,32,34,31681,31706⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31681 z31221 z31704 z31705 z31687 z31706 z31707
  conv =>
    lhs
    simp only [z31681, z31221, z31704, z31705, z31687, z31706, z31707, w1252, input34 h, input1252 v, wire31703 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
  rfl

theorem wire31709 {v : Array Nat} (h : Live v) : v[31709]! = (outputs (pins v)).io_aw_bits_id := by
  have z31687 := h.atNode 31687 ⟨.constant,4,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31692 := h.atNode 31692 ⟨.constant,1,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31708 := h.atNode 31708 ⟨.concat,4,31692,31703,3⟩ (by decide +kernel) (by decide) (by decide)
  have z31709 := h.atNode 31709 ⟨.mux,4,34,31687,31708⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31687 z31692 z31708 z31709
  conv =>
    lhs
    simp only [z31687, z31692, z31708, z31709, input34 h, wire31703 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
  rfl

theorem wire31721 {v : Array Nat} (h : Live v) : v[31721]! = (outputs (pins v)).io_w_bits_data := by
  have w1247 : (raw.graph source).widths[1247]! = 1024 :=
    (width _ _ _ (by decide +kernel)).trans (by decide +kernel)
  have z31712 := h.atNode 31712 ⟨.constant,64,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31221 := h.atNode 31221 ⟨.constant,3,7,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31716 := h.atNode 31716 ⟨.sub,3,31221,31715,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31717 := h.atNode 31717 ⟨.arrayGet,128,1247,31716,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31718 := h.atNode 31718 ⟨.extract,64,31717,64,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31719 := h.atNode 31719 ⟨.extract,64,31717,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31720 := h.atNode 31720 ⟨.mux,64,1251,31718,31719⟩ (by decide +kernel) (by decide) (by decide)
  have z31721 := h.atNode 31721 ⟨.mux,64,34,31712,31720⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31712 z31221 z31716 z31717 z31718 z31719 z31720 z31721
  conv =>
    lhs
    simp only [z31712, z31221, z31716, z31717, z31718, z31719, z31720, z31721, w1247, input34 h, input1251 h, input1247 v, wire31715 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
  rfl

theorem wire31722 {v : Array Nat} (h : Live v) : v[31722]! = (outputs (pins v)).io_w_bits_last := by
  have z31722 := h.atNode 31722 ⟨.and,1,31217,1251,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31722
  conv =>
    lhs
    simp only [z31722, wire31217 h, input1251 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
  rfl

theorem wire31727 {v : Array Nat} (h : Live v) : v[31727]! = (outputs (pins v)).io_w_bits_strb := by
  have w1246 : (raw.graph source).widths[1246]! = 128 :=
    (width _ _ _ (by decide +kernel)).trans (by decide +kernel)
  have z31222 := h.atNode 31222 ⟨.constant,8,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31221 := h.atNode 31221 ⟨.constant,3,7,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31716 := h.atNode 31716 ⟨.sub,3,31221,31715,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31723 := h.atNode 31723 ⟨.arrayGet,16,1246,31716,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31724 := h.atNode 31724 ⟨.extract,8,31723,8,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31725 := h.atNode 31725 ⟨.extract,8,31723,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31726 := h.atNode 31726 ⟨.mux,8,1251,31724,31725⟩ (by decide +kernel) (by decide) (by decide)
  have z31727 := h.atNode 31727 ⟨.mux,8,34,31222,31726⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31222 z31221 z31716 z31723 z31724 z31725 z31726 z31727
  conv =>
    lhs
    simp only [z31222, z31221, z31716, z31723, z31724, z31725, z31726, z31727, w1246, input34 h, input1251 h, input1246 v, wire31715 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
  rfl

theorem wire86266 {v : Array Nat} (h : Live v) : v[86266]! = b (pins v) := by
  have z86266 := h.atNode 86266 ⟨.extract,3,25,0,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86266
  conv =>
    lhs
    simp only [z86266, input25 v]
  rfl

theorem wire86287 {v : Array Nat} (h : Live v) : v[86287]! = r (pins v) := by
  have z86287 := h.atNode 86287 ⟨.extract,3,29,0,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86287
  conv =>
    lhs
    simp only [z86287, input29 v]
  rfl

theorem wire86285 {v : Array Nat} (h : Live v) : v[86285]! = (matchB (pins v)).toNat := by
  have z31692 := h.atNode 31692 ⟨.constant,1,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86267 := h.atNode 86267 ⟨.concat,4,31692,86266,3⟩ (by decide +kernel) (by decide) (by decide)
  have z86268 := h.atNode 86268 ⟨.eq,1,25,86267,4⟩ (by decide +kernel) (by decide) (by decide)
  have z31259 := h.atNode 31259 ⟨.constant,5,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86269 := h.atNode 86269 ⟨.concat,8,31259,86266,3⟩ (by decide +kernel) (by decide) (by decide)
  have z86270 := h.atNode 86270 ⟨.shru,8,1244,86269,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86271 := h.atNode 86271 ⟨.extract,1,86270,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86281 := h.atNode 86281 ⟨.and,1,86268,86271,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86272 := h.atNode 86272 ⟨.shru,8,1258,86269,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86273 := h.atNode 86273 ⟨.extract,1,86272,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86282 := h.atNode 86282 ⟨.and,1,86281,86273,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86274 := h.atNode 86274 ⟨.shru,8,1235,86269,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86275 := h.atNode 86275 ⟨.extract,1,86274,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86283 := h.atNode 86283 ⟨.and,1,86282,86275,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86276 := h.atNode 86276 ⟨.shru,8,1238,86269,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86277 := h.atNode 86277 ⟨.extract,1,86276,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86284 := h.atNode 86284 ⟨.and,1,86283,86277,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86278 := h.atNode 86278 ⟨.shru,8,1239,86269,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86279 := h.atNode 86279 ⟨.extract,1,86278,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86280 := h.atNode 86280 ⟨.xor,1,86279,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86285 := h.atNode 86285 ⟨.and,1,86284,86280,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31692 z86267 z86268 z31259 z86269 z86270 z86271 z86281 z86272 z86273 z86282 z86274 z86275 z86283 z86276 z86277 z86284 z86278 z86279 z31216 z86280 z86285
  conv =>
    lhs
    simp only [z31692, z86267, z86268, z31259, z86269, z86270, z86271, z86281, z86272, z86273, z86282, z86274, z86275, z86283, z86276, z86277, z86284, z86278, z86279, z31216, z86280, z86285, input25 v, wire86266 h, input1244 v, input1258 v, input1235 v, input1238 v, input1239 v]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, packed]
  rfl

theorem wire86304 {v : Array Nat} (h : Live v) : v[86304]! = (matchR (pins v)).toNat := by
  have z31692 := h.atNode 31692 ⟨.constant,1,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86288 := h.atNode 86288 ⟨.concat,4,31692,86287,3⟩ (by decide +kernel) (by decide) (by decide)
  have z86289 := h.atNode 86289 ⟨.eq,1,29,86288,4⟩ (by decide +kernel) (by decide) (by decide)
  have z31259 := h.atNode 31259 ⟨.constant,5,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86290 := h.atNode 86290 ⟨.concat,8,31259,86287,3⟩ (by decide +kernel) (by decide) (by decide)
  have z86291 := h.atNode 86291 ⟨.shru,8,1244,86290,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86292 := h.atNode 86292 ⟨.extract,1,86291,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86301 := h.atNode 86301 ⟨.and,1,86289,86292,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86293 := h.atNode 86293 ⟨.shru,8,1258,86290,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86294 := h.atNode 86294 ⟨.extract,1,86293,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z31216 := h.atNode 31216 ⟨.constant,1,1,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86295 := h.atNode 86295 ⟨.xor,1,86294,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86302 := h.atNode 86302 ⟨.and,1,86301,86295,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86296 := h.atNode 86296 ⟨.shru,8,1235,86290,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86297 := h.atNode 86297 ⟨.extract,1,86296,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86303 := h.atNode 86303 ⟨.and,1,86302,86297,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86298 := h.atNode 86298 ⟨.shru,8,1239,86290,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86299 := h.atNode 86299 ⟨.extract,1,86298,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86300 := h.atNode 86300 ⟨.xor,1,86299,31216,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86304 := h.atNode 86304 ⟨.and,1,86303,86300,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31692 z86288 z86289 z31259 z86290 z86291 z86292 z86301 z86293 z86294 z31216 z86295 z86302 z86296 z86297 z86303 z86298 z86299 z86300 z86304
  conv =>
    lhs
    simp only [z31692, z86288, z86289, z31259, z86290, z86291, z86292, z86301, z86293, z86294, z31216, z86295, z86302, z86296, z86297, z86303, z86298, z86299, z86300, z86304, input29 v, wire86287 h, input1244 v, input1258 v, input1235 v, input1239 v]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, packed]
  rfl

theorem wire86306 {v : Array Nat} (h : Live v) : v[86306]! = (wFire (pins v)).toNat := by
  have z86306 := h.atNode 86306 ⟨.and,1,31729,33,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86306
  conv =>
    lhs
    simp only [z86306, wire31729 h, input33 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
  rfl

theorem wire86307 {v : Array Nat} (h : Live v) : v[86307]! = (awFire (pins v)).toNat := by
  have z86307 := h.atNode 86307 ⟨.and,1,31711,24,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86307
  conv =>
    lhs
    simp only [z86307, wire31711 h, input24 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
  rfl

theorem wire86308 {v : Array Nat} (h : Live v) : v[86308]! = (arFire (pins v)).toNat := by
  have z86308 := h.atNode 86308 ⟨.and,1,31700,23,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86308
  conv =>
    lhs
    simp only [z86308, wire31700 h, input23 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
  rfl

theorem wire86310 {v : Array Nat} (h : Live v) : v[86310]! = (write (pins v)).toNat := by
  have z86309 := h.atNode 86309 ⟨.constant,16,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86310 := h.atNode 86310 ⟨.ne,1,31392,86309,16⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86309 z86310
  conv =>
    lhs
    simp only [z86309, z86310, input31392 v]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
  rfl

theorem wire86311 {v : Array Nat} (h : Live v) : v[86311]! = (push (pins v)).toNat := by
  have z86311 := h.atNode 86311 ⟨.and,1,31411,31414,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86311
  conv =>
    lhs
    simp only [z86311, input31411 h, wire31414 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero]
  rfl

theorem wire86339 {v : Array Nat} (h : Live v) : v[86339]! = (upper (pins v)).toNat := by
  have z31259 := h.atNode 31259 ⟨.constant,5,0,0,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86290 := h.atNode 86290 ⟨.concat,8,31259,86287,3⟩ (by decide +kernel) (by decide) (by decide)
  have z86338 := h.atNode 86338 ⟨.shru,8,1254,86290,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86339 := h.atNode 86339 ⟨.extract,1,86338,0,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z31259 z86290 z86338 z86339
  conv =>
    lhs
    simp only [z31259, z86290, z86338, z86339, input1254 v, wire86287 h]
  try simp only [inv, band, bor, mux, Nat.zero_mul, Nat.zero_or, Nat.or_zero, packed]
  rfl

theorem wire86340 {v : Array Nat} (h : Live v) : v[86340]! = (malformed (pins v)).toNat := by
  have z86340 := h.atNode 86340 ⟨.ne,1,30,86339,1⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86340
  conv =>
    lhs
    simp only [z86340, input30 v, wire86339 h]
  have arg : (upper (pins v)).toNat = take (pins v .upper) (r (pins v)) := (packed _ _).symm
  rw [arg]
  rfl

theorem wire86341 {v : Array Nat} (h : Live v) : v[86341]! = (bad (pins v)).toNat := by
  have z86337 := h.atNode 86337 ⟨.extract,1,31,1,0⟩ (by decide +kernel) (by decide) (by decide)
  have z86341 := h.atNode 86341 ⟨.or,1,86337,86340,0⟩ (by decide +kernel) (by decide) (by decide)
  simp (disch := decide) only [denote, prior] at z86337 z86341
  conv =>
    lhs
    simp only [z86337, z86341, input31 v, wire86340 h]
  rw [resultBit, bor]
  rfl


end BoomBus
