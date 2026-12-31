import Std

/- Concrete synchronous replay of a complete CIRCT transition.

   Wire numbers start with inputs, then the current register and array
   values, then the instructions in topological order. The result vector
   lists all outputs followed by all next states. All reads on an edge see
   the old state. The compiler supplies the flat ordered port ABI.

   The symbolic tile proof uses BitVec terms. This interpreter also
   supports reset analysis and the shared SoC controller proof. -/
namespace RTLReplay

structure Op where
  kind : Nat
  width : Nat
  a : Nat
  b : Nat
  c : Nat
  deriving Inhabited

structure Program where
  inputs : Array Nat
  outputs : Array Nat
  state : Array Nat
  ops : Array Op
  results : Array Nat
  widths : Array Nat
  deriving Inhabited

private def numbers (s : String) : Option (Array Nat) := do
  let mut ns := #[]
  let mut x := 0
  let mut digits := false
  for ch in s.toUTF8 do
    if ch >= 48 && ch <= 57 then
      x := x * 10 + (ch.toNat - 48)
      digits := true
    else if ch == 32 || ch == 10 then
      if digits then ns := ns.push x
      digits := false
      x := 0
    else failure
  if digits then ns := ns.push x
  return ns

-- Return zero for a forward reference. All real widths must be positive.
private def valid (ws : Array Nat) (op : Op) : Bool :=
  let ⟨k,w,a,b,c⟩ := op
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := ws.getD c 0
  w != 0 && match k with
  | 0 => a < 2^w
  | 1 | 2 | 3 | 4 | 5 | 6 => x == w && y == w
  | 7 | 8 | 9 => x == w && y != 0
  | 10 => x != 0 && y != 0 && x + y == w && y == c
  | 11 => x == 1 && y == w && z == w
  | 12 => b + w <= x
  | 13 => x == b && b != 0 && w % b == 0
  | 14 | 15 | 16 | 17 | 18 | 19 => x == c && y == c && c != 0 && w == 1
  | 20 => x != 0 && w == 1
  | 21 => x != 0 && x % w == 0 && y != 0
  | 22 => x == w && y != 0 && z != 0 && w % z == 0
  | 23 => x == w
  | _ => false

def decode (ins outs : Array Nat) (registers code : String) : Option Program := do
  let state ← numbers registers
  let [body, endIds] := code.splitOn "outputs\n" | none
  let operands ← numbers body
  let results ← numbers endIds
  guard (operands.size % 5 == 0 && results.size == outs.size + state.size)
  let mut widths := ins ++ state
  guard (!widths.contains 0 && !outs.contains 0)
  let mut ops := Array.emptyWithCapacity (operands.size / 5)
  for i in [:operands.size / 5] do
    let j := 5 * i
    let op : Op := ⟨operands[j]!, operands[j+1]!, operands[j+2]!, operands[j+3]!, operands[j+4]!⟩
    guard (valid widths op)
    ops := ops.push op
    widths := widths.push op.width
  guard (results.map (widths.getD · 0) == outs ++ state)
  return ⟨ins, outs, state, ops, results, widths⟩

private def narrow (x w : Nat) : Nat := x &&& (2^w - 1)
private def sign (x w : Nat) : Bool := x.testBit (w - 1)

-- Widths and operand bounds are checked once by decode. Keep values
-- unboxed when possible. In particular, a mux never copies a wide RAM.
def eval (ws values : Array Nat) (op : Op) : Nat := Id.run do
  let ⟨k,w,a,b,c⟩ := op
  if k == 0 then return a
  let x := values[a]!
  match k with
  | 11 => return if x == 0 then values[c]! else values[b]!
  | 12 => return narrow (x >>> b) w
  | 13 => return x * ((2^w - 1) / (2^b - 1))
  | 20 =>
    let mut v := x
    let mut shift := 1
    for _ in [:ws[a]!.log2 + 1] do
      v := v ^^^ (v >>> shift)
      shift := shift * 2
    return v % 2
  | 23 => return x
  | _ => pure ()
  let y := values[b]!
  match k with
  | 1 => return x &&& y
  | 2 => return x ||| y
  | 3 => return x ^^^ y
  | 4 => return narrow (x + y) w
  | 5 => return if x >= y then x - y else 2^w + x - y
  | 6 => return narrow (x * y) w
  | 7 => return if y >= w then 0 else narrow (x <<< y) w
  | 8 => return if y >= w then 0 else x >>> y
  | 9 =>
    let n := min w y
    return if sign x w then (x >>> n) ||| (2^w - 2^(w-n)) else x >>> n
  | 10 => return (x <<< c) ||| y
  | 14 => return (x == y).toNat
  | 15 => return (x != y).toNat
  | 16 => return decide (x < y) |>.toNat
  | 17 => return decide (x <= y) |>.toNat
  | 18 => return if sign x c != sign y c then (sign x c).toNat else (decide (x < y)).toNat
  | 19 => return if sign x c != sign y c then (sign x c).toNat else (decide (x <= y)).toNat
  | 21 => return if y * w >= ws[a]! then 0 else narrow (x >>> (y * w)) w
  | 22 =>
    let width := ws[c]!
    let lo := y * width
    if lo >= w then return x
    let old := narrow (x >>> lo) width
    return x ^^^ ((old ^^^ values[c]!) <<< lo)
  | _ => return 0

def fits (widths data : Array Nat) : Bool := Id.run do
  if widths.size != data.size then return false
  for w in widths, d in data do
    if d >= 2^w then return false
  return true

def step (p : Program) (s u : Array Nat) : Array Nat × Array Nat := Id.run do
  let mut v := Array.emptyWithCapacity p.widths.size
  v := v ++ u ++ s
  for op in p.ops do
    let value := eval p.widths v op
    v := v.push value
  let result := p.results.map (v[·]!)
  return (result.extract 0 p.outputs.size, result.extract p.outputs.size result.size)

def simulate (p : Program) (init : Array Nat) (inputs : Array (Array Nat)) :
    Option (Array (Array Nat)) := do
  guard (fits p.state init)
  let mut state := init
  let mut trace := #[]
  for u in inputs do
    guard (fits p.inputs u)
    let (pins, successor) := step p state u
    state := successor
    trace := trace.push pins
  return trace
end RTLReplay
