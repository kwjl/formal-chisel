import SVExpression

/-!
A single-clock flat module of unsigned packed vectors. The ordered internal
namespace is primary inputs, current-state registers, then nets in definition
order. Output drivers and register D inputs can name any of those wires.
Tick samples the outputs and all D inputs from one combinational evaluation,
then updates all registers simultaneously. There is no implicit reset or
initial value. The state supplied to tick is the state before the edge.

The theorems compare structured modules with CIRCTSSA graphs. Rendering is
an executable projection for synthesis and testing; no claim about parsing,
simulation delta cycles, four-state values or external synthesis is made.
-/
namespace CIRCTSSA.SV

structure Net where
  width : Nat
  rhs : Expr

structure Module where
  inputs : Array Nat
  outputs : Array Nat
  state : Array Nat
  nets : Array Net
  drivers : Array Nat
  next : Array Nat

def emit (g : Graph) : Module :=
  let targets := g.yields.toArray
  { inputs := g.inputs, outputs := g.outputs, state := g.state
    nets := g.body.toArray.map (fun o => ⟨o.width, expr g.widths o⟩)
    drivers := targets.extract 0 g.outputs.size
    next := targets.extract g.outputs.size targets.size }

def Module.wires (m : Module) (s u : Array Nat) : Array Nat :=
  m.nets.foldl (fun wires net => wires.push (net.rhs.eval wires)) (u ++ s)

def Module.tick (m : Module) (s u : Array Nat) : Array Nat × Array Nat :=
  let wires := m.wires s u
  (m.drivers.map (fun i => wires[i]!), m.next.map (fun i => wires[i]!))

theorem allWires (g : Graph) (s u : Array Nat) :
    (emit g).wires s u =
      g.body.foldl (fun v o => v.push (denote g.widths v o)) (u ++ s) := by
  simp only [Module.wires, emit, Array.foldl_map, primitive]
  simp only [← Array.foldl_toList,
    List.toList_toArray]

theorem correct (g : Graph) : (emit g).tick = run g := by
  funext s u
  simp only [Module.tick, allWires]
  simp only [List.length_map, emit, Array.map_extract, List.map_toArray,
    Array.size_map, List.size_toArray, run]

def wireName (id : Nat) : String := "n" ++ toString id

def packed (width : Nat) : String :=
  "[" ++ toString (width - 1) ++ ":0] "

-- Requires a legal module identifier and a well-typed graph. References
-- always denote unsigned vectors, even for single-bit part selects.
def Module.render (m : Module) (name : String) : String := Id.run do
  let mut out := "module " ++ name ++ "(input wire clk"
  for w in m.inputs, i in [:m.inputs.size] do
    out := out ++ ",\n  input wire " ++ packed w ++ "i" ++ toString i
  for w in m.outputs, i in [:m.outputs.size] do
    out := out ++ ",\n  output wire " ++ packed w ++ "o" ++ toString i
  out := out ++ ");\n"
  let mut id := 0
  for w in m.inputs do
    out := out ++ "wire " ++ packed w ++ wireName id ++ " = i" ++ toString id ++ ";\n"
    id := id + 1
  for w in m.state do
    out := out ++ "reg " ++ packed w ++ wireName id ++ ";\n"
    id := id + 1
  for net in m.nets do
    out := out ++ "wire " ++ packed net.width ++ wireName id ++ " = " ++
      net.rhs.render wireName ++ ";\n"
    id := id + 1
  for src in m.drivers, i in [:m.drivers.size] do
    out := out ++ "assign o" ++ toString i ++ " = " ++ wireName src ++ ";\n"
  if !m.state.isEmpty then
    out := out ++ "always @(posedge clk) begin\n"
    for src in m.next, i in [:m.next.size] do
      out := out ++ "  " ++ wireName (m.inputs.size + i) ++ " <= " ++ wireName src ++ ";\n"
    out := out ++ "end\n"
  return out ++ "endmodule\n"

end CIRCTSSA.SV
