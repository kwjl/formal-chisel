module
import BoomMemorySourceProof
open CIRCTSSA.MemorySource
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000

def wrong (i : Instance) (key : String) (rhs : Expr) : Instance :=
  { i with wiring := { i.wiring with ports := i.wiring.ports.map (fun p =>
    if p.name == key then {p with arg := rhs} else p) } }

def edited (table : List Instance) (index : Nat) (key : String) (rhs : Expr) :=
  (table[index]?).map (fun i => source (wrong i key rhs))

example : rawHW[21]? = (hw[21]?).map source := by decide +kernel
example : rawHW[21]? = edited hw 21 "W0_en"
    (conj (bit (net "io_write_bits_way_en" 8) 0) (net "io_write_valid" 1)) := by decide +kernel
example : rawHW[21]? ≠ edited hw 21 "W0_en"
    (conj (bit (net "io_write_bits_way_en" 8) 1) (net "io_write_valid" 1)) := by decide +kernel
example : rawRef[21]? ≠ edited firrtl 21 "W0_mask" (lit 2 3) := by decide +kernel
example : rawHW[90]? ≠ edited hw 90 "RW0_wmode" (lit 1 1) := by decide +kernel
example : rawRef[95]? ≠ edited firrtl 95 "RW0_addr" (lit 9 0) := by decide +kernel
end
