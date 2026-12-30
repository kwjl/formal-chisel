import ParallelSail

/-! Synthetic S2 pins, including a negative exact-byte profile test.
No higher-level RTL reachability of these pins is claimed. -/
namespace SailBridge.Parallel.Example
open AtomStage AtomSchedule
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

def tiles : Tiles := fun h => h == 0

def stimulus (offset : BitVec 40) (n : Nat) : Inputs := fun h =>
  ⟨(if h = 0 then 0 else 64) + (if n = 0 then 0 else offset),
    (if n = 0 then 6 else 7),3,1,1,1,0,4,0,0,1,1,0,0,0,1,0,0,0⟩

def counters (off : BitVec 40) : Nat → File
  | 0 => fun _ => AtomCounter.initial
  | n+1 => tick tiles (counters off n) (pins tiles (counters off n) (stimulus off n))

def chip (off : BitVec 40) : Chip where
  harts := 2
  b := tiles
  q := counters off
  i := stimulus off
  arg := fun _ h => if h = 0 then 17 else 42
  probe := fun _ _ => ⟨1,0,0,0,0,0,0,0,0,0⟩
  pending := fun _ _ => false
  reset := fun _ => by change ¬AtomCounter.valid AtomCounter.initial; decide
  clock := fun _ => rfl

theorem together : ((chip 0).issued 2).map AtomOrder.Event.hart = [0,1,0,1] ∧
    ((chip 0).issued 2).map AtomOrder.Event.kind = [.lr,.lr,.sc,.sc] ∧
    ((chip 0).issued 2).map AtomOrder.Event.result = [0,0,0,0] := by decide

theorem correct : AtomOrder.check AtomOrder.Event.rank (fun _ => 0) ((chip 0).issued 2) = true ∧
    image (fun _ => 0) ((chip 0).issued 2) 0 = 17 ∧
    image (fun _ => 0) ((chip 0).issued 2) 64 = 42 := by decide

-- Both controllers compare line tags. Moving SC by one doubleword
-- keeps the success bits, but invalidates the exact-byte witness.
theorem offset : ((chip 8).issued 2).map AtomOrder.success = [false,false,true,true] ∧
    AtomOrder.check AtomOrder.Event.rank (fun _ => 0) ((chip 8).issued 2) = false := by decide

end SailBridge.Parallel.Example
