import PrivateHWNext
import PrivateFIRRTLNext
import PrivateBridge

/- Per-export simulation of the complete private state on all 64 harts.
   Both machines below use flat register arrays, including the unobserved
   state. The reference here is the normalized SSA, not a symbolic bank.
   Inputs and state are clipped to their declared widths at a tile boundary. -/
namespace CIRCTSSA.Feedback
open BoomSoC BoomOutputs Private Private.Ports
open BoomFabric (cache resetIndex ports writeIndex)
set_option maxHeartbeats 3000000
set_option maxRecDepth 96000

structure System where
  tiles : Hart → Bus
  fabric : Bus
  ram : BoomSRAM.Physical

abbrev Tile := Bus → Valuation → Observation × Bus
abbrev Shared := Bus → BitVec 1 → (Nat → Nat) → Bus × Bus

def values (d : Design) (q : Bus) (u : Valuation) (i : Nat) :=
  if i < d.inputs.size then (u (d.named.width i) i).toNat else q.getD (i - d.inputs.size) 0

def tile (d : Design) (t : Private.Circuit) : Tile := fun q u =>
  let f := values d q u
  let a := t (regs d f) (pins d f)
  (PrivateBridge.pack a.1.toList, a.2)

def source (g : Graph) : Shared := fun q rst i =>
  run g (FabricReset.pack g.state (fun j => q.getD j 0))
    (FabricReset.pack g.inputs (FabricReset.drive resetIndex rst i))

def replay (p : Controller) : Shared := fun q rst i =>
  FabricReset.clock (p.getD default) q resetIndex rst i

def launch (t : Tile) (s : System) (i : Input) (h : Hart) :=
  (t (s.tiles h) (reply i.reset #[] h)).1

-- Justify the two combinational evaluations. Every response pin may
-- change between them, but none can affect a tile's current requests.
def Stable (t : Tile) : Prop :=
  ∀ (s : System) (i : Input) (h : Hart) (bus : Bus),
    (t (s.tiles h) (reply i.reset bus h)).1 = launch t s i h

def cycle (t : Tile) (p : Shared) (s : System) (i : Input) (noise : BoomSRAM.Words) :
    Sample × System :=
  let bus := p s.fabric i.reset (drive i (launch t s i) s.ram)
  let a := fun h => t (s.tiles h) (reply i.reset bus.1 h)
  ((ports.map (bus.1[·]!), fun h => (a h).1),
   ⟨fun h => (a h).2, bus.2,
    cache.advance s.ram (decide (i.reset = 1)) bus.1[writeIndex]! noise⟩)

-- Keep the final private register files and all RAM words in the result.
def simulate (t : Tile) (p : Shared) (s : System) (noise : Nat → BoomSRAM.Words) :
    List Input → List Sample × System
  | [] => ([],s)
  | i :: xs =>
    let a := cycle t p s i (noise xs.length)
    let b := simulate t p a.2 noise xs
    (a.1 :: b.1,b.2)

theorem tileEq {d : Design} {rows : FabricReset.Cert.Pages} (ok : Next.Checked d rows) :
    tile d (Next.edge d rows) = tile d (run d.graph) := by
  funext q u
  have s : (regs d (values d q u)).size = d.regs := by simp [regs, start, Design.base]
  have v : (pins d (values d q u)).size = d.inputs.size := by simp [pins, start, Design.base]
  simp only [tile, Next.exact_edge ok s v]

theorem fabricEq {g : Graph} {p : Controller} (ok : lower g = p.getD default) :
    replay p = source g := by
  funext q rst i
  unfold source replay FabricReset.clock
  rw [← ok, compile]
  rfl

theorem stableHW : Stable (tile PrivateHW.tile (Next.edge PrivateHW.tile PrivateHW.rows)) := by
  rw [tileEq PrivateHW.drivers]
  intro q i h bus
  change PrivateBridge.pack (observed PrivateHW.tile (values PrivateHW.tile (q.tiles h)
    (reply i.reset bus h))) = PrivateBridge.pack (observed PrivateHW.tile
    (values PrivateHW.tile (q.tiles h) (reply i.reset #[] h)))
  rw [PrivateHW.outputs, PrivateHW.outputs]
  rfl

theorem stableRef :
    Stable (tile PrivateFIRRTL.tile (Next.edge PrivateFIRRTL.tile PrivateFIRRTL.rows)) := by
  rw [tileEq PrivateFIRRTL.drivers]
  intro q i h bus
  change PrivateBridge.pack (observed PrivateFIRRTL.tile (values PrivateFIRRTL.tile (q.tiles h)
    (reply i.reset bus h))) = PrivateBridge.pack (observed PrivateFIRRTL.tile
    (values PrivateFIRRTL.tile (q.tiles h) (reply i.reset #[] h)))
  rw [PrivateFIRRTL.outputs, PrivateFIRRTL.outputs]
  rfl

theorem hw64 :
    simulate (tile PrivateHW.tile (Next.edge PrivateHW.tile PrivateHW.rows)) (replay BoomFabric.hw) =
    simulate (tile PrivateHW.tile (run PrivateHW.tile.graph))
      (source (BoomFabric.raw.graph BoomFabric.source)) := by
  rw [tileEq PrivateHW.drivers, fabricEq (p := BoomFabric.hw) BoomFabric.links.1.1]

theorem firrtl64 :
    simulate (tile PrivateFIRRTL.tile (Next.edge PrivateFIRRTL.tile PrivateFIRRTL.rows))
        (replay BoomFabric.firrtl) =
    simulate (tile PrivateFIRRTL.tile (run PrivateFIRRTL.tile.graph))
      (source (BoomFabric.rawRef.graph BoomFabric.reference)) := by
  rw [tileEq PrivateFIRRTL.drivers, ← BoomFabric.programs,
    fabricEq (p := BoomFabric.hw) BoomFabric.links.2.1]

end CIRCTSSA.Feedback
