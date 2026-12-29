import PacketLoop
import BoomALU
import RocketALU

/-! Per-product specializations and negative checks for the three-lane
    rank-to-ISA composition. The state machine here is the ADD/BNE loop. -/
noncomputable section
namespace SailBridge.Sequence
open RVFI Lanes

-- BOOM presents all three ROB architectural valid bits. Rocket drives
-- lane zero and ties the two high bits low.
def boomPackets := @PacketLoop.any_masks BoomALU.alu
  ⟨BoomALU.add_ok, BoomALU.sub_ok, BoomALU.xor_ok, BoomALU.or_ok, BoomALU.and_ok⟩

def rocketPackets (q : Loop.Counter) (valid : List Bool) :=
  @PacketLoop.any_masks RocketALU.alu
    ⟨RocketALU.add_ok, RocketALU.sub_ok, RocketALU.xor_ok, RocketALU.or_ok, RocketALU.and_ok⟩
    q (PacketLoop.singleLane valid)

-- Ignore the inactive middle payload. Check the two live orders on
-- opposite sides of wrap and reject both a skipped and a duplicate rank.
private def slotValue (n : Nat) : Event := ⟨n,0,0,0,0,0,0,0,0,0⟩
private def sparse (n : Nat) : Packet :=
  ⟨0b101, slotValue (2^64-1), slotValue 42, slotValue n⟩

example : Tapped (-1) (sparse 0) 1 := by unfold Tapped; decide
example : ¬Tapped (-1) (sparse 1) 1 := by unfold Tapped; decide
example : ¬Tapped (-1) (sparse (2^64-1)) 1 := by unfold Tapped; decide
example : ¬Tapped (-1) (sparse 0) 2 := by unfold Tapped; decide

private def wrap : Loop.Counter := ⟨false, -1, 2^64 - 2⟩
example : (linearize (PacketLoop.packets BoomALU.alu wrap [0b001,0,0b101,0b111])).map Event.order =
    [2^64 - 2, 2^64 - 1, 0, 1, 2, 3] := by decide
example : (linearize (PacketLoop.packets RocketALU.alu wrap
    (PacketLoop.singleLane [false,true,false,true,true]))).map Event.order =
    [2^64 - 2, 2^64 - 1, 0] := by decide

end SailBridge.Sequence
