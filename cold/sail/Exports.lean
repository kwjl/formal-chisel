import BoomALU
import SimBoomALU
import RocketALU
import SimRocketALU

-- The Icarus export preserves initialization and can change lowering.
-- Compare every output for every control word, including word mode.
set_option maxRecDepth 64000
set_option maxHeartbeats 6000000

theorem BoomALU.exports (dw fn rhs lhs) :
    BoomALU.dut dw fn rhs lhs = SimBoomALU.dut dw fn rhs lhs := by
  simp [BoomALU.dut, SimBoomALU.dut]
  all_goals bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem RocketALU.exports (dw fn rhs lhs) :
    RocketALU.dut dw fn rhs lhs = SimRocketALU.dut dw fn rhs lhs := by
  simp [RocketALU.dut, SimRocketALU.dut]
  all_goals bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

#print axioms BoomALU.exports
#print axioms RocketALU.exports
