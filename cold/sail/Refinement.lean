import Bridge
import Exports
import RVFIOrder

-- Each specialization is universally quantified over Sail register indices.
-- The generated instruction body still performs the architectural actions.
namespace BoomALU
def sail_add := SailBridge.add alu add_ok
def sail_sub := SailBridge.sub alu sub_ok
def sail_addi := SailBridge.addi alu add_ok
def sail_xor := SailBridge.xor alu xor_ok
def sail_or := SailBridge.bor alu or_ok
def sail_and := SailBridge.band alu and_ok
end BoomALU

namespace RocketALU
def sail_add := SailBridge.add alu add_ok
def sail_sub := SailBridge.sub alu sub_ok
def sail_addi := SailBridge.addi alu add_ok
def sail_xor := SailBridge.xor alu xor_ok
def sail_or := SailBridge.bor alu or_ok
def sail_and := SailBridge.band alu and_ok
end RocketALU

#print axioms BoomALU.sail_add
#print axioms RocketALU.sail_add
#print axioms RVFIOrder.ordered
