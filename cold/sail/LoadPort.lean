import Load
import Bridge

namespace SailBridge
open NativeSystem.Load LeanRV64D LeanRV64D.Functions

-- The emitted DCache port has already selected a forwarded word. For any
-- aligned read that returns valid data, its actual LDQ tag and data agree
-- with the selected bytes and the generated Sail extension function.
def portBytes (q : Request) (word : BitVec 64) :=
  payload (word >>> (q.addr.extractLsb' 0 3 ++ 0#3)) q.size

theorem boom_port (r : Start) (g : Gate) (v high : BitVec 64)
    (valid : (fullPort r g v high).1 = 1) (load : NativeSystem.Load.read r.q)
    (align : aligned r.q) :
    (fullPort r g v high).2.1 = r.q.ldq ∧
    (fullPort r g v high).2.2 = extend_value (r.q.sign == 0) (portBytes r.q v) := by
  obtain ⟨_,_,_,tag,data⟩ := format_full r g v high valid
  exact ⟨tag, (data load align).trans (extension _ _ _)⟩

-- This step needs no sampled trace. The read hypothesis fixes the value
-- of memory on the Sail side. It leaves translation and freshness open.
theorem boom_execute (r : Start) (g : Gate) (v high : BitVec 64)
    (valid : (fullPort r g v high).1 = 1) (load : NativeSystem.Load.read r.q)
    (align : aligned r.q) (imm : BitVec 12) (src rd : regidx) (pre post : State)
    (mem : vmem_read src (sign_extend (m := 64) imm) (width r.q.size) (.Load .Data)
      false false false pre = .ok (.Ok (portBytes r.q v)) post) :
    execute_LOAD imm src rd (r.q.sign == 0) (width r.q.size) pre =
      commit rd (fullPort r g v high).2.2 post := by
  rw [(boom_port r g v high valid load align).2]
  exact load_ok _ _ _ _ _ _ _ _ mem

end SailBridge

#print axioms SailBridge.boom_port
#print axioms SailBridge.boom_execute
