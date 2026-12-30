import BRMemoryRTL
import BRAXILive

/-! A wired, reset-started infinite run of the generated controller.
AR handshakes. R is permanently absent. Every ready input stays high. -/
noncomputable section
namespace SailBridge.ExternalStall
open NativeSystem AXI AXI.Memory
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000

def blank : State :=
  ⟨false,0,0,0,0,0,0,0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,
    fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,0,0,0,0,0,false,0,0⟩

def idle : Inputs :=
  ⟨true,false,false,0x80002000,0,0,5,true,true,true,false,0,0,true,false,0,0,0,false⟩
def start := {idle with io_valid := true}
def init := step blank {idle with reset := true}
def waiting := step (step init start) idle

def command : Nat → Inputs
  | 0 => start
  | _+1 => idle

def states : Nat → State
  | 0 => init
  | 1 => step init start
  | _+2 => waiting

def port (t : Nat) : Responses.Inputs :=
  ⟨true,false,(command t).io_valid,true,false,(command t).io_valid,0x80002000,0,0,5,
    false,io_resp_tag (states t) (command t),false,0⟩

def respStart := Responses.step ⟨false,false,0,0,fun _ => 0,0⟩ {(port 0) with reset := true}
def mux : Nat → Responses.State
  | 0 => respStart
  | _+1 => Responses.step respStart (port 0)

theorem fixed : step waiting idle = waiting := by rfl

def trace : Trace where
  s := states
  i := command
  mux := mux
  port := port
  init := .reset blank {idle with reset := true} rfl
  stepS := by intro t; match t with
    | 0 | 1 => rfl
    | _+2 => exact fixed.symm
  stepM := by intro t; cases t <;> rfl
  run := by intro t; cases t <;> rfl
  runM := by intro t; rfl
  requestGate := by intro t p; cases t <;> contradiction
  validWire := by intro t; match t with
    | 0 | 1 | _+2 => rfl
  readyWire := by intro t; cases t <;> rfl
  tagWire := by intro t; match t with
    | 0 | 1 | _+2 => rfl

theorem connected : Wiring trace where
  empty := rfl
  mem := fun _ => rfl
  tag := by intro t; cases t <;> rfl
  gated := by intro t p; cases t <;> contradiction
  ready := by intro t; cases t <;> rfl

-- First clock accepts the read. Its only AR transfer occurs on the next.
-- From clock two onward ID zero remains occupied, without any fault or
-- response. Both the response mux and controller participate in the run.
theorem blocked :
    (trace.port 0).valid ∧ (trace.port 0).ready ∧ pushR (trace.s 0) (trace.i 0) ∧
    popR (trace.s 1) (trace.i 1) ∧ io_ar_bits_addr (trace.s 1) (trace.i 1) = 0x80002000 ∧
    (∀ t, (trace.s (t+2)).live = 1 ∧ (trace.s (t+2)).addr_sent = 1 ∧
       (trace.s (t+2)).done = 0 ∧ (trace.s (t+2)).fault = false) ∧
    ∀ t, Responses.resp_valid (trace.mux t) (trace.port t) = false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl,rfl,rfl⟩,by intro t; cases t <;> rfl⟩

theorem impossible :
    ¬ ∀ x : Trace, Wiring x → ∀ t, (x.port t).valid → (x.port t).ready →
       ∃ n > t, Responses.resp_valid (x.mux n) (x.port n) := by
  intro claim
  obtain ⟨n,_,v⟩ := claim trace connected 0 blocked.1 blocked.2.1
  rw [blocked.2.2.2.2.2.2 n] at v
  contradiction

-- Inspect the actual resp_valid bit on the translated RTL, rather than
-- relying solely on the abstract port trace.
def raw (q : State) (i : Inputs) :=
      memoryHW (BitVec.ofBool i.reset) (BitVec.ofBool i.io_valid) i.io_address i.io_wdata
        i.io_wmask i.io_tag (BitVec.ofBool i.io_resp_ready) (BitVec.ofBool i.io_aw_ready)
        (BitVec.ofBool i.io_w_ready) (BitVec.ofBool i.io_b_valid) i.io_b_bits_id
        i.io_b_bits_resp (BitVec.ofBool i.io_ar_ready) (BitVec.ofBool i.io_r_valid)
        i.io_r_bits_id i.io_r_bits_data i.io_r_bits_resp (BitVec.ofBool i.io_r_bits_last)
        (BitVec.ofBool q.fault) q.live q.writing q.addr_sent q.data_sent q.upper q.done q.failed
        q.read_tail q.write_tail q.ar_head q.aw_head q.w_head (BitVec.ofBool q.second)
        q.priority_mask q.held (rows q.tag) (rows q.sector) (rows q.mask)
        (rows q.payload) (rows q.low_data) (rows q.high_data) (rows q.reads) (rows q.writes)

theorem rawValid (q : State) (i : Inputs) :
    (raw q i).2.1 = BitVec.ofBool (io_resp_valid q i) :=
  (memory_step i q 0).2.2.2.2.1

theorem silent (t : Nat) : (raw (trace.s t) (trace.i t)).2.1 = 0 := by
  rw [rawValid,← trace.validWire]
  rfl

end SailBridge.ExternalStall
