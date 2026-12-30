import AtomPair
import SailAtomISA
import SailAtomLR

/-! A single prefix of global memory supplies both the read and
write of an AMO. No interleaving point exists between these actions. -/
noncomputable section
namespace SailBridge.AtomOrder
open RVWMO Memory Memory.Scalar LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def state (m : RAM) (es pre : List Event) (s : State) :=
  (pre.map effect).foldl advance (seed s m (footprint (es.map effect)))

/-- Any visible cut is a real read of the Sail byte map. For a
    buffered load use the local view. For an atomic use the global state. -/
theorem view {era m es} (ok : check era m es = true) {pre post : List Event} {e}
    (splitAt : es = pre ++ e :: post) (load : reads e = true) (s : State)
    (init : agrees s m (visible pre e post ++ [sample e])) :
    let t := (visible pre e post).foldl advance s
    read_ram .Read_plain (.Physaddr e.addr) (width e.size) false t =
      .ok (payload e.result e.size,()) t := by
  have h := Buffer.project m s _ _ init
  apply ram
  intro i hi
  have eq := bytes (observed ok splitAt load) rfl i hi
  change byte e.result i = (visible pre e post).foldl update m (e.addr.toNat + i) at eq
  rw [eq]
  exact h _ (List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))

theorem shared {era m es} (ok : check era m es = true) {pre post : List Event} {e}
    (splitAt : es = pre ++ e :: post) (load : reads e = true)
    (ordered : visible pre e post = pre.map effect) (s : State) :
    let t := state m es pre s
    read_ram .Read_plain (.Physaddr e.addr) (width e.size) false t =
      .ok (payload e.result e.size,()) t := by
  have action := view ok splitAt load (seed s m (footprint (es.map effect)))
  rw [ordered] at action
  apply action
  intro x hx
  apply initial
  rw [splitAt]
  simp only [footprint,List.map_append,List.map_cons,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.mem_append] at hx ⊢
  exact hx.imp_right Or.inl

theorem following (m : RAM) (es pre : List Event) (s : State) (e : Event) :
    state m es (pre ++ [e]) s = advance (state m es pre s) (effect e) := by
  simp [state]

theorem writeValue (e : Event) (wr : writes e = true) (s : State) :
    write_ram .Write_plain (.Physaddr e.addr) (width e.size)
      (payload (value e) e.size) () s = .ok true (advance s (effect e)) := by
  simp only [advance,effect,wr,if_true]
  exact Memory.Scalar.write _ _ _ _

theorem amo {era m es} (ok : check era m es = true) {pre post : List Event} {e f}
    (splitAt : es = pre ++ e :: post) (k : e.kind = .amo f) (s : State)
    {rs1 rs2 rd aq rl pb}
    (port : SailAtom.AMOPort (state m es pre s) rs1 rs2 rd e.addr e.operand e.size
      (SailAtom.operation f) aq rl pb) :
    execute_AMO (SailAtom.operation f) aq rl rs2 rs1 (width e.size) rd (state m es pre s) =
      commit rd e.result (state m es (pre ++ [e]) s) := by
  have h := cut ok splitAt
  simp only [valid,Bool.and_eq_true] at h
  have w := h.1.1.1.2
  simp only [well,k,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at w
  have r := shared ok splitAt (by simp [reads,k]) (noForward ok splitAt (by simp [k])) s
  have wr := writeValue e (by simp [writes,k]) (state m es pre s)
  rw [following]
  simp only [value,k,SailAtom.amo] at wr
  have legal := w.2
  change (!(SailAtom.operation f == .AMOCAS)) = true at legal
  simp only [Bool.not_eq_true'] at legal
  rw [SailAtom.executeAMO e.result w.1.1 legal port r wr,w.1.2]

theorem lr {era m es} (ok : check era m es = true) {pre post : List Event} {e}
    (splitAt : es = pre ++ e :: post) (k : e.kind = .lr) (s : State)
    {rs1 rd aq rl}
    (port : SailAtom.LRPort (state m es pre s) rs1 e.addr e.size aq rl) :
    execute_LOADRES aq rl rs1 (width e.size) rd (state m es pre s) =
      commit rd e.result (state m es (pre ++ [e]) s) := by
  have h := cut ok splitAt
  simp only [valid,Bool.and_eq_true] at h
  have w := h.1.1.1.2
  simp only [well,k,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at w
  have r := shared ok splitAt (by simp [reads,k]) (noForward ok splitAt (by simp [k])) s
  rw [SailAtom.executeLR e.result w.1 port r,w.2,following]
  simp [advance,effect,writes,k]

-- In the litmus we can strengthen the general one-way SC guard.
-- The port is parameterized by the reservation computed from the
-- history, independently of the recorded SC result.
theorem sc {era m es} (ok : check era m es = true) {pre post : List Event} {e}
    (splitAt : es = pre ++ e :: post) (k : e.kind = .sc) (s : State)
    (status : e.result = if held e pre.reverse then 0 else 1)
    {rs1 rs2 rd aq rl}
    (port : SailAtom.SCPort (state m es pre s) rs1 rs2 e.addr e.operand e.size aq rl
      (held e pre.reverse)) :
    execute_STORECON aq rl rs2 rs1 (width e.size) rd (state m es pre s) =
      commit rd e.result (state m es (pre ++ [e]) s) := by
  have h := cut ok splitAt
  simp only [valid,Bool.and_eq_true] at h
  have w := h.1.1.1.2
  simp only [well,k,Bool.or_eq_true,beq_iff_eq] at w
  rw [SailAtom.executeSC w port (Memory.Scalar.write _ e.addr e.operand e.size),following]
  cases win : held e pre.reverse <;> simp [win] at status <;>
    simp [status,advance,effect,writes,k,value]

end SailBridge.AtomOrder
