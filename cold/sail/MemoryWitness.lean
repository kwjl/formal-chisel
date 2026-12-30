import MemoryTrace

/-! Two concrete schedules on each hardware projection. A speculative
read is invalidated by SD. LD reuses the tag after sampling either the
forwarded value or the drained RAM. Neither input value is fixed. -/
noncomputable section
namespace SailBridge.InFlight.Witness
open Sequence RVFI LeanRV64D
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def image : Image := [0x0020b023,0x0000b183]

def machine (a old d : Data) : Machine :=
  ⟨0x80000000, fun i => if i = 1 then a else if i = 2 then d else 0, fun _ => old⟩

def sd (a d : Data) : Event := ⟨0,0x80000000,0x0020b023,0,0,a,0,255,0,d⟩
def ld (a d : Data) : Event := ⟨1,0x80000004,0x0000b183,3,d,a,255,0,d,0⟩

def initialCore (a old d : Data) := start (machine a old d) (· ∈ [index a])
def stale (a old d : Data) := sample (initialCore a old d) 7 (index a)
def pending (a old d : Data) := after (stale a old d) (sd a d)
def fresh (a old d : Data) := sample (pending a old d) 7 (index a)

def drained (a old d : Data) : Core :=
  {pending a old d with
    q := ⟨StoreBuffer.put (StoreBuffer.pack (sd a d)) (machine a old d).mem,[]⟩}

def ready (a old d : Data) := sample (drained a old d) 7 (index a)
def finish (a old d : Data) := after (ready a old d) (ld a d)

theorem store (boom : Bool) (a old d : Data)
    (fits : a < 0x4000000000) (align : a.extractLsb' 0 3 = 0) :
    Emit boom (stale a old d) (sd a d) := by
  let u := stale a old d
  let w : BitVec 32 := 0x0020b023
  have enc : w &&& 0x707f = 0x3023 := by decide
  have base : MemHW.baseVal (view u) w = a := by
    rw [MemHW.baseVal, show w.extractLsb' 15 5 = 1 by decide]
    rfl
  have addr : MemHW.storeAddr (view u) w = a := by
    simp only [MemHW.storeAddr,base,show MemHW.sdOff w = 0 by decide]
    simp
  have lo := base.symm ▸ fits
  have hi := addr.symm ▸ fits
  have ok := addr.symm ▸ align
  have h := Emit.store (boom := boom) (u := u) w enc lo hi ok
  rw [MemHW.storeForm _ _ _ _ enc lo hi ok,addr,show w.extractLsb' 20 5 = 2 by decide] at h
  exact h

theorem bypass (a old d : Data) (align : a.extractLsb' 0 3 = 0) :
    StoreBuffer.read (pending a old d).q (index a) = d := by
  change StoreBuffer.put (StoreBuffer.pack (sd a d)) (machine a old d).mem (index a) = d
  simp only [StoreBuffer.put,StoreBuffer.pack,sd,ne_eq,not_true_eq_false,if_false,
    machine,lane,align,Event.size,RVFI.extend]
  change (old &&& ~~~((-1#64) <<< (0#6))) ||| (d <<< (0#6)) = d
  simp

theorem samples (a old d : Data) (align : a.extractLsb' 0 3 = 0) :
    (stale a old d).table 7 = some (index a,old) ∧
    (pending a old d).table 7 = none ∧
    (pending a old d).q.backing (index a) = old ∧
    (fresh a old d).table 7 = some (index a,d) ∧
    (drained a old d).q.backing (index a) = d ∧
    (ready a old d).table 7 = some (index a,d) := by
  have forward := bypass a old d align
  have invalid : (pending a old d).table 7 = none := by
    change invalidate (sd a d) (stale a old d).table 7 = none
    have before : (stale a old d).table 7 = some (index a,old) := rfl
    simp [invalidate,before,sd]
  exact ⟨rfl,invalid,rfl,congrArg (fun x => some (index a,x)) forward,
    forward,congrArg (fun x => some (index a,x)) forward⟩

theorem drain (a old d : Data) : Quiet (pending a old d) (drained a old d) :=
  Quiet.drain _ _ (StoreBuffer.Drain.pick (machine a old d).mem [] []
    (StoreBuffer.pack (sd a d)) (by simp))

theorem drainSample (a old d : Data) : Quiet (fresh a old d) (ready a old d) :=
  Quiet.drain _ _ (StoreBuffer.Drain.pick (machine a old d).mem [] []
    (StoreBuffer.pack (sd a d)) (by simp))

theorem readyPC (a old d : Data) : (ready a old d).pc = 0x80000004 := by
  change (advance (view (stale a old d)) (sd a d)).pc = _
  rw [advance]
  simp only [effect,sd,MemHW.decodeStore 0x0020b023 (by decide),predict]
  decide

theorem load (boom : Bool) (a old d : Data)
    (fits : a < 0x4000000000) (align : a.extractLsb' 0 3 = 0) :
    Emit boom (ready a old d) (ld a d) := by
  let u := ready a old d
  let w : BitVec 32 := 0x0000b183
  have enc : w &&& 0x707f = 0x3003 := by decide
  have base : MemHW.baseVal (view u) w = a := by
    rw [MemHW.baseVal, show w.extractLsb' 15 5 = 1 by decide]
    rfl
  have addr : MemHW.loadAddr (view u) w = a := by
    simp only [MemHW.loadAddr,base,show MemHW.ldOff w = 0 by decide]
    simp
  have lo := base.symm ▸ fits
  have hi := addr.symm ▸ fits
  have ok := addr.symm ▸ align
  have known : u.known (index (MemHW.loadAddr (view u) w)) := by
    rw [addr]
    exact .inl (.head _)
  have hit : u.table 7 = some (index (MemHW.loadAddr (view u) w),d) := by
    rw [addr]; exact (samples a old d align).2.2.2.2.2
  have h := Emit.load (boom := boom) (u := u) w 7 d enc lo hi ok known hit
  rw [MemHW.loadForm _ _ _ _ _ enc lo hi ok,addr,
    show w.extractLsb' 7 5 = 3 by decide,
    show (view u).pc = 0x80000004 by exact readyPC a old d] at h
  exact h

def via (forward : Bool) (a old d : Data) :=
  if forward then fresh a old d else drained a old d

theorem routes (forward : Bool) (a old d : Data) :
    Quiet (pending a old d) (via forward a old d) ∧
      Quiet (via forward a old d) (ready a old d) := by
  cases forward
  · exact ⟨drain a old d,.read _ 7 (index a)⟩
  · exact ⟨.read _ 7 (index a),drainSample a old d⟩

theorem path (boom forward : Bool) (a old d : Data)
    (fits : a < 0x4000000000) (align : a.extractLsb' 0 3 = 0) :
    Path boom image (initialCore a old d) [sd a d] (via forward a old d) ∧
    Path boom image (via forward a old d) [ld a d] (finish a old d) ∧
    Path boom image (initialCore a old d) [sd a d, ld a d] (finish a old d) := by
  have last : Path boom image (ready a old d) [ld a d] (finish a old d) :=
    .event (load boom a old d fits align) (by rw [readyPC]; change lookup image 0x80000004 = some 0x0000b183; decide)
      (.stop _)
  obtain ⟨before,afterDrain⟩ := routes forward a old d
  have word : lookup image (stale a old d).pc = some (sd a d).insn := by
    change lookup image 0x80000000 = some 0x0020b023
    decide
  have emit := store boom a old d fits align
  have first := Quiet.read (initialCore a old d) 7 (index a)
  exact ⟨.idle first (.event emit word (.idle before (.stop _))),
    .idle afterDrain last, .idle first (.event emit word (.idle before (.idle afterDrain last)))⟩

theorem decoded : DecodedImage image := by sail_image image

theorem sail (boom : Bool) {alu : ALU} (unit : Correct alu) (a old d : Data)
    (fits : a < 0x4000000000) (align : a.extractLsb' 0 3 = 0)
    (s : State) (ok : StateOK (machine a old d) s) :
    let m := machine a old d
    let t := Memory.seed s m [index a]
    let events := [sd a d, ld a d]
    mapped image m t events →
      ∃ z, run image 2 t = .ok () z ∧ Execution alu image m t events z ∧
      readX 3 z = some d ∧
      LeanRV64D.Functions.read_ram .Read_plain (.Physaddr a) 8 false z = .ok (d,()) z := by
  intro m t events flat
  obtain ⟨init,ram,known⟩ := Memory.seed_ok s m [index a] ok
  have p := (path boom boom a old d fits align).2.2
  obtain ⟨_,_,_,z,runOK,history,last,coherent,full⟩ :=
    InFlight.simulate unit decoded p init ram known (initial m _) flat
  have key : (finish a old d).known (index a) := .inl (.inl (.head _))
  have aligned : Sequence.aligned a 3 = true := by rw [Sequence.aligned,align]; decide
  have read := Memory.get_word coherent (full _ key) aligned
  have actual : (view (finish a old d)).mem (index a) = d := bypass _ _ _ align
  rw [actual] at read
  exact ⟨z,runOK,history,last.regs 3,read⟩

end SailBridge.InFlight.Witness
