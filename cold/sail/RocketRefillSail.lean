import RocketRefillTrace
import LastStore

/-! A checked prefix supplies the backing memory for a new cache miss.
Its instructions can include any number of overlapping stores. No RVFI
fields of the *new* load beyond the instruction are used. -/
noncomputable section
namespace SailBridge.RocketRefill
open RocketFresh Sequence LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

def physical (a : Addr) := a.zeroExtend 64
def source (a : Addr) (k : Sector) (h : Half) : Word :=
  (addr a k).zeroExtend 64 + (h ++ 0#3).zeroExtend 64

def response (m : Machine) (a : Addr) (k : Sector) : Beat :=
  m.mem (index (source a k 1)) ++ m.mem (index (source a k 0))

theorem address (a : Addr) (lo : a.extractLsb' 32 8 = 0) (aligned : a.extractLsb' 0 3 = 0) :
    source a (chosen a) (half a) = physical a := by
  unfold source physical RocketFresh.half chosen
  rw [location]
  bv_decide -structures -enums

theorem sectorByte (m : Machine) (a : Addr) (k : Sector) (l : Lane) :
    selectByte (response m a k) a l =
      byteAt (m.mem (index (source a k (half a)))) l := by
  have casesH : half a = 0 ∨ half a = 1 := by bv_decide -structures -enums
  unfold response
  rcases casesH with h|h <;> rw [h]
  · exact (port (m.mem (index (source a k 0))) (m.mem (index (source a k 1))) a l).1 h
  · exact (port (m.mem (index (source a k 0))) (m.mem (index (source a k 1))) a l).2 h

variable {a : Addr} {w : Way}

def value (m : Machine) (b : Burst a w) (p : Inspect) :=
  result (build b (response m a) p) a

-- The one cold snapshot used for all four sectors may be nonzero.
theorem refill (m : Machine) (b : Burst a w) (p : Inspect)
    (absent : miss p.initial a p.previous) (normal : p.select.accepted &&& p.select.uncached = 0)
    (lo : a.extractLsb' 32 8 = 0) (aligned : a.extractLsb' 0 3 = 0) :
    value m b p = m.mem (index (physical a)) := by
  apply ext
  intro l
  exact (delivered b (response m a) p l absent normal aligned).trans
    ((sectorByte m a (chosen a) l).trans
      (congrArg (fun x => byteAt (m.mem (index x)) l) (address a lo aligned)))

-- Track all eight words so the actual generated read_ram for each
-- half-sector is justified before the requester selects its own word.
def keys (a : Addr) (es : List RVFI.Event) :=
  List.flatMap (fun k => [index (source a k 0),index (source a k 1)]) [0,1,2,3] ++
  Memory.Scalar.keysOf es

theorem included (a : Addr) (es : List RVFI.Event) (k : Sector) (h : Half) :
    index (source a k h) ∈ keys a es := by
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  have k4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by bv_decide -enums
  have h2 : h = 0 ∨ h = 1 := by bv_decide -enums
  refine ⟨k, by simpa using k4,?_⟩
  rcases h2 with rfl|rfl <;> simp

def Backed (m : Machine) (s : State) (a : Addr) :=
  ∀ k h, read_ram .Read_plain (.Physaddr (source a k h)) 8 false s =
    .ok (m.mem (index (source a k h)),()) s

theorem backed (m : Machine) (s : State) (a : Addr) (es : List RVFI.Event)
    (ok : Memory.Scalar.Matches (keys a es) m s) : Backed m s a := by
  intro k h
  have align : Sequence.aligned (source a k h) 3 = true := by
    unfold Sequence.aligned source
    rw [location]
    bv_decide -structures -enums
  apply Memory.read_word
  intro i hi
  rw [← (Memory.base_ok _ align).2]
  exact ok _ (included a es k h) i hi

-- Physical readback and generated execute_LOAD agree with the port data.
theorem execute (m : Machine) (s : State) (b : Burst a w) (p : Inspect)
    (absent : miss p.initial a p.previous) (normal : p.select.accepted &&& p.select.uncached = 0)
    (lo : a.extractLsb' 32 8 = 0) (aligned : a.extractLsb' 0 3 = 0)
    (ram : Backed m s a) (e : RVFI.Event)
    (ok : StateOK m s) (status : s.regs.get? .mstatus = some 0)
    (ea : x m e + (immediate e).signExtend 64 = physical a) (route : Memory.AddrRead s (physical a)) :
    execute_LOAD (immediate e) (SailBridge.base e) (dest e) false 8 s =
      .ok RETIRE_SUCCESS (install (e.insn.extractLsb' 7 5) (value m b p) s) := by
  have read := ram (chosen a) (half a)
  rw [address a lo aligned,← refill m b p absent normal lo aligned] at read
  have virtual := Memory.flatRead s m ok status e (by rw [ea]; exact route)
  rw [ea] at virtual
  have load := load_ok (immediate e) (SailBridge.base e) (dest e) 3 false
    (value m b p) s s (virtual _ s read)
  have extEq (v : Word) : extend_value false (v : BitVec (8 * width 3)) = v := by
    have h := extension v 3 false
    rw [Memory.payload_full] at h
    exact h.symm
  erw [extEq] at load
  exact load.trans (commit_eq _ _ _)

theorem lastWriter (es : List RVFI.Event) (b : Burst a w) (p : Inspect)
    (check : checks reset es = true)
    (absent : miss p.initial a p.previous) (normal : p.select.accepted &&& p.select.uncached = 0)
    (lo : a.extractLsb' 32 8 = 0) (aligned : a.extractLsb' 0 3 = 0) (i : Nat) (hi : i < 8) :
    Memory.byte (value (es.foldl advance reset) b p) i =
      Memory.Scalar.latest es (index (physical a)) i := by
  rw [refill _ b p absent normal lo aligned,Memory.Scalar.lastLane _ _ _ hi _ check]
  unfold Memory.Scalar.latest
  cases Memory.Scalar.lastStore es (index (physical a)) i with
  | some _ => rfl
  | none => simp [Memory.byte,reset]

-- Unlike a checked load, the extra miss has no expected value premise.
-- Its data is obtained by responding to the eight physical reads from
-- the single Sail state reached at the end of the prefix.
theorem fromHistory {alu : ALU} {prog : Image} (unit : Correct alu) (image : DecodedImage prog)
    (es : List RVFI.Event) (s : State) (ok : StateOK reset s)
    (fetch : fetched prog es = true) (check : checks reset es = true)
    (b : Burst a w) (p : Inspect)
    (absent : miss p.initial a p.previous) (normal : p.select.accepted &&& p.select.uncached = 0)
    (lo : a.extractLsb' 32 8 = 0) (aligned : a.extractLsb' 0 3 = 0)
    (route : Memory.Scalar.routed prog (Memory.seed s reset (keys a es)) es) :
    let start := Memory.seed s reset (keys a es)
    let m := es.foldl advance reset
    let d := value m b p
    ∃ z, Execution alu prog reset start es z ∧ Sequence.run prog es.length start = .ok () z ∧
      StateOK m z ∧ Backed m z a ∧
      (∀ i, i < 8 → Memory.byte d i = Memory.Scalar.latest es (index (physical a)) i) ∧
      ∀ e, z.regs.get? .mstatus = some 0 → x m e + (immediate e).signExtend 64 = physical a →
        Memory.AddrRead z (physical a) →
        execute_LOAD (immediate e) (SailBridge.base e) (dest e) false 8 z =
          .ok RETIRE_SUCCESS (install (e.insn.extractLsb' 7 5) d z) := by
  intro start m d
  have known : ∀ e ∈ es, index e.addr ∈ keys a es := by
    intro e he
    apply List.mem_append_right
    exact List.mem_map_of_mem he
  obtain ⟨init,bytes⟩ := Memory.Scalar.initial (keys a es) s reset ok
  obtain ⟨z,exec,run,after,coherent⟩ :=
    Memory.Scalar.execute unit image init bytes known fetch check route
  have mem := backed m z a es coherent
  refine ⟨z,exec,run,after,mem,lastWriter es b p check absent normal lo aligned,?_⟩
  intro e status ea mapped
  exact execute m z b p absent normal lo aligned mem e after status ea mapped

-- The DCache result is the data passed into the translated RocketTile
-- response arbiter. WB retirement forces the hit and excludes a nack.
theorem writeback (es : List RVFI.Event) (check : checks reset es = true)
    (b : Burst a w) (p : Inspect) (absent : miss p.initial a p.previous)
    (normal : p.select.accepted &&& p.select.uncached = 0)
    (lo : a.extractLsb' 32 8 = 0) (aligned : a.extractLsb' 0 3 = 0)
    (f : PipeRTL.Front) (mid : PipeRTL.Middle) (insn score : BitVec 32) (stale : Word) (hit : Half)
    (valid : (PipeRTL.launch f insn 0 3).1 = 1) (live : mid.kill = 0)
    (cached : mid.grant &&& mid.grantData = 0)
    (retire : (PipeRTL.run f mid insn 0 hit score (value (es.foldl advance reset) b p) stale).1 = 1) :
    let pin := PipeRTL.run f mid insn 0 hit score (value (es.foldl advance reset) b p) stale
    let rd := insn.extractLsb' 7 5
    pin.2.1 = BitVec.ofBool (rd != 0) ∧ pin.2.2.1 = ~~~rd ∧
    ∀ i, i < 8 → Memory.byte pin.2.2.2.1 i = Memory.Scalar.latest es (index (physical a)) i := by
  let d := value (es.foldl advance reset) b p
  have gate := (PipeRTL.retryOnMiss f mid insn 0 hit score d stale (.inl rfl) valid live cached).1
  rw [retire] at gate
  have clear : hit = 1 ∧ mid.nack = 0 := by bv_decide -structures -enums -fixedInt
  rw [clear.1,PipeRTL.hitLoad f mid insn score d stale valid live cached clear.2]
  exact ⟨rfl,rfl,lastWriter es b p check absent normal lo aligned⟩

end SailBridge.RocketRefill
