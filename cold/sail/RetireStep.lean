import RetireHW
import MixedChecks

noncomputable section
namespace SailBridge.Retirement
open LeanRV64D LeanRV64D.Functions IntegerHW Sequence RetireHW
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

-- Event for a nontrapping, register-only RVFI retirement. An inactive
-- register write and all memory fields are canonicalized to zero.
def event (order : Nat) (pc : Data) (w : Word) (rd : BitVec 5) (v : Data) : RVFI.Event :=
  ⟨order,pc,w,rd,if rd = 0 then 0 else v,0,0,0,0,0⟩

def effect (ev : RVFI.Event) (s : State) :=
  (ext_decode ev.insn >>= execute) s = .ok RETIRE_SUCCESS (install ev.rd ev.value s)

theorem agree (env : Registers.UnitEnv) (w : Word) (ok : Mixed.legal w)
    (m : Machine) (s : State) (state : StateOK m s) (n : Nat) :
    effect (event n m.pc w (d w) (Mixed.alu env w m)) s := by
  have step := (Mixed.step env w ok m s state).2.2
  unfold effect event
  simp only [step]
  by_cases z : d w = 0
  · simp [install,z]
  rw [if_neg z]

def rocketEvent (u : Advance) (p : Side) (e : RocketExtra) (w : Word)
    (m : Machine) (n : Nat) : Option RVFI.Event :=
  let (i,pc,retire,_,we,addr,v) :=
    RetireHW.result u p w e.pc (retireCtrl w 0) (Mixed.alu (.rocketUnit e) w m)
  if retire = 1 then some (event n (pc.signExtend 64) i (if we = 1 then ~~~addr else 0) v)
  else none

-- An accepted, unflushed integer EX instruction, through MEM and WB.
-- No hypothesis on the CSR retirement decision, RF address, data, or
-- write enable. Replay from an unrelated memory return is excluded.
theorem rocket_step (e : RocketExtra) (w : Word) (ok : Mixed.legal w)
    (m : Machine) (s : State) (state : StateOK m s) (n : Nat)
    (u : Advance) (p : Side) (path : clearPath u) (free : ¬collision p)
    (pc : e.pc.signExtend 64 = m.pc) :
    (rocketEvent u p e w m n = none ↔ p.nack ≠ 0) ∧
    ∀ ev, rocketEvent u p e w m n = some ev →
      ev.order = n ∧ ev.pc = m.pc ∧ ev.insn = w ∧ ev.rd = d w ∧ effect ev s := by
  have ctrl : IntegerViews.rocketD w = 5 ∨ IntegerViews.rocketD w = 7 := by
    rw [(Mixed.step (.rocketUnit e) w ok m s state).1]
    unfold Mixed.controls
    split <;> simp
  let v := Mixed.alu (.rocketUnit e) w m
  have hw := result_ok u p w e.pc _ v ctrl path free
  have covered : valid w ∨ validI w ∨ validW w := by
    rcases ok with h | ⟨h,_⟩ | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  unfold rocketEvent
  rw [retireCtrl_ok w 0 covered]
  generalize RetireHW.result u p w e.pc (IntegerViews.rocketD w) v = t at hw ⊢
  obtain ⟨i,a,r,trap,we,addr,data⟩ := t
  obtain ⟨inst,address,retire,_,write⟩ := hw
  subst i a
  by_cases yes : r = 1
  · obtain ⟨en,rd,val⟩ := write yes
    have eq : (if we = 1 then ~~~addr else 0) = d w := by rw [en,rd]; bv_decide
    simp only [yes,if_true,eq,val,pc]
    constructor
    · simp only [retire.mp yes, ne_eq]; simp
    intro ev fired
    cases fired
    exact ⟨rfl,rfl,rfl,rfl,agree (.rocketUnit e) w ok m s state n⟩
  simp only [if_neg yes, ne_eq, mt retire.mpr yes]; simp

-- A retiring uop is identified by its compact ROB metadata. Model all
-- intervening physical writes explicitly, up to the retirement edge.
abbrev Cell := BitVec 7
abbrev RF := Cell → Data
abbrev Port := BitVec 1 × Cell × Data

def update (rf : RF) (p : Port) : RF :=
  fun k => if p.1 = 1 ∧ p.2.1 = k then p.2.2 else rf k

def survives (k : Cell) (ws : List Port) :=
  ∀ w ∈ ws, w.1 = 1 → w.2.1 ≠ k

theorem held (rf : RF) (k : Cell) (ws : List Port) (live : survives k ws) :
    ws.foldl update rf k = rf k := by
  induction ws generalizing rf with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons,ih _ (fun x hx => live x (.tail _ hx))]
    exact if_neg (fun h => live w (.head _) h.1 h.2)

def observed (n : Nat) (pc : Data) (w : Word) (r : Rob) (b : Bypasses)
    (lane : Lane) (rf : RF) : Option RVFI.Event :=
  let (dst,pdst,kind) := destination r.head b lane
  if (slot r lane).2 = 1 ∧ kind = 0 then
    some (event n pc w (dst.extractLsb' 0 5) (rf pdst))
  else none

-- Execution lane and commit lane are independent. Both can be any of
-- the three. Ownership of the physical destination, the surviving
-- uop's instruction/PC and intervening RF writes are trace obligations.
theorem boom_step (e : BoomExtra) (w : Word) (ok : Mixed.legal w)
    (m : Machine) (s : State) (state : StateOK m s) (n : Nat)
    (r : Rob) (b : Bypasses) (lane exec : Lane) (x y z : RetireHW.ALU)
    (rf : RF) (ws : List Port)
    (issued : (select exec x y z).valid = 1)
    (integer : (select exec x y z).kind = 0)
    (port : (select exec x y z).data = Mixed.alu (.boomUnit e) w m)
    (same : (latest r.head b lane).extractLsb' 7 7 = (select exec x y z).dest)
    (reg : (latest r.head b lane).extractLsb' 14 6 = (d w).zeroExtend 6)
    (kind : (latest r.head b lane).extractLsb' 20 2 = 0)
    (live : survives (select exec x y z).dest ws) :
    let now := ws.foldl update (update rf (RetireHW.write x y z exec))
    let out := observed n m.pc w r b lane now
    (out = none ↔ ¬architectural r lane) ∧
    ∀ ev, out = some ev →
      ev.order = n ∧ ev.pc = m.pc ∧ ev.insn = w ∧ ev.rd = d w ∧ effect ev s := by
  obtain ⟨en,idx,value⟩ := writes x y z exec
  have observedData :
      ws.foldl update (update rf (RetireHW.write x y z exec)) (select exec x y z).dest =
        Mixed.alu (.boomUnit e) w m := by
    rw [held _ _ _ live]
    exact (if_pos ⟨en.mpr ⟨issued,integer⟩,idx⟩).trans (value.trans port)
  have addr : ((d w).zeroExtend 6).extractLsb' 0 5 = d w := by bv_decide
  dsimp only [observed]
  rw [fields,reg,same,kind]
  simp only [addr,observedData,and_true]
  by_cases ready : architectural r lane
  · simp only [(slots r lane).2.mpr ready,if_true,ready]
    constructor
    · simp
    intro ev eq
    cases eq
    exact ⟨rfl,rfl,rfl,rfl,agree (.boomUnit e) w ok m s state n⟩
  simp only [if_neg (mt (slots r lane).2.mp ready),ready]; simp

end SailBridge.Retirement
