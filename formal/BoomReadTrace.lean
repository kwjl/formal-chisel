import BoomReadSV

/- Two-state pre-edge reads. Physical outputs consult payload and valid
   arrays independently. Logical reads use only a zero-cleared image.
   Registered ports use the *old* enable, address and direction. -/
namespace CIRCTSSA.MemorySource.ReadSV
open BoomSRAM (Bytes join Physical Words Pair Read)
open BoomSRAM.Bytes (dec)
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

def clear (b : Bank) (f : Nets) := (lookup b "fcClear").eval f == 1

def incoming (b : Bank) (k : Style) (f : Nets) (j : Nat) : Sample :=
  let id := if k == .shared then ("RW0" : Bytes) else join ["R", dec j]
  let get := fun name => (lookup b (join [id,name])).eval f
  ⟨get "_addr", get "_en" == 1, k == .shared && get "_wmode" == 1⟩

def advance (b : Bank) (k : Style) (f : Nets) : Sample :=
  if k == .immediate then ⟨0,false,false⟩ else capture (clear b f) (incoming b k f 0)

def query (b : Bank) (k : Style) (old : Sample) (f : Nets) (j : Nat) : Sample :=
  match k with
  | .immediate => incoming b k f j
  | .registered => {old with mode := false}
  | .shared => old

def drive (b : Bank) (old : Sample) (f : Nets) : BoomSRAM.Signals :=
  ⟨fun name =>
    if name == "_RW0_ren_d0 & ~_RW0_rmode_d0" then old.en && !old.mode
    else if name == "_R0_en_d0" then old.en else (lookup b name).eval f == 1,
   fun name =>
    if name == "_RW0_raddr_d0" || name == "_R0_addr_d0" then old.addr
    else (lookup b name).eval f, fun _ => 0⟩

def addresses (m : BoomSRAM.Bank) (a : Read) (j : Nat) : Prop :=
  ∀ (b : Bank) (old : Sample) (f : Nets),
    let s := query b (style m) old f j
    (drive b old f).address a.addr = s.addr ∧
    (drive b old f).guardVal a.enable = (s.en && !s.mode)

def distinct (m : BoomSRAM.Bank) (a : Read) :=
  style m != .immediate ||
  (a.addr != "_RW0_raddr_d0" && a.addr != "_R0_addr_d0" &&
   a.enable != "_RW0_ren_d0 & ~_RW0_rmode_d0" && a.enable != "_R0_en_d0")

theorem pins (m : BoomSRAM.Bank) (a : Read) (j : Nat)
    (good : readOK (style m) a j = true) (sep : distinct m a = true) :
    addresses m a j := by
  intro b old f
  cases h : style m with
  | immediate =>
    simp only [h, readOK, Bool.and_eq_true, beq_iff_eq] at good
    simp [h, distinct, show (Style.immediate != Style.immediate) = false from rfl, show (Style.immediate == Style.immediate) = true from rfl] at sep
    obtain ⟨⟨⟨p,q⟩,r⟩,s⟩ := sep
    simp [drive, query, incoming, show (Style.immediate == Style.shared) = false from rfl, good.2, good.1.2, p, q, r, s]
  | registered =>
    simp [h, readOK] at good
    simp [drive, query, good.2, good.1.2]
  | shared =>
    simp [h, readOK] at good
    simp [drive, query, good.2, good.1.2]

def result (m : BoomSRAM.Bank) (q : Words) (s : Sample) (n : Nat) :=
  if (s.en && !s.mode) && decide (s.addr < m.depth) then
    q s.addr (n / m.bits) (n % m.bits)
  else false

theorem read (b : Bank) (m : BoomSRAM.Bank) (a : Read) (j : Nat) (h : addresses m a j)
    (p : Physical) (old : Sample) (f : Nets) (n : Nat) :
    BoomSRAM.sramRead m p (drive b old f) a n =
      result m (BoomSRAM.image p) (query b (style m) old f j) n := by
  rw [BoomSRAM.outputs, BoomSRAM.clearRead, (h b old f).1, (h b old f).2]
  rfl

abbrev Responses := List (Nat → Bool)

def rtl (b : Bank) (m : BoomSRAM.Bank) :
    Sample → Physical → List Nets → List Responses × Sample × Physical
  | old,p,[] => ([],old,p)
  | old,p,f::fs =>
    let out := m.reads.map (BoomSRAM.sramRead m p (drive b old f))
    let (trace,last,ram) := rtl b m (advance b (style m) f)
      (BoomSRAM.sramStep m (signals b m f) p) fs
    (out::trace,last,ram)

def model (b : Bank) (m : BoomSRAM.Bank) :
    Sample → Words → List Nets → List Responses × Sample × Words
  | old,q,[] => ([],old,q)
  | old,q,f::fs =>
    let out := m.reads.zipIdx.map fun (_,j) => result m q (query b (style m) old f j)
    let (trace,last,ram) := model b m (advance b (style m) f)
      (BoomSRAM.clearStep m (signals b m f) q) fs
    (out::trace,last,ram)

def visible (x : List Responses × Sample × Physical) := (x.1,x.2.1,BoomSRAM.image x.2.2)
def Valid (m : BoomSRAM.Bank) := ∀ r ∈ m.reads.zipIdx, addresses m r.1 r.2

theorem simulate (b : Bank) (m : BoomSRAM.Bank) (ok : Valid m)
    (old : Sample) (p : Physical) (fs : List Nets) :
    visible (rtl b m old p fs) = model b m old (BoomSRAM.image p) fs := by
  induction fs generalizing old p with
  | nil => rfl
  | cons f fs ih =>
    have outs : m.reads.map (BoomSRAM.sramRead m p (drive b old f)) =
        m.reads.zipIdx.map (fun r => result m (BoomSRAM.image p) (query b (style m) old f r.2)) := by
      conv => lhs; rw [← List.zipIdx_map_fst 0 m.reads, List.map_map]
      apply List.map_congr_left
      intro r hr
      exact funext (read b m r.1 r.2 (ok r hr) p old f)
    have step := ih (advance b (style m) f) (BoomSRAM.sramStep m (signals b m f) p)
    rw [BoomSRAM.successor] at step
    simp only [rtl, model, outs, ← step, visible]

def complete (pairs : List Pair) : Prop := ∀ p ∈ pairs, p.Matches ∧ Valid p.bank ∧
  ∀ (b : Bank) (old : Sample) (q : Physical) (fs : List Nets),
    visible (rtl b p.bank old q fs) = model b p.bank old (BoomSRAM.image q) fs

theorem allPorts (pairs : List Pair) (text : pairs.all Pair.check = true)
    (grammar : pairs.all recognized = true)
    (sep : pairs.all (fun p => p.bank.reads.all (distinct p.bank)) = true) : complete pairs := by
  intro p hp
  have good := List.all_eq_true.mp grammar p hp
  have names := List.all_eq_true.mp sep p hp
  have h : Valid p.bank := by
    simp only [recognized, Bool.and_eq_true] at good
    intro r hr
    apply pins _ _ _ (List.all_eq_true.mp good.2 r hr)
    apply List.all_eq_true.mp names
    have : r.1 ∈ p.bank.reads.zipIdx.map Prod.fst := List.mem_map_of_mem hr
    simpa using this
  exact ⟨BoomSRAM.matches_of_check p (List.all_eq_true.mp text p hp), h, fun b => simulate b p.bank h⟩

def Certified : Prop := rawNative = BoomSRAM.hw.map Pair.sramSV ∧
  rawReference = BoomSRAM.firrtl.map Pair.sramSV ∧
  complete BoomSRAM.hw ∧ complete BoomSRAM.firrtl

theorem checked : Certified :=
  ⟨nativeBytes, referenceBytes, allPorts _ BoomSRAM.hwBytes nativePipes (by decide +kernel),
    allPorts _ BoomSRAM.firrtlBytes referencePipes (by decide +kernel)⟩
end
end CIRCTSSA.MemorySource.ReadSV
