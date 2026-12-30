import RocketFresh
import PipeRTL

/-! From a scalar cache read through sync data and metadata sampling,
S2 way selection, arbiter delivery and physical register write. -/
noncomputable section
namespace SailBridge.RocketFresh
open RocketFreshViews
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

abbrev Addr := BitVec 40
abbrev Index := BitVec 6
abbrev TagRow := BitVec 88
abbrev Entry := BitVec 22
abbrev Tag := BitVec 20

structure Meta where
  row : Index
  valid : Half
  wr : Half
  mem : Index → TagRow

structure Access where
  row : Index
  valid : Half
  wr : Half
  ways : BitVec 4
  entry : TagRow

def tagStep (s : Meta) (u : Access) : TagRow × Meta :=
  let (v,a,b,c,m) := tags u.row u.valid u.wr u.entry u.ways s.row s.valid s.wr s.mem
  (v,⟨a,b,c,m⟩)

def entry (v : TagRow) (w : Way) : Entry :=
  if w = 0 then v.extractLsb' 0 22 else if w = 1 then v.extractLsb' 22 22 else
    if w = 2 then v.extractLsb' 44 22 else v.extractLsb' 66 22

def metadata (s : Meta) (r : Index) (w : Way) := entry (s.mem (63#6-r)) w

private theorem selectApply {α β : Type} (b : Bool) (f g : α → β) (x : α) :
    (bif b then f else g) x = (bif b then f x else g x) := by cases b <;> rfl

def tagWrite (r : Index) (w : Way) (old : Entry) (u : Access) :=
  if u.valid = 1 ∧ u.wr = 1 ∧ u.row = r ∧ enables u.ways w = true then entry u.entry w else old

theorem tagUpdate (s : Meta) (u : Access) (r : Index) (w : Way) :
    metadata (tagStep s u).2 r w = tagWrite r w (metadata s r w) u := by
  by_cases eq : r = u.row
  · subst r
    simp only [metadata,entry,tagStep,tags,tagWrite,enables,selectApply,beq_self_eq_true,Bool.cond_true]
    bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst
  · simp only [metadata,entry,tagStep,tags,tagWrite,enables,selectApply]
    bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

def tagRun (s : Meta) (xs : List Access) := xs.foldl (fun x u => (tagStep x u).2) s

theorem tagHistory (s : Meta) (xs : List Access) (r : Index) (w : Way) :
    metadata (tagRun s xs) r w = xs.foldl (tagWrite r w) (metadata s r w) := by
  induction xs generalizing s with
  | nil => rfl
  | cons u xs ih =>
    change metadata (tagRun (tagStep s u).2 xs) r w = _
    rw [ih,tagUpdate]; rfl

def matchWord (e : Entry) (t : Tag) := e.extractLsb' 20 2 ≠ 0 ∧ e.extractLsb' 0 20 = t

theorem matchWay (t : Tag) (m : TagRow) (w : Way) :
    enables (tagMatches t m) w = true ↔ matchWord (entry m w) t := by
  dsimp only [enables,tagMatches,matchWord,entry]
  bv_decide

def half (a : Addr) := a.extractLsb' 3 1
def halves (a : Addr) := 1#2 <<< half a
def sample (a : Addr) (d : Beat) : Request := ⟨1,a.extractLsb' 0 12,0,d,halves a,255,15⟩

theorem readPins (a : Addr) (d : Beat) :
    let p := port (sample a d) (half a)
    p.addr = a.extractLsb' 4 8 ∧ p.enable = 1 ∧ p.wr = 0 := by
  dsimp only [port,sample,halves,half,pins]
  bv_decide

def readOut (s : Cache) (h : Half) (later : Request) :=
  (tick (s h) (port later h)).1

theorem sampled (s : Cache) (a : Addr) (d : Beat) (later : Request) :
    readOut (step s (sample a d)) (half a) later = (s (half a)).mem (255 - a.extractLsb' 4 8) := by
  let h := half a
  let p := port (sample a d) h
  have path (b : Bank) (x y : Port) (en : x.enable = 1) (rd : x.wr = 0) :
      (tick (tick b x).2 y).1 = b.mem (255-x.addr) := by
    rcases x with ⟨r,v,c,z,m⟩
    dsimp only at en rd
    subst v c
    have z0 : (0 : Half).getLsbD 0 = false := rfl
    have z1 : (1 : Half).getLsbD 0 = true := rfl
    simp only [tick,data,z0,z1,Bool.and_false,Bool.true_and,Bool.false_or,Bool.cond_false]
    rfl
  have ok := readPins a d
  exact (path (s h) p (port later h) ok.2.1 ok.2.2).trans
    (congrArg (fun addr => (s h).mem (255 - addr)) ok.1)

def tagRead (a : Addr) : Access := ⟨a.extractLsb' 6 6,1,0,0,0⟩
def observe (s : Meta) (a : Addr) (later : Access) :=
  (tagStep (tagStep s (tagRead a)).2 later).1

theorem sampledTag (s : Meta) (a : Addr) (later : Access) :
    observe s a later = s.mem (63#6 - a.extractLsb' 6 6) := by
  have z0 : (0 : Half).getLsbD 0 = false := rfl
  have z1 : (1 : Half).getLsbD 0 = true := rfl
  simp only [observe,tagRead,tagStep,tags,z0,z1,Bool.and_false,Bool.true_and,Bool.false_or,Bool.cond_false]
  rfl

def one (w : Way) : BitVec 4 := 1#4 <<< w

def Unique (s : Meta) (xs : List Access) (a : Addr) (w : Way) :=
  let r := a.extractLsb' 6 6
  ∀ v, matchWord (xs.foldl (tagWrite r v) (metadata s r v)) (a.extractLsb' 12 20) ↔ w = v

theorem chosen (s : Meta) (xs : List Access) (a : Addr) (w : Way) (later : Access)
    (unique : Unique s xs a w) :
    tagMatches (a.extractLsb' 12 20) (observe (tagRun s xs) a later) = one w := by
  rw [sampledTag]
  have matchesAll (v : Way) :
      enables (tagMatches (a.extractLsb' 12 20) ((tagRun s xs).mem (63#6 - a.extractLsb' 6 6))) v = true ↔ w = v := by
    rw [matchWay]
    have h := unique v
    rw [← tagHistory] at h
    exact h
  have h0 := matchesAll 0
  have h1 := matchesAll 1
  have h2 := matchesAll 2
  have h3 := matchesAll 3
  generalize tagMatches _ _ = mask at *
  dsimp only [one,enables,Way] at *
  bv_decide

structure S1 where
  ways : BitVec 4
  accepted : Half
  uncached : Half
  dword : Beat
  uncachedAddr : Addr
  oldLow : Word
  oldHigh : Word
  opcode : BitVec 3
  source : Half
  signed : Half
  count : BitVec 7
  reserved : BitVec 34

def respond (i : S1) (a : Addr) (hits : BitVec 4) (lo hi : Bus) :=
  let (x,y) := selectData lo hi hits 0 i.ways i.accepted i.uncached i.dword i.uncachedAddr
    1 1 (halves a) i.oldLow i.oldHigh i.opcode i.source
  formatLoad 0 a 3 i.signed i.count i.reserved x y

def byteAt (d : Word) (l : Lane) : Byte := (d >>> (l ++ 0#3)).extractLsb' 0 8

theorem routed (i : S1) (a : Addr) (w : Way) (lo hi : Bus) (l : Lane)
    (cached : i.accepted &&& i.uncached = 0) (aligned : a.extractLsb' 0 3 = 0) :
    byteAt (respond i a (one w) lo hi) l =
      atByte (if half a = 0 then lo else hi) (w ++ l) := by
  dsimp only [byteAt,respond,one,selectData,halves,half,formatLoad,atByte,Half,Way,Lane,Addr,Bus,Byte,Word] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

structure History where
  cache : Cache
  requests : List Request
  initialTags : Meta
  changes : List Access
  fill : Beat
  next : Request
  nextMeta : Access
  select : S1

def result (p : History) (a : Addr) :=
  let s := step (p.requests.foldl step p.cache) (sample a p.fill)
  let tags := observe (tagRun p.initialTags p.changes) a p.nextMeta
  respond p.select a (tagMatches (a.extractLsb' 12 20) tags) (readOut s 0 p.next) (readOut s 1 p.next)

def cell (a : Addr) (w : Way) (l : Lane) : Cell := ⟨a.extractLsb' 4 8,w,half a,l⟩

theorem fresh (p : History) (a : Addr) (w : Way) (l : Lane)
    (unique : Unique p.initialTags p.changes a w)
    (cached : p.select.accepted &&& p.select.uncached = 0) (aligned : a.extractLsb' 0 3 = 0) :
    byteAt (result p a) l = latest (cell a w l) p.requests (pick p.cache (cell a w l)) := by
  rw [← history]
  dsimp only [result]
  rw [chosen _ _ _ _ _ unique, routed _ _ _ _ _ _ cached aligned]
  have select (s : Cache) :
      (if half a = 0 then readOut s 0 p.next else readOut s 1 p.next) = readOut s (half a) p.next := by
    have h : half a = 0 ∨ half a = 1 := by generalize half a = x; bv_decide
    rcases h with h|h <;> rw [h] <;> rfl
  rw [select,sampled]
  rfl

-- Arbitration inputs at the store buffer, refill, writeback and CPU ports.
structure Inputs where
  store : Request
  refill : Request
  releaseValid : Half
  releaseAddr : BitVec 12
  metaRead : Half
  metaWrite : Half
  valid : Half
  addr : Addr
  cmd : BitVec 5
  oldRead : Half
  oldMask : BitVec 2

def dispatch (p : Inputs) :=
  let s := p.store
  let f := p.refill
  let (en,a,m,d,b,k,w,read,mask) := arbitrate s.valid s.wr s.addr s.words s.ways s.mask s.payload
    f.valid f.wr f.addr p.releaseValid p.releaseAddr p.metaRead p.metaWrite f.ways f.payload
    p.valid p.addr p.cmd p.oldRead p.oldMask
  (Request.mk en a m d b k w,read,mask)

theorem priority (p : Inputs) :
    (p.store.valid = 1 → (dispatch p).1 = p.store) ∧
    (p.store.valid = 0 → p.refill.valid = 1 →
      (dispatch p).1 = {p.refill with words := 3,mask := 255}) ∧
    (p.store.valid = 0 → p.refill.valid = 0 → p.releaseValid = 0 →
      p.metaRead = 1 → p.metaWrite = 0 → p.valid = 1 → p.cmd = 0 →
      dispatch p = (sample p.addr p.refill.payload,1,halves p.addr)) := by
  rcases p with ⟨⟨_,_,_,_,_,_,_⟩,⟨_,_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_⟩
  simp only [dispatch,arbitrate,Request.mk.injEq,Prod.mk.injEq,sample,halves,half,Half,Beat,Byte]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

-- Unlike the history theorem, this result is independent of every byte
-- of the initial SRAM. The last producer can be a refill or a masked store.
theorem lastWriter (p : History) (a : Addr) (w : Way) (l : Lane)
    (unique : Unique p.initialTags p.changes a w)
    (cached : p.select.accepted &&& p.select.uncached = 0) (aligned : a.extractLsb' 0 3 = 0)
    (xs ys : List Request) (u : Request)
    (split : p.requests = xs ++ u :: ys) (writer : writes u (cell a w l) = true)
    (later : ∀ v ∈ ys, writes v (cell a w l) = false) :
    byteAt (result p a) l = sent u (cell a w l) := by
  rw [fresh p a w l unique cached aligned,← history,split]
  exact overwritten _ _ _ _ _ writer later

open PipeRTL in
theorem writeback (p : History) (a : Addr) (way : Way) (l : Lane)
    (unique : Unique p.initialTags p.changes a way)
    (cached : p.select.accepted &&& p.select.uncached = 0) (aligned : a.extractLsb' 0 3 = 0)
    (f : Front) (m : Middle) (w score : W) (stale : D) (hit : B)
    (fire : (launch f w 0 3).1 = 1)
    (live : m.kill = 0) (normal : m.grant &&& m.grantData = 0)
    (retired : (run f m w 0 hit score (result p a) stale).1 = 1) :
    let pin := run f m w 0 hit score (result p a) stale
    let k := cell a way l
    let rd := w.extractLsb' 7 5
    pin.2.1 = BitVec.ofBool (rd != 0) ∧ pin.2.2.1 = ~~~rd ∧
      byteAt pin.2.2.2.1 l = latest k p.requests (pick p.cache k) := by
  have gate := (retryOnMiss f m w 0 hit score (result p a) stale (.inl rfl) fire live normal).1
  rw [retired] at gate
  have clear : hit = 1 ∧ m.nack = 0 := by bv_decide -structures -fixedInt -enums
  rw [clear.1,hitLoad _ _ _ _ _ _ fire live normal clear.2]
  exact ⟨rfl,rfl,fresh p a way l unique cached aligned⟩

end SailBridge.RocketFresh
