import RobReach

/-! Compact ROB metadata at retirement. The linked RAM has 32 words of
90 bits with three independent 30-bit writes. It is not reset. -/
noncomputable section
namespace SailBridge.RobReach
open RetireHW WindowRTL RobReachViews
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

structure Meta where
  fencei : Bit
  ftq : Row
  ld : Bit
  st : Bit
  kind : BitVec 2
  dst : BitVec 6
  phys : Index
  stale : Index

abbrev Slice := BitVec 30
abbrev Line := BitVec 90
abbrev RAM := Row → Line

def compact (x : Meta) : Slice :=
  x.fencei ++ x.ftq ++ x.ld ++ x.st ++ x.kind ++ x.dst ++ x.phys ++ x.stale

def bus (d : Trio Meta) : Line :=
  let a := d .first
  let b := d .second
  let c := d .third
  payload a.fencei a.ftq a.ld a.st a.kind a.dst a.phys a.stale
    b.fencei b.ftq b.ld b.st b.kind b.dst b.phys b.stale
    c.fencei c.ftq c.ld c.st c.kind c.dst c.phys c.stale

def field (v : Line) (j : Lane) : Slice :=
  select j (v.extractLsb' 0 30) (v.extractLsb' 30 30) (v.extractLsb' 60 30)

theorem fieldBus (d : Trio Meta) (j : Lane) :
    field (bus d) j = compact (d j) := by
  cases j <;> dsimp only [field,select,bus,payload,compact,Bit,Row,Index] <;>
    bv_decide -structures -enums

structure RecentStages where
  front : Recent
  delay : Recent
  back : Recent

def forwardEdge (t : Row) (e : Bit) (x : Meta) (prev : Recent) : RecentStages :=
  let (r,s,u,v,w,y,a,b,c) := forward t e x.fencei x.ftq x.ld x.st x.kind x.dst x.phys x.stale
    prev.row prev.live prev.payload
  ⟨⟨r,s,u⟩,⟨v,w,y⟩,⟨a,b,c⟩⟩

theorem capture (t : Row) (e : Bit) (x : Meta) (prev : Recent) :
    forwardEdge t e x prev = ⟨⟨t,e,compact x⟩,⟨t,e,compact x⟩,prev⟩ := by
  rfl

structure File where
  rows : RAM
  en : Bit
  addr : Row
  recent : Trio RecentStages

-- CIRCT packs Memory[0:31] with logical address 0 at hardware index 31.
def word (q : File) (r : Row) (j : Lane) := field (q.rows (31-r)) j

def clock (q : File) (rd wr : Row) (re we : Bit) (mask : BitVec 3) (d : Trio Meta) :=
  sram rd re wr we (bus d) mask q.rows q.en q.addr

def store (q : File) (o : Out) (e : Trio Bit) (d : Trio Meta) (tail : Row) :=
  let (_,rows,en,addr) := clock q o.rd o.wr o.ren o.wen o.mask d
  File.mk rows en addr (fun j => forwardEdge tail (e j) (d j) (q.recent j).delay)

def read (q : File) : Line := (sram 0 0 0 0 0 0 q.rows q.en q.addr).1

theorem async (q : File) (o : Out) (d : Trio Meta) (high : q.en = 1) :
    (clock q o.rd o.wr o.ren o.wen o.mask d).1 = read q ∧
    read q = q.rows (31-q.addr) := by
  simp [clock,read,sram,high]

def issue (e : Trio Bit) (tail : Row) (j : Lane) (r : Row) := e j = 1 ∧ tail = r

private theorem storeBus (q : File) (rd wr : Row) (e : Trio Bit) (d : Trio Meta)
    (j : Lane) (r : Row) :
    field ((clock q rd wr 1 1 (packetBits e) d).2.1 (31-r)) j =
      if e j = 1 ∧ wr = r then field (bus d) j else word q r j := by
  have app (b : Bool) (f g : RAM) (x : Row) :
      (bif b then f else g) x = (bif b then f x else g x) := by cases b <;> rfl
  by_cases eq : wr = r
  · subst wr
    cases j <;> simp only [clock,sram,field,packetBits,word,select,Row,Bit,and_true] <;> simp only [app] <;>
      bv_decide -structures -enums -fixedInt -andFlattening -embeddedConstraintSubst
  · cases j <;> simp only [clock,sram,field,packetBits,word,select,Row,Bit] <;> simp only [app] <;>
    bv_decide -structures -enums -fixedInt -andFlattening -embeddedConstraintSubst

def wired (o : Out) (t : Row) (e : Trio Bit) :=
  o.ren = 1 ∧ o.wr = t ∧ o.wen = 1 ∧ o.mask = packetBits e

theorem stored (q : File) (o : Out) (e : Trio Bit) (d : Trio Meta) (t : Row) (busOK : wired o t e)
    (j : Lane) (r : Row) :
    (issue e t j r → word (store q o e d t) r j = compact (d j)) ∧
    (¬issue e t j r → word (store q o e d t) r j = word q r j) := by
  obtain ⟨re,wr,we,m⟩ := busOK
  change (issue e t j r → field ((clock q o.rd o.wr o.ren o.wen o.mask d).2.1 (31-r)) j = _) ∧
    (¬issue e t j r → field ((clock q o.rd o.wr o.ren o.wen o.mask d).2.1 (31-r)) j = _)
  rw [re,wr,we,m,storeBus,fieldBus]
  unfold issue
  exact ⟨fun h => if_pos h,fun h => if_neg h⟩


def visible (q : File) : Bypasses :=
  let front := fun j => (q.recent j).front
  let back := fun j => (q.recent j).back
  ⟨front .first,front .second,front .third,back .first,back .second,back .third,read q⟩

def override (u : Recent) (h : Row) (other : Slice) :=
  if u.row = h ∧ u.live = 1 then u.payload else other

theorem visibleEq (q : File) (h : Row) (j : Lane) :
    latest h (visible q) j = override (q.recent j).front h
      (override (q.recent j).back h (field (read q) j)) := by
  cases j <;> rfl

def delayed (q : File) :=
  ∀ (j : Lane) (r : Row), let x := (q.recent j).delay
                          x.row = r → x.live = 1 → x.payload = word q r j

theorem delayOK (q : File) (o : Out) (e : Trio Bit) (d : Trio Meta) (t : Row) (link : wired o t e) :
    delayed (store q o e d t) := by
  intro j r
  change (forwardEdge t (e j) (d j) (q.recent j).delay).delay.row = r → _
  simp only [store,capture]
  intro pos live
  exact ((stored q o e d t link j r).1 ⟨live,pos⟩).symm

theorem readPort (q : File) (o : Out) (e : Trio Bit) (d : Trio Meta) (t : Row)
    (link : wired o t e) (correct : o.rd = o.head) (j : Lane) :
    let q' := store q o e d t
    field (read q') j = word q' o.head j := by
  let q' := store q o e d t
  have en : q'.en = 1 := link.1
  change field (read q') j = word q' o.head j
  rw [(async q' o d en).2]
  have same : q'.addr = o.head := correct
  rw [same]
  rfl

-- The front and back bypass stages agree with the selected RAM word
-- on every reachable live read, including two consecutive writes to
-- the same physical slot. No initial RAM or bypass values are fixed.
theorem latestWrite (q : File) (o : Out) (e : Trio Bit) (d : Trio Meta) (t : Row)
    (link : wired o t e) (correct : o.rd = o.head) (prev : delayed q) (j : Lane) :
    let q' := store q o e d t
    latest o.head (visible q') j = word q' o.head j := by
  let q' := store q o e d t
  change latest o.head (visible q') j = word q' o.head j
  rw [visibleEq]
  have ports : q'.recent j = ⟨⟨t,e j,compact (d j)⟩,⟨t,e j,compact (d j)⟩,(q.recent j).delay⟩ :=
    capture ..
  rw [ports]
  have mem : field (read q') j = word q' o.head j := readPort q o e d t link correct j
  rw [mem]
  simp only [override]
  split
  · rename_i hit
    exact ((stored q o e d t link j o.head).1 ⟨hit.2,hit.1⟩).symm
  · rename_i miss
    split
    · rename_i prevHit
      have no : ¬issue e t j o.head := fun x => miss ⟨x.2,x.1⟩
      exact (prev j o.head prevHit.1 prevHit.2).trans ((stored q o e d t link j o.head).2 no).symm
    · rfl

end SailBridge.RobReach
