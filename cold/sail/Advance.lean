import ConnectedTrace
import AdvanceViews

/-! The five-entry fetch queue and instruction buffer. All occupancy,
data movement, bypass and flush equations are from the linked product. -/
namespace SailBridge.Advance
open IntegerHW RetireHW Reach
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

@[ext] structure Packet where
  pc : PC
  word : Word
  taken : Bit
  idx : Bit
  replay : Bit

structure Queue where
  v0 : Bit
  v1 : Bit
  v2 : Bit
  v3 : Bit
  v4 : Bit
  p0 : Packet
  p1 : Packet
  p2 : Packet
  p3 : Packet
  p4 : Packet

structure Response where
  valid : Bit
  data : Packet

structure Port where
  ready : Bit
  mask : BitVec 5
  out : Response
  next : Queue

def transfer (q : Queue) (rst pop : Bit) (inlet : Response) : Port :=
  let p := inlet.data
  let (ready,mask,valid,pc,w,t,i,r,v0,v1,v2,v3,v4,
       a0,b0,c0,d0,e0,a1,b1,c1,d1,e1,a2,b2,c2,d2,e2,a3,b3,c3,d3,e3,a4,b4,c4,d4,e4) :=
    AdvanceViews.queue q.v0 q.v1 q.v2 q.v3 q.v4
      q.p0.pc q.p0.word q.p0.taken q.p0.idx q.p0.replay
      q.p1.pc q.p1.word q.p1.taken q.p1.idx q.p1.replay
      q.p2.pc q.p2.word q.p2.taken q.p2.idx q.p2.replay
      q.p3.pc q.p3.word q.p3.taken q.p3.idx q.p3.replay
      q.p4.pc q.p4.word q.p4.taken q.p4.idx q.p4.replay
      rst pop inlet.valid p.pc p.word p.taken p.idx p.replay
  ⟨ready,mask,⟨valid,pc,w,t,i,r⟩,⟨v0,v1,v2,v3,v4,
    ⟨a0,b0,c0,d0,e0⟩,⟨a1,b1,c1,d1,e1⟩,⟨a2,b2,c2,d2,e2⟩,⟨a3,b3,c3,d3,e3⟩,⟨a4,b4,c4,d4,e4⟩⟩⟩

def mask (q : Queue) := q.v4 ++ q.v3 ++ q.v2 ++ q.v1 ++ q.v0

def present (q : Queue) (p : Response) : Response :=
  if q.v0 = 1 then ⟨1,q.p0⟩ else p

theorem head (q : Queue) (rst pop : Bit) (inlet : Response) :
    let z := transfer q rst pop inlet
    z.ready = ~~~q.v4 ∧ z.mask = mask q ∧ z.out = present q inlet := by
  cases inlet with
  | mk v p =>
    simp only [transfer,AdvanceViews.queue,mask,present]
    split <;> simp only [Response.mk.injEq,Packet.ext_iff,Bit] <;>
      bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

def packed (q : Queue) :=
  (q.v4 = 1 → q.v3 = 1) ∧ (q.v3 = 1 → q.v2 = 1) ∧ (q.v2 = 1 → q.v1 = 1) ∧
  (q.v1 = 1 → q.v0 = 1)

def empty (q : Queue) := q.v0 = 0 ∧ q.v1 = 0 ∧ q.v2 = 0 ∧ q.v3 = 0 ∧ q.v4 = 0

theorem flush (q : Queue) (pop : Bit) (p : Response) :
    empty (transfer q 1 pop p).next := by
  simp only [empty,transfer,AdvanceViews.queue,Bit]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem stalled (q : Queue) (p : Response) (ok : packed q)
    (valid : (present q p).valid = 1) :
    let q' := (transfer q 0 0 p).next
    q'.v0 = 1 ∧ q'.p0 = (present q p).data := by
  simp only [present] at valid ⊢
  split at valid <;> simp_all only [ite_true,ite_false,transfer,AdvanceViews.queue,
    Packet.ext_iff,packed,Bit] <;>
    bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem idle (q : Queue) (pop : Bit) (p : Response) (ok : empty q)
    (none : (present q p).valid ≠ 1) :
    empty (transfer q 0 pop p).next := by
  simp only [empty,present,transfer,AdvanceViews.queue,Bit] at *
  split at none <;> bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

def accepts (P : Packet → Prop) (v : Bit) (p : Packet) := v = 1 → P p

def carries (P : Packet → Prop) (q : Queue) :=
  packed q ∧ accepts P q.v0 q.p0 ∧ accepts P q.v1 q.p1 ∧
    accepts P q.v2 q.p2 ∧ accepts P q.v3 q.p3 ∧ accepts P q.v4 q.p4

theorem cleared {q : Queue} (P : Packet → Prop) (ok : empty q) : carries P q := by
  obtain ⟨a,b,c,d,e⟩ := ok
  simp [carries,packed,accepts,a,b,c,d,e]

theorem output {P : Packet → Prop} {q : Queue} {p : Response}
    (h : carries P q) (push : accepts P p.valid p.data) :
    accepts P (present q p).valid (present q p).data := by
  unfold present
  split
  · rename_i yes
    exact fun _ => h.2.1 yes
  · exact push

def fromThree (p : Response) (v w : Bit) (x y : Packet) (valid : Bit) (z : Packet) :=
  valid = 1 → (v = 1 ∧ z = x) ∨ (w = 1 ∧ z = y) ∨ (p.valid = 1 ∧ z = p.data)

theorem moves (q : Queue) (rst pop : Bit) (p : Response) (ok : packed q) :
    let z := (transfer q rst pop p).next
    packed z ∧
    fromThree p q.v0 q.v1 q.p0 q.p1 z.v0 z.p0 ∧
    fromThree p q.v1 q.v2 q.p1 q.p2 z.v1 z.p1 ∧
    fromThree p q.v2 q.v3 q.p2 q.p3 z.v2 z.p2 ∧
    fromThree p q.v3 q.v4 q.p3 q.p4 z.v3 z.p3 ∧
    fromThree p q.v4 q.v4 q.p4 q.p4 z.v4 z.p4 := by
  simp only [transfer,AdvanceViews.queue,fromThree,Packet.ext_iff,packed,Bit] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem retain {P : Packet → Prop} {p : Response} {v w e : Bit} {x y z : Packet}
    (push : accepts P p.valid p.data) (a : accepts P v x) (b : accepts P w y)
    (h : fromThree p v w x y e z) : accepts P e z := by
  intro valid
  rcases h valid with ⟨ok,rfl⟩ | ⟨ok,rfl⟩ | ⟨ok,rfl⟩
  · exact a ok
  · exact b ok
  · exact push ok

theorem contents {P : Packet → Prop} {q : Queue} {p : Response} (rst pop : Bit)
    (h : carries P q) (push : accepts P p.valid p.data) :
    carries P (transfer q rst pop p).next := by
  obtain ⟨pack,a,b,c,d,e⟩ := h
  obtain ⟨ok,aa,bb,cc,dd,ee⟩ := moves q rst pop p pack
  exact ⟨ok,retain push a b aa,retain push b c bb,retain push c d cc,
    retain push d e dd,retain push e e ee⟩

-- These links cross the actual tile in both directions, including
-- the instruction-buffer ready signal returned to the shift queue.
theorem connected (v : Bit) (p : Packet) (ready : Bit) :
    AdvanceViews.link v p.pc p.word p.taken p.idx p.replay ready =
    (v,p.pc,p.word,p.taken,p.idx,p.replay,ready) := rfl

-- Mutate the reverse link in a second translation of the actual tile.
-- A nonempty response now arrives at a different instruction address.
theorem fault :
    let observed := AdvanceViews.crossed 1 0x80000000 0x00100093 0 0 0 1
    observed.1 = 1 ∧ observed.2.1 = 0x80000004 ∧
      observed.2.1 ≠ (AdvanceViews.link 1 0x80000000 0x00100093 0 0 0 1).2.1 := by
  decide

theorem controls (stall wb mem : Bit) :
    AdvanceViews.control stall wb mem = (wb ||| mem,~~~stall) := by
  simp only [AdvanceViews.control,Prod.mk.injEq,Bit]
  bv_decide

structure Buffer where
  valid : Bit
  pc : PC
  data : Word
  replay : Bit

structure Decoded where
  ready : Bit
  valid : Bit
  pc : PC
  word : Word
  replay : Bit
  short : Bit
  next : Buffer

def decode (b : Buffer) (rst kill ready : Bit) (p : Response) : Decoded :=
  let v := p.data
  let (r,ok,pc,w,replay,short,valid,a,d,j) :=
    AdvanceViews.buffer b.valid b.pc b.data b.replay rst kill ready p.valid
      v.pc v.word v.taken v.idx v.replay
  ⟨r,ok,pc,w,replay,short,valid,a,d,j⟩

-- A complete, noncompressed 32-bit fetch response.
def full (p : Packet) :=
  p.pc.extractLsb' 0 2 = 0 ∧ p.word.extractLsb' 0 2 = 3 ∧
    (p.taken = 0 ∨ p.idx = 1) ∧ p.replay = 0

theorem resetBuffer (b : Buffer) (kill ready : Bit) (p : Response) :
    (decode b 1 kill ready p).next.valid = 0 := by
  simp only [decode,AdvanceViews.buffer,Bit]
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

theorem expand (b : Buffer) (kill ready : Bit) (p : Response)
    (none : b.valid = 0) (clean : accepts full p.valid p.data) :
    let z := decode b 0 kill ready p
    z.valid = p.valid ∧ z.pc = p.data.pc ∧ z.replay = 0 ∧ z.next.valid = 0 ∧
      (p.valid = 1 → z.word = p.data.word ∧ z.short = 0 ∧ z.ready = ready) := by
  simp only [decode,AdvanceViews.buffer,accepts,full,Bit] at *
  bv_decide -structures -fixedInt -enums -andFlattening -embeddedConstraintSubst

end SailBridge.Advance
