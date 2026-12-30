import RocketLive

/-! If the next ordinary word is in the image and served by ICache,
retirement follows within five clocks. No assumption of eventual
instruction issue or eventual retirement. -/
noncomputable section
namespace SailBridge.RocketLive
open IntegerHW RetireHW Reach Connected Advance
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def mapped (prog : Sequence.Image) (pc : PC) :=
  pc.extractLsb' 0 2 = 0 ∧ ∃ w : Word, w.extractLsb' 0 2 = 3 ∧ wordOK prog pc w

structure Running (d : Design) (e : Frontend) (prog : Sequence.Image) : Prop where
  boundary : Boundary d e prog
  wired : ∃ side, (∀ n, available (side n)) ∧
    ∀ n, (bus d n).stall = interlockAt d side n
  cache : ∀ n, mapped prog (cursor d n) → service (state d e n) (clock d e n) (cursor d n)

variable {d : Design} {e : Frontend} {prog : Sequence.Image}

theorem unblocked (h : Running d e prog) (n : Nat) : (bus d n).stall = 0 := by
  obtain ⟨side,ok,link⟩ := h.wired
  exact (link n).trans (issue (close h.boundary) ok n)

def absent (d : Design) (t : Nat) := (pipe d t).m.valid ≠ 1

-- A quiet MEM edge rules out any same-cycle redirect. A second one
-- implies that the previous EX stage was also empty.
theorem quiet (h : Running d e prog) (n : Nat) (no : absent d n) :
    (bus d n).redirect = 0 ∧ (clock d e n).req.1 ≠ 1 ∧
    cursor d (n+1) = cursor d n ∧ (absent d (n+1) → (pipe d n).x.valid ≠ 1) := by
  have bound := close h.boundary
  let q := pipe d n
  let i := bus d n
  have red : i.redirect = 0 :=
    (congrArg Prod.snd (Recovery.redirectWire d.seed d.u d.f d.old d.resp n)).trans
      (Recovery.Witness.noRedirect q i (d.resp n) no)
  obtain ⟨_,_,_,wb,_,mem⟩ := motion q i (preserved bound n).1 (bound.stable n)
  have send : (request q i (d.side n)).1 = 0 := by
    rw [(priority q i (d.side n)).1,red,wb]
    rfl
  have next : cursor d (n+1) = cursor d n := by
    rw [follows bound n (aligned bound n),if_neg no]
  refine ⟨red,fun fire => (by decide : (0 : Bit) ≠ 1) (send.symm.trans fire),next,?_⟩
  change (tick q i).next.m.valid ≠ 1 → q.x.valid ≠ 1
  rw [mem,red]
  exact fun h => h

theorem drain (h : Running d e prog) (n : Nat) (valid : mapped prog (cursor d n))
    (m : absent d n) (m1 : absent d (n+1)) (m2 : absent d (n+2)) :
    (state d e n).f.second = 0 ∧ (state d e (n+1)).f.retry = 0 ∧
    ((state d e n).f.retry = 0 → (state d e (n+1)).f.second = 1) := by
  obtain ⟨red,no,_,live⟩ := quiet h n m
  have x := live m1
  have y := (quiet h (n+1) m1).2.2.2 m2
  have inv := close h.boundary
  have denied : (bus d n).valid ≠ 1 := by
    have norm := motion _ _ (preserved inv n).1 (inv.stable n)
    change (tick (pipe d n) (bus d n)).next.x.valid ≠ 1 at y
    rw [norm.2.2.2.2.1,red,unblocked h n] at y
    exact y
  have miss : (offered (state d e n) (clock d e n) 0).valid ≠ 1 :=
    fun v => denied ((window h.boundary n).1.trans v)
  have owed := outstanding h.boundary n m x
  have eq : cursor d n = debt d n := by rw [cursor,oldest,if_neg m,if_neg x]
  rw [← eq] at owed
  exact moves _ _ _ owed no (h.cache n valid) miss

theorem progress (h : Running d e prog) (n : Nat) (valid : mapped prog (cursor d n)) :
    ∃ t, n < t ∧ t ≤ n+5 ∧ (Reach.pins d.seed (bus d) t).retire = 1 := by
  apply Classical.byContradiction
  intro stop
  have no (t) (beg : n ≤ t) (last : t ≤ n+4) : absent d t :=
    fun live => stop ⟨t+1,by omega,by omega,(active (close h.boundary) t).trans live⟩
  have m0 := no n (by omega) (by omega)
  have m1 := no (n+1) (by omega) (by omega)
  have m2 := no (n+2) (by omega) (by omega)
  have m3 := no (n+3) (by omega) (by omega)
  have m4 := no (n+4) (by omega) (by omega)
  have v1 : mapped prog (cursor d (n+1)) := by rw [(quiet h n m0).2.2.1]; exact valid
  have v2 : mapped prog (cursor d (n+2)) := by rw [(quiet h (n+1) m1).2.2.1]; exact v1
  have clear := (drain h n valid m0 m1 m2).2.1
  have start := (drain h (n+1) v1 m1 m2 m3).2.2 clear
  have fail := (drain h (n+2) v2 m2 m3 m4).1
  exact (by decide : (0 : Bit) ≠ 1) (fail.symm.trans start)

def region (prog : Sequence.Image) (pc : PC) : Nat → Prop
  | 0 => True
  | n+1 => mapped prog pc ∧ region prog (pc + 4) n

-- Use the earliest actual fire, since a later witness might already
-- be the next word. Count the three-cycle pipeline offset once.
theorem prefixCount (h : Running d e prog) (k t : Nat)
    (area : region prog (cursor d (t+2)) k) :
    ∃ len, len ≤ 5*k ∧ count d.seed (bus d) t len = k := by
  induction k generalizing t with
  | zero => exact ⟨0,by decide,rfl⟩
  | succ k ih =>
    have one (fuel t : Nat) (code : region prog (cursor d (t+2)) (k+1))
        (scheduled : ∃ j, t+2 < j ∧ j ≤ t+2+fuel ∧ (Reach.pins d.seed (bus d) j).retire = 1) :
        ∃ len, len ≤ 5*k+fuel ∧ count d.seed (bus d) t len = k+1 := by
      induction fuel generalizing t with
      | zero =>
        obtain ⟨j,l,r,_⟩ := scheduled
        omega
      | succ fuel lo =>
        have guide := close h.boundary
        have pc := follows guide (t+2) (aligned guide (t+2))
        have retired := active guide (t+2)
        by_cases fire : (Reach.pins d.seed (bus d) (t+3)).retire = 1
        · rw [if_pos (retired.symm.trans fire)] at pc
          have rest : region prog (cursor d ((t+1)+2)) k := pc.symm ▸ code.2
          obtain ⟨len,le,eq⟩ := ih (t+1) rest
          exact ⟨len+1,by omega,by rw [count,if_pos fire,eq]⟩
        · rw [if_neg (fun v => fire (retired.trans v))] at pc
          have here : region prog (cursor d ((t+1)+2)) (k+1) := pc.symm ▸ code
          obtain ⟨j,l,r,v⟩ := scheduled
          have ne : j ≠ t+3 := fun eq => fire (eq ▸ v)
          obtain ⟨len,le,eq⟩ := lo (t+1) here ⟨j,by omega,by omega,v⟩
          exact ⟨len+1,by omega,by rw [count,if_neg fire,eq]⟩
    obtain ⟨len,le,eq⟩ := one 5 t area (progress h (t+2) area.1)
    exact ⟨len,by omega,eq⟩

end SailBridge.RocketLive
