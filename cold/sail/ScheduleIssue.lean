import Schedule
import Issue
import Recovery

/-! Connection to the translated issue pins and to Rocket. The two
pipelines need only agree on counts, the image and the initial file. -/
noncomputable section
namespace SailBridge.Retirement.Schedule
open Sequence IntegerHW RetireHW Operands BoomReach
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

theorem appendPins (q : Core) (xs : List Job) (x : Job) (s : Snapshots) :
    let u := before q xs
    let rd := d x.op.word
    spec u.tags q.committed s 0 0 0 0 (if rd = 0 then 0 else 1) rd x.tag =
      image (before q (xs ++ [x])).tags := by
  dsimp only [before]
  rw [speculative,List.foldl_append]
  dsimp only [List.foldl_cons,List.foldl_nil,push,rename]
  split <;> simp

theorem commitMap (q : Core) (x : Job) :
    commitPins (bank q x) (d x.op.word) = image (commit q x).committed := by
  dsimp only [commitPins,bank,commit,rename]
  split
  · apply idle_ok
  · apply edge_ok

def active (q : Core) (xs : List Job) (x : Job) : BankState :=
  ⟨(before q xs).tags,x.tag,q.rf⟩

def response (q : Core) (xs : List Job) (x : Job) (u : SailBridge.Issue.Issued) :=
  SailBridge.Issue.launch (active q xs x) x.op (SailBridge.Issue.accepted u)

theorem granted {prog : Image} (q : Core) (xs : List Job) (x : Job) (ys : List Job)
    (u : SailBridge.Issue.Issued) (grant : u.valid = 1)
    (waits : x.phase = .waiting) (live : available (before q xs) x)
    (dest : u.dst = x.tag) (left : u.src = (before q xs).tags (a x.op.word))
    (right : u.rhs = (before q xs).tags (b x.op.word)) :
    (SailBridge.Issue.accepted u).valid = 1 ∧
    Edge prog q (xs ++ x :: ys) none q
      (xs ++ {x with phase := .issued (response q xs x u)} :: ys) := by
  unfold response
  rw [SailBridge.Issue.accepted_eq,SailBridge.Issue.launched _ _ _ dest left right]
  exact ⟨grant,Edge.issue q xs x ys waits live⟩

def first (e : BoomExtra) : Job := ⟨⟨0x00100093,.first,e⟩,32,.waiting⟩
def second (e : BoomExtra) : Job := ⟨⟨0x00200093,.third,e⟩,33,.waiting⟩

def exampleCode : Image := [0x00100093,0x00200093]

-- Both writer ports are produced by the scheduler. The younger
-- instruction issues first, writes first, and retires second.
theorem witness (e f : BoomExtra) (m : Machine) (pc : m.pc = 0x80000000) :
    let i := first e
    let j := second f
    let q := startCore m
    let p := response q [i] j (SailBridge.Issue.fire SailBridge.Issue.together 2)
    let u := {q with rf := physical q.rf p}
    let r := response u [] i (SailBridge.Issue.fire SailBridge.Issue.later 0)
    let v := {u with rf := physical u.rf r}
    let z := commit (commit v i) j
    ∃ es, Path exampleCode q [] es z [] ∧ (es.filterMap id).length = 2 := by
  let i := first e
  let j := second f
  let q := startCore m
  let p := response q [i] j (SailBridge.Issue.fire SailBridge.Issue.together 2)
  let u := {q with rf := physical q.rf p}
  let r := response u [] i (SailBridge.Issue.fire SailBridge.Issue.later 0)
  let v := {u with rf := physical u.rf r}
  let z := commit (commit v i) j
  obtain ⟨_,young,older⟩ := SailBridge.Issue.reversed
  have ja := (granted (prog := exampleCode) q [i] j []
      (SailBridge.Issue.fire SailBridge.Issue.together 2) (by rw [young])
      rfl (by
        simp only [available,before,List.foldl_cons,List.foldl_nil,push,released,i,j,second,first]
        rw [if_neg (by decide),if_neg (by decide)]
        exact ⟨trivial,trivial⟩)
      (by rw [young]; rfl)
      (by rw [young]; dsimp only [before,q,startCore,i,j,initial,first,second,List.foldl_cons,
          List.foldl_nil,push,rename,released]; rw [if_neg (by decide)]; simp only [Operands.install]; decide)
      (by rw [young]; dsimp only [before,q,startCore,i,j,initial,first,second,List.foldl_cons,
          List.foldl_nil,push,rename,released]; rw [if_neg (by decide)]; simp only [Operands.install]; decide)).2
  have ia := (granted (prog := exampleCode) u [] i [{j with phase := .done}]
      (SailBridge.Issue.fire SailBridge.Issue.later 0) (by rw [older])
      rfl ⟨trivial,trivial⟩ (by rw [older]; rfl)
      (by rw [older]; dsimp only [before,u,q,startCore,i,initial,first,List.foldl_nil,released]; decide)
      (by rw [older]; dsimp only [before,u,q,startCore,i,initial,first,List.foldl_nil,released]; decide)).2
  have codeI : Sequence.lookup exampleCode v.pc = some i.op.word := by
    change Sequence.lookup _ m.pc = _
    rw [pc]; rfl
  have codeJ : Sequence.lookup exampleCode (commit v i).pc = some j.op.word := by
    change Sequence.lookup _ (m.pc+4) = _
    rw [pc]; rfl
  have safeI : fresh q.committed i.tag := by
    refine ⟨by change 32#7 < 100; decide,fun l => ?_⟩
    change l.zeroExtend 7 ≠ 32
    bv_decide -structures -enums
  have safeJ : fresh q.committed j.tag := by
    refine ⟨by change 33#7 < 100; decide,fun l => ?_⟩
    change l.zeroExtend 7 ≠ 33
    bv_decide -structures -enums
  have legalI : Mixed.legal i.op.word := by
    simp only [i,first,Mixed.legal,valid,validI,validW]; decide
  have legalJ : Mixed.legal j.op.word := by
    simp only [j,second,Mixed.legal,valid,validI,validW]; decide
  let a := {i with phase := Phase.done}
  let b := {j with phase := Phase.done}
  let es := [none,none,none,none,none,none,output v a,output (commit v a) b]
  have path : Path exampleCode q [] es z [] :=
    .tick (.append q [] i.op i.tag safeI (by simp))
    (.tick (.append q [i] j.op j.tag safeJ (by simp [i,j,first,second]))
    (.tick ja
    (.tick (.writeback q [i] {j with phase := .issued p} [] p rfl)
    (.tick ia
    (.tick (.writeback u [] {i with phase := .issued r} [b] r rfl)
    (.tick (.retire v a [b] rfl codeI legalI)
    (.tick (.retire (commit v a) b [] rfl codeJ legalJ)
    (.stop z []))))))))
  have count := (historyOf path (init m)).1
  change 2 = 0 + (es.filterMap id).length at count
  rw [Nat.zero_add] at count
  exact ⟨es,path,count.symm⟩

open Reach Reach.Recovery RocketOperands

theorem agreeRocket (seed : Pipe) (u : Stream) (empty : Reach.empty seed)
    (free : ∀ k, isolated (u k)) (f : File) (old : Nat → Pending) (resp : Nat → Bit)
    (prog : Image) (n : Nat) (pc : Data)
    (code : imageOK prog seed (wired seed u f old resp) 0 n pc)
    {z : Core} {zs : List Job} {es : List (Option RVFI.Event)}
    (path : Path prog (startCore {reset with pc := pc, reg := RocketOperands.read f}) [] es z zs)
    (counted : z.order = count seed (wired seed u f old resp) 0 n) :
    ∀ r, z.rf (z.committed r) =
      RocketOperands.read (stateAt seed u f old resp (n+3)).rf r := by
  obtain ⟨count,_,t,last,ran,state,_,_,boom⟩ := fromReset _ rfl path
  obtain ⟨t',last',ran',state',rocket⟩ :=
    Reach.Recovery.refines seed u empty free f old resp prog n pc code
  rw [← count,counted,ran'] at ran
  cases ran
  intro r
  exact (boom r).trans ((Option.some.inj ((state.regs r).symm.trans (state'.regs r))).trans
    (rocket r).symm)

end SailBridge.Retirement.Schedule
