import Blanc.Chain.CodelessTransaction

/-! # A codeless account through a block, counting its recorded roots -/

namespace Blanc.Chain

open Jaune CallView

/-- Number of recorded roots with the given caller. -/
def sentCount (a : Address) (roots : List TopLevel.Execution) : Nat :=
  roots.countP fun root => decide (root.running.context.caller = a)

private theorem systemRoot_count_bare {a : Address} {n : Nat} {s : State} {block : BlockContext}
    {o : Option TopLevel.Execution} (hsys : systemAddress ≠ a) (hb : Bare a n s)
    (hroot : ∀ root, o = some root →
      root.running.context.caller = systemAddress ∧ root.running.context.block = block ∧
      ∀ v ∈ root.run.visits, v.node.start.context.recipient = a → v.node.start.context.code.size = 0) :
    Bare a (n + sentCount a o.toList) s ∧
      ∀ root, o = some root → root.running.context.block = block ∧
        ∀ v ∈ root.run.visits, v.node.start.context.recipient = a → v.node.start.context.code.size = 0 := by
  refine ⟨?_, fun root hr => (hroot root hr).2⟩
  cases he : o with
  | none => exact hb
  | some root =>
    have hc := (hroot root he).1
    simpa only [Option.toList_some, sentCount, List.countP_cons, List.countP_nil, hc, hsys,
      decide_false, Bool.false_eq_true, ite_false, Nat.add_zero] using hb

/-- A recorded body operation keeps the account codeless with the nonce floor raised by the
number of its recorded roots with that caller, at most one. A system root does not count
because the account differs from the system address. -/
theorem stepRun_bare {block : BlockContext} {q next : Jaune.Body.InterimResult}
    {op : BodyOperation} {rec : Body.OperationResult} {a : Address} {n : Nat}
    (hn : block.rules.stateGas = none) (hd : block.rules.delegationEnabled = false)
    (hpre : ¬ block.rules.isPrecompile a) (hsys : systemAddress ≠ a)
    (hroot : ∀ root, rec.execution? = some root → RootNoCreateAt a root)
    (hb : Bare a n q.state) (h : Body.stepRecorded block q op = .ok (rec, next)) :
    Bare a (n + sentCount a rec.execution?.toList) next.state ∧
      ∀ root, rec.execution? = some root → root.running.context.block = block ∧
        ∀ v ∈ root.run.visits, v.node.start.context.recipient = a → v.node.start.context.code.size = 0 := by
  have noRoot (he : rec.execution? = none) (hb' : Bare a n next.state) :
      Bare a (n + sentCount a rec.execution?.toList) next.state ∧
        ∀ root, rec.execution? = some root → root.running.context.block = block ∧
          ∀ v ∈ root.run.visits, v.node.start.context.recipient = a → v.node.start.context.code.size = 0 := by
    rw [he]
    exact ⟨hb', fun _ hr => nomatch hr⟩
  cases op with
  | transaction tx idx =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨⟨run, bout⟩, hrun, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨hend, hvisits⟩ := transaction_bare hn hd hpre hroot hb hrun
    refine ⟨?_, fun root hr => (hvisits root hr).2.2⟩
    change Bare a (n + sentCount a run.messageResult.execution?.toList) run.state
    cases he : run.messageResult.execution? with
    | none =>
      change Bare a n run.state
      exact hend.mono (Nat.le_add_right _ _)
    | some root =>
      have hc := (hvisits root he).2.1
      simpa only [Option.toList_some, sentCount, List.countP_cons, List.countP_nil, hc, Nat.zero_add,
        decide_eq_true_eq] using hend
  | systemCall address data idx =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    obtain ⟨run, hr, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨hend, hvisits⟩ := systemRun_bare hn hd hpre hroot hb (Except.mapError_eq_ok_iff.mp hr)
    exact systemRoot_count_bare hsys hend hvisits
  | requestCall type address idx =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨run, hr, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨hend, hvisits⟩ := systemRun_bare hn hd hpre hroot hb (requestCall_native hr)
    exact systemRoot_count_bare hsys hend hvisits
  | withdrawals ws idx =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    exact noRoot rfl (hb.foldl (fun _ wd _ h => h.addBalance wd.address _))
  | rewards coinbase reward credits =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    change Bare a _ (creditAll credits (q.state.addBalance coinbase reward.toU256)) ∧ _
    exact noRoot rfl ((hb.addBalance coinbase _).foldl (fun _ credit _ h => h.addBalance credit.1 _))
  | depositRequests =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    exact noRoot rfl hb
  | buildAccessList =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    exact noRoot rfl hb
  | checkAccessListLimit =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    exact noRoot rfl hb

/-- A recorded body preserves empty code and raises the nonce floor by the number of roots
with the account as caller. Every visit running as the account uses empty code. -/
theorem body_bare {block : BlockContext} {q : Jaune.Body.InterimResult}
    {ops : List BodyOperation} {res : Body.RecordedResult} {a : Address} {n : Nat}
    (hn : block.rules.stateGas = none) (hd : block.rules.delegationEnabled = false)
    (hpre : ¬ block.rules.isPrecompile a) (hsys : systemAddress ≠ a)
    (hroot : ∀ root ∈ res.records.filterMap Body.OperationResult.execution?, RootNoCreateAt a root)
    (hb : Bare a n q.state) (h : Body.runRecorded block q ops = .ok res) :
    Bare a (n + sentCount a (res.records.filterMap Body.OperationResult.execution?)) res.final.state ∧
      ∀ root ∈ res.records.filterMap Body.OperationResult.execution?,
        root.running.context.block = block ∧
        ∀ v ∈ root.run.visits, v.node.start.context.recipient = a → v.node.start.context.code.size = 0 := by
  induction ops generalizing q res n with
  | nil =>
    cases h
    exact ⟨hb, fun _ hr => nomatch hr⟩
  | cons op ops ih =>
    unfold Body.runRecorded at h
    obtain ⟨⟨rec, next⟩, hstep, h⟩ := Except.bind_eq_ok h
    obtain ⟨⟨tail, final⟩, hbody, h⟩ := Except.bind_eq_ok h
    cases h
    have hhead root (hr : rec.execution? = some root) : root ∈
        (rec :: tail).filterMap Body.OperationResult.execution? :=
      List.mem_filterMap.mpr ⟨rec, List.mem_cons_self, hr⟩
    have htail root (hr : root ∈ tail.filterMap Body.OperationResult.execution?) : root ∈
        (rec :: tail).filterMap Body.OperationResult.execution? := by
      obtain ⟨r, hm, he⟩ := List.mem_filterMap.mp hr
      exact List.mem_filterMap.mpr ⟨r, List.mem_cons_of_mem rec hm, he⟩
    obtain ⟨hb', hfirst⟩ := stepRun_bare hn hd hpre hsys (fun root hr => hroot root (hhead root hr)) hb hstep
    obtain ⟨hend, hlater⟩ := ih (res := ⟨tail, final⟩) (fun root hr => hroot root (htail root hr)) hb' hbody
    refine ⟨?_, ?_⟩
    · cases he : rec.execution? <;>
        simpa only [List.filterMap_cons, he, sentCount, Option.toList_none, Option.toList_some,
          List.countP_nil, List.countP_cons, Nat.zero_add, Nat.add_zero, Nat.add_left_comm,
          Nat.add_assoc, Nat.add_comm] using hend
    · intro root hr
      obtain ⟨r, hm, he⟩ := List.mem_filterMap.mp hr
      rcases List.mem_cons.mp hm with h | h
      · exact hfirst root (h ▸ he)
      · exact hlater root (List.mem_filterMap.mpr ⟨r, h, he⟩)

/-- In a block that never creates at the codeless account, the change in its nonce bounds the
number of its recorded roots. The block's roots use the initialized block context. -/
theorem blockRun_bare {cfg : ChainConfig} (r : Block.Run cfg) {a : Address} {n : Nat}
    (hn : r.fork.ruleSet.stateGas = none) (hd : r.fork.ruleSet.delegationEnabled = false)
    (hpre : ¬ r.fork.ruleSet.isPrecompile a) (hsys : systemAddress ≠ a)
    (hroot : ∀ root ∈ r.body.executions, RootNoCreateAt a root)
    (hb : Bare a n r.parent.state) :
    Bare a (n + sentCount a r.body.executions) r.post.state ∧
      ∀ root ∈ r.body.executions,
        root.running.context.block = initBlockContext r.fork r.parent r.block.header ∧
        ∀ v ∈ root.run.visits, v.node.start.context.recipient = a → v.node.start.context.code.size = 0 := by
  have h := r.run_eq
  unfold Block.runBodyRecorded at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  obtain ⟨⟨records, final⟩, hrun, h⟩ := Except.bind_eq_ok h
  have he := (Except.ok.inj h).symm
  have hstate := r.post_state
  rw [he] at hroot hstate ⊢
  rw [← hstate]
  exact body_bare (res := ⟨records, final⟩) hn hd hpre hsys hroot hb hrun

end Blanc.Chain
