import Blanc.Uniswap.V4.Proof.SegmentLocksEntry

/-! The accepted top-level inputs start with empty transient storage. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

private theorem authorizationStep_transient {auth : Authorization} {input next : TopLevel.Input}
    {r r' : U256} (h : TopLevel.authorizationStep auth input r = .ok (next, r')) :
    next.checkpoint.world.transientStorage = input.checkpoint.world.transientStorage := by
  unfold TopLevel.authorizationStep at h
  repeat' (first | dsimp only at h | split at h)
  all_goals cases h
  all_goals rfl

private theorem authorizationLoop_transient {auth : List Authorization} {input next : TopLevel.Input}
    {r r' : U256} (h : TopLevel.authorizationLoop auth input r = .ok (next, r')) :
    next.checkpoint.world.transientStorage = input.checkpoint.world.transientStorage := by
  induction auth generalizing input r with
  | nil => cases h; rfl
  | cons a rest ih =>
    unfold TopLevel.authorizationLoop at h
    obtain ⟨⟨mid, rmid⟩, hs, hl⟩ := Except.bind_eq_ok h
    exact (ih hl).trans (authorizationStep_transient hs)

private theorem applyAuthorizations_transient {input next : TopLevel.Input} {refund : Nat}
    (h : TopLevel.applyAuthorizations input = .ok (next, refund)) :
    next.checkpoint.world.transientStorage = input.checkpoint.world.transientStorage := by
  unfold TopLevel.applyAuthorizations at h
  split at h
  · cases h
    rfl
  · obtain ⟨⟨mid, rmid⟩, hl, h⟩ := Except.bind_eq_ok h
    dsimp only at h
    split at h
    · cases h
    · cases h
      change mid.checkpoint.world.transientStorage = _
      exact authorizationLoop_transient hl

private theorem prepared_transient {input : TopLevel.Input} {msg : Message} {s : Frame.State} {refund : Nat}
    (hn : input.message.context.block.rules.stateGas = none)
    (h : TopLevel.prepare input = .ok (.frame msg s refund)) :
    s.world.transientStorage = input.checkpoint.world.transientStorage := by
  simp only [TopLevel.prepare, hn] at h
  change TopLevel.prepareWithoutStateGas input = _ at h
  unfold TopLevel.prepareWithoutStateGas at h
  split at h
  · split at h <;> cases h
    rfl
  · obtain ⟨⟨mid, rmid⟩, ha, h⟩ := Except.bind_eq_ok h
    cases h
    have hs : (TopLevel.resolveCodeDelegation mid).checkpoint.world.transientStorage =
        mid.checkpoint.world.transientStorage := by
      unfold TopLevel.resolveCodeDelegation
      dsimp only
      split <;> rfl
    exact hs.trans (applyAuthorizations_transient ha)

/-- Entering a frame keeps its checkpoint's transient storage. -/
theorem enterWith_transient {f : Frame} {s : Frame.State} {r : Frame.Running}
    (h : enterWith f s = .run r) : r.state.world.transientStorage = f.checkpoint.world.transientStorage := by
  have entered : f.enteredWorld.transientStorage = f.checkpoint.world.transientStorage := by
    unfold Frame.enteredWorld
    cases f.message.kind <;> rfl
  unfold enterWith at h
  rcases ht : f.message.transfer f.enteredWorld with _ | w <;> simp only [ht] at h
  · cases h
  · have hw := (transfer_protectedKept ht).1.trans entered
    rcases hc : f.message.codeAddress with _ | address <;> simp only [hc] at h
    · cases h
      exact hw
    · split at h
      · cases h
      · cases h
        exact hw

private theorem topLevel_root_transient {input : TopLevel.Input} {run : TopLevel.Result} {root : TopLevel.Execution}
    (hn : input.message.context.block.rules.stateGas = none) (accepted : TopLevel.run input = .ok run)
    (entry : run.execution? = some root) :
    root.running.state.world.transientStorage = input.checkpoint.world.transientStorage := by
  unfold TopLevel.run at accepted
  obtain ⟨prepared, hp, accepted⟩ := Except.bind_eq_ok accepted
  cases prepared with
  | refused => cases accepted; cases entry
  | frame msg s refund =>
    have hs := prepared_transient hn hp
    simp only [TopLevel.Prepared.toPreparation, TopLevel.Preparation.run] at accepted
    cases htop : Frame.runTop ⟨msg, s⟩ with
    | error fault => rw [htop] at accepted; cases accepted
    | ok top =>
      rw [htop] at accepted
      cases accepted
      have hr := Frame.runTop_root htop
      cases hroot : top.root with
      | none => simp only [TopLevel.Result.execution?, hroot, Option.map_none, reduceCtorEq] at entry
      | some r =>
        simp only [TopLevel.Result.execution?, hroot, Option.map_some, Option.some.injEq] at entry
        subst root
        rw [hroot] at hr
        cases he : enterWith ⟨msg, s⟩ s with
        | done => rw [he] at hr; cases hr
        | run running =>
          rw [he, Option.some.injEq] at hr
          rw [hr]
          exact (enterWith_transient he).trans hs

private theorem transaction_entry_transient {block st bout tx index run next}
    (h : Transaction.run block st bout tx index = .ok (run, next)) :
    run.entry.message.context.block = block ∧ run.entry.checkpoint.world.transientStorage = .empty := by
  unfold Transaction.run at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  obtain ⟨prepared, hp, h⟩ := Except.bind_eq_ok h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  unfold Transaction.settle at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  cases h
  unfold Transaction.prepare at hp
  obtain ⟨_, _, hp⟩ := Except.bind_eq_ok hp
  cases hp
  exact ⟨rfl, rfl⟩

private theorem operation_root_transient {block : BlockContext} {q : Jaune.Body.InterimResult} {op : BodyOperation}
    {rec : Body.OperationResult} {next : Jaune.Body.InterimResult} {root : TopLevel.Execution}
    (hn : block.rules.stateGas = none) (h : Body.stepRecorded block q op = .ok (rec, next))
    (hr : rec.execution? = some root) : root.running.state.world.transientStorage = .empty := by
  cases op with
  | transaction tx index =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨⟨run, bo⟩, htr, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨hb, hτ⟩ := transaction_entry_transient htr
    have hs : run.entry.message.context.block.rules.stateGas = none := by rw [hb]; exact hn
    exact (topLevel_root_transient hs (Transaction.run_messageExecutions htr).1 hr).trans hτ
  | systemCall address data index =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    obtain ⟨sr, hsr, h⟩ := Except.bind_eq_ok h
    cases h
    have hsys := Except.mapError_eq_ok_iff.mp hsr
    unfold SystemCall.run at hsys
    obtain ⟨run, accepted, hsys⟩ := Except.bind_eq_ok hsys
    obtain ⟨_, _, hsys⟩ := Except.bind_eq_ok hsys
    cases hsys
    exact topLevel_root_transient hn accepted hr
  | requestCall type address index =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨sr, hsr, h⟩ := Except.bind_eq_ok h
    cases h
    unfold SystemCall.runChecked at hsr
    dsimp only at hsr
    split at hsr
    · cases hsr
    · obtain ⟨sr', hs, hfin⟩ := Except.bind_eq_ok hsr
      have hsys := Except.mapError_eq_ok_iff.mp hs
      unfold SystemCall.run at hsys
      obtain ⟨run, accepted, hsys⟩ := Except.bind_eq_ok hsys
      obtain ⟨_, _, hsys⟩ := Except.bind_eq_ok hsys
      cases hsys
      split at hfin
      · cases hfin
      · cases hfin
        exact topLevel_root_transient hn accepted hr
  | withdrawals ws index => simp only [Body.stepRecorded, Body.stepWith] at h; cases h; cases hr
  | depositRequests =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h; cases hr
  | rewards a b c => simp only [Body.stepRecorded, Body.stepWith] at h; cases h; cases hr
  | buildAccessList => simp only [Body.stepRecorded, Body.stepWith] at h; cases h; cases hr
  | checkAccessListLimit =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h; cases hr

private theorem accepted_root_transient {cfg : ChainConfig} {r : Block.Run cfg} {root : TopLevel.Execution}
    (hf : r.fork ∈ managerForks) (hr : root ∈ r.body.executions) :
    root.running.state.world.transientStorage = .empty := by
  have hex := r.body_eq
  unfold Block.runBodyRecorded at hex
  obtain ⟨decoded, _, hex⟩ := Except.bind_eq_ok hex
  obtain ⟨⟨ops, final⟩, hbody, hex⟩ := Except.bind_eq_ok hex
  unfold Block.BodyRecord.executions at hr
  rw [← Except.ok.inj hex] at hr
  obtain ⟨rec, hrec, hroot⟩ := List.mem_filterMap.mp hr
  obtain ⟨q, op, next, hstep⟩ := body_run_records hbody _ hrec
  have hnone : (initBlockContext r.fork r.parent r.block.header).rules.stateGas = none := by
    simp only [managerForks, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with hf | hf | hf | hf | hf <;> rw [hf] <;> rfl
  exact operation_root_transient hnone hstep hroot

/-- A top-level frame in the accepted history is entered locked. Its input starts a new
transaction or system message, whose transient storage is empty. -/
theorem topLevel_entry_locked {hist : History} (hcov : UnderManagerForks hist) {j : hist.Place}
    {v : Frame.Run.Visit} (hv : (hist.pt j).visit = some v)
    (hs : v.frameStart = true) (he : v.enclosing = []) :
    Locked v.node.start.state.world := by
  obtain ⟨r, hr_mem, root, hr, hvis⟩ := hist.visit_mem_roots hv
  rw [root_entry_running hvis hs he]
  unfold Locked tload
  rw [accepted_root_transient (hcov r hr_mem) hr]
  rfl

end Blanc.V4.Proof
