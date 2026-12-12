import Blanc.Chain.DeletionWord
import Blanc.Chain.CodeHistoryTopCut
import Blanc.Chain.CodeHistoryEffects
import Blanc.Chain.CodeHistoryOperationInput

/-!
# The deletions a root reports to its operation

Contract-neutral (goal `blanc-uniswap-line-v1`, the USDC upgraders). Three small facts the
upgrader's phase argument uses, with the connection to the operation's deletion set:

* `sstore_not_static`: a storing node that went on is not static (a static `SSTORE` faults);
* `op_root_fresh`: a root run by a body operation is entered with nothing scheduled for deletion;
* `root_not_deleting`: a root none of whose visits running as `a` is at `SELFDESTRUCT`, entered
  with `a` not scheduled, hands no deletion of `a` to its transaction (`settledDeleting`);
* `stepRecorded_root_deletions`: the operation reports exactly its root's settled deletions.
-/

namespace Blanc.Chain.PlaceCarry

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift

/-- **A storing node that went on is not static**: a static `SSTORE` faults. -/
theorem sstore_not_static {ss : Frame.Run.Node} (hss : IsSStoreNode ss) :
    ss.start.context.isStatic = false := by
  rcases ss with ⟨r, out, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd | callDone | callRan =>
    obtain ⟨_, _, _, hh⟩ := hss; simp only [Frame.Run.Node.head] at hh; cases hh
  | next hs rest =>
    have hop := hss.1
    rw [step_of_next hop] at hs
    have hrun : NextOp.Run r.context r.state (.plain .sstore) _ := ⟨r.pc, _, Or.inl (Except.ok.inj hs)⟩
    by_contra hst
    have htrue : r.context.isStatic = true := Bool.eq_true_of_not_eq_false hst
    obtain ⟨_, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun hrun)
    simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, Frame.State.liftStore] at h
    split at h
    · cases h
    · rename_i m t hm
      unfold SstoreRow.step at hm
      rw [htrue] at hm
      cases hrow : (SstoreRow.ofRules r.context.block.rules).staticFirst with
      | true => simp only [hrow, Bool.and_self, ↓reduceIte, reduceCtorEq] at hm
      | false =>
        simp only [hrow, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          Bool.true_and] at hm
        split at hm; · cases hm
        split at hm; · cases hm
        split at hm; · cases hm
        split at hm; · cases hm
        split at hm <;> cases hm

/-- A root of an accepted top-level run, from an input with nothing scheduled for deletion, is
entered with nothing scheduled. -/
theorem topLevel_root_fresh {input : TopLevel.Input} {run : TopLevel.Result} {root : TopLevel.Execution}
    (hn : input.message.context.block.rules.stateGas = none)
    (hinit : ∀ a : Address, a ∉ input.checkpoint.selfDestructs)
    (h : TopLevel.run input = .ok run) (hr : run.execution? = some root) :
    ∀ a : Address, a ∉ root.running.state.selfDestructs := by
  obtain ⟨⟨refund, hp⟩, he⟩ := topLevel_root_prepared h hr
  intro a
  change a ∉ root.running.state.substate.selfDestructs
  rw [enterWith_selfDestructs he]
  change a ∉ root.frame.checkpoint.selfDestructs
  rw [prepare_deletions_noStateGas hn hp]
  exact hinit a

/-- **A root run by a body operation is entered with nothing scheduled for deletion.** -/
theorem op_root_fresh {block : BlockContext} {q next : Jaune.Body.InterimResult} {op : BodyOperation}
    {rec : Body.OperationResult} {root : TopLevel.Execution} (hn : block.rules.stateGas = none)
    (h : Body.stepRecorded block q op = .ok (rec, next)) (hr : rec.execution? = some root) :
    ∀ a : Address, a ∉ root.running.state.selfDestructs := by
  cases op with
  | transaction tx i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨⟨run, bout⟩, hrun, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨_, prepared, hp, hentry, htop⟩ := transaction_run_input hrun
    obtain ⟨_, hb', _, hinit⟩ := transaction_prepare_start hp
    rw [← hentry] at hb' hinit
    exact topLevel_root_fresh (by rw [hb']; exact hn) hinit htop hr
  | systemCall addr d i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨data, _, h⟩ := Except.bind_eq_ok h
    obtain ⟨sr, hsr, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨-, hb', -, hinit, htop⟩ := systemRun_input (Except.mapError_eq_ok_iff.mp hsr)
    exact topLevel_root_fresh (by rw [hb']; exact hn) hinit htop hr
  | requestCall kind addr i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨sr, hsr, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨-, hb', -, hinit, htop⟩ := systemRun_input (requestCall_native hsr)
    exact topLevel_root_fresh (by rw [hb']; exact hn) hinit htop hr
  | withdrawals ws i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    cases hr
  | rewards cb reward credits =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    cases hr
  | depositRequests =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    cases hr
  | buildAccessList =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    cases hr
  | checkAccessListLimit =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    cases hr

private theorem topLevel_root_deletions {input : TopLevel.Input} {run : TopLevel.Result}
    {root : TopLevel.Execution} (hn : input.message.context.block.rules.stateGas = none)
    (h : TopLevel.run input = .ok run) (hr : run.execution? = some root) :
    (run.settlement input).accountsToDelete.toList = settledDeleting root := by
  obtain ⟨result, refund, rfl, settled⟩ := TopLevel.run_execution_settled h hr
  rw [settledDeleting, settled]
  cases result <;>
    simp only [TopLevel.Result.settlement, hn, Option.map_some, Option.map_none,
      Option.getD_some, Option.getD_none, Std.HashSet.toList_emptyWithCapacity]

/-- A recorded operation that enters an interpreter root reports that root's settled deletions
under rules without state gas. -/
theorem stepRecorded_root_deletions {block : BlockContext} {q next : Jaune.Body.InterimResult}
    {op : BodyOperation} {rec : Body.OperationResult} {root : TopLevel.Execution}
    (hn : block.rules.stateGas = none) (h : Body.stepRecorded block q op = .ok (rec, next))
    (hr : rec.execution? = some root) :
    (operationDeletions rec).toList = settledDeleting root := by
  cases op with
  | transaction tx i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨⟨run, bout⟩, hrun, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨_, prepared, hp, hentry, htop⟩ := transaction_run_input hrun
    have hb := (transaction_prepare_start hp).2.1
    exact topLevel_root_deletions (by rw [hentry, hb]; exact hn) htop hr
  | systemCall addr data i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    obtain ⟨run, hrun, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨_, hb, _, _, htop⟩ := systemRun_input (Except.mapError_eq_ok_iff.mp hrun)
    exact topLevel_root_deletions (by rw [hb]; exact hn) htop hr
  | requestCall kind addr i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨run, hrun, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨_, hb, _, _, htop⟩ := systemRun_input (requestCall_native hrun)
    exact topLevel_root_deletions (by rw [hb]; exact hn) htop hr
  | withdrawals ws i =>
    cases h
    cases hr
  | rewards cb reward credits =>
    cases h
    cases hr
  | depositRequests =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    cases hr
  | buildAccessList =>
    cases h
    cases hr
  | checkAccessListLimit =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    cases hr

/-- **A root schedules no deletion of an account that never self-destructs in it.** -/
theorem root_not_deleting {a : Address} {root : TopLevel.Execution}
    (hn : root.running.context.block.rules.stateGas = none)
    (h0 : a ∉ root.running.state.selfDestructs)
    (safe : ∀ v ∈ root.run.visits, v.node.start.context.recipient = a →
      v.node.start.getOp ≠ some (.halt .selfdestruct)) :
    a ∉ settledDeleting root := by
  have hraw := frame_raw_noDeletion root.run hn h0 [] true true [] 0
    (fun v hv => safe v (List.mem_filterMap.mpr ⟨_, hv, rfl⟩))
  unfold settledDeleting
  split
  · rename_i o g m w sub tr hs
    change root.outcome >>= settle root.frame = _ at hs
    obtain ⟨e, he, hsettle⟩ := Except.bind_eq_ok hs
    have hnf : root.frame.message.context.block.rules.stateGas = none := by
      rw [← (Frame.enterWith_run root.entered).2.1]
      exact hn
    rw [Std.HashSet.mem_toList, settle_success_deletions hnf hsettle]
    exact hraw e he
  · exact List.not_mem_nil

end Blanc.Chain.PlaceCarry
