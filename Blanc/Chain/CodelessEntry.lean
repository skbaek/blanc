import Blanc.Chain.CodelessTransaction

/-! # A recorded call transaction to a non-precompile enters a root -/

namespace Blanc.Chain

open Jaune CallView

/-- Without state gas or delegation, an accepted call with a non-precompile code address enters
its original message. A failed entry transfer would have propagated a fault instead. -/
private theorem topLevel_call_execution {input : TopLevel.Input} {run : TopLevel.Result}
    {target : Address} (hn : input.message.context.block.rules.stateGas = none)
    (hd : input.message.context.block.rules.delegationEnabled = false)
    (hk : input.message.kind = .call) (ht : input.message.codeAddress = some target)
    (hpre : ¬ input.message.context.block.rules.isPrecompile target)
    (h : TopLevel.run input = .ok run) :
    ∃ root, run.execution? = some root ∧ root.running.context = input.message.context := by
  have hp : TopLevel.prepare input = .ok (.frame input.message input.checkpoint 0) := by
    simp only [TopLevel.prepare, hn, TopLevel.prepareWithoutStateGas, hk,
      applyAuthorizations_disabled hd, bind, Except.bind, TopLevel.resolveCodeDelegation,
      ForkRules.delegatedCodeAddress_disabled hd]
  unfold TopLevel.run at h
  rw [hp] at h
  let f : Frame := ⟨input.message, input.checkpoint⟩
  change f.runTop.map (.frame f 0) = .ok run at h
  obtain ⟨res, hres, rfl⟩ := map_ok_source h
  rw [Frame.runTop_eq] at hres
  have he : ∃ running, enterWith f f.checkpoint = .run running := by
    unfold enterWith at hres ⊢
    dsimp only at hres ⊢
    cases htrans : input.message.transfer f.enteredWorld with
    | error fault =>
      rw [show f.message = input.message from rfl, htrans] at hres
      cases hres
    | ok world =>
      rw [ht]
      have hpre' : ¬ f.message.context.block.rules.isPrecompile target := hpre
      simp only [hpre', decide_false, Bool.and_false, Bool.false_eq_true, ite_false]
      exact ⟨_, rfl⟩
  obtain ⟨running, entered⟩ := he
  let root : TopLevel.Execution := .ofEntry f running entered
  exact ⟨root, root.frame_topLevelExecution?, (Frame.enterWith_run entered).2.1⟩

/-- An accepted non-precompile transaction to a signed destination records a root with that
recipient, the recorded sender, and the signed calldata. -/
theorem transaction_call_execution {block : BlockContext} {q : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {run : Transaction.Result} {next : BlockOutput}
    {target : Address} (hn : block.rules.stateGas = none)
    (hd : block.rules.delegationEnabled = false) (hpre : ¬ block.rules.isPrecompile target)
    (h : Transaction.run block q bout tx index = .ok (run, next))
    (hto : run.transaction.type.to? = some target) :
    ∃ root, run.messageResult.execution? = some root ∧ root.running.context.caller = run.sender ∧
      root.running.context.recipient = target ∧ root.running.context.calldata = run.transaction.data := by
  unfold Transaction.run at h
  obtain ⟨admitted, _, h⟩ := Except.bind_eq_ok h
  obtain ⟨prepared, hp, h⟩ := Except.bind_eq_ok h
  obtain ⟨message, hm, h⟩ := Except.bind_eq_ok h
  obtain ⟨-, hblock, -, -⟩ := transaction_prepare_start hp
  unfold Transaction.settle at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  cases h
  have htop := Except.mapError_eq_ok_iff.mp hm
  have hinput : prepared.input.message.kind = .call ∧ prepared.input.message.codeAddress = some target ∧
      prepared.input.message.context.caller = admitted.sender ∧
      prepared.input.message.context.recipient = target ∧ prepared.input.message.context.calldata = tx.data := by
    change tx.type.to? = some target at hto
    unfold Transaction.prepare at hp
    obtain ⟨_, _, hp⟩ := Except.bind_eq_ok hp
    cases hp
    rw [hto]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hk, ht, hc, hrec, hdata⟩ := hinput
  obtain ⟨root, hr, hctx⟩ := topLevel_call_execution (hblock ▸ hn) (hblock ▸ hd)
    hk ht (hblock ▸ hpre) htop
  exact ⟨root, hr, hctx ▸ hc, hctx ▸ hrec, hctx ▸ hdata⟩

/-- The transaction read from a block body and the root it enters are related by the accepted
transaction run. -/
theorem blockRun_call_execution {cfg : ChainConfig} (r : Block.Run cfg)
    {tx : Transaction.Result} {target : Address}
    (hn : r.fork.ruleSet.stateGas = none) (hd : r.fork.ruleSet.delegationEnabled = false)
    (hpre : ¬ r.fork.ruleSet.isPrecompile target)
    (htx : Body.OperationResult.transaction tx ∈ r.body.operationResults)
    (hto : tx.transaction.type.to? = some target) :
    ∃ root ∈ r.body.executions, root.running.context.caller = tx.sender ∧
      root.running.context.recipient = target ∧ root.running.context.calldata = tx.transaction.data := by
  have h := r.run_eq
  unfold Block.runBodyRecorded at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  obtain ⟨⟨records, final⟩, hrun, h⟩ := Except.bind_eq_ok h
  have htxrec : Body.OperationResult.transaction tx ∈ records := by
    rw [← Except.ok.inj h] at htx
    exact htx
  obtain ⟨_, _, _, hstep⟩ := body_run_records hrun _ htxrec
  obtain ⟨_, _, _, _, _, htr⟩ := stepRun_transaction hstep
  obtain ⟨root, hr, hc, hrec, hdata⟩ := transaction_call_execution
    (block := initBlockContext r.fork r.parent r.block.header) hn hd hpre htr hto
  exact ⟨root, List.mem_filterMap.mpr ⟨.transaction tx, htx, hr⟩, hc, hrec, hdata⟩

end Blanc.Chain
