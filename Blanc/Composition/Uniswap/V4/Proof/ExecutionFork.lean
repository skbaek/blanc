import Blanc.Chain.CodeHistoryOperationInput
import Blanc.Chain.HistoryBlockContext
import Blanc.Composition.Uniswap.V4.Headline.WithdrawalCall

/-! # Fork provenance for V4 execution roots -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4.Headline

/-- A recorded root of an accepted block inherits the block's manager fork. -/
theorem recordedRoot_managerFork {cfg : ChainConfig} {b : Block.Run cfg}
    {root : TopLevel.Execution} (fork : b.fork ∈ managerForks) (mem : root ∈ b.body.executions) :
    root.running.context.block.fork ∈ managerForks := by
  rw [execution_block mem (managerForks_rules fork).1]
  exact fork

/-- A pre-execution or transaction root of the block in progress runs under a manager fork. -/
theorem landingRoot_managerFork {hist : History} (landing : BlockInProgress hist)
    {root : TopLevel.Execution} (mem : root ∈ landing.pre.executions ++ landing.txs.executions) :
    root.running.context.block.fork ∈ managerForks := by
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  have block : root.running.context.block = landing.block :=
    (List.mem_append.mp mem).elim
      (body_recorded_block noGas landing.preRan) (body_recorded_block noGas landing.txsRan)
  rw [block]
  exact landing.fork_mem

/-- The transaction root underlying a call tried in the next transaction uses the landing fork. -/
theorem triedNextRoot_managerFork {hist : History} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {root : TopLevel.Execution}
    {c : CallTried} (tried : TriedInNext landing tx admitted root c) :
    root.running.context.block.fork ∈ managerForks := by
  obtain ⟨prep, frame, ⟨prepared, refund, framed⟩, entry⟩ := tried.2.1
  have block := (transaction_prepare_start prepared).2.1
  have noGas : prep.input.message.context.block.rules.stateGas = none :=
    block ▸ (managerForks_rules landing.fork_mem).1
  obtain ⟨running, entered, rfl⟩ := Frame.topLevelExecution?_eq_some entry
  change running.context.block.fork ∈ managerForks
  rw [(Frame.enterWith_run entered).2.1, prepare_checkpoint_block noGas framed, block]
  exact landing.fork_mem

end Blanc.V4.Proof
