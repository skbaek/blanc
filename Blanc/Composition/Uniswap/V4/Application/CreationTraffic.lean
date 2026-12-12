import Blanc.Composition.Uniswap.V4.Application.SystemCode
import Blanc.Composition.Uniswap.V4.Usdc.ManagerHistory

/-! # The system call in the manager deployment block

At block 21,688,329 the only pre-execution call is the beacon-roots update.
Its authenticated runtime cannot spawn another frame. The operations after
the transactions do not enter code. Thus the frame observations needed for
the manager's creation are confined to the recorded transactions.
-/

namespace Blanc.V4.Usdc.Books

open Jaune Blanc.Chain Blanc.V4.Headline ProxyWindows

/-- Observations on transaction frames, including reverted calls. The run starts
after the actual pre-execution operations of the same block. -/
def DeploymentTransactions {cfg : ChainConfig} (b : Block.Run cfg) : Prop :=
  let ctx := initBlockContext .cancun b.parent b.block.header
  ∀ pre txs : Body.RecordedResult,
    Body.runRecorded ctx (.init b.parent.state) (Body.preExecutionOperations ctx) = .ok pre →
    Body.runRecorded ctx pre.final (Body.transactionOperations b.body.transactions) = .ok txs →
    ∀ root ∈ txs.executions, ∀ F ∈ root.run.frames,
      (F.start.context.recipient = usdc → F.start.context.caller ≠ manager) ∧
      (F.start.context.recipient = manager →
        calldataSelector F.start.context.calldata ≠ selIsValidSignature)

/-- Use the parent state for the beacon-roots runtime and the deployment header
for the fork. The transaction observations do not cover any system operation. -/
theorem creationTraffic_of_transactions {hist : History} {n0 : Nat}
    (cfg : hist.cfg = mainnetChainConfig) (numbered : Numbered hist n0)
    (covers : n0 ≤ proxyFrom ∧ proxyTo - n0 < hist.runs.length)
    (time : (hist.runs[proxyTo - n0]'covers.2).block.header.timestamp = 1737649007)
    (beacon : (hist.runs[proxyTo - n0]'covers.2).parent.state.getCode beaconRootsAddress = beaconRootsCode)
    (traffic : DeploymentTransactions (hist.runs[proxyTo - n0]'covers.2)) :
    CreationTraffic hist n0 := by
  intro b found root member F frame
  rw [List.getElem?_eq_getElem covers.2] at found
  obtain rfl := Option.some.inj found
  let b := (hist.runs[proxyTo - n0]'covers.2)
  have height : b.block.header.number = proxyTo := by
    exact (numbered _ covers.2).trans (Nat.add_sub_of_le (covers.1.trans (by decide)))
  have fork : b.fork = .cancun := by
    have scheduled := b.forkAt_eq
    rw [height, show b.block.header.timestamp = _ from time] at scheduled
    rw (occs := .pos [1]) [cfg] at scheduled
    exact Except.ok.inj scheduled.symm
  let ctx := initBlockContext .cancun b.parent b.block.header
  have recorded : Body.runRecorded ctx (.init b.parent.state)
      (Body.operations ctx b.body.transactions b.block.ommers b.block.withdrawals) =
      .ok ⟨b.body.operationResults, b.body.final⟩ := by
    have ran := b.run_eq
    rw [fork] at ran
    unfold Block.runBodyRecorded at ran
    obtain ⟨_, _, ran⟩ := Except.bind_eq_ok ran
    obtain ⟨⟨_, _⟩, body, ran⟩ := Except.bind_eq_ok ran
    rw [← Except.ok.inj ran]
    exact body
  rw [Body.operations, List.append_assoc] at recorded
  obtain ⟨pre, rest, preRun, restRun, records, _⟩ := Body.runRecorded_split recorded
  obtain ⟨txs, post, txRun, postRun, restRecords, _⟩ := Body.runRecorded_split restRun
  have tail : post.executions = [] := by
    have postEq := congrArg (Except.map Body.RecordedResult.executions) postRun
    have empty : (Except.ok [] : Except TransitionError (List TopLevel.Execution)) =
        Except.ok post.executions := postEq
    exact (Except.ok.inj empty).symm
  have split : b.body.executions = pre.executions ++ txs.executions := by
    change b.body.operationResults = _ at records
    rw [Block.BodyRecord.executions, records, restRecords, List.filterMap_append, List.filterMap_append]
    change pre.executions ++ (txs.executions ++ post.executions) = _
    rw [tail, List.append_nil]
  change root ∈ b.body.executions at member
  rw [split] at member
  rcases List.mem_append.mp member with sys | tx
  · have only : ∀ op ∈ Body.preExecutionOperations ctx, SystemCallTo [beaconRootsAddress] op := by
      intro op mem
      change op ∈ [BodyOperation.systemCall beaconRootsAddress (.ok ctx.parentBeaconBlockRoot.toBytes) 0] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨_, _, _, rfl, List.mem_singleton_self _⟩
    have quiet : QuietSystemCode (b.parent.state.getCode beaconRootsAddress) := by
      rw [show b.parent.state.getCode beaconRootsAddress = _ from beacon]
      exact beaconRootsCode_quiet
    obtain ⟨_, _, _, target, free⟩ := systemCalls_executions rfl rfl only
      (fun a ha => by rw [List.mem_singleton.mp ha]; exact quiet) preRun root sys
    rw [frames_of_callFree root.run free] at frame
    obtain rfl := List.mem_singleton.mp frame
    have who : root.running.context.recipient = beaconRootsAddress := by
      rw [(Frame.enterWith_run root.entered).2.1]
      exact List.mem_singleton.mp target
    change (root.running.context.recipient = usdc → _) ∧ (root.running.context.recipient = manager → _)
    rw [who]
    exact ⟨fun h => False.elim ((by decide : beaconRootsAddress ≠ usdc) h),
      fun h => False.elim ((by decide : beaconRootsAddress ≠ manager) h)⟩
  · obtain ⟨caller, selector⟩ := traffic pre txs preRun txRun root tx F frame
    exact ⟨caller, fun recipient sel => (selector recipient sel).elim⟩

end Blanc.V4.Usdc.Books
