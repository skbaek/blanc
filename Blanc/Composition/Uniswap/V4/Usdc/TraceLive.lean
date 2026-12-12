import Blanc.Composition.Uniswap.V4.Usdc.AdminSilence
import Blanc.Composition.Uniswap.V4.Usdc.TraceRecorded
import Blanc.Composition.Uniswap.V4.Usdc.TraceVisited

/-! # The USDC checkpoint of the next transaction

Transaction preparation can debit fees and apply authorizations. Neither
operation touches the storage of an ordinary account holding proxy code.
Every frame visited by the transaction contributes its attempted hashes.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline Blanc.V4.Proof ProxyWindows

variable {hist : History} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {root : TopLevel.Execution} {c : CallTried}
    {freshAt readAt : Nat} {r : Address}

/-- The history plus the prefix and the whole attempted transaction are
the hash inputs of the next transaction's storage proofs. -/
abbrev observed (landing : BlockInProgress hist) (root : TopLevel.Execution) :=
  didSoFar landing ++ [allTried root]

theorem CodeState.checkpoint (code : Codes landing.state)
    (tried : TriedInNext landing tx admitted root c) :
    wordsOf usdc root.frame.checkpoint.world = (landing.state.getStorage usdc).get := by
  obtain ⟨prep, f, ⟨hp, refund, framed⟩, entry⟩ := tried.2.1
  obtain ⟨_, atBlock, stored⟩ :=
    transaction_prepare_code ProxyCarry.code_size_ne code.proxy hp
  have ordinary : HoldsContractCode prep.input.checkpoint.world usdc := by
    change (prep.input.checkpoint.world.state.getCode usdc).size ≠ 0 ∧
      ¬ isValidDelegation (prep.input.checkpoint.world.state.getCode usdc)
    rw [stored]
    exact ⟨ProxyCarry.code_size_ne, ProxyCarry.code_not_designator⟩
  have noGas : prep.input.message.context.block.rules.stateGas = none := by
    rw [atBlock]
    exact (managerForks_rules landing.fork_mem).1
  have prepared := prepare_accountKept ordinary noGas framed
  have before := transaction_prepare_storageUnchanged (a := usdc)
    (by rw [show landing.state.getCode usdc = PlacePoints.proxyCode from code.proxy]
        exact ProxyCarry.code_size_ne) hp
  obtain ⟨_, _, rfl⟩ := Frame.topLevelExecution?_eq_some entry
  exact congrArg (fun storage => storage.get) (prepared.storage.trans before)

theorem noAdmin_of_callers {execution : TopLevel.Execution}
    (silent : ∀ v ∈ execution.run.visits, v.frameStart = true →
      v.node.start.context.caller ≠ usdcAdmin) : NoAdmin (rootNode execution) := by
  rintro _ ⟨v, mem, start, rfl⟩
  exact silent v mem start

structure Live (landing : BlockInProgress hist) (root : TopLevel.Execution)
    (freshAt readAt : Nat) (r : Address) : Prop where
  reading : Reading hist (observed landing root) freshAt readAt r
  earlier : ∀ e ∈ landing.pre.executions ++ landing.txs.executions, NoAdmin (rootNode e)
  silent : NoAdmin (rootNode root)
  current : Current hist (observed landing root) root
  same : wordsOf usdc root.running.state.world = (landing.state.getStorage usdc).get
  stored : Stored hist (observed landing root) freshAt r (wordsOf usdc root.running.state.world)

theorem Live.of_read (forks : UnderManagerForks hist)
    (read : UsdcRead PlacePoints.proxyCode mainnetCodes.v22 mainnetCodes.lib hist freshAt readAt r)
    (tried : TriedOutside usdc landing tx admitted root c)
    (admin : UsdcAdminSilent hist freshAt c)
    (apart : UsdcSlotsApart hist (observed landing root) r) :
    Live landing root freshAt readAt r := by
  obtain ⟨past, earlier, here⟩ := usdc_admin_silent_callers forks tried admin
  have reading : Reading hist (observed landing root) freshAt readAt r :=
    ⟨forks, read, apart, fun i hi later e mem => noAdmin_of_callers (past i hi later e mem)⟩
  have prior := fun e mem => noAdmin_of_callers (earlier e mem)
  have initial := (reading.landing prior).1
  have checkpoint := CodeState.checkpoint initial.1 tried.1
  have current := (RootCodes.next forks read tried.1).current
    (by rw [checkpoint]; exact initial.2.ready)
    (hist := hist) (run := observed landing root)
    (fun _ => Tracks.of_visit (visitIn_self _))
  have same := current.entry.trans checkpoint
  exact ⟨reading, prior, noAdmin_of_callers here, current, same, by rw [same]; exact initial.2⟩

end Blanc.V4.Usdc.Trace
