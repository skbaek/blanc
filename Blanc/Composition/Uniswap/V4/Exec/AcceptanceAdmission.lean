import Blanc.Composition.Uniswap.V4.Exec.AcceptanceHolding
import Blanc.Composition.Uniswap.V4.Exec.AcceptanceIntrinsic
import Blanc.Uniswap.V4.HexJoin
import Blanc.Uniswap.V4.Proof.SolvencyShared
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinSeeds
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinTx
import Blanc.Chain.EtherHistoryBalance
import Blanc.Chain.PlainKept

/-! # The recorded withdrawal request and its admitted sender

The calldata is checked one ABI word at a time. The transaction's own
call is among the attempts covered by the sender restriction. Admission
rules out a sender whose code is the manager runtime. -/

namespace Blanc.V4.Witness.Acceptance

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline
open WidenedRequest (held ask)

/-- Reading the six recorded storage words yields the stated holding.
Matching those words to the actual block end still uses `HoldingSlotsAgree`. -/
theorem holding_tx115 : Withdrawal.heldAsB BlockEnd.reading held = true := by
  apply (Withdrawal.heldAsB_iff _ _).mpr
  have info : Posm.infoAt BlockEnd.reading held.t =
      0x98316e8405502774a5d0a0761276b5d26505a8195c19051698fcfd40fcef8800 := by decide +kernel
  have pool : Lp.poolKeyAt BlockEnd.reading held.t = held.pool := by
    rw [Lp.poolKeyAt, Posm.poolKeyPreAt, info]
    decide +kernel
  refine ⟨by decide, by decide +kernel, pool, ?_, ?_⟩
  · rw [Lp.liquidityAt, Lp.positionAt, pool, info]
    decide +kernel
  · rw [Lp.hasSubscriberAt, info]
    decide +kernel

private theorem input_hex : txInputHex = WidenedRequest.txData := by
  simp only [txInputHex, WidenedRequest.txData, String.reduceAppend]

/-- Every byte of the recorded data agrees with the owner's request. -/
theorem calldata_tx115 : requestOf held ask = tx.data := by
  have decoded : Hex.toBytes txInputHex = some (requestOf held ask) := by
    simp only [input_hex]
    change Hex.toBytes WidenedRequest.txData = some (removalCallWith held.pool held.t ask)
    unfold removalCallWith Lp.abiBytes
    rw [Lp.unlockData_length, selModifyLiquidities_eq,
      show List.replicate ((32 - 576 % 32) % 32) (0 : UInt8) = [] from rfl, List.append_nil]
    unfold WidenedRequest.txData
    have acts : Lp.abiBytes Lp.actions = wordOf 2 ++ wordOf (0x0111 * 2 ^ 240) := by decide +kernel
    have dec : Lp.abiBytes (Lp.decreaseParamsWith held.t ask.amount ask.min0.val ask.min1.val) =
        wordOf 192 ++ Lp.decreaseParamsWith held.t ask.amount ask.min0.val ask.min1.val := by
      decide +kernel
    have pair : Lp.abiBytes (Lp.takePairParams held.pool.currency0 held.pool.currency1 ask.recipientWord) =
        wordOf 96 ++ Lp.takePairParams held.pool.currency0 held.pool.currency1 ask.recipientWord := by
      decide +kernel
    simp only [Lp.unlockDataWith, acts, dec, pair]
    simp only [Lp.decreaseParamsWith, Lp.takePairParams, ← List.append_assoc]
    iterate 21
      refine HexJoin.toBytes_append ?_ (by decide +kernel)
    decide +kernel
  simp only [tx, decoded, Option.getD_some]

/-- An admitted typed transaction must carry the landing block's chain ID. -/
theorem chain_tx115 {hist : History} {landing : BlockInProgress hist}
    {execution : TopLevel.Execution} (observed : IsRun landing tx execution) :
    landing.block.chainId = 1 := by
  obtain ⟨_, h, _⟩ := observed
  unfold AdmittedNext Transaction.admit at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := Except.bind_eq_ok h
  dsimp only at h
  obtain ⟨_, checked, _⟩ := Except.bind_eq_ok h
  unfold checkTransaction at checked
  obtain ⟨_, _, checked⟩ := Except.bind_eq_ok checked
  obtain ⟨⟨⟩, ok, _⟩ := Except.bind_eq_ok checked
  have idOk := Except.mapError_eq_ok_iff.mp ok
  simp only [checkTransactionChainId, tx] at idOk
  split at idOk
  · exact (by assumption : 1 = landing.block.chainId).symm
  cases idOk

/-- The signed request ran the position manager itself. Its caller was
the sender admitted for that transaction. -/
theorem entry_tx115 {hist : History} {readAt freshAt posmFreshAt : Nat}
    {landing : BlockInProgress hist} {execution : TopLevel.Execution} {adm : Transaction.Admitted}
    (forks : UnderManagerForks hist)
    (contracts : ContractsInPlaceBy hist freshAt posmFreshAt readAt)
    (next : AdmittedNext landing tx adm) (ran : IsRunAs landing tx adm execution) :
    Lp.RunsPosm (ownCall execution).made.call.message.context ∧
      sentBy (ownCall execution).made.call = adm.sender := by
  obtain ⟨prep, f, prepares, entry⟩ := ran
  have frameEq := (Lp.entered_of_prepares next landing.gasLimit_lt prepares entry).1
  obtain ⟨-, recipient, -, code, caller, -⟩ := Lp.prepare_frame_of_carries
    (managerForks_rules landing.fork_mem).1 (show Lp.FeeMarket tx from trivial)
    (cd := tx.data) ⟨rfl, rfl, rfl⟩ (Lp.posmInPlace_of_fresh landing forks contracts.1.2) prepares
  change Lp.RunsPosm execution.frame.message.context ∧ execution.frame.message.context.caller = adm.sender
  rw [frameEq]
  exact ⟨⟨recipient, code⟩, caller⟩

/-- The transaction's recovered sender is the owner on any such landing. -/
theorem signature_tx115 {hist : History} {readAt freshAt posmFreshAt : Nat}
    (landing : BlockInProgress hist) (execution : TopLevel.Execution)
    (forks : UnderManagerForks hist)
    (contracts : ContractsInPlaceBy hist freshAt posmFreshAt readAt)
    (chain : landing.block.chainId = 1)
    (observed : IsRun landing tx execution)
    (senders : ∀ made inside after, Item.call made inside after ∈ everywhere [attempt execution] →
      Lp.RunsPosm made.message.context → sentBy made = WidenedRequest.held.owner ∨ sentBy made = manager) :
    signatureInputs = true := by
  obtain ⟨adm, next, ran⟩ := observed
  obtain ⟨root, caller⟩ := entry_tx115 forks contracts next ran
  have who := senders (ownCall execution).made.call
    (keeping Lp.Ours (ownCall execution).made.inside) (ownCall execution).made.after
    (mem_everywhere (show attempt execution ∈ [attempt execution] from List.mem_cons_self)) root
  rw [caller] at who
  have owner := who.resolve_right (sender_ne_of_code managerCode_size_gt_designator
    (Lp.managerInPlace_of_fresh landing forks contracts.1.1) (transaction_admitted_sender_code next))
  have recovered := transaction_admitted_sender next
  rw [chain, owner] at recovered
  simp only [signatureInputs, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨calldata_tx115, recovered⟩

end Blanc.V4.Witness.Acceptance
