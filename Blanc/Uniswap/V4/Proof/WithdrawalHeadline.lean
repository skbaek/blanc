import Blanc.Chain.NoFault
import Blanc.Uniswap.V4.Headline.GasFigure
import Blanc.Uniswap.V4.Headline.WithdrawalTx
import Blanc.Uniswap.V4.Proof.IntegrityCodeHeld
import Blanc.Uniswap.V4.Proof.IntegrityCodeStays
import Blanc.Uniswap.V4.Proof.IntegrityDelegates
import Blanc.Uniswap.V4.Proof.IntegrityFrameRules
import Blanc.Uniswap.V4.Proof.IntegrityKeyFiled
import Blanc.Uniswap.V4.Proof.IntegrityManagerSide
import Blanc.Uniswap.V4.Proof.IntegrityManagerSpan
import Blanc.Uniswap.V4.Proof.IntegrityMulticallDelegates
import Blanc.Uniswap.V4.Proof.IntegrityRequestSpares
import Blanc.Uniswap.V4.Proof.IntegritySelfCalls
import Blanc.Uniswap.V4.Proof.IntegritySpanLock
import Blanc.Uniswap.V4.Proof.IntegrityUnlockEntry
import Blanc.Uniswap.V4.Proof.IntegrityUnlockForwards
import Blanc.Uniswap.V4.Proof.WithdrawalJoinExec
import Blanc.Uniswap.V4.Proof.WithdrawalJoinSubscribed
import Blanc.Uniswap.V4.Proof.WithdrawalTxAdmitted

/-!
# Uniswap v4: a liquidity provider can withdraw (`v4_withdraws`)

The headline `v4_withdraws_headline` (`Headline/WithdrawalTx.lean`), proved at the gas figure
`Lp.walkFigure` (`Headline/GasFigure.lean`), by composing proved pieces:

* the admission and the run: `Lp.withdrawalTx_admitted`, `Lp.sendsAs_of_sendsWith`,
  `Lp.isRunAs_of_sendsAs`;
* integrity over the span, from the walk facts and the carry side's proved pieces, with the filed
  key read off the reading (`keyFiled_of_read`, the user's decision of 2026-12-11 that replaced
  `KeyFiledStatement`): `closedAndSame_of_pieces`, and across the attempt's outside calls
  `outsideCall_samePosition` and `outsideCall_noRequest`;
* the composed withdrawal, `v4_withdrawn_of_headline_parts'`.

The headline's conduct and hash premises give integrity's: `KeptAsReadThroughout` is
`KeptThroughout` for the world as read, `CertainThroughout` gives the zero-address premise and the
first half of `SpanSlotsApart`, and `CallersApartThroughout` the second.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- **The code and callback facts over the span**, from the carry side's proved pieces (C1a, C1
and C3a, each over the blocks after the fresh contracts and over the withdrawal's block). -/
theorem spanCodeFacts {gasFigure : Lp.GasFigure} {hist : History} {freshAt posmFreshAt readAt : Nat}
    {held : Holding} {ask : Ask} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    (forks : UnderManagerForks hist) (readEnds : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (sends : SendsAs gasFigure landing tx admitted held ask) (isRun : IsRunAs landing tx admitted execution) :
    (∀ blk ∈ hist.runs.drop (posmFreshAt + 1), PosmCodeRunsIn (blockDid blk)) ∧
      PosmCodeRunsIn (didSoFar landing ++ [attempt execution]) ∧
      (∀ blk ∈ hist.runs.drop (freshAt + 1), ManagerCallsBackToUnlocker (blockDid blk)) ∧
      ManagerCallsBackToUnlocker (didSoFar landing ++ [attempt execution]) := by
  have placed := readEnds.1
  have heldBlocks := posmCodeHeldStatement hist freshAt posmFreshAt readAt forks placed
  refine ⟨codeStaysStatement posmDelegatesToSelf hist freshAt posmFreshAt readAt forks placed heldBlocks,
    codeStaysInSpanStatement posmDelegatesToSelf gasFigure hist freshAt posmFreshAt readAt held ask landing
      tx admitted execution forks readEnds sends isRun heldBlocks
      (posmCodeHeldInSpanStatement gasFigure hist freshAt posmFreshAt readAt held ask landing tx admitted
        execution forks readEnds sends isRun),
    managerCallbackStatement hist freshAt posmFreshAt readAt forks placed,
    managerCallbackInSpanStatement gasFigure hist freshAt posmFreshAt readAt held ask landing tx admitted
      execution forks readEnds sends isRun⟩

/-- **The companion's conclusion from the proved pieces**: `ClosedAndSameThroughout` from the
companion's premises, the filed key read off the reading (`keyFiled_of_read`), and no call from
the zero address after the reading. It is `v4_position_kept_throughout_of_pieces` without
`PosmPastRules`, `KeyFiledStatement` and `PastCallersSlotsApart`, which only the deleted C4
needed, with the carry (`spanLanding`, `spanGood`) and the code facts proved. -/
theorem closedAndSame_of_pieces {gasFigure : Lp.GasFigure} {hist : History}
    {freshAt posmFreshAt readAt : Nat} {held : Holding} {ask : Ask} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    {read : World} (forks : UnderManagerForks hist)
    (readEnds : ReadAtBlockEnds hist freshAt posmFreshAt readAt held) (atRead : AtBlockEnd hist readAt read)
    (sends : SendsAs gasFigure landing tx admitted held ask) (isRun : IsRunAs landing tx admitted execution)
    (kept : KeptThroughout hist readAt landing execution read held.t)
    (noZero : NoCallFromZeroThroughout hist readAt landing execution)
    (apart : SpanSlotsApart hist readAt landing execution held read) :
    ClosedAndSameThroughout hist readAt landing execution read held.t := by
  obtain ⟨runs, runsSpan, callsBack, callsBackSpan⟩ := spanCodeFacts forks readEnds sends isRun
  obtain ⟨inHist, readEq⟩ := atRead
  have filed : KeyFiled read held.t := by
    rw [readEq]
    exact keyFiled_of_read readEnds inHist
  have landed := spanLanding posmFrameRules forks readEnds ⟨inHist, readEq⟩ isRun runs runsSpan callsBack
    callsBackSpan filed kept noZero apart
  have good := spanGood posmUnlockEntry posmUnlockForwards posmMulticallDelegates posmCallsSelfOutsideRows
    posmFrameRules posmRequestSpares forks readEnds ⟨inHist, readEq⟩ sends isRun runs runsSpan callsBack
    callsBackSpan filed kept noZero apart
  exact ⟨landed.atLanding.1.1, landed.atLanding.1.2.2,
    ⟨landed.blocks.nobody, landed.nobody, fun c member out => (good c member out).1⟩,
    ⟨landed.blocks.same, landed.same, fun c member out => (good c member out).2.1⟩⟩

end Blanc.V4.Proof

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof

/-- **Uniswap v4: a liquidity provider can withdraw**, at the gas figure `Lp.walkFigure`.

The block admits the withdrawal transaction (`Lp.withdrawalTx_admitted`), so the provider's
choices give `SendsAs` (`Lp.sendsAs_of_sendsWith`) and its call has a run (`Lp.isRunAs_of_sendsAs`).
For that run, the headline's conduct premise is integrity's for the world as read, its certain
premises give integrity's zero-address and hash premises, and integrity
(`closedAndSame_of_pieces`, `outsideCall_samePosition`, `outsideCall_noRequest`) gives the
composed theorem's `same`, `outsideKept` and `subscriberLock`. A subscriber's notification
returns at every address (`spawnedChildReturns`). -/
theorem v4_withdraws : v4_withdraws_headline Lp.walkFigure := by
  intro hist freshAt posmFreshAt readAt held ask landing choice sig forks readEnds subscriberSet sendsWith
  obtain ⟨admitted, admits, -, -⟩ :=
    Lp.withdrawalTx_admitted landing held ask choice sig sendsWith.2.2.2.1 sendsWith.2.2.2.2.1
  have sends := Lp.sendsAs_of_sendsWith sendsWith admits
  obtain ⟨execution, run⟩ := Lp.isRunAs_of_sendsAs sends
  refine ⟨execution, ⟨admitted, admits, run⟩,
    fun books keptAsRead behave minimaMet certain callersApart => ?_⟩
  obtain ⟨inHist, -⟩ := readEnds.2.1
  have atRead : AtBlockEnd hist readAt (stateWorld hist.runs[readAt].post.state) := ⟨inHist, rfl⟩
  have kept := keptAsRead _ atRead
  have apart : SpanSlotsApart hist readAt landing execution held
      (stateWorld hist.runs[readAt].post.state) := ⟨certain.2, callersApart _ atRead⟩
  obtain ⟨runs, runsSpan, callsBack, callsBackSpan⟩ := spanCodeFacts forks readEnds sends run
  have filed := keyFiled_of_read readEnds inHist
  have closed := closedAndSame_of_pieces forks readEnds atRead sends run kept certain.1 apart
  have same := Lp.samePosition_at_call_of_integrity forks readEnds sends run atRead closed
  have outsideKept := outsideCall_samePosition posmUnlockEntry posmUnlockForwards posmMulticallDelegates
    posmCallsSelfOutsideRows posmFrameRules posmRequestSpares forks readEnds atRead sends run runs runsSpan
    callsBack callsBackSpan filed kept certain.1 apart
  have subscriberLock : held.subscribed = true → ∀ c ∈ callsAmong (ownCalls [attempt execution]),
      ¬ Lp.Ours c.call.message.context → Lp.NoRequest c.call.start → Lp.NoRequest c.after :=
    fun _ => outsideCall_noRequest posmUnlockEntry posmUnlockForwards posmMulticallDelegates
      posmCallsSelfOutsideRows posmFrameRules posmRequestSpares forks readEnds atRead sends run runs
      runsSpan callsBack callsBackSpan filed kept certain.1 apart
  exact v4_withdrawn_of_headline_parts' forks
    (Lp.sendsAs_of_le (Lp.tightFigure_le_walkFigure _ _ _ _) sends) run behave minimaMet certain readEnds same
    subscriberSet (fun _ a => spawnedChildReturns a) outsideKept subscriberLock

end Blanc.V4.Headline
