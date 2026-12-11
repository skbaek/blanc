import Blanc.Chain.NoFault
import Blanc.Uniswap.V4.Headline.GasFigure
import Blanc.Uniswap.V4.Headline.WithdrawalTx
import Blanc.Uniswap.V4.Proof.IntegrityHeadline
import Blanc.Uniswap.V4.Proof.IntegritySpanLock
import Blanc.Uniswap.V4.Proof.WithdrawalJoinExec
import Blanc.Uniswap.V4.Proof.WithdrawalJoinSubscribed
import Blanc.Uniswap.V4.Proof.WithdrawalTxAdmitted

/-!
# Uniswap v4: a liquidity provider can withdraw (`v4_withdraws`)

The headline `v4_withdraws_headline` (`Headline/WithdrawalTx.lean`), proved at the gas figure
`Lp.walkFigure` (`Headline/GasFigure.lean`), by composing proved pieces:

* the admission and the run: `Lp.withdrawalTx_admitted`, `Lp.sendsAs_of_sendsWith`,
  `Lp.isRunAs_of_sendsAs`;
* integrity over the span (`Proof/IntegrityHeadline.lean`), from the walk facts and the carry
  side's proved pieces, with the filed key read off the reading (`keyFiled_of_read`):
  `closedAndSame_of_pieces`, and across the attempt's outside calls `outsideCall_samePosition` and
  `outsideCall_noRequest`;
* the composed withdrawal, `v4_withdrawn_of_headline_parts'`.

The headline's conduct and hash premises give integrity's: `KeptAsReadThroughout` is
`KeptThroughout` for the world as read, `CertainThroughout` gives the zero-address premise and the
first half of `SpanSlotsApart`, and `CallersApartThroughout` the second.
-/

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
