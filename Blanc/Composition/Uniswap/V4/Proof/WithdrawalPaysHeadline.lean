import Blanc.Chain.NoFault
import Blanc.Composition.Uniswap.V4.Headline.GasFigure
import Blanc.Composition.Uniswap.V4.Headline.WithdrawalPays
import Blanc.Composition.Uniswap.V4.Proof.IntegritySpanLock
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinExec
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinSubscribed
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalTxAdmitted
import Blanc.Composition.Uniswap.V4.Proof.SubscriberHistory
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalPaysUndisturbed

/-!
# Uniswap v4: what a withdrawal pays, from a reading at a block's end (`v4_withdrawal_pays`)

The headline `v4_withdrawal_pays_headline` (`Headline/WithdrawalPays.lean`), proved at the gas
figure `Lp.walkFigure` (`Headline/GasFigure.lean`), by composing proved pieces:

* the admission and the run: `Lp.withdrawalTx_admitted`, `Lp.sendsAs_of_sendsWith`,
  `Lp.isRunAs_of_sendsAs`;
* the one conduct premise gives integrity's over the span (`keptThroughout_of_conduct`), and with
  the certain premises integrity holds (`closedAndSame_of_pieces`): the position where the
  transaction's call starts is the one read (`Lp.samePosition_at_call_of_integrity`), and across
  the attempt's outside calls it is the same (`outsideCall_samePosition`, `outsideCall_noRequest`);
* the composed withdrawal and its removal, `v4_withdrawn_of_headline_parts'`;
* what the removal is paid, from the reading: `paidFromReading_of_undisturbed`, with its second
  clause from the conduct premise (`undisturbed_before_removal`) and the pool's two currencies
  apart from the join's premises (`Lp.joinPremises_of_headline'`).
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof

/-- **Uniswap v4: what a withdrawal pays**, at the gas figure `Lp.walkFigure`.

The block admits the withdrawal transaction (`Lp.withdrawalTx_admitted`), so the provider's
choices give `SendsAs` (`Lp.sendsAs_of_sendsWith`) and its call has a run (`Lp.isRunAs_of_sendsAs`).
For that run, the conduct premise gives integrity's (`keptThroughout_of_conduct`); with the certain
premises integrity gives the composed theorem's `same`, `outsideKept` and `subscriberLock`, and the
composed theorem (`v4_withdrawn_of_headline_parts'`) the withdrawal and its removal
(`Lp.RemovalCallIs` where the call starts). What the removal is paid is then read off the reading
(`paidFromReading_of_undisturbed`): no liquidity call on the position comes between the reading and
the removal (`undisturbed_before_removal`, from the same conduct premise), and the pool's currencies
are in order (`Lp.joinPremises_of_headline'`), so apart. A subscriber's notification returns at
every address (`spawnedChildReturns`). -/
theorem v4_withdrawal_pays : v4_withdrawal_pays_headline Lp.walkFigure := by
  intro hist freshAt posmFreshAt readAt held ask landing choice sig read atEnd forks reading sendsWith
  obtain ⟨inHist, rfl⟩ := atEnd
  obtain ⟨readEnds, order⟩ := reading
  have atRead : AtBlockEnd hist readAt (stateWorld hist.runs[readAt].post.state) := ⟨inHist, rfl⟩
  obtain ⟨admitted, admits, -, -⟩ :=
    Lp.withdrawalTx_admitted landing held ask choice sig sendsWith.2.2.2.1 sendsWith.2.2.2.2.1
  have sends := Lp.sendsAs_of_sendsWith sendsWith admits
  obtain ⟨execution, run⟩ := Lp.isRunAs_of_sendsAs sends
  refine ⟨execution, ⟨admitted, admits, run⟩, fun books quiet behave minimaMet virtually => ?_⟩
  obtain ⟨certain, callersApart, zeroCodeless⟩ := virtually
  have subscriberSet : SubscriberSetAtBlockEnd hist readAt held := fun sub =>
    subscriber_set_at_block_end forks readEnds (order sub) certain.2 (zeroCodeless sub) sub
  have apart : SpanSlotsApart hist readAt landing execution held (stateWorld hist.runs[readAt].post.state) :=
    ⟨certain.2, callersApart inHist⟩
  have kept := keptThroughout_of_conduct forks readEnds atRead sends run quiet certain.1 apart
  obtain ⟨runs, runsSpan, callsBack, callsBackSpan⟩ := spanCodeFacts forks readEnds sends run
  have filed := keyFiled_of_read forks readEnds inHist (certain.2 inHist).1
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
  obtain ⟨withdrawn, is⟩ := v4_withdrawn_of_headline_parts' forks sends run behave minimaMet certain
    readEnds same subscriberSet (fun _ a => spawnedChildReturns a) outsideKept subscriberLock
  have ordered : held.pool.currency0.toU256.toNat < held.pool.currency1.toU256.toNat :=
    (Lp.joinPremises_of_headline' forks readEnds sends run behave certain same).2.2.2.2.1
  have distinct : held.pool.currency0 ≠ held.pool.currency1 := fun eq => by
    rw [eq] at ordered
    exact Nat.lt_irrefl _ ordered
  refine ⟨withdrawn, ?_⟩
  refine paidFromReading_of_undisturbed (ask := ask) (books := books)
    (read := stateWorld hist.runs[readAt].post.state) (W0 := execution.running.state.world) forks readEnds atRead
    certain admits run same distinct withdrawn.2 is ?_
  intro count removal _ first only
  exact undisturbed_before_removal forks readEnds atRead sends run quiet certain.1 apart only first

end Blanc.V4.Headline
