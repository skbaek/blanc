import Blanc.Uniswap.V4.Proof.WithdrawalJoinPayments
import Blanc.Uniswap.V4.Proof.WithdrawalJoinHeadlinePremises
import Blanc.Uniswap.V4.Proof.WithdrawalJoinTx

/-!
# The withdrawal is withdrawn, from the headline's pieces

`v4_withdrawn_of_sends` took the join's premises (`joined`) and what each actual removal site owes
the two takes (`payments`). Both now come from the headline's own pieces:
`Lp.joinPremises_of_headline'` gives `joined` from `CertainThroughout`, and
`Lp.removalPaymentSite_of_execution` gives `payments` from the transaction.
`v4_withdrawn_of_headline_parts` is `Withdrawn` with both discharged.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift

/-- **The withdrawal is withdrawn, from the headline's pieces.**

Headline pieces: `forks`, `sends` (at the walks' gas figure `Lp.walkFigure`), `run`, `behave`, `minimaMet`, `certain`, `read`, `same`.

Two hypotheses remain beside them:
* `unsubscribed`: the position has no subscriber; the subscribed case is being split off and
  proved separately.
* `outsideKept`: across each call the two contracts make to outside code in what the call
  tried, the position is the same (integrity across outside calls, `outsideCall_samePosition`).
  From it the position is the same from where the removal returns to where the call returns
  (`withdrawal_payout_samePosition_any`, inside `v4_withdrawn_of_sends`).

`joined` (`Lp.joinPremises_of_headline'`, from `certain`) and `payments`
(`Lp.removalPaymentSite_of_execution`) are discharged. -/
theorem v4_withdrawn_of_headline_parts {hist : History}
    {freshAt posmFreshAt readAt : Nat}
    {held : Holding} {ask : Ask} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution} {books : RuleBooks}
    (forks : UnderManagerForks hist)
    (sends : SendsAs Lp.walkFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution)
    (behave : CurrenciesBehave books hist freshAt landing (ownCall execution) held ask payDepth
      (PlainRecipient hist readAt landing ask.recipient))
    (minimaMet : MinimaMet held ask (attempt execution))
    (certain : CertainThroughout hist readAt landing execution held)
    (read : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (same : ∀ inHist : readAt < hist.runs.length,
      SamePosition held.t (stateWorld hist.runs[readAt].post.state) execution.running.state.world)
    (unsubscribed : held.subscribed = false)
    (outsideKept : ∀ c ∈ callsAmong (ownCalls [attempt execution]), ¬ Lp.Ours c.call.message.context →
      SamePosition held.t c.call.start c.after) :
    Withdrawn books held ask landing tx execution :=
  have joined := Lp.joinPremises_of_headline' forks read sends run behave certain same
  v4_withdrawn_of_sends forks sends run behave minimaMet joined read same unsubscribed
    (Lp.removalPaymentSite_of_execution forks sends run behave minimaMet joined read same
      unsubscribed)
    outsideKept

end Blanc.V4.Headline
