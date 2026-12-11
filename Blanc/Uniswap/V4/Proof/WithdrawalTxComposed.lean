import Blanc.Uniswap.V4.Proof.WithdrawalJoinSubscribed
import Blanc.Uniswap.V4.Proof.WithdrawalTxAdmitted

/-!
# The withdrawal is withdrawn, for the deterministic withdrawal transaction

`v4_withdrawn_of_tx` is `v4_withdrawn_of_headline_parts'` with the transaction determined
(`Lp.withdrawalTx`) and the headline's `Lp.SendsWith` in place of `SendsAs`: the admission record is
the block's own (`IsRun`), and the bridge `Lp.sendsAs_of_sendsWith` supplies `SendsAs` for it. The
execution stays bound, as in the headline.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4

/-- **Uniswap v4: a liquidity provider can withdraw**, from the headline's pieces, for the
deterministic withdrawal transaction `Lp.withdrawalTx`: `v4_withdrawn_of_headline_parts'` with
`Lp.SendsWith` (at the walks' gas figure) in place of `SendsAs`, and the block's run of the
transaction (`IsRun`) in place of a run for a given admission. -/
theorem v4_withdrawn_of_tx {hist : History} {freshAt posmFreshAt readAt : Nat}
    {held : Holding} {ask : Ask} {landing : BlockInProgress hist} {choice : Lp.TxChoice}
    {sig : Lp.Signature} {execution : TopLevel.Execution} {books : RuleBooks}
    (forks : UnderManagerForks hist)
    (sends : Lp.SendsWith Lp.walkFigure landing held ask choice sig)
    (run : IsRun landing (Lp.withdrawalTx landing held ask choice sig) execution)
    (behave : CurrenciesBehave books hist freshAt landing (ownCall execution) held ask payDepth
      (PlainRecipient hist readAt landing ask.recipient))
    (minimaMet : MinimaMet held ask (attempt execution))
    (certain : CertainThroughout hist readAt landing execution held)
    (read : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (same : ∀ inHist : readAt < hist.runs.length,
      SamePosition held.t (stateWorld hist.runs[readAt].post.state) execution.running.state.world)
    (subscriberSet : held.subscribed = true → ∀ inHist : readAt < hist.runs.length,
      Lp.subscriber (stateWorld hist.runs[readAt].post.state) held.t ≠ 0)
    (subscriberReturns : held.subscribed = true →
      ∀ a, PositionManager.GasUnsubscribe.SubscriberReturns a)
    (outsideKept : ∀ c ∈ callsAmong (ownCalls [attempt execution]),
      ¬ Lp.Ours c.call.message.context → SamePosition held.t c.call.start c.after)
    (subscriberLock : held.subscribed = true → ∀ c ∈ callsAmong (ownCalls [attempt execution]),
      ¬ Lp.Ours c.call.message.context → Lp.NoRequest c.call.start → Lp.NoRequest c.after) :
    Withdrawn books held ask landing (Lp.withdrawalTx landing held ask choice sig) execution := by
  obtain ⟨admitted, admits, runAs⟩ := run
  exact v4_withdrawn_of_headline_parts' forks (Lp.sendsAs_of_sendsWith sends admits) runAs behave
    minimaMet certain read same subscriberSet subscriberReturns outsideKept subscriberLock

end Blanc.V4.Headline
