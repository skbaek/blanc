import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinPayments
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinHeadlinePremises
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinTx
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalTakeFigure

/-!
# The withdrawal is withdrawn, from the headline's pieces

`v4_withdrawn_of_sends` took the join's premises (`joined`) and what each actual removal site owes
the two takes (`payments`). Both now come from the headline's own pieces:
`Lp.joinPremises_of_headline'` gives `joined` from `CertainThroughout`, and
`Lp.removalPaymentSite_of_execution` gives `payments` from the transaction.
`v4_withdrawn_of_headline_parts` is `Withdrawn` with both discharged, at the walks' figure
`Lp.walkFigure`, through `v4_withdrawn_of_sendsAt` at what the figure reads where the transaction
lands: the removal's modification (`Lp.modifyNeed landing.world held ask`, which the removal's
need is within, `Lp.modifyWithin_need`) and the send's tariff (`Lp.etherTariffIn landing.world held
ask`): `payments` with the pair's tariffs (`Lp.removalPaymentSiteAt_of_execution`), and the walks'
floor at both within the walks' figure (`Lp.tightFloor_le`).
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Headline
open Blanc.Lift.UniswapV4 PoolManager.GasModify PositionManager.GasCallback
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (managerWord)
open Proof

/-- **What each actual removal site owes the two takes, the first take's send charged at most the
tariff read where the transaction lands**: `Lp.removalPaymentSite_of_execution`, and the pair's
tariffs at `Lp.etherTariffIn landing.world held ask` (`Lp.pairTariffs_of_removal`): the removal
keeps every account but the manager's, the recipient is not the manager (`RecipientFits`), and the
sender, warm where the call starts (`Lp.sender_warm_at_entry`), is warm at the site
(`Lp.warm_at_removalSite`). -/
theorem Lp.removalPaymentSiteAt_of_execution {hist : History}
    {freshAt posmFreshAt readAt : Nat} {gasFigure : Lp.GasFigure} {M T0 : Nat}
    {held : Holding} {ask : Ask} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution} {books : RuleBooks}
    (forks : UnderManagerForks hist)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution)
    (behave : CurrenciesBehave books hist freshAt landing (ownCall execution) held ask payDepth
      (PlainRecipient hist readAt landing ask.recipient))
    (minimaMet : MinimaMet held ask (attempt execution))
    (joined :
      let W := execution.running.state.world
      let S := Lp.landingSeeds landing execution W held.t
      let B := books.forCurrency1
      (landing.state.getCode manager = managerCode ∧ landing.state.getCode Posm.addr = Posm.code) ∧
      (Lp.poolKey W held.t = held.pool ∧ Lp.NoRemovalHook (Lp.poolKey W held.t) ∧
        Lp.ApprovedOrOwner W held.owner held.t ∧ ask.amount ≤ Lp.liquidity W held.t ∧
        Lp.WordsApart W held.t) ∧
      (B.token.addr ≠ manager ∧ B.token.addr ≠ Posm.addr) ∧
      (held.pool.currency0 ≠ 0 → held.pool.currency0 ≠ manager ∧ held.pool.currency0 ≠ Posm.addr) ∧
      held.pool.currency0.toU256.toNat < held.pool.currency1.toU256.toNat ∧
      ((∃ Gh, Proof.RelOn S W Gh) ∧ (∀ pre ∈ (Lp.position W held.t).readPre, pre ∈ S) ∧
        LockFactsOn S W ∧ Proof.PreApart (S ++ constantPres) ∧ Locked W ∧
        (B.token.balance W manager < 2 ^ 127 →
          (held.pool.currency0 ≠ 0 → books.forCurrency0.token.balance W manager < 2 ^ 127) →
          ∀ i : Fin 2, Lp.owed W held.t ask.amount i < 2 ^ 127)) ∧
      (deltaPre Posm.addr (Lp.poolKey W held.t).currency0 ∈ S ∧
        deltaPre Posm.addr (Lp.poolKey W held.t).currency1 ∈ S ∧
        bitmapPre (Lp.poolKey W held.t)
          (PoolManager.flipWordPos (PoolManager.intW (Lp.position W held.t).lo.val)
            (PoolManager.intW (Lp.poolKey W held.t).tickSpacing.val)).toInt ∈ S ∧
        bitmapPre (Lp.poolKey W held.t)
          (PoolManager.flipWordPos (PoolManager.intW (Lp.position W held.t).hi.val)
            (PoolManager.intW (Lp.poolKey W held.t).tickSpacing.val)).toInt ∈ S) ∧
      Proof.PreApart (S ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr B.token.addr] ++
        constantPres) ∧
      ∀ a, (∀ b ∈ B.token.reads ++ B.allowanceReads,
          manager ≠ b ∧ (Lp.callbackWorld W a).state.Protected b) ∧
        TokenState (S ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr B.token.addr]) B.token 0
          (Lp.callbackWorld W a) 0 ∧
        (∀ s, B.allowance (Lp.callbackWorld W a) manager s = 0) ∧
        ((Lp.callbackWorld W a).state.get B.token.addr).code.size ≠ 0 ∧
        Lp.FirstAt held.pool.currency0 books.forCurrency0
          (S ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr B.token.addr]) 0 0
          (Lp.callbackWorld W a))
    (read : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (same : ∀ inHist : readAt < hist.runs.length,
      SamePosition held.t (stateWorld hist.runs[readAt].post.state) execution.running.state.world)
    (unsubscribed : held.subscribed = false)
    (within : Lp.ModifyWithin execution.running.state.world held.owner held.t ask.amount M)
    (need : Lp.withdrawGasFloorAt M (Lp.pairNeed held.pool.currency0 T0 (ask.gas.forSide .token0)
      (ask.gas.forSide .token1)) ≤ gasFigure landing.block.fork landing.world held ask) :
    ∀ callback state site access after,
      Lp.NegativeRemovalSite execution.running.state.world execution.frame.message.context
        execution.running.state.machine.gasLeft held.t ask.amount ask.min0.val ask.min1.val
        ask.recipientWord callback state site access →
      Lp.ActualCallback ⟨0, execution.frame.message.context, execution.running.state⟩ callback state →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld execution.running.state.world held.owner) site.state
          (Lp.valsWith execution.running.state.world held.owner held.t ask.amount ask.min0.val
            ask.min1.val) site.state.machine.gasLeft access)
        delta fees after charge) →
      Lp.RemovalPaymentSiteAt (Lp.etherTariffIn landing.world held ask) (ownCall execution).made
        execution.running.state.world held.owner held.t ask.amount ask.min0.val ask.min1.val
        ask.recipient books.forCurrency0 books.forCurrency1
        (Lp.landingSeeds landing execution execution.running.state.world held.t) site access after := by
  intro callback state site access after atSite actual receipt
  obtain ⟨paying, kept, recipient, fork⟩ := Lp.removalPaymentSiteKept_of_execution forks sends run
    behave minimaMet joined read same unsubscribed within need callback state site access after atSite actual receipt
  exact ⟨paying, Lp.pairTariffs_of_removal joined.1.2 sends run kept sends.2.1.1.1
    (Lp.warm_at_removalSite atSite actual (Lp.sender_warm_at_entry joined.1.2 sends run)) fork
    recipient⟩

end Blanc.V4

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
    Withdrawn books held ask landing tx execution ∧
      Lp.RemovalCallIs held ask execution.running.state.world (executionDid execution) := by
  have joined := Lp.joinPremises_of_headline' forks read sends run behave certain same
  obtain ⟨code, ⟨pool, -, -, part, apart⟩, -, -, -, ⟨⟨Gh, related⟩, listed, -⟩, -⟩ := id joined
  have holds := (Lp.positionParts_of_same read sends.1 same).2.2.2.2
  have within := Lp.modifyWithin_need code sends run held.owner related listed holds part apart
  have key : (Lp.position landing.world held.t).key = held.pool := by
    rw [← Lp.position_tie code sends run (w := execution.running.state.world) rfl held.t]
    exact pool
  have need := Lp.tightFloor_le landing.block.fork landing.world held ask unsubscribed
  rw [key] at need
  exact v4_withdrawn_of_sendsAt forks sends run behave minimaMet joined read same unsubscribed
    (Lp.removalPaymentSiteAt_of_execution forks sends run behave minimaMet joined read same
      unsubscribed within need)
    within need outsideKept

end Blanc.V4.Headline
