import Blanc.Uniswap.V4.Application.WithdrawalPayment
import Blanc.Uniswap.V4.Exec.AcceptanceHolding
import Blanc.Uniswap.V4.Exec.AcceptanceMinimaReading
import Blanc.Uniswap.V4.Exec.AcceptanceSignature
import Blanc.Uniswap.V4.Headline.TokenTheorems

/-! # Position 484266, transaction 115 in block 26,505,970

Use the block-end holding, the landing gas inputs and the price at removal
at their respective points in the history. The signature and holding checks
are the Boolean results recorded in their own modules. -/

namespace Blanc.V4.Witness.Acceptance

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Exec Blanc.V4.Headline

def pricedAsk : Ask :=
  { WidenedRequest.ask with gas := ⟨0, usdcTransferGasFresh⟩ }

/-- The position and ticks used for pricing, in the state before the transaction. -/
def LandingReads (w : World) : Prop :=
  let p := Lp.position w WidenedRequest.held.t
  p.key.currency0 = 0 ∧ p.lo.val = -200824 ∧ p.hi.val = -197312 ∧
    tick w p.key = -201777 ∧
    (tickInfo w p.key p.lo.val).liquidityGross = 3259719039773903867 ∧
    (tickInfo w p.key p.hi.val).liquidityGross = 2150416333532927

theorem figure_of_landing_reads {w : World} {fork : Fork} (reads : LandingReads w)
    (nonce : (w.state.get WidenedRequest.held.owner).nonce = 368)
    (code : (w.state.get WidenedRequest.held.owner).code.size = 0) :
    Lp.walkFigure fork w WidenedRequest.held pricedAsk = 180245 := by
  obtain ⟨eth, lo, hi, atTick, grossLo, grossHi⟩ := reads
  have tariff : Lp.etherTariffIn w WidenedRequest.held pricedAsk = 9100 := by
    have plain : getDelegatedCodeAddress (w.state.get WidenedRequest.held.owner).code = none := by
      unfold getDelegatedCodeAddress
      apply ite_eq_right
      intro delegated
      have size := delegated.1
      rw [code] at size
      exact (show 0 ≠ eoaDelegatedCodeLength by decide) size
    have live : ¬ (w.state.get WidenedRequest.held.owner).isEmpty := by
      intro empty
      exact (show (368 : UInt64) ≠ 0 by decide) (nonce.symm.trans empty.2.1)
    unfold Lp.etherTariffIn
    rw [show pricedAsk.recipient = WidenedRequest.held.owner from rfl, plain,
      decide_eq_false live, decide_eq_true rfl]
    rfl
  unfold Lp.walkFigure
  dsimp only
  rw [grossLo, grossHi, atTick, lo, hi, decide_eq_true eth, tariff]
  decide +kernel

theorem reading_of_slots {hist : History} {readAt freshAt posmFreshAt : Nat}
    (contracts : ContractsInPlaceBy hist freshAt posmFreshAt readAt)
    (inHist : readAt < hist.runs.length)
    (slots : BlockEnd.HoldingSlotsAgree (stateWorld hist.runs[readAt].post.state))
    (checked : Withdrawal.heldAsB BlockEnd.reading WidenedRequest.held = true) :
    ReadAndWorld hist freshAt posmFreshAt readAt WidenedRequest.held
      (stateWorld hist.runs[readAt].post.state) := by
  refine ⟨⟨contracts, BlockEnd.heldAtBlockEnd_of_slots inHist slots checked,
    by decide, ?_⟩, ?_, inHist, rfl⟩
  · refine ⟨?_, ?_⟩
    · unfold Lp.NoRemovalHook
      decide +kernel
    · intro side
      cases side <;> decide +kernel
  · intro sub
    exact (show WidenedRequest.held.subscribed ≠ true by decide) sub |>.elim

/-- The execution allocation evaluated in AcceptanceGas. -/
def AllocationChecked : Prop :=
  (allocateEvmGas (Fork.ruleSet .bpo2) txChoice.gasLimit
    (Transaction.intrinsicGas (Fork.ruleSet .bpo2) tx WidenedRequest.held.owner).1).executionGas =
      182917

theorem sends_tx115 {hist : History} (landing : BlockInProgress hist)
    (timestamp : landing.block.timestamp.toNat = 1795775627)
    (fork : landing.block.fork = .bpo2)
    (chain : landing.block.chainId = 1)
    (nonce : (landing.state.get WidenedRequest.held.owner).nonce = 368)
    (code : (landing.state.get WidenedRequest.held.owner).code.size = 0)
    (checked : signatureInputs = true)
    (reads : LandingReads landing.world) (allocation : AllocationChecked)
    (canPay : Lp.CanPay landing WidenedRequest.held pricedAsk txChoice) :
    Lp.SendsWith Lp.walkFigure landing WidenedRequest.held pricedAsk txChoice txSignature ∧
      Lp.withdrawalTx landing WidenedRequest.held pricedAsk txChoice txSignature = tx := by
  have signed := signsFor_tx115 landing pricedAsk.gas chain nonce checked
  simp only [signatureInputs, Bool.and_eq_true, decide_eq_true_eq] at checked
  have same : Lp.withdrawalTx landing WidenedRequest.held pricedAsk txChoice txSignature = tx :=
    withdrawalTx_eq_tx115 landing pricedAsk.gas chain nonce checked.1
  refine ⟨⟨by decide, ⟨?_, fun _ => rfl⟩, ?_, signed, canPay, ?_⟩, same⟩
  · unfold Lp.Admits
    decide +kernel
  · unfold NotPastIn
    rw [timestamp]
    decide
  · unfold Lp.CoversGasFor
    rw [figure_of_landing_reads reads nonce code, Lp.withdrawalIntrinsic_eq _ _ _ _ txSignature,
      same, BlockContext.rules, fork]
    exact Nat.le_trans (show 180245 ≤ 182917 by decide) (Nat.le_of_eq (Eq.symm allocation))

/-- Apply the payment theorem to the signed transaction. The evidence for
the readings, token behaviour and trace is required on one history. -/
theorem payment_tx115 {hist : History} {readAt freshAt posmFreshAt : Nat}
    (landing : BlockInProgress hist) (execution : TopLevel.Execution) (books : RuleBooks)
    (last : readAt + 1 = hist.runs.length)
    (forks : UnderManagerForks hist)
    (contracts : ContractsInPlaceBy hist freshAt posmFreshAt readAt)
    (slots : BlockEnd.HoldingSlotsAgree (stateWorld (hist.runs[readAt]'(by omega)).post.state))
    (holding : Withdrawal.heldAsB BlockEnd.reading WidenedRequest.held = true)
    (timestamp : landing.block.timestamp.toNat = 1795775627)
    (fork : landing.block.fork = .bpo2)
    (chain : landing.block.chainId = 1)
    (nonce : (landing.state.get WidenedRequest.held.owner).nonce = 368)
    (code : (landing.state.get WidenedRequest.held.owner).code.size = 0)
    (signature : signatureInputs = true)
    (reads : LandingReads landing.world) (allocation : AllocationChecked)
    (canPay : Lp.CanPay landing WidenedRequest.held pricedAsk txChoice)
    (observed : IsRun landing tx execution)
    (quiet : SystemCodesQuiet hist)
    (earlier : NoPositionManagerCalls (txsDid landing))
    (outside : ∀ c ∈ callsAmong (ownCalls [attempt execution]), ¬ Lp.Ours c.call.message.context →
      NoPositionManagerCalls c.inside)
    (senders : ∀ made inside after, Item.call made inside after ∈ everywhere [attempt execution] →
      Lp.RunsPosm made.message.context → sentBy made = WidenedRequest.held.owner ∨ sentBy made = manager)
    (apart : SlotsApartAsRead hist readAt landing WidenedRequest.held (attempt execution))
    (tokens : CurrenciesBehave books hist freshAt landing (ownCall execution)
      WidenedRequest.held pricedAsk payDepth (PlainRecipient hist readAt landing pricedAsk.recipient))
    (removal : ∀ c ∈ liquidityCallsIn (attempt execution),
      let w := c.call.start
      let p := Lp.position w WidenedRequest.held.t
      p.lo.val = -200824 ∧ p.hi.val = -197312 ∧
        sqrtPrice w p.key = 3292892235306196220391531 ∧ tick w p.key = -201777) :
    Withdrawn books WidenedRequest.held pricedAsk landing tx execution ∧
      PaidFromReading WidenedRequest.held pricedAsk (stateWorld (hist.runs[readAt]'(by omega)).post.state)
        (momentsThrough hist WidenedRequest.held.pool freshAt landing execution)
        (blockEndPlace hist WidenedRequest.held.pool freshAt readAt) (executionDid execution) ∧
      ∃ c ∈ paymentsIn (executionDid execution), ∃ wei,
        1190205209557287740 ≤ wei ∧ PaysEther c WidenedRequest.held.owner wei := by
  have reading := reading_of_slots contracts (by omega) slots holding
  obtain ⟨sent, same⟩ := sends_tx115 landing timestamp fork chain nonce code signature reads allocation canPay
  have minima : MinimaMet WidenedRequest.held pricedAsk (attempt execution) :=
    minimaMet_of_removal_read removal
  obtain ⟨withdrawn, paid⟩ := withdrawalPays_of_call_trace landing execution WidenedRequest.held
    pricedAsk txChoice txSignature _ books forks reading sent (by rw [same]; exact observed)
    last quiet earlier outside senders (by decide) apart tokens minima
  rw [same] at withdrawn
  exact ⟨withdrawn, paid, withdrawn.ether_of_minimum minima rfl (by decide)⟩

end Blanc.V4.Witness.Acceptance
