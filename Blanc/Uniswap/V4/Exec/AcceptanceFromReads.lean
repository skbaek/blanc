import Blanc.Uniswap.V4.Exec.AcceptanceAdmission
import Blanc.Uniswap.V4.Exec.AcceptanceOwner
import Blanc.Uniswap.V4.Application.SystemCode
import Blanc.Uniswap.V4.Proof.CallTriedCodeFacts
import Blanc.Uniswap.V4.Usdc.TracePayments

/-! # Transaction 115 from block-end, prefix and payment evidence

All the readings and execution premises refer to one history and landing.
Currency zero is ether, so its rule book is unused. For currency one, the
admitted call runs the position manager. The USDC history, conduct and
code proofs therefore apply directly to the signed withdrawal, including
payments that the manager attempted before returning. -/

namespace Blanc.V4.Witness.Acceptance

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Exec Blanc.V4.Headline

theorem payment_tx115_of_reads {hist : History} {readAt freshAt posmFreshAt : Nat}
    (landing : BlockInProgress hist) (execution : TopLevel.Execution) (unused : RuleBook)
    (last : readAt + 1 = hist.runs.length)
    (forks : UnderManagerForks hist)
    (contracts : ContractsInPlaceBy hist freshAt posmFreshAt readAt)
    (slots : BlockEnd.HoldingSlotsAgree (hist.runs[readAt]'(by omega)).post.state)
    (timestamp : landing.block.timestamp.toNat = 1795775627)
    (nonceRead : ((hist.runs[readAt]'(by omega)).post.state.get WidenedRequest.held.owner).nonce = 368)
    (codeRead : ((hist.runs[readAt]'(by omega)).post.state.getCode WidenedRequest.held.owner).size = 0)
    (balanceRead : ((hist.runs[readAt]'(by omega)).post.state.get WidenedRequest.held.owner).balance.toNat =
      17185719055956395)
    (sendsNone : SendsNoneIn landing WidenedRequest.held.owner)
    (noDelegation : NoDelegationBy WidenedRequest.held.owner landing.earlier)
    (fork : landing.block.fork = .bpo2)
    (baseFee : landing.block.baseFeePerGas = blockBaseFee)
    (limit : landing.block.gasLimit = blockGasLimit)
    (used : landing.txs.final.toBlockOutput.blockGasUsed = receiptCumulativeGasUsed - receiptGasUsed)
    (reads : LandingReads landing.world)
    (observed : IsRun landing tx execution)
    (beacon : hist.now.state.getCode beaconRootsAddress = beaconRootsCode)
    (history : hist.now.state.getCode historyStorageAddress = historyStorageCode)
    (earlier : NoPositionManagerCalls (txsDid landing))
    (outside : ∀ c ∈ contractCalls [attempt execution], ¬ Lp.Ours c.call.message.context →
      NoPositionManagerCalls c.inside)
    (senders : ∀ made inside after, Item.call made inside after ∈ everywhere [attempt execution] →
      Lp.RunsPosm made.message.context → sentBy made = WidenedRequest.held.owner ∨ sentBy made = manager)
    (apart : SlotsApartAsRead hist readAt landing WidenedRequest.held (attempt execution))
    (ether : EtherFits hist freshAt landing)
    (usdcRead : UsdcRead Blanc.Lift.Usdc.Proxy.code Blanc.Lift.Usdc.Impl.code
      Blanc.Lift.Usdc.Lib.code hist freshAt readAt pricedAsk.recipient)
    (creation : UsdcFromCreation hist freshAt)
    (conduct : UsdcConduct hist freshAt readAt landing (ownCall execution) pricedAsk.recipient)
    (storage : UsdcSlotsApart hist (didSoFar landing ++ [allTried execution]) pricedAsk.recipient)
    (removal : ∀ c ∈ liquidityCallsIn (attempt execution),
      let w := c.call.start
      let p := Lp.position w WidenedRequest.held.t
      p.lo.val = -200824 ∧ p.hi.val = -197312 ∧
        sqrtPrice w p.key = 3292892235306196220391531 ∧ tick w p.key = -201777) :
    Withdrawn ⟨unused, usdcBook⟩ WidenedRequest.held pricedAsk landing tx execution ∧
      PaidFromReading WidenedRequest.held pricedAsk (hist.runs[readAt]'(by omega)).post.state
        (momentsThrough hist WidenedRequest.held.pool freshAt landing execution)
        (blockEndPlace hist WidenedRequest.held.pool freshAt readAt) (executionDid execution) ∧
      ∃ c ∈ paymentsIn (executionDid execution), ∃ wei,
        1190205209557287740 ≤ wei ∧ PaysEther c WidenedRequest.held.owner wei := by
  have chain := chain_tx115 observed
  have signature := signature_tx115 landing execution forks contracts chain observed senders
  obtain ⟨nonce, code, canPay, allocation, plain⟩ :=
    owner_tx115 landing last nonceRead codeRead balanceRead sendsNone noDelegation
      ether.2.1 chain fork baseFee limit used signature
  refine payment_tx115 landing execution ⟨unused, usdcBook⟩ last forks contracts slots holding_tx115
    timestamp fork chain nonce code signature reads allocation canPay observed
    (systemCodesQuiet_of_codes beacon history) earlier outside senders apart ?_ removal
  intro side
  cases side with
  | token0 =>
    rw [ite_eq_left (show currencyOf WidenedRequest.held.pool .token0 = 0 from rfl)]
    exact ⟨ether, .inl plain⟩
  | token1 =>
    rw [ite_eq_right (show currencyOf WidenedRequest.held.pool .token1 ≠ 0 by decide)]
    obtain ⟨admitted, next, ran⟩ := observed
    have tried : TriedOutside usdc landing tx admitted execution (ownCall execution) :=
      ⟨⟨next, ran, ownCall_tried execution⟩, fun _ h => nomatch h⟩
    have posm := (entry_tx115 forks contracts next ran).1
    have entry := Proof.execution_rootFacts forks contracts.1.1 next ran
    have earlierEntries := Proof.landing_rootFacts forks contracts.1.1 landing
    have live := Usdc.Trace.Live.of_read forks usdcRead tried conduct.1 storage
    have chosen : UsdcPaymentChosen pricedAsk.recipient usdcTransferGasFresh payDepth
        (attempt execution) := ⟨by decide, by decide, by decide, .inl le_rfl⟩
    exact ⟨rfl, live.readsApart,
      (live.toCall entry earlierEntries contracts.1.1 creation tried conduct.2).1,
      live.inside entry tried (.inr posm), live.below creation tried conduct.2,
      live.pays entry creation tried conduct.2 chosen⟩

end Blanc.V4.Witness.Acceptance
