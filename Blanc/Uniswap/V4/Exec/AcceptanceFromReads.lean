import Blanc.Uniswap.V4.Exec.AcceptanceAdmission
import Blanc.Uniswap.V4.Exec.AcceptanceOwner
import Blanc.Uniswap.V4.Application.SystemCode

/-! # Transaction 115 from block-end, prefix and payment evidence

All the readings and execution premises refer to one history and landing.
Currency zero is ether, so its rule book is unused. The USDC theorem,
its history and conduct inputs, and the call observations remain explicit. -/

namespace Blanc.V4.Witness.Acceptance

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Exec Blanc.V4.Headline

theorem payment_tx115_of_reads {hist : History} {readAt freshAt posmFreshAt : Nat}
    (landing : BlockInProgress hist) (execution : TopLevel.Execution) (unused : RuleBook)
    (last : readAt + 1 = hist.runs.length)
    (forks : UnderManagerForks hist)
    (contracts : ContractsInPlaceBy hist freshAt posmFreshAt readAt)
    (slots : BlockEnd.HoldingSlotsAgree (stateWorld (hist.runs[readAt]'(by omega)).post.state))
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
    (outside : ∀ c ∈ callsAmong (ownCalls [attempt execution]), ¬ Lp.Ours c.call.message.context →
      NoPositionManagerCalls c.inside)
    (senders : ∀ made inside after, Item.call made inside after ∈ everywhere [attempt execution] →
      Lp.RunsPosm made.message.context → sentBy made = WidenedRequest.held.owner ∨ sentBy made = manager)
    (apart : SlotsApartAsRead hist readAt landing WidenedRequest.held (attempt execution))
    (ether : EtherFits hist freshAt landing)
    {proxy impl lib : ByteArray}
    (behavior : usdc_behaves proxy impl lib)
    (usdcRead : UsdcRead proxy impl lib hist freshAt readAt pricedAsk.recipient)
    (creation : UsdcFromCreation hist freshAt)
    (conduct : UsdcConduct hist freshAt readAt landing (ownCall execution) pricedAsk.recipient)
    (storage : UsdcSlotsApart hist (didSoFar landing ++ [allTried execution]) pricedAsk.recipient)
    (removal : ∀ c ∈ liquidityCallsIn (attempt execution),
      let w := c.call.start
      let p := Lp.position w WidenedRequest.held.t
      p.lo.val = -200824 ∧ p.hi.val = -197312 ∧
        sqrtPrice w p.key = 3292892235306196220391531 ∧ tick w p.key = -201777) :
    Withdrawn ⟨unused, usdcBook⟩ WidenedRequest.held pricedAsk landing tx execution ∧
      PaidFromReading WidenedRequest.held pricedAsk (stateWorld (hist.runs[readAt]'(by omega)).post.state)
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
    refine ⟨rfl, behavior hist freshAt readAt landing tx admitted execution (ownCall execution)
      pricedAsk.recipient usdcTransferGasFresh payDepth forks contracts.1.1 usdcRead creation
      ?_ conduct storage ?_⟩
    · exact ⟨⟨next, ran, ownCall_tried execution⟩, fun _ h => nomatch h⟩
    · exact ⟨by decide, by decide, by decide, .inl le_rfl⟩

end Blanc.V4.Witness.Acceptance
