import Blanc.Uniswap.V4.Exec.AcceptanceAmounts
import Blanc.Uniswap.V4.Exec.AcceptanceFromReads
import Blanc.Uniswap.V4.Exec.AcceptanceUsdc
import Blanc.Uniswap.V4.Usdc.CreationReadings

/-! # Transaction 115 on the manager history of the USDC proof

The full record starts early enough to cover the USDC seed. The suffix
begins with block 21,688,329. The position manager is read at block
21,689,089 and the position at the end of block 26,505,969. -/

namespace Blanc.V4.Witness.Acceptance

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Exec Blanc.V4.Headline
  Blanc.V4.Usdc.Books Blanc.V4.Usdc.ProxyWindows

variable {full : History} {n0 : Nat}

def managerRuns (R : CreationReadings full n0) : History :=
  fromBlock full (proxyTo - n0) R.covers.2

theorem managerRuns_length (R : CreationReadings full n0)
    (height : n0 + full.runs.length = 26505970) :
    4817640 + 1 = (managerRuns R).runs.length := by
  have first := R.covers.1
  change 4817640 + 1 = (full.runs.drop (proxyTo - n0)).length
  rw [List.length_drop]
  unfold proxyFrom at first
  unfold proxyTo
  omega

/-- Each index of the manager history still names its mainnet block. -/
theorem managerRuns_numbered (R : CreationReadings full n0) :
    Numbered (managerRuns R) 21688329 := by
  intro j hj
  change j < (full.runs.drop (proxyTo - n0)).length at hj
  change ((full.runs.drop (proxyTo - n0))[j]).block.header.number = 21688329 + j
  rw [List.getElem_drop, R.numbered]
  have first := R.covers.1
  unfold proxyFrom at first
  unfold proxyTo
  omega

/-- The two deployment readings come from the same history as the USDC upgrades. -/
theorem managerRuns_contracts (R : CreationReadings full n0)
    (height : n0 + full.runs.length = 26505970)
    (contracts : ContractsInPlace full (21688329 - n0) (21689089 - n0)) :
    ContractsInPlaceBy (managerRuns R) 0 760 4817640 := by
  have last := managerRuns_length R height
  have suffix : 4817640 + 1 = (full.runs.drop (proxyTo - n0)).length := last
  have first := R.covers.1
  unfold proxyFrom at first
  obtain ⟨⟨_, managerFresh⟩, ⟨_, posmFresh⟩⟩ := contracts
  refine ⟨⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩, by decide, by decide⟩
  · change FreshManager ((full.runs.drop (proxyTo - n0))[0]'(by omega)).post.state
    simp only [List.getElem_drop, Nat.add_zero]
    exact managerFresh
  · change FreshPosm ((full.runs.drop (proxyTo - n0))[760]'(by omega)).post.state
    simp only [List.getElem_drop, show proxyTo - n0 + 760 = 21689089 - n0 by unfold proxyTo; omega]
    exact posmFresh

def managerTip (R : CreationReadings full n0) (height : n0 + full.runs.length = 26505970) : State :=
  ((managerRuns R).runs[4817640]'(by have bound := managerRuns_length R height; omega)).post.state

/-- The ether branch does not use a rule book. Supply the same book for both
fields, so the application needs only USDC. -/
theorem payment_tx115_of_creation (R : CreationReadings full n0)
    (height : n0 + full.runs.length = 26505970)
    (landing : BlockInProgress (managerRuns R)) (execution : TopLevel.Execution)
    (contracts : ContractsInPlace full (21688329 - n0) (21689089 - n0))
    (slots : BlockEnd.HoldingSlotsAgree (stateWorld (managerTip R height)))
    (timestamp : landing.block.timestamp.toNat = 1795775627)
    (nonceRead : ((managerTip R height).get WidenedRequest.held.owner).nonce = 368)
    (codeRead : ((managerTip R height).getCode WidenedRequest.held.owner).size = 0)
    (balanceRead : ((managerTip R height).get WidenedRequest.held.owner).balance.toNat =
      17185719055956395)
    (sendsNone : SendsNoneIn landing WidenedRequest.held.owner)
    (noDelegation : NoDelegationBy WidenedRequest.held.owner landing.earlier)
    (fork : landing.block.fork = .bpo2)
    (baseFee : landing.block.baseFeePerGas = blockBaseFee)
    (limit : landing.block.gasLimit = blockGasLimit)
    (used : landing.txs.final.toBlockOutput.blockGasUsed = receiptCumulativeGasUsed - receiptGasUsed)
    (reads : LandingReads landing.world)
    (observed : IsRun landing tx execution)
    (beacon : (managerRuns R).now.state.getCode beaconRootsAddress = beaconRootsCode)
    (history : (managerRuns R).now.state.getCode historyStorageAddress = historyStorageCode)
    (earlier : NoPositionManagerCalls (txsDid landing))
    (outside : ∀ c ∈ callsAmong (ownCalls [attempt execution]), ¬ Lp.Ours c.call.message.context →
      NoPositionManagerCalls c.inside)
    (senders : ∀ made inside after, Item.call made inside after ∈ everywhere [attempt execution] →
      Lp.RunsPosm made.message.context → sentBy made = WidenedRequest.held.owner ∨ sentBy made = manager)
    (apart : SlotsApartAsRead (managerRuns R) 4817640 landing WidenedRequest.held (attempt execution))
    (ether : EtherFits (managerRuns R) 0 landing)
    (behavior : usdc_behaves Blanc.Lift.Usdc.Proxy.code Blanc.Lift.Usdc.Impl.code Blanc.Lift.Usdc.Lib.code)
    (readings : UsdcReadings (managerRuns R) 0 4817640)
    (adminSendsNone : SendsNoneIn landing usdcAdmin)
    (adminNoDelegation : NoDelegationBy usdcAdmin landing.earlier)
    (usdcEarlier : UsdcEntries (txsDid landing))
    (usdcAttempt : UsdcEntries [attempt execution])
    (storage : UsdcSlotsApart (managerRuns R) (didSoFar landing ++ [allTried execution]) pricedAsk.recipient)
    (removal : ∀ c ∈ liquidityCallsIn (attempt execution), RemovalReads c.call.start) :
    Withdrawn ⟨usdcBook, usdcBook⟩ WidenedRequest.held pricedAsk landing tx execution ∧
      PaidFromReading WidenedRequest.held pricedAsk (stateWorld (managerTip R height))
        (momentsThrough (managerRuns R) WidenedRequest.held.pool 0 landing execution)
        (blockEndPlace (managerRuns R) WidenedRequest.held.pool 0 4817640) (executionDid execution) ∧
      BothPayments execution := by
  obtain ⟨forks, creation⟩ := R.manager_books
  have last := managerRuns_length R height
  have inPlace := managerRuns_contracts R height contracts
  have chain := chain_tx115 observed
  have signature := signature_tx115 landing execution forks inPlace chain observed senders
  have conduct := readings.conduct landing execution last chain signature observed
    adminSendsNone adminNoDelegation (systemCodesQuiet_of_codes beacon history) usdcEarlier usdcAttempt
  obtain ⟨withdrawn, paid, _⟩ := payment_tx115_of_reads landing execution usdcBook last forks inPlace
    slots timestamp nonceRead codeRead balanceRead
    sendsNone noDelegation fork baseFee limit used reads observed beacon history earlier outside
    senders apart ether behavior readings.read creation conduct storage (fun c hc => (removal c hc).1)
  exact ⟨withdrawn, paid, both_payments_tx115 withdrawn paid removal⟩

end Blanc.V4.Witness.Acceptance
