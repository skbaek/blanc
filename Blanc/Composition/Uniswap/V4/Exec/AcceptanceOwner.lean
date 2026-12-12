import Blanc.Composition.Uniswap.V4.Application.MidBlockBalance
import Blanc.Composition.Uniswap.V4.Exec.AcceptanceIntrinsic
import Blanc.Composition.Uniswap.V4.Exec.AcceptancePayment

/-! # The owner of position 484266 before transaction 115

Carry the last completed block's account reading through the prefix of the
landing block. The signed request fixes both the intrinsic gas and
the calldata floor. Admission checks both, while the execution allocation
subtracts only the intrinsic gas.
-/

namespace Blanc.V4.Witness.Acceptance

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline

/-- The owner can pay for the signed withdrawal and is a plain recipient for
its ether payment. The nonce, code and allocation are the other owner and gas
inputs of `payment_tx115`. -/
theorem owner_tx115 {hist : History} {readAt : Nat} (landing : BlockInProgress hist)
    (last : readAt + 1 = hist.runs.length)
    (nonceRead : ((hist.runs[readAt]'(by omega)).post.state.get WidenedRequest.held.owner).nonce = 368)
    (codeRead : ((hist.runs[readAt]'(by omega)).post.state.getCode WidenedRequest.held.owner).size = 0)
    (balanceRead : ((hist.runs[readAt]'(by omega)).post.state.get WidenedRequest.held.owner).balance.toNat =
      17185719055956395)
    (sendsNone : SendsNoneIn landing WidenedRequest.held.owner)
    (noDelegation : NoDelegationBy WidenedRequest.held.owner landing.earlier)
    (fits : totalEther hist.now.state < 2 ^ 256)
    (chain : landing.block.chainId = 1)
    (fork : landing.block.fork = .bpo2)
    (baseFee : landing.block.baseFeePerGas = blockBaseFee)
    (limit : landing.block.gasLimit = blockGasLimit)
    (used : landing.txs.final.executionGasUsed = receiptCumulativeGasUsed - receiptGasUsed)
    (signature : signatureInputs = true) :
    (landing.state.get WidenedRequest.held.owner).nonce = 368 ∧
      (landing.state.get WidenedRequest.held.owner).code.size = 0 ∧
      Lp.CanPay landing WidenedRequest.held pricedAsk txChoice txSignature ∧
      AllocationChecked ∧ PlainRecipient hist readAt landing pricedAsk.recipient := by
  have nonzero : ((hist.runs[readAt]'(by omega)).post.state.get WidenedRequest.held.owner).nonce ≠ 0 := by
    rw [nonceRead]
    decide
  have now := now_eq_blockEnd last
  have plain : PlainAtEnd hist WidenedRequest.held.owner := by
    unfold PlainAtEnd
    rw [now]
    exact ⟨codeRead, nonzero, by decide, by decide, by decide⟩
  obtain ⟨keptNonce, keptCode⟩ := landing_plainKept landing plain sendsNone noDelegation
  have nonce : (landing.state.get WidenedRequest.held.owner).nonce = 368 := by
    rw [keptNonce, now, nonceRead]
  have code : (landing.state.get WidenedRequest.held.owner).code.size = 0 := by
    rw [keptCode, now]
    exact codeRead
  have recipient : PlainRecipient hist readAt landing pricedAsk.recipient := by
    refine ⟨⟨by omega, codeRead, nonzero⟩, plain.2.2.1, ?_, noDelegation⟩
    rw [last, List.drop_length]
    intro _ member
    cases member
  have intrinsic := intrinsic_tx115 signature
  simp only [signatureInputs, Bool.and_eq_true, decide_eq_true_eq] at signature
  have same : Lp.withdrawalTx landing WidenedRequest.held pricedAsk txChoice txSignature = tx :=
    withdrawalTx_eq_tx115 landing pricedAsk.gas chain nonce signature.1
  have gas :
      Lp.withdrawalIntrinsic landing WidenedRequest.held pricedAsk txChoice txSignature =
        (24436, 29590) := by
    unfold Lp.withdrawalIntrinsic
    rewrite [same, BlockContext.rules, fork]
    exact intrinsic
  have allocation : AllocationChecked := by
    unfold AllocationChecked
    rewrite [intrinsic]
    decide
  refine ⟨nonce, code, ?_, allocation, recipient⟩
  refine canPay_of_read landing last _ _ _ txSignature plain sendsNone noDelegation fits
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [baseFee]
    decide
  · rw [limit, used]
    decide
  · intro c cap
    rw [BlockContext.rules, fork] at cap
    change some 16777216 = some c at cap
    rw [← Option.some.inj cap]
    decide
  · rw [balanceRead]
    decide
  · rw [nonceRead]
    decide
  · rw [gas]
    decide

end Blanc.V4.Witness.Acceptance
