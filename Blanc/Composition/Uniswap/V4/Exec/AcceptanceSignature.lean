import Blanc.Composition.Uniswap.V4.Exec.AcceptancePrestate
import Blanc.Composition.Uniswap.V4.Exec.WidenedRequestCheck
import Blanc.Composition.Uniswap.V4.Headline.WithdrawalTx

/-! # The recorded signature on position 484266's withdrawal -/

namespace Blanc.V4.Witness.Acceptance

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline

/-- The priority fee, maximum fee and gas limit signed by the owner. -/
def txChoice : Lp.TxChoice := ⟨600000000, 687200000, 207353⟩

/-- The three signature fields as recorded in the transaction. -/
def txSignature : Lp.Signature := ⟨tx.v, tx.r, tx.s⟩

/-- The recorded transaction carries the request and recovers to the owner. -/
def signatureInputs : Bool :=
  decide (requestOf WidenedRequest.held WidenedRequest.ask = tx.data) &&
    decide (recoverSender 1 tx = .ok WidenedRequest.held.owner)

#guard signatureInputs

/-- Reconstruct the same signed transaction at a landing with chain id 1 and
owner nonce 368. Pricing the payment can change the ask's gas budget. -/
theorem withdrawalTx_eq_tx115 {hist : History} (landing : BlockInProgress hist)
    (gas : Lp.PayGas) (chain : landing.block.chainId = 1)
    (nonce : (landing.state.get WidenedRequest.held.owner).nonce = 368)
    (data : requestOf WidenedRequest.held WidenedRequest.ask = tx.data) :
    Lp.withdrawalTx landing WidenedRequest.held { WidenedRequest.ask with gas }
      txChoice txSignature = tx := by
  let withData (t : Transaction) (calldata : Bytes) : Transaction := { t with data := calldata }
  have withData_eq (t : Transaction) (calldata : Bytes) (same : calldata = t.data) :
      withData t calldata = t := by
    subst calldata
    cases t
    rfl
  have fields (calldata : Bytes) :
      Transaction.mk (landing.state.get WidenedRequest.held.owner).nonce
        txChoice.gasLimit 0 calldata txSignature.v txSignature.r txSignature.s
        (.eip1559 landing.block.chainId txChoice.maxPriorityFee txChoice.maxFee (some Posm.addr) []) =
        withData tx calldata := by
    simp only [chain, nonce]
    rfl
  have requestGas (held : Holding) (ask : Ask) :
      requestOf held { ask with gas } = requestOf held ask := rfl
  exact (fields (requestOf WidenedRequest.held { WidenedRequest.ask with gas })).trans
    (withData_eq tx _ ((requestGas WidenedRequest.held WidenedRequest.ask).trans data))

/-- The recorded signature supplies the headline's signature premise at a
landing whose chain id and owner nonce match the recorded ones. -/
theorem signsFor_tx115 {hist : History} (landing : BlockInProgress hist)
    (gas : Lp.PayGas) (chain : landing.block.chainId = 1)
    (nonce : (landing.state.get WidenedRequest.held.owner).nonce = 368)
    (checked : signatureInputs = true) :
    Lp.SignsFor landing WidenedRequest.held { WidenedRequest.ask with gas } txChoice txSignature := by
  simp only [signatureInputs, Bool.and_eq_true, decide_eq_true_eq] at checked
  unfold Lp.SignsFor
  rw [withdrawalTx_eq_tx115 landing gas chain nonce checked.1, chain]
  exact checked.2

end Blanc.V4.Witness.Acceptance
