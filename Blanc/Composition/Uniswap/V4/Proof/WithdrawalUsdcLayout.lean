import Blanc.Composition.Uniswap.V4.Headline.TokenTheorems
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalRemovalSolvency
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalSubscriberSolvency

/-! # USDC's proxy storage at the bundled withdrawal's internal writes -/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.V4.Proof
open Blanc.Lift.UniswapV4.PositionManager

/-- Both USDC observations use the proxy's storage, so the two position-manager writes
during unsubscribe are outside both read sets. -/
theorem usdc_unsubscribe_readLayout :
    Posm.addr ∉ usdcBook.token.reads ∧ Posm.addr ∉ usdcBook.allowanceReads := by
  change Posm.addr ∉ [usdc] ∧ Posm.addr ∉ [usdc]
  decide +kernel

/-- The nonempty code at the USDC proxy protects the single account read for balances
and allowances. The removal writes at a distinct account, the deployed pool manager. -/
theorem usdc_removal_readLayout {w : World} (code : (w.state.get usdc).code.size ≠ 0) :
    ∀ a ∈ usdcBook.token.reads ++ usdcBook.allowanceReads, manager ≠ a ∧ w.state.Protected a := by
  intro a read
  change a ∈ ([usdc, usdc] : List Address) at read
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at read
  subst a
  exact ⟨by decide +kernel, protected_of_code code⟩

/-- The bundle's unsubscribe stores preserve USDC coverage at the same margin and preserve
every zero allowance from the pool manager. -/
theorem usdc_unsubscribe_stores {S : List Bytes} {W : World} {ctx : CallContext}
    {v : GasUnsubscribe.Vals} {U : Int} {K : Nat} (posm : ctx.recipient = Posm.addr)
    (covered : TokenState S usdcToken U W K) (zero : ∀ s, usdcBook.allowance W manager s = 0) :
    TokenState S usdcToken U (GasUnsubscribe.world2 W ctx v) K ∧
      ∀ s, usdcBook.allowance (GasUnsubscribe.world2 W ctx v) manager s = 0 :=
  unsubscribe_stores_keep_tokenState (B := usdcBook) posm
    usdc_unsubscribe_readLayout.1 usdc_unsubscribe_readLayout.2 covered zero

/-- USDC coverage and allowances at the posted credits of the actual negative removal.
The generic protected-read condition follows from the proxy's code at entry. -/
theorem usdc_negativeRemoval_keeps_tokenState {seeds listed : List Bytes} {site : Frame.Running}
    {W after : World} {v : GasCallback.Vals} {L access charge K : Nat} {delta fees : U256} {U : Int}
    (apart : PreApart (seeds ++ listed ++ constantPres)) :
    let child := GasCallback.modifyChild site.context W site.state v L access
    Lp.TransferTracked seeds child → GasCallback.NegativeModifyCallbackReceipt site child delta fees after charge →
    ChildKeeps child (CallsAre · []) → (child.checkpoint.world.state.get usdc).code.size ≠ 0 →
    TokenState (seeds ++ listed) usdcToken U child.checkpoint.world K →
    (∀ s, usdcBook.allowance child.checkpoint.world manager s = 0) →
    TokenState (seeds ++ listed) usdcToken U after K ∧ ∀ s, usdcBook.allowance after manager s = 0 := by
  intro child tracked receipt quiet code covered zero
  exact negativeRemoval_keeps_tokenState (B := usdcBook) apart tracked receipt quiet
    (usdc_removal_readLayout code) covered zero

end Blanc.V4.Headline
