import Blanc.Lift.CallKeepSite
import Blanc.Lift.UniswapV4.PositionManager.DelegateSite
import Blanc.Uniswap.V4.Proof.RulesOverMoves
import Blanc.Uniswap.V4.Usdc.V2ApprovalKeys

/-! # What the manager's messages can request of USDC

The manager's only message with a balance-debit selector is transfer.
Direct allowance updates are disjoint from all five message classes.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.BinaryDispatch
open Blanc.V4.Headline
open Blanc.Lift.UniswapV4.PositionManager.DelegateSite (calldataSelector_lt)

def debiting : List U256 := [0xa9059cbb, 0x23b872dd, 0x42966c68]

private theorem callback (cb : HookCallback) :
    cb.selector.toU256 ∉ directApprovalSelectors ++ debiting := by
  cases cb <;> decide +kernel

theorem manager_selectors {made : Call} {role : Sent} (h : IsManagerCall role made) :
    word made.message.context.calldata ∉ directApprovalSelectors ∧
    (role.isTransfer = false → word made.message.context.calldata ∉ debiting) := by
  have sel : word made.message.context.calldata =
      (calldataSelector made.message.context.calldata).toU256 :=
    calldataSelectorWord_shr rfl (calldataSelector_lt _)
  rw [sel]
  have kind := h.2
  cases role with
  | transfer currency recipient amount =>
    obtain ⟨_, _, _, _, data⟩ := kind
    rw [data, List.append_assoc, calldataSelector_append_four (by
      simp only [List.length_drop, wordOf, U256.length_toBytes])]
    simp only [Sent.isTransfer, Bool.true_eq_false, false_implies, and_true]
    decide +kernel
  | balanceOf currency =>
    obtain ⟨_, _, _, _, data⟩ := kind
    rw [data, calldataSelector_append_four (by
      simp only [List.length_drop, wordOf, U256.length_toBytes])]
    simp only [Sent.isTransfer, true_implies]
    decide +kernel
  | hook key cb =>
    obtain ⟨_, _, selected, _⟩ := kind
    rw [selected]
    exact ⟨fun mem => callback cb (List.mem_append_left _ mem),
      fun _ mem => callback cb (List.mem_append_right _ mem)⟩
  | unlockCallback opener =>
    obtain ⟨_, _, _, selected⟩ := kind
    rw [selected]
    simp only [Sent.isTransfer, true_implies]
    decide +kernel
  | payEther recipient amount =>
    obtain ⟨_, _, data⟩ := kind
    rw [data]
    simp only [Sent.isTransfer, true_implies]
    decide +kernel

end Blanc.V4.Usdc.Trace
