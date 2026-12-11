import Blanc.Uniswap.V4.Usdc.FrameInterface
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # USDC balance coverage across the packed-balance cutover -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4.Headline Blanc.V4.Usdc

/-- Passing from the raw V2.1 word to the V2.2 packed balance preserves coverage
at the same world and supply. -/
theorem usdc_cutover : Blanc.V4.Usdc.UsdcCutover := by
  intro w s covered
  change BalancesWithin usdcRawToken w s at covered
  change BalancesWithin usdcToken w s
  obtain ⟨holders, outside, total⟩ := covered
  have lower (a : Address) : usdcToken.balance w a ≤ usdcRawToken.balance w a := by
    exact Nat.mod_le _ _
  refine ⟨holders, ?_, ?_⟩
  · intro a absent
    apply Nat.eq_zero_of_le_zero
    simpa only [outside a absent] using lower a
  · calc
      holders.sum (usdcToken.balance w) ≤ holders.sum (usdcRawToken.balance w) :=
        Finset.sum_le_sum fun a _ => lower a
      _ ≤ s := total

end Blanc.V4.Proof
