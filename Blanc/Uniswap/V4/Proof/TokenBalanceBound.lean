import Blanc.Uniswap.V4.Headline.TokenTheorems
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Balance coverage under pointwise comparison of two balance readers -/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain

/-- If every individual balance can only decrease, the old support and
supply bound still cover all holders. -/
theorem BalancesWithin.of_nonincrease {T U : Token} {pre post : World} {cap : Nat}
    (covered : BalancesWithin T pre cap)
    (lower : ∀ a, U.balance post a ≤ T.balance pre a) : BalancesWithin U post cap := by
  obtain ⟨holders, outside, total⟩ := covered
  refine ⟨holders, ?_, le_trans (Finset.sum_le_sum (fun a _ => lower a)) total⟩
  intro a absent
  exact Nat.eq_zero_of_le_zero ((lower a).trans_eq (outside a absent))

end Blanc.V4.Headline
