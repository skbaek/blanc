import Blanc.Composition.Uniswap.V4.Headline.TokenTheorems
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

/-- A token balance reader restricted to a fixed set of accounts. This lets a
proof track the balances touched by a trace without requiring any separation
between storage keys that the trace never uses. -/
noncomputable def _root_.Blanc.Chain.Token.onAccounts (T : Token) (watch : Address → Prop) : Token := by
  classical
  exact { T with
    balance := fun w a => if watch a then T.balance w a else 0
    balance_lt := fun w a => by split; exacts [T.balance_lt w a, by decide]
    balance_local := fun w w' h => by rw [T.balance_local w w' h] }

theorem _root_.Blanc.Chain.Token.onAccounts_of_mem {watch : Address → Prop} {a : Address}
    (T : Token) (w : World) (ha : watch a) : (T.onAccounts watch).balance w a = T.balance w a := by
  simp only [Token.onAccounts, ha, ↓reduceIte]

theorem _root_.Blanc.Chain.Token.onAccounts_of_not_mem {watch : Address → Prop} {a : Address}
    (T : Token) (w : World) (ha : ¬ watch a) : (T.onAccounts watch).balance w a = 0 := by
  simp only [Token.onAccounts, ha, ↓reduceIte]

theorem BalancesWithin.onAccounts {T : Token} {w : World} {cap : Nat}
    (covered : BalancesWithin T w cap) (watch : Address → Prop) :
    BalancesWithin (T.onAccounts watch) w cap := by
  refine covered.of_nonincrease fun a => ?_
  by_cases h : watch a
  · exact (T.onAccounts_of_mem w h).le
  · rw [T.onAccounts_of_not_mem w h]
    exact Nat.zero_le _

theorem BalancesWithin.balance_le {T : Token} {w : World} {cap : Nat}
    (covered : BalancesWithin T w cap) (a : Address) : T.balance w a ≤ cap := by
  obtain ⟨holders, outside, total⟩ := covered
  by_cases ha : a ∈ holders
  · exact (Finset.single_le_sum (f := T.balance w) (fun _ _ => Nat.zero_le _) ha).trans total
  · rw [outside a ha]
    exact Nat.zero_le _

end Blanc.V4.Headline
