import Blanc.CL.Principal

/-!
# The signed principal, case by case

`principalSigned` reads a liquidity change `d` from the owner's side: a removal (`d < 0`) is
credited `principalDown` of `|d|`, anything else is charged `principalUp` of `|d|`. The lemmas
below state the two cases with the change's sign as a hypothesis, and in particular for a change
written as a natural number (an addition of `n`) or its negation (a removal of `n`). A change of
zero takes both readings, since `principalUp` and `principalDown` of no liquidity are both `0`.
-/

namespace Blanc.CL

/-- **A position of liquidity `0` is charged no principal.** -/
theorem principalUp_zero_liquidity (i : Fin 2) (lo hi : Int) (sqrtP : Nat) (t : Int) :
    principalUp i 0 lo hi sqrtP t = 0 := by
  unfold principalUp amount0Up amount1Up SqrtPriceMath.amount0Ceil SqrtPriceMath.amount1Ceil
  dsimp only
  split_ifs <;> simp only [Nat.zero_mul, ceilDiv_zero_left]

/-- **A change that is not a removal is charged `principalUp`**, negated. -/
theorem principalSigned_of_nonneg (i : Fin 2) {d : Int} (h : 0 ≤ d) (lo hi : Int) (sqrtP : Nat)
    (t : Int) : principalSigned i d lo hi sqrtP t = -(principalUp i d.toNat lo hi sqrtP t : Int) := by
  unfold principalSigned
  rw [ite_eq_right (by omega), show d.natAbs = d.toNat by omega]

/-- **A change that is not an addition is credited `principalDown`** of its size. -/
theorem principalSigned_of_nonpos (i : Fin 2) {d : Int} (h : d ≤ 0) (lo hi : Int) (sqrtP : Nat)
    (t : Int) : principalSigned i d lo hi sqrtP t = (principalDown i (-d).toNat lo hi sqrtP t : Int) := by
  unfold principalSigned
  by_cases hd : d < 0
  · rw [ite_eq_left hd, show d.natAbs = (-d).toNat by omega]
  · rw [ite_eq_right hd, show d = 0 by omega]
    simp only [Int.natAbs_zero, Int.neg_zero, Int.toNat_zero, principalUp_zero_liquidity,
      principalDown_zero_liquidity, Int.natCast_zero]

/-- **An addition of `n` is charged `principalUp` of `n`**, negated. -/
theorem principalSigned_natCast (i : Fin 2) (n : Nat) (lo hi : Int) (sqrtP : Nat) (t : Int) :
    principalSigned i (n : Int) lo hi sqrtP t = -(principalUp i n lo hi sqrtP t : Int) := by
  rw [principalSigned_of_nonneg i (Int.natCast_nonneg n), Int.toNat_natCast]

/-- **A removal of `n` is credited `principalDown` of `n`.** -/
theorem principalSigned_neg_natCast (i : Fin 2) (n : Nat) (lo hi : Int) (sqrtP : Nat) (t : Int) :
    principalSigned i (-(n : Int)) lo hi sqrtP t = (principalDown i n lo hi sqrtP t : Int) := by
  rw [principalSigned_of_nonpos i (by omega), Int.neg_neg, Int.toNat_natCast]

end Blanc.CL
