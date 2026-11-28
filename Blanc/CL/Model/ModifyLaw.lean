import Blanc.CL.Model.Bridge

/-!
# Fact (i) for `modifyLiquidity`: the position's own term

The arithmetic half of the delta law for a liquidity change `d` of one position: the change in its
exact principal (at the unchanged price), plus the amount the contract credits it
(`principalSigned`, positive when credited), is at most zero. An addition is charged
`principalUp`, at least the exact principal it adds; a removal is credited `principalDown`, at
most the exact principal it removes (`own_principal_le`). With `feesOwed_le_feesExact` (the fees
paid are at most the exact fees the reset snapshot discards) this is the position's own share of
the law; the frame half (every other live position's term is unchanged) is not yet proved.

`principalAt_add`: the exact principal is additive in liquidity.
-/

namespace Blanc.CL.Model

open TickMath SqrtPriceMath

/-- **The exact principal is additive in liquidity.** -/
theorem principalAt_add (i : Fin 2) (L₁ L₂ : Nat) (lo hi : Int) (sqrtP : Nat) :
    principalAt i (L₁ + L₂) lo hi sqrtP
      = principalAt i L₁ lo hi sqrtP + principalAt i L₂ lo hi sqrtP := by
  unfold principalAt amount0Exact amount1Exact
  dsimp only
  split <;> simp only [Nat.add_mul, Nat.cast_add, add_div]

/-- **The position's own principal law**: for a change `d` leaving liquidity `L + d ≥ 0`, at a
price that agrees with the stored tick, the change in exact principal plus what the contract
credits is at most zero. -/
theorem own_principal_le (i : Fin 2) {L : Nat} {d : Int} {lo hi tick : Int} {sqrtP : Nat}
    (hck : checkTicks lo hi) (ht1 : -887272 ≤ tick) (ht2 : tick < 887272)
    (hp1 : sqrtPriceAtTick tick ≤ sqrtP) (hp2 : sqrtP ≤ sqrtPriceAtTick (tick + 1))
    (hp0 : 0 < sqrtP) (hL : 0 ≤ (L : Int) + d) :
    principalAt i ((L : Int) + d).toNat lo hi sqrtP - principalAt i L lo hi sqrtP
      + (principalSigned i d lo hi sqrtP tick : ℚ) ≤ 0 := by
  have heq := principalExact_eq_principalAt i (L := d.natAbs) hck ht1 ht2 hp1 hp2
  unfold principalSigned
  by_cases hd : d < 0
  · rw [if_pos hd]
    have hLM : L = ((L : Int) + d).toNat + d.natAbs := by omega
    have hdn := principalDown_le_exact i d.natAbs lo hi tick hp0
    rw [heq] at hdn
    conv_lhs => rw [show principalAt i L lo hi sqrtP
      = principalAt i (((L : Int) + d).toNat + d.natAbs) lo hi sqrtP by rw [← hLM]]
    rw [principalAt_add]
    push_cast
    linarith
  · rw [if_neg hd]
    have hLM : ((L : Int) + d).toNat = L + d.natAbs := by omega
    have hup := exact_le_principalUp i d.natAbs lo hi tick hp0
    rw [heq] at hup
    rw [hLM, principalAt_add]
    push_cast
    linarith

/-- A snapshot equal to the growth inside owes nothing. -/
theorem feesExact_self (x : Int) (L : Nat) : feesExact x x L = 0 := by
  unfold feesExact; rw [sub_self, Int.cast_zero, zero_mul, zero_div]

/-- **The position's own term of the law** for `modifyLiquidity`: its term afterwards (principal
at `L + d`, snapshot reset to the growth inside `x`) less its term before, plus what the contract
pays it (principal credited and fees), is at most zero, given that the fees paid are at most the
exact fees (`feesOwed_le_feesExact`). -/
theorem own_term_le (i : Fin 2) {L : Nat} {d : Int} {lo hi tick : Int} {sqrtP : Nat}
    {x insideU lastU : Int} {fees : Nat}
    (hck : checkTicks lo hi) (ht1 : -887272 ≤ tick) (ht2 : tick < 887272)
    (hp1 : sqrtPriceAtTick tick ≤ sqrtP) (hp2 : sqrtP ≤ sqrtPriceAtTick (tick + 1))
    (hp0 : 0 < sqrtP) (hL : 0 ≤ (L : Int) + d) (hfee : (fees : ℚ) ≤ feesExact insideU lastU L) :
    (principalAt i ((L : Int) + d).toNat lo hi sqrtP + feesExact x x ((L : Int) + d).toNat)
      - (principalAt i L lo hi sqrtP + feesExact insideU lastU L)
      + ((principalSigned i d lo hi sqrtP tick : ℚ) + fees) ≤ 0 := by
  have := own_principal_le i hck ht1 ht2 hp1 hp2 hp0 hL
  rw [feesExact_self]
  linarith

end Blanc.CL.Model
