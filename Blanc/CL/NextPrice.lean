import Blanc.CL.SwapMath

/-!
# The next price from an amount: the rounding laws of `SqrtPriceMath.getNextSqrtPrice*`

For each of the four next-price functions, what the price it returns satisfies, in integer
cross-multiplied form (`N = L·2^96`):

* from a token-0 input (`getNextSqrtPriceFromAmount0RoundingUp … true`, the price falls):
  `n ≤ p` and `N·p ≤ n·(N + a·p)`, so the exact token-0 amount `N·(p − n)/(p·n)` is at most `a`;
* from a token-1 input (`getNextSqrtPriceFromAmount1RoundingDown … true`, the price rises):
  `p ≤ n` and `(n − p)·L ≤ a·2^96`;
* from a token-1 output (`… RoundingDown … false`, the price falls): `n ≤ p`,
  `a·2^96 ≤ (p − n)·L < a·2^96 + L`;
* from a token-0 output (`… RoundingUp … false`, the price rises): `p ≤ n`,
  `N·p ≤ n·(N − a·p) < N·p + (N − a·p)`.

Each rounds in the pool's favour: an input moves the price no further than the exact amount
would, an output moves it at least as far.
-/

namespace Blanc.CL.SqrtPriceMath

open Jaune

private theorem mulW_eq_of_div {a p : Nat} (ha : a ≠ 0) (h : mulW a p / a = p) :
    mulW a p = a * p := by
  unfold mulW at h ⊢
  have h1 : a * p % 2 ^ 256 ≤ a * p := Nat.mod_le _ _
  have h2 : a * (a * p % 2 ^ 256 / a) ≤ a * p % 2 ^ 256 := Nat.mul_div_le _ _
  rw [h] at h2
  omega

/-- **From a token-0 input**, the price falls no further than the exact amount allows. -/
theorem next0_add_bounds {p L a n : Nat} (hp : 0 < p) (hp160 : p < 2 ^ 160) (hL : L < 2 ^ 128)
    (h : getNextSqrtPriceFromAmount0RoundingUp p L a true = some n) :
    n ≤ p ∧ L * 2 ^ 96 * p ≤ n * (L * 2 ^ 96 + a * p) := by
  unfold getNextSqrtPriceFromAmount0RoundingUp at h
  by_cases ha : a = 0
  · simp only [ha, ite_true, Option.some.injEq] at h
    subst h; subst ha
    exact ⟨le_refl _, by rw [Nat.zero_mul, Nat.add_zero, Nat.mul_comm]⟩
  simp only [ha, ite_false, ite_true] at h
  have hN : L * 2 ^ 96 < 2 ^ 224 := by
    calc L * 2 ^ 96 < 2 ^ 128 * 2 ^ 96 := Nat.mul_lt_mul_of_pos_right hL (Nat.two_pow_pos 96)
      _ = 2 ^ 224 := by rw [← Nat.pow_add]
  split at h
  · rename_i hc
    obtain ⟨hdiv, hadd⟩ := hc
    have hm := mulW_eq_of_div ha hdiv
    rw [hm] at hadd h
    have hap : a * p < 2 ^ 256 := by
      have := Nat.mod_lt (a * p) (Nat.two_pow_pos 256)
      unfold mulW at hm; omega
    have hsum : addW (L * 2 ^ 96) (a * p) = L * 2 ^ 96 + a * p := by
      unfold addW at hadd ⊢
      omega
    rw [hsum] at h
    cases hr : FullMath.mulDivRoundingUp (L * 2 ^ 96) p (L * 2 ^ 96 + a * p) with
    | none => rw [hr] at h; simp only [Option.map_none, reduceCtorEq] at h
    | some r =>
      rw [hr] at h
      simp only [Option.map_some, Option.some.injEq] at h
      obtain ⟨b1, b2⟩ := FullMath.mulDivRoundingUp_bounds hr
      have hrp : r ≤ p := by
        by_contra hrp
        have : (p + 1) * (L * 2 ^ 96 + a * p) ≤ r * (L * 2 ^ 96 + a * p) :=
          Nat.mul_le_mul_right _ (by omega)
        have hap' : a * p ≥ p := Nat.le_mul_of_pos_left p (Nat.pos_of_ne_zero ha)
        nlinarith
      have : r % 2 ^ 160 = r := Nat.mod_eq_of_lt (by omega)
      rw [this] at h
      subst h
      exact ⟨hrp, by linarith⟩
  · cases hq : solDiv (L * 2 ^ 96) p with
    | none => rw [hq] at h; simp only [Option.map_none, reduceCtorEq] at h
    | some q =>
      rw [hq] at h
      simp only at h
      cases hd : checkedAddW q a with
      | none => rw [hd] at h; simp only [Option.map_none, reduceCtorEq] at h
      | some den =>
        rw [hd] at h
        simp only [Option.some.injEq] at h
        have hq' : q = L * 2 ^ 96 / p := by
          unfold solDiv at hq; split at hq <;> first
          | simp only [Option.map_none, reduceCtorEq] at hq
          | (simp only [Option.some.injEq] at hq; omega)
        have hd' : den = q + a := by
          unfold checkedAddW at hd; split at hd <;> first
          | simp only [Option.map_none, reduceCtorEq] at hd
          | (simp only [Option.some.injEq] at hd; omega)
        have hden : den ≠ 0 := by omega
        rw [UnsafeMath.divRoundingUp_eq_ceilDiv hden] at h
        have c1 := le_ceilDiv_mul hden (L * 2 ^ 96)
        have c2 := ceilDiv_mul_lt hden (L * 2 ^ 96)
        set c := ceilDiv (L * 2 ^ 96) den with hc
        have hqp : q * p ≤ L * 2 ^ 96 := by rw [hq']; exact Nat.div_mul_le_self _ _
        have hqp2 : L * 2 ^ 96 < (q + 1) * p := by
          have e1 := Nat.div_add_mod (L * 2 ^ 96) p
          have e2 := Nat.mod_lt (L * 2 ^ 96) hp
          rw [hq']; nlinarith
        have hcp : c ≤ p := by
          by_contra hcp
          have : (p + 1) * den ≤ c * den := Nat.mul_le_mul_right _ (by omega)
          have : (q + 1) * p ≤ den * p := Nat.mul_le_mul_right _ (by omega)
          nlinarith
        have : c % 2 ^ 160 = c := Nat.mod_eq_of_lt (by omega)
        rw [this] at h
        subst h
        refine ⟨hcp, ?_⟩
        have : c * (L * 2 ^ 96 + a * p) ≥ c * (den * p) := by
          rw [hd']; apply Nat.mul_le_mul_left; nlinarith
        nlinarith

/-- **From a token-1 input**, the price rises no further than the exact amount allows. -/
theorem next1_add_bounds {p L a n : Nat} (hL : 0 < L)
    (h : getNextSqrtPriceFromAmount1RoundingDown p L a true = some n) :
    p ≤ n ∧ (n - p) * L ≤ a * 2 ^ 96 := by
  unfold getNextSqrtPriceFromAmount1RoundingDown at h
  simp only [ite_true] at h
  generalize hQ : (if a ≤ 2 ^ 160 - 1 then solDiv (a * 2 ^ 96) L
    else FullMath.mulDiv a q96 L) = Q at h
  cases Q with
  | none => simp only [Option.map_none, reduceCtorEq] at h
  | some q =>
    simp only at h
    have hqL : q * L ≤ a * 2 ^ 96 := by
      split at hQ
      · unfold solDiv at hQ
        split at hQ
        · omega
        · simp only [Option.some.injEq] at hQ; subst hQ; exact Nat.div_mul_le_self _ _
      · have := (FullMath.mulDiv_bounds hQ).1; unfold q96 at this; linarith
    cases hs : checkedAddW p q with
    | none => rw [hs] at h; simp only [Option.map_none, reduceCtorEq] at h
    | some t =>
      rw [hs] at h
      simp only at h
      have ht : t = p + q := by unfold checkedAddW at hs; split at hs <;> first
          | simp only [Option.map_none, reduceCtorEq] at hs
          | (simp only [Option.some.injEq] at hs; omega)
      have hn : n = t := by unfold toUint160 at h; split at h <;> first
          | simp only [Option.map_none, reduceCtorEq] at h
          | (simp only [Option.some.injEq] at h; omega)
      subst hn; subst ht
      refine ⟨by omega, ?_⟩
      rw [Nat.add_sub_cancel_left]; exact hqL

/-- **To a token-1 output**, the price falls at least as far as the exact amount needs, and by
less than one more liquidity quantum. -/
theorem next1_sub_bounds {p L a n : Nat} (hL : 0 < L)
    (h : getNextSqrtPriceFromAmount1RoundingDown p L a false = some n) :
    n ≤ p ∧ a * 2 ^ 96 ≤ (p - n) * L ∧ (p - n) * L < a * 2 ^ 96 + L := by
  unfold getNextSqrtPriceFromAmount1RoundingDown at h
  simp only [Bool.false_eq_true, ite_false] at h
  generalize hQ : (if a ≤ 2 ^ 160 - 1 then some (UnsafeMath.divRoundingUp (a * 2 ^ 96) L)
    else FullMath.mulDivRoundingUp a q96 L) = Q at h
  cases Q with
  | none => simp only [Option.map_none, reduceCtorEq] at h
  | some q =>
    simp only at h
    have hb : a * 2 ^ 96 ≤ q * L ∧ q * L < a * 2 ^ 96 + L := by
      split at hQ
      · simp only [Option.some.injEq] at hQ
        rw [UnsafeMath.divRoundingUp_eq_ceilDiv (by omega)] at hQ
        subst hQ
        exact ⟨le_ceilDiv_mul (by omega) _, ceilDiv_mul_lt (by omega) _⟩
      · have := FullMath.mulDivRoundingUp_bounds hQ; unfold q96 at this; exact this
    split at h
    · rename_i hqp
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨by omega, ?_⟩
      rw [Nat.sub_sub_self (by omega)]; exact hb
    · simp only [Option.map_none, reduceCtorEq] at h

/-- **To a token-0 output**, the price rises at least as far as the exact amount needs. -/
theorem next0_sub_bounds {p L a n : Nat} (hL : 0 < L)
    (h : getNextSqrtPriceFromAmount0RoundingUp p L a false = some n) :
    p ≤ n ∧ a * p < L * 2 ^ 96 ∧ L * 2 ^ 96 * p ≤ n * (L * 2 ^ 96 - a * p) ∧
      n * (L * 2 ^ 96 - a * p) < L * 2 ^ 96 * p + (L * 2 ^ 96 - a * p) := by
  have hN : 0 < L * 2 ^ 96 := Nat.mul_pos hL (Nat.two_pow_pos 96)
  unfold getNextSqrtPriceFromAmount0RoundingUp at h
  by_cases ha : a = 0
  · simp only [ha, ite_true, Option.some.injEq] at h
    subst h; subst ha
    simp only [Nat.zero_mul, Nat.sub_zero]
    refine ⟨le_refl _, hN, by rw [Nat.mul_comm], by rw [Nat.mul_comm]; omega⟩
  simp only [ha, ite_false, Bool.false_eq_true] at h
  split at h
  · rename_i hc
    obtain ⟨hdiv, hlt⟩ := hc
    have hm := mulW_eq_of_div ha hdiv
    rw [hm] at hlt h
    cases hr : FullMath.mulDivRoundingUp (L * 2 ^ 96) p (L * 2 ^ 96 - a * p) with
    | none => rw [hr] at h; simp only [Option.map_none, reduceCtorEq] at h
    | some r =>
      rw [hr] at h
      simp only at h
      have hn : n = r := by unfold toUint160 at h; split at h <;> first
          | simp only [Option.map_none, reduceCtorEq] at h
          | (simp only [Option.some.injEq] at h; omega)
      subst hn
      obtain ⟨b1, b2⟩ := FullMath.mulDivRoundingUp_bounds hr
      refine ⟨?_, hlt, b1, b2⟩
      by_contra hnp
      have : n * (L * 2 ^ 96 - a * p) ≤ n * (L * 2 ^ 96) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have : n * (L * 2 ^ 96) < p * (L * 2 ^ 96) := Nat.mul_lt_mul_of_pos_right (by omega) hN
      nlinarith
  · simp only [Option.map_none, reduceCtorEq] at h

end Blanc.CL.SqrtPriceMath
