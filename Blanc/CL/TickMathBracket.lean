import Blanc.CL.TickMathForward
import Blanc.CL.TickMathLogSandwich
import Blanc.CL.TickMathWord
import Blanc.CL.TickMathRevert

/-!
# The bracket of `getTickAtSqrtPrice` for every tick, analytically (step C, log-free)

For every tick `t` with `−887272 ≤ t < 887272`:

* `bracket_high`: `t ≤ tickHigh (P t)`;
* `bracket_low`: `tickLow (P (t + 1) − 1) ≤ t`;

and so (`tickAtSqrtPrice_eq`, `getTickAtSqrtPriceW_correct`) the inverse returns `t` on every
price of `[P t, P (t + 1))`, with no bracket hypothesis.

The argument: the fixed-point logarithm's 14 squarings give `2^e ≤ X^(2^13) ≤ 2^(e+1)·(1+2^-95)`
with `X = p^2 / 2^192` and `log2Q64 p = e · 2^50` (`sandwichQ`); step A gives `X` within the
factor `θ = 1 − 2^-56` of `c^t` (`forward_lower`, `forward_upper`). Raising to the power
`B = 2^30` turns `c^(2^13·t)` into `(c^(2^43))^t`, and the two squaring certificates
`2^A ≤ c^(2^43) ≤ 2^(A+2)` (`cert_low`, `cert_up`, `A = 1268944532`) turn the comparison of `e`
with `t` into integer linear arithmetic, which holds at the range's ends with a margin of about
0.0087 tick and so everywhere between (`linarith`). No `Real.log` and no per-tick evaluation;
the only kernel evaluations are the two 43-step squaring chains on 256-bit mantissas.

Proof-performance note: every power with a huge exponent (`(1 + 2^-95)^(2^30)`, `θ^(2^43)`,
`2^(2^21)`, `c^(2^43)`) is kept symbolic and generalised away before any arithmetic tactic runs,
so that no tactic tries to evaluate it.
-/

namespace Blanc.CL.TickMath

open Jaune

/-! ### The certificates for `c^(2^43)` -/

/-- `A = 1268944532 ≤ 2^43 · log₂ 1.0001 ≤ A + 2`. -/
def certA : Int := 1268944532

theorem lowChain_43 : (lowChain 43).2 = 1268944277 ∧ 2 ^ 255 ≤ (lowChain 43).1 := by
  decide +kernel

theorem upChain_43 : (upChain 43).2 = 1268944277 ∧ (upChain 43).1 ≤ 2 ^ 257 := by
  decide +kernel

theorem cert_low : (2 : ℚ) ^ certA ≤ cQ ^ (2 ^ 43) := by
  have h := lowChain_spec 43
  obtain ⟨hk, hm⟩ := lowChain_43
  rw [hk] at h
  have hm' : (2 : ℚ) ^ (255 : Nat) ≤ ((lowChain 43).1 : ℚ) := by exact_mod_cast hm
  calc (2 : ℚ) ^ certA = 2 ^ (255 : Nat) * 2 ^ (1268944277 : Int) := by
        unfold certA
        rw [show (1268944532 : Int) = ((255 : Nat) : Int) + 1268944277 by norm_num only,
          zpow_add₀ (by norm_num only), zpow_natCast]
    _ ≤ ((lowChain 43).1 : ℚ) * 2 ^ (1268944277 : Int) :=
        mul_le_mul_of_nonneg_right hm' (two_zpow_pos _).le
    _ ≤ cQ ^ (2 ^ 43) := h

theorem cert_up : cQ ^ (2 ^ 43) ≤ (2 : ℚ) ^ (certA + 2) := by
  have h := upChain_spec 43
  obtain ⟨hk, hm⟩ := upChain_43
  rw [hk] at h
  have hm' : ((upChain 43).1 : ℚ) ≤ (2 : ℚ) ^ (257 : Nat) := by exact_mod_cast hm
  calc cQ ^ (2 ^ 43) ≤ ((upChain 43).1 : ℚ) * 2 ^ (1268944277 : Int) := h
    _ ≤ 2 ^ (257 : Nat) * 2 ^ (1268944277 : Int) :=
        mul_le_mul_of_nonneg_right hm' (two_zpow_pos _).le
    _ = (2 : ℚ) ^ (certA + 2) := by
        unfold certA
        rw [show (1268944532 + 2 : Int) = ((257 : Nat) : Int) + 1268944277 by norm_num only,
          zpow_add₀ (by norm_num only), zpow_natCast]

/-! ### Small facts -/

theorem theta_pow_ge : (1 / 2 : ℚ) ≤ theta ^ (2 ^ 43) := by
  have h := one_sub_pow_ge (x := 1 / 2 ^ 56) (by norm_num only) (by norm_num only) (2 ^ 43)
  have hb : (1 / 2 : ℚ) ≤ 1 - ((2 ^ 43 : Nat) : ℚ) * (1 / 2 ^ 56) := by norm_num only
  unfold theta
  generalize (1 - 1 / 2 ^ 56 : ℚ) ^ (2 ^ 43) = Y at h ⊢
  generalize (1 - ((2 ^ 43 : Nat) : ℚ) * (1 / 2 ^ 56)) = Z at h hb
  exact le_trans hb h

theorem one_add_pow_B_le : (1 + 1 / 2 ^ 95 : ℚ) ^ (2 ^ 30) ≤ 2 := by
  have h := one_add_pow_le (x := 1 / 2 ^ 95) (by norm_num only) (2 ^ 30) (by norm_num only)
  have hpos : (0 : ℚ) ≤ (1 + 1 / 2 ^ 95) ^ (2 ^ 30) := pow_nonneg (by norm_num only) _
  have hb : (1 / 2 : ℚ) ≤ 1 - ((2 ^ 30 : Nat) : ℚ) * (1 / 2 ^ 95) := by norm_num only
  generalize (1 + 1 / 2 ^ 95 : ℚ) ^ (2 ^ 30) = Y at h hpos ⊢
  generalize (1 - ((2 ^ 30 : Nat) : ℚ) * (1 / 2 ^ 95)) = Z at h hb
  nlinarith

theorem zpow_two_le_iff {m n : Int} : (2 : ℚ) ^ m ≤ 2 ^ n ↔ m ≤ n :=
  zpow_le_zpow_iff_right₀ (by norm_num only)

/-- `(a^t)^n = (a^n)^t`. -/
theorem zpow_pow_comm (a : ℚ) (t : Int) (n : Nat) : (a ^ t) ^ n = (a ^ n) ^ t := by
  rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast a n, ← zpow_mul, mul_comm]

theorem two_zpow_pow (z : Int) (n : Nat) : ((2 : ℚ) ^ z) ^ n = 2 ^ (z * n) := by
  rw [← zpow_natCast, ← zpow_mul]

/-- `(c^(2^43))^t` against `2^(A·t)` (`t ≥ 0`) or `2^((A+2)·t)` (`t < 0`), from below. -/
theorem cpow_lower (t : Int) :
    (2 : ℚ) ^ ((if 0 ≤ t then certA else certA + 2) * t) ≤ (cQ ^ (2 ^ 43)) ^ t := by
  split
  · rename_i ht
    rw [zpow_mul]
    exact zpow_le_zpow_left₀ ht (two_zpow_pos _).le cert_low
  · rename_i ht
    rw [zpow_mul]
    have hn : t = -((t.natAbs : Nat) : Int) := by omega
    rw [hn, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    apply inv_anti₀ (pow_pos (pow_pos cQ_pos _) _)
    exact pow_le_pow_left₀ (pow_pos cQ_pos _).le cert_up _

/-- And from above. -/
theorem cpow_upper (t : Int) :
    (cQ ^ (2 ^ 43)) ^ t ≤ (2 : ℚ) ^ ((if 0 ≤ t then certA + 2 else certA) * t) := by
  split
  · rename_i ht
    rw [zpow_mul]
    exact zpow_le_zpow_left₀ ht (pow_pos cQ_pos _).le cert_up
  · rename_i ht
    rw [zpow_mul]
    have hn : t = -((t.natAbs : Nat) : Int) := by omega
    rw [hn, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    apply inv_anti₀ (pow_pos (two_zpow_pos _) _)
    exact pow_le_pow_left₀ (two_zpow_pos _).le cert_low _

/-! ### The logarithm sandwich in `ℚ` -/

/-- The integer exponent of the fixed-point logarithm: `log2Q64 p = e · 2^50`. -/
def logE (p : Nat) : Int :=
  ((ebits 14 (normReg (p * 2 ^ 32) (Nat.log2 (p * 2 ^ 32))) +
    Nat.log2 (p * 2 ^ 32) * 2 ^ 14 : Nat) : Int) - 2 ^ 21

theorem log2Q64_eq_logE (p : Nat) : log2Q64 p = logE p * 2 ^ 50 := by
  rw [log2Q64_eq_ebits, logE]; push_cast; ring

private theorem pow_identity (p : Nat) :
    ((p : ℚ) ^ 2 / 2 ^ 192) ^ (2 ^ 13) = (((p * 2 ^ 32 : Nat) : ℚ) ^ (2 ^ 14)) / 2 ^ (2 ^ 21) := by
  have hexp : (2 : Nat) ^ 21 = 32 * 2 ^ 14 + 192 * 2 ^ 13 := by norm_num only
  have e1 : (2 : ℚ) ^ (2 ^ 21) = 2 ^ (32 * 2 ^ 14) * 2 ^ (192 * 2 ^ 13) := by
    rw [hexp, pow_add]
  have e2 : ((p : ℚ) ^ 2) ^ (2 ^ 13) = (p : ℚ) ^ (2 ^ 14) := by
    rw [← pow_mul, show 2 * 2 ^ 13 = 2 ^ 14 by norm_num only]
  have h1 : (0 : ℚ) < 2 ^ (32 * 2 ^ 14) := pow_pos (by norm_num only) _
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_pow, mul_pow, e1, e2, ← pow_mul, ← pow_mul,
    mul_comm ((2 : ℚ) ^ (32 * 2 ^ 14)), mul_div_mul_right _ _ h1.ne']

private theorem sandwich_alg {U V Y T : ℚ} (hT : 0 < T) (h1 : U ≤ Y)
    (h2 : Y * 2 ^ 128 ≤ V * (2 ^ 128 + 2 ^ 33)) :
    U / T ≤ Y / T ∧ Y / T ≤ V / T * (1 + 1 / 2 ^ 95) := by
  constructor
  · exact div_le_div_of_nonneg_right h1 hT.le
  · rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hT.le
    have e : V * (2 ^ 128 + 2 ^ 33) = V * (1 + 1 / 2 ^ 95) * 2 ^ 128 := by ring
    rw [e] at h2
    exact le_of_mul_le_mul_right h2 (by norm_num only)

/-- `2^e ≤ X^(2^13) ≤ 2^(e+1)·(1 + 2^-95)` with `X = p^2 / 2^192`. -/
theorem sandwichQ {p : Nat} (hp : p ≠ 0) :
    (2 : ℚ) ^ logE p ≤ ((p : ℚ) ^ 2 / 2 ^ 192) ^ (2 ^ 13) ∧
      ((p : ℚ) ^ 2 / 2 ^ 192) ^ (2 ^ 13) ≤ 2 ^ (logE p + 1) * (1 + 1 / 2 ^ 95) := by
  have hx : p * 2 ^ 32 ≠ 0 := Nat.mul_ne_zero hp (by norm_num only)
  obtain ⟨h1, h2⟩ := price_sandwich hx
  generalize hE : ebits 14 (normReg (p * 2 ^ 32) (Nat.log2 (p * 2 ^ 32))) +
    Nat.log2 (p * 2 ^ 32) * 2 ^ 14 = E at h1 h2
  have hlog : logE p = (E : Int) - ((2 ^ 21 : Nat) : Int) := by
    unfold logE; rw [hE]; push_cast; ring
  have h1q : ((2 ^ E : Nat) : ℚ) ≤ ((p * 2 ^ 32 : Nat) ^ (2 ^ 14) : Nat) := by
    exact Nat.cast_le.mpr h1
  have h2q : (((p * 2 ^ 32 : Nat) ^ (2 ^ 14) : Nat) : ℚ) * ((2 ^ 128 : Nat) : ℚ)
      ≤ ((2 ^ (E + 1) : Nat) : ℚ) * ((2 ^ 128 + 2 ^ 33 : Nat) : ℚ) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul]; exact Nat.cast_le.mpr h2
  rw [Nat.cast_pow (2 : Nat) E, Nat.cast_ofNat] at h1q
  rw [Nat.cast_pow (2 : Nat) (E + 1), Nat.cast_pow (2 : Nat) 128, Nat.cast_add,
    Nat.cast_pow (2 : Nat) 128, Nat.cast_pow (2 : Nat) 33, Nat.cast_ofNat] at h2q
  have hz : (2 : ℚ) ^ logE p = 2 ^ E / 2 ^ (2 ^ 21) := by
    rw [hlog, zpow_sub₀ (by norm_num only), zpow_natCast, zpow_natCast]
  have hz1 : (2 : ℚ) ^ (logE p + 1) = 2 ^ (E + 1) / 2 ^ (2 ^ 21) := by
    rw [hlog, show (E : Int) - ((2 ^ 21 : Nat) : Int) + 1 = ((E + 1 : Nat) : Int) - ((2 ^ 21 : Nat) : Int)
      by push_cast; ring, zpow_sub₀ (by norm_num only), zpow_natCast, zpow_natCast]
  rw [pow_identity, hz, hz1, ← Nat.cast_pow]
  exact sandwich_alg (pow_pos (by norm_num only) _) h1q h2q

/-! ### The two sides of the bracket -/

/-- The integer step of the upper side. -/
private theorem high_linear {t e : Int} (h1 : -887272 ≤ t) (h2 : t < 887272)
    (hA : (if 0 ≤ t then certA else certA + 2) * t ≤ 2 ^ 30 * (e + 1) + 2) :
    t * 2 ^ 128 ≤ e * 2 ^ 50 * logScale + highOffset := by
  unfold certA at hA; unfold logScale highOffset
  split at hA
  · linarith
  · linarith

/-- The integer step of the lower side. -/
private theorem low_linear {s e : Int} (h1 : -887271 ≤ s) (h2 : s ≤ 887272)
    (hA : 2 ^ 30 * e ≤ (if 0 ≤ s then certA + 2 else certA) * s + 1) :
    e * 2 ^ 50 * logScale - lowOffset < s * 2 ^ 128 := by
  unfold certA at hA; unfold logScale lowOffset
  split at hA
  · linarith
  · linarith

/-- **The upper side of the bracket at every tick**: `t ≤ tickHigh (P t)`. -/
theorem bracket_high {t : Int} (h1 : -887272 ≤ t) (h2 : t < 887272) :
    t ≤ tickHigh (sqrtPriceAtTick t) := by
  have hp : sqrtPriceAtTick t ≠ 0 := (sqrtPriceAtTick_pos t).ne'
  have hfl := forward_lower h1 h2.le
  obtain ⟨-, hsu⟩ := sandwichQ hp
  generalize sqrtPriceAtTick t = p at hp hfl hsu ⊢
  have hX : cQ ^ t * theta ≤ (p : ℚ) ^ 2 / 2 ^ 192 := by
    rw [le_div_iff₀ (by norm_num only)]; linarith [hfl]
  have h0 : (0 : ℚ) ≤ cQ ^ t * theta := mul_nonneg (zpow_pos cQ_pos t).le theta_pos.le
  have h3 : (cQ ^ t * theta) ^ (2 ^ 13) ≤ 2 ^ (logE p + 1) * (1 + 1 / 2 ^ 95) :=
    le_trans (pow_le_pow_left₀ h0 hX _) hsu
  have h4 := pow_le_pow_left₀ (pow_nonneg h0 _) h3 (2 ^ 30)
  rw [← pow_mul, mul_pow, mul_pow, two_zpow_pow] at h4
  have e43 : (2 : Nat) ^ 13 * 2 ^ 30 = 2 ^ 43 := by norm_num only
  rw [e43, zpow_pow_comm] at h4
  have hc := cpow_lower t
  have hθ := theta_pow_ge
  have hB := one_add_pow_B_le
  have hpos1 : (0 : ℚ) < (cQ ^ (2 ^ 43)) ^ t := zpow_pos (pow_pos cQ_pos _) t
  generalize (1 + 1 / 2 ^ 95 : ℚ) ^ (2 ^ 30) = PB at h4 hB
  generalize theta ^ (2 ^ 43) = T at h4 hθ
  generalize (cQ ^ (2 ^ 43)) ^ t = CT at h4 hc hpos1
  have hz : (2 : ℚ) ^ ((if 0 ≤ t then certA else certA + 2) * t)
      ≤ 2 ^ ((logE p + 1) * ((2 ^ 30 : Nat) : Int)) * 4 := by
    have hlhs : (2 : ℚ) ^ ((if 0 ≤ t then certA else certA + 2) * t) * (1 / 2) ≤ CT * T :=
      mul_le_mul hc hθ (by norm_num only) hpos1.le
    have hrhs : 2 ^ ((logE p + 1) * ((2 ^ 30 : Nat) : Int)) * PB
        ≤ 2 ^ ((logE p + 1) * ((2 ^ 30 : Nat) : Int)) * 2 :=
      mul_le_mul_of_nonneg_left hB (two_zpow_pos _).le
    generalize (2 : ℚ) ^ ((if 0 ≤ t then certA else certA + 2) * t) = U at hlhs ⊢
    generalize (2 : ℚ) ^ ((logE p + 1) * ((2 ^ 30 : Nat) : Int)) = V at hrhs h4 ⊢
    linarith
  have e4 : (2 : ℚ) ^ ((logE p + 1) * ((2 ^ 30 : Nat) : Int)) * 4
      = 2 ^ ((logE p + 1) * ((2 ^ 30 : Nat) : Int) + 2) := by
    rw [zpow_add₀ (by norm_num only)]; norm_num only
  rw [e4, zpow_two_le_iff] at hz
  have hA : (if 0 ≤ t then certA else certA + 2) * t ≤ 2 ^ 30 * (logE p + 1) + 2 := by
    push_cast at hz; linarith
  unfold tickHigh
  rw [log2Q64_eq_logE, shiftRight128_eq, Int.le_ediv_iff_mul_le (by norm_num only)]
  exact high_linear h1 h2 hA

/-- **The lower side of the bracket at every tick**: `tickLow (P (t + 1) − 1) ≤ t`. -/
theorem bracket_low {t : Int} (h1 : -887272 ≤ t) (h2 : t < 887272) :
    tickLow (sqrtPriceAtTick (t + 1) - 1) ≤ t := by
  have hs1 : -887271 ≤ t + 1 := by omega
  have hs2 : t + 1 ≤ 887272 := by omega
  have hgt : sqrtPriceAtTick (-887272) < sqrtPriceAtTick (t + 1) :=
    sqrtPriceAtTick_lt (by norm_num only) (by omega) hs2
  have hpos0 := sqrtPriceAtTick_pos (-887272)
  have hp : sqrtPriceAtTick (t + 1) - 1 ≠ 0 := by omega
  have hfu := forward_upper (t := t + 1) (by omega) hs2
  obtain ⟨hsl, -⟩ := sandwichQ hp
  generalize sqrtPriceAtTick (t + 1) - 1 = p at hp hfu hsl ⊢
  have hX : (p : ℚ) ^ 2 / 2 ^ 192 * theta ≤ cQ ^ (t + 1) := by
    have : (p : ℚ) ^ 2 / 2 ^ 192 * theta = (p : ℚ) ^ 2 * theta / 2 ^ 192 := by ring
    rw [this, div_le_iff₀ (by norm_num only)]; linarith [hfu]
  have hX0 : (0 : ℚ) ≤ (p : ℚ) ^ 2 / 2 ^ 192 := div_nonneg (sq_nonneg _) (by norm_num only)
  have h3 : 2 ^ logE p * theta ^ (2 ^ 13) ≤ (cQ ^ (t + 1)) ^ (2 ^ 13) := by
    calc 2 ^ logE p * theta ^ (2 ^ 13) ≤ ((p : ℚ) ^ 2 / 2 ^ 192) ^ (2 ^ 13) * theta ^ (2 ^ 13) :=
          mul_le_mul_of_nonneg_right hsl (pow_nonneg theta_pos.le _)
      _ = ((p : ℚ) ^ 2 / 2 ^ 192 * theta) ^ (2 ^ 13) := (mul_pow _ _ _).symm
      _ ≤ (cQ ^ (t + 1)) ^ (2 ^ 13) :=
          pow_le_pow_left₀ (mul_nonneg hX0 theta_pos.le) hX _
  have h0 : (0 : ℚ) ≤ 2 ^ logE p * theta ^ (2 ^ 13) :=
    mul_nonneg (two_zpow_pos _).le (pow_nonneg theta_pos.le _)
  have h4 := pow_le_pow_left₀ h0 h3 (2 ^ 30)
  rw [mul_pow, two_zpow_pow, ← pow_mul, ← pow_mul] at h4
  have e43 : (2 : Nat) ^ 13 * 2 ^ 30 = 2 ^ 43 := by norm_num only
  rw [e43, zpow_pow_comm] at h4
  have hc := cpow_upper (t + 1)
  have hθ := theta_pow_ge
  generalize theta ^ (2 ^ 43) = T at h4 hθ
  generalize (cQ ^ (2 ^ 43)) ^ (t + 1) = CT at h4 hc
  have hz : (2 : ℚ) ^ (logE p * ((2 ^ 30 : Nat) : Int))
      ≤ 2 ^ ((if 0 ≤ t + 1 then certA + 2 else certA) * (t + 1)) * 2 := by
    have hpos : (0 : ℚ) < 2 ^ (logE p * ((2 ^ 30 : Nat) : Int)) := two_zpow_pos _
    have hm := mul_le_mul_of_nonneg_left hθ hpos.le
    generalize (2 : ℚ) ^ (logE p * ((2 ^ 30 : Nat) : Int)) = U at hm h4 hpos ⊢
    generalize (2 : ℚ) ^ ((if 0 ≤ t + 1 then certA + 2 else certA) * (t + 1)) = V at hc ⊢
    linarith
  have e2 : (2 : ℚ) ^ ((if 0 ≤ t + 1 then certA + 2 else certA) * (t + 1)) * 2
      = 2 ^ ((if 0 ≤ t + 1 then certA + 2 else certA) * (t + 1) + 1) := by
    rw [zpow_add₀ (by norm_num only)]; norm_num only
  rw [e2, zpow_two_le_iff] at hz
  have hA : 2 ^ 30 * logE p ≤ (if 0 ≤ t + 1 then certA + 2 else certA) * (t + 1) + 1 := by
    push_cast at hz; linarith
  unfold tickLow
  rw [log2Q64_eq_logE, shiftRight128_eq]
  have key := low_linear hs1 hs2 hA
  have : (logE p * 2 ^ 50 * logScale - lowOffset) / 2 ^ 128 < t + 1 := by
    rw [Int.ediv_lt_iff_lt_mul (by norm_num only)]; exact key
  omega

/-! ### The inverse, with no bracket hypothesis -/

/-- **`tickAtSqrtPrice` returns the tick whose interval holds the price**, for every tick. -/
theorem tickAtSqrtPrice_eq {t : Int} (h1 : -887272 ≤ t) (h2 : t < 887272) {p : Nat}
    (hp1 : sqrtPriceAtTick t ≤ p) (hp2 : p < sqrtPriceAtTick (t + 1)) :
    tickAtSqrtPrice p = t :=
  tickAtSqrtPrice_eq_of_bracket (bracket_low h1 h2) (bracket_high h1 h2) hp1 hp2

theorem sqrtPriceAtTick_minTick : sqrtPriceAtTick (-887272) = minSqrtPrice := by decide

/-- **The contract's `getTickAtSqrtPrice` on words returns that tick.** -/
theorem getTickAtSqrtPriceW_correct {t : Int} (h1 : -887272 ≤ t) (h2 : t < 887272) {p : Nat}
    (hp1 : sqrtPriceAtTick t ≤ p) (hp2 : p < sqrtPriceAtTick (t + 1)) :
    getTickAtSqrtPriceW p = some t := by
  have hmin : minSqrtPrice ≤ p := by
    rcases Int.lt_or_eq_of_le h1 with hlt | heq
    · have := sqrtPriceAtTick_lt (by norm_num only) hlt (by omega)
      rw [sqrtPriceAtTick_minTick] at this; omega
    · rw [← heq, sqrtPriceAtTick_minTick] at hp1; exact hp1
  have hmax : p < maxSqrtPrice := by
    rcases Int.lt_or_eq_of_le (show t + 1 ≤ 887272 by omega) with hlt | heq
    · have := sqrtPriceAtTick_lt (by omega) hlt (by norm_num only)
      rw [sqrtPriceAtTick_maxTick] at this; omega
    · rw [heq, sqrtPriceAtTick_maxTick] at hp2; exact hp2
  rw [getTickAtSqrtPriceW_eq hmin hmax, tickAtSqrtPrice_eq h1 h2 hp1 hp2]

/-! ### The tick of a price, as a bracket

Every price in `[MIN_SQRT_PRICE, MAX_SQRT_PRICE)` lies in exactly one tick interval `[P(t), P(t + 1))`
(`exists_tick_bracket`), so what `getTickAtSqrtPrice` returns is that tick (`getTickAtSqrtPrice_spec`). -/

private theorem bracket_aux {p : Nat} (h1 : minSqrtPrice ≤ p) : ∀ k : Nat, k ≤ 1774544 →
    p < sqrtPriceAtTick (-887272 + k) →
    ∃ t, -887272 ≤ t ∧ t < 887272 ∧ sqrtPriceAtTick t ≤ p ∧ p < sqrtPriceAtTick (t + 1)
  | 0, _, h => by
    rw [Nat.cast_zero, add_zero, sqrtPriceAtTick_minTick] at h; omega
  | k + 1, hk, h => by
    by_cases hc : sqrtPriceAtTick (-887272 + k) ≤ p
    · refine ⟨-887272 + k, by omega, by omega, hc, ?_⟩
      have e : -887272 + (k : Int) + 1 = -887272 + ((k + 1 : Nat) : Int) := by push_cast; ring
      rw [e]; exact h
    · exact bracket_aux h1 k (by omega) (by omega)

/-- **Every valid price lies in a tick interval.** -/
theorem exists_tick_bracket {p : Nat} (h1 : minSqrtPrice ≤ p) (h2 : p < maxSqrtPrice) :
    ∃ t, -887272 ≤ t ∧ t < 887272 ∧ sqrtPriceAtTick t ≤ p ∧ p < sqrtPriceAtTick (t + 1) :=
  bracket_aux h1 1774544 (le_refl _) (by
    have e : (-887272 : Int) + ((1774544 : Nat) : Int) = 887272 := by norm_num only
    rw [e, sqrtPriceAtTick_maxTick]; exact h2)

/-- **What `getTickAtSqrtPrice` returns brackets the price.** -/
theorem getTickAtSqrtPrice_spec {p : Nat} {t : Int} (h : getTickAtSqrtPrice p = some t) :
    -887272 ≤ t ∧ t < 887272 ∧ sqrtPriceAtTick t ≤ p ∧ p < sqrtPriceAtTick (t + 1) := by
  unfold getTickAtSqrtPrice at h
  by_cases hp : minSqrtPrice ≤ p ∧ p < maxSqrtPrice
  · rw [if_pos hp, Option.some.injEq] at h
    obtain ⟨t0, a, b, c, d⟩ := exists_tick_bracket hp.1 hp.2
    rw [tickAtSqrtPrice_eq a b c d] at h
    subst h
    exact ⟨a, b, c, d⟩
  · rw [if_neg hp] at h; cases h

end Blanc.CL.TickMath
