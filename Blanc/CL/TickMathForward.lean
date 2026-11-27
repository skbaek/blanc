import Blanc.CL.TickMathPowCert
import Blanc.CL.TickMathMono

/-!
# Step A of the bracket: the forward relative-error bound of `getSqrtPriceAtTick`

With `c = 1.0001` and `θ = 1 − 2^-56`, for every tick `t` in `[−887272, 887272]`:

* `forward_lower`: `2^192 · c^t · θ ≤ P(t)^2`;
* `forward_upper`: `(P(t) − 1)^2 · θ ≤ 2^192 · c^t`.

(`P(t)` is a Q64.96 square-root price, so `P(t)^2 ≈ 2^192 · c^t`.) The route: each of the twenty
constants satisfies `c_i^2 · c^(2^i) = 2^256 · (1 ± 2^-80)` (`tickConst_bounds`, certified by the
squaring chains of `TickMathPowCert` and kernel arithmetic on numbers below `2^600`); each
truncated multiplication loses less than `2^-63` relatively, because every register stays at or
above the smallest ratio `ratioAtAbs 887272 ≥ 2^64` (`ratio_bounds`); the reciprocal and the
final rounding up cost a factor `(1 − 2^-127)^2` and an additive one.
-/

namespace Blanc.CL.TickMath

open Jaune

/-- A constant's certificate: `c^2 · m·2^k` and `c^2 · M·2^K` against `2^256 · (1 ± 2^-80)`,
with the chains' bounds on `c^(2^i)`. -/
def constOK (i c : Nat) : Bool :=
  decide ((lowChain i).2 ≤ 0) && decide ((upChain i).2 ≤ 0) &&
  decide ((2 ^ 80 - 1) * 2 ^ 256 * 2 ^ (lowChain i).2.natAbs ≤ 2 ^ 80 * (c * c) * (lowChain i).1) &&
  decide (2 ^ 80 * (c * c) * (upChain i).1 ≤ (2 ^ 80 + 1) * 2 ^ 256 * 2 ^ (upChain i).2.natAbs)

/-- The bound a constant at bit `i` meets. -/
def ConstBound (i c : Nat) : Prop :=
  (1 - 1 / 2 ^ 80 : ℚ) * 2 ^ 256 ≤ (c : ℚ) ^ 2 * cQ ^ (2 ^ i) ∧
  (c : ℚ) ^ 2 * cQ ^ (2 ^ i) ≤ (1 + 1 / 2 ^ 80 : ℚ) * 2 ^ 256

private theorem zpow_neg_natAbs {k : Int} (hk : k ≤ 0) : (2 : ℚ) ^ k = 1 / 2 ^ k.natAbs := by
  have : k = -((k.natAbs : Nat) : Int) := by omega
  conv_lhs => rw [this]
  rw [zpow_neg, zpow_natCast, one_div]

theorem constOK_spec {i c : Nat} (h : constOK i c = true) : ConstBound i c := by
  simp only [constOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk, hK⟩, hlo⟩, hup⟩ := h
  have hl := lowChain_spec i
  have hu := upChain_spec i
  rw [zpow_neg_natAbs hk] at hl
  rw [zpow_neg_natAbs hK] at hu
  set m := (lowChain i).1; set s := (lowChain i).2.natAbs
  set M := (upChain i).1; set S := (upChain i).2.natAbs
  have hlo' : ((2 ^ 80 - 1 : Nat) : ℚ) * 2 ^ 256 * 2 ^ s ≤ 2 ^ 80 * ((c : ℚ) * c) * m := by
    exact_mod_cast hlo
  have hup' : 2 ^ 80 * ((c : ℚ) * c) * M ≤ (2 ^ 80 + 1) * 2 ^ 256 * 2 ^ S := by exact_mod_cast hup
  have h80 : ((2 ^ 80 - 1 : Nat) : ℚ) = 2 ^ 80 - 1 := by norm_num only
  rw [h80] at hlo'
  have hs : (0 : ℚ) < 2 ^ s := pow_pos (by norm_num only) _
  have hS : (0 : ℚ) < 2 ^ S := pow_pos (by norm_num only) _
  have hc2 : (0 : ℚ) ≤ (c : ℚ) ^ 2 := sq_nonneg _
  constructor
  · calc (1 - 1 / 2 ^ 80 : ℚ) * 2 ^ 256 ≤ (c : ℚ) ^ 2 * (m * (1 / 2 ^ s)) := by
          have e1 : (1 - 1 / 2 ^ 80 : ℚ) * 2 ^ 256 = (2 ^ 80 - 1) * 2 ^ 256 / 2 ^ 80 := by ring
          have e2 : (c : ℚ) ^ 2 * (m * (1 / 2 ^ s)) = ((c : ℚ) * c * m) / 2 ^ s := by ring
          rw [e1, e2, div_le_div_iff₀ (by norm_num only) hs]
          linarith
      _ ≤ (c : ℚ) ^ 2 * cQ ^ (2 ^ i) := mul_le_mul_of_nonneg_left hl hc2
  · calc (c : ℚ) ^ 2 * cQ ^ (2 ^ i) ≤ (c : ℚ) ^ 2 * (M * (1 / 2 ^ S)) :=
          mul_le_mul_of_nonneg_left hu hc2
      _ ≤ (1 + 1 / 2 ^ 80 : ℚ) * 2 ^ 256 := by
          have e1 : (1 + 1 / 2 ^ 80 : ℚ) * 2 ^ 256 = (2 ^ 80 + 1) * 2 ^ 256 / 2 ^ 80 := by ring
          have e2 : (c : ℚ) ^ 2 * (M * (1 / 2 ^ S)) = ((c : ℚ) * c * M) / 2 ^ S := by ring
          rw [e1, e2, div_le_div_iff₀ hS (by norm_num only)]
          linarith

/-- The certificates of all twenty constants. -/
def allConstOK : Bool := (List.range 20).all fun i => constOK i (tickConsts.getD i 0)

/-- All twenty constants, by kernel evaluation of their certificates. -/
theorem allConstOK_eq : allConstOK = true := by decide +kernel

theorem tickConst_bounds (i : Nat) (hi : i < 20) : ConstBound i (tickConsts.getD i 0) := by
  have h := allConstOK_eq
  unfold allConstOK at h
  rw [List.all_eq_true] at h
  exact constOK_spec (h i (List.mem_range.mpr hi))

/-! ### The truncated product -/

/-- The per-constant factor of the lower bound: the constant's error and one truncation. -/
def lowF : ℚ := (1 - 1 / 2 ^ 80) * (1 - 1 / 2 ^ 63) ^ 2

/-- The per-constant factor of the upper bound. -/
def upF : ℚ := 1 + 1 / 2 ^ 80

theorem lowF_nonneg : 0 ≤ lowF := by unfold lowF; norm_num only
theorem lowF_le_one : lowF ≤ 1 := by unfold lowF; norm_num only
theorem one_le_upF : 1 ≤ upF := by unfold upF; norm_num only

theorem mulShr_upper (x c : Nat) : (mulShr x c : ℚ) ≤ (x : ℚ) * c / 2 ^ 128 := by
  unfold mulShr q128
  rw [le_div_iff₀ (by norm_num only)]
  have := Nat.div_mul_le_self (x * c) (2 ^ 128)
  exact_mod_cast this

theorem mulShr_lower {x c : Nat} (hy : 2 ^ 64 ≤ mulShr x c) :
    (x : ℚ) * c / 2 ^ 128 * (1 - 1 / 2 ^ 63) ≤ mulShr x c := by
  have hlt : x * c < (mulShr x c + 1) * 2 ^ 128 := by
    unfold mulShr q128
    have := Nat.lt_div_mul_add (a := x * c) (Nat.two_pow_pos 128)
    rw [Nat.add_mul, Nat.one_mul]; exact this
  have hlt' : (x : ℚ) * c / 2 ^ 128 < mulShr x c + 1 := by
    rw [div_lt_iff₀ (by norm_num only)]; exact_mod_cast hlt
  have hy' : (2 : ℚ) ^ 64 ≤ mulShr x c := by exact_mod_cast hy
  have hf : (0 : ℚ) ≤ 1 - 1 / 2 ^ 63 := by norm_num only
  calc (x : ℚ) * c / 2 ^ 128 * (1 - 1 / 2 ^ 63) ≤ (mulShr x c + 1) * (1 - 1 / 2 ^ 63) :=
        mul_le_mul_of_nonneg_right hlt'.le hf
    _ ≤ mulShr x c := by nlinarith

theorem mulShr_nonneg_q (x c : Nat) : (0 : ℚ) ≤ (x : ℚ) * c / 2 ^ 128 :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num only)

/-- **The register invariant through `ratioGo`.** -/
theorem fold_bounds : ∀ (cs : List Nat) (n a x b j : Nat),
    (∀ i < cs.length, ConstBound (n + i) (cs.getD i 0)) → (∀ c ∈ cs, c ≤ q128) →
    2 ^ 64 ≤ ratioGo cs a x →
    lowF ^ j * 2 ^ 256 ≤ (x : ℚ) ^ 2 * cQ ^ b → (x : ℚ) ^ 2 * cQ ^ b ≤ upF ^ j * 2 ^ 256 →
    lowF ^ (j + cs.length) * 2 ^ 256 ≤
        (ratioGo cs a x : ℚ) ^ 2 * cQ ^ (b + 2 ^ n * (a % 2 ^ cs.length)) ∧
      (ratioGo cs a x : ℚ) ^ 2 * cQ ^ (b + 2 ^ n * (a % 2 ^ cs.length)) ≤
        upF ^ (j + cs.length) * 2 ^ 256
  | [], n, a, x, b, j, _, _, _, hl, hu => by
    simp only [ratioGo_nil, List.length_nil, Nat.pow_zero, Nat.mod_one, Nat.mul_zero, Nat.add_zero]
    exact ⟨hl, hu⟩
  | c :: cs, n, a, x, b, j, hcb, hcs, hge, hl, hu => by
    rw [ratioGo_cons] at hge ⊢
    have hc : c ≤ q128 := hcs c (List.mem_cons_self ..)
    have hcs' : ∀ c' ∈ cs, c' ≤ q128 := fun c' h => hcs c' (List.mem_cons_of_mem _ h)
    have hcb' : ∀ i < cs.length, ConstBound (n + 1 + i) (cs.getD i 0) := by
      intro i hi
      have := hcb (i + 1) (by simp only [List.length_cons, add_lt_add_iff_right]; omega)
      simpa only [Nat.add_assoc, Nat.add_comm 1 i, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ] using this
    have hexp : b + 2 ^ n * (a % 2 ^ (c :: cs).length)
        = (b + 2 ^ n * (a % 2)) + 2 ^ (n + 1) * (a / 2 % 2 ^ cs.length) := by
      simp only [List.length_cons, Nat.pow_succ]
      rw [Nat.mul_comm (2 ^ cs.length) 2, Nat.mod_mul]
      ring
    rw [hexp, show j + (c :: cs).length = (j + 1) + cs.length by simp only [List.length_cons]; omega]
    have hlF := lowF_nonneg
    have hX0 : (0 : ℚ) ≤ (x : ℚ) ^ 2 * cQ ^ b := mul_nonneg (sq_nonneg _) (pow_nonneg cQ_pos.le _)
    apply fold_bounds cs (n + 1) (a / 2) _ _ (j + 1) hcb' hcs' hge
    · -- lower
      split
      · rename_i hbit
        rw [hbit, Nat.mul_one]
        rw [if_pos hbit] at hge
        have hy : 2 ^ 64 ≤ mulShr x c := Nat.le_trans hge (ratioGo_le cs hcs' _ _)
        have hlow := mulShr_lower hy
        have hcB := (hcb 0 (by simp only [List.length_cons, lt_add_iff_pos_left, add_pos_iff,
          zero_lt_one, or_true])).1
        simp only [Nat.add_zero, List.getD_cons_zero] at hcB
        have h0 : (0 : ℚ) ≤ (x : ℚ) * c / 2 ^ 128 * (1 - 1 / 2 ^ 63) :=
          mul_nonneg (mulShr_nonneg_q x c) (by norm_num only)
        have hsq : ((x : ℚ) * c / 2 ^ 128 * (1 - 1 / 2 ^ 63)) ^ 2 ≤ (mulShr x c : ℚ) ^ 2 :=
          pow_le_pow_left₀ h0 hlow 2
        have key : ((x : ℚ) * c / 2 ^ 128 * (1 - 1 / 2 ^ 63)) ^ 2 * cQ ^ (b + 2 ^ n)
            = ((x : ℚ) ^ 2 * cQ ^ b) * ((c : ℚ) ^ 2 * cQ ^ (2 ^ n)) * (1 - 1 / 2 ^ 63) ^ 2 / 2 ^ 256 := by
          rw [pow_add]; ring
        calc lowF ^ (j + 1) * 2 ^ 256
            = (lowF ^ j * 2 ^ 256) * ((1 - 1 / 2 ^ 80) * 2 ^ 256) * (1 - 1 / 2 ^ 63) ^ 2 / 2 ^ 256 := by
              unfold lowF; ring
          _ ≤ ((x : ℚ) ^ 2 * cQ ^ b) * ((c : ℚ) ^ 2 * cQ ^ (2 ^ n)) * (1 - 1 / 2 ^ 63) ^ 2 / 2 ^ 256 := by
              apply div_le_div_of_nonneg_right _ (by norm_num only)
              apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
              apply mul_le_mul hl hcB (by norm_num only) hX0
          _ = ((x : ℚ) * c / 2 ^ 128 * (1 - 1 / 2 ^ 63)) ^ 2 * cQ ^ (b + 2 ^ n) := key.symm
          _ ≤ (mulShr x c : ℚ) ^ 2 * cQ ^ (b + 2 ^ n) :=
              mul_le_mul_of_nonneg_right hsq (pow_nonneg cQ_pos.le _)
      · rename_i hbit
        have : a % 2 = 0 := by omega
        rw [this, Nat.mul_zero, Nat.add_zero, pow_succ lowF j]
        calc lowF ^ j * lowF * 2 ^ 256 ≤ lowF ^ j * 2 ^ 256 := by
              have := mul_le_mul_of_nonneg_left lowF_le_one (pow_nonneg hlF j)
              nlinarith
          _ ≤ _ := hl
    · -- upper
      split
      · rename_i hbit
        rw [hbit, Nat.mul_one]
        have hcB := (hcb 0 (by simp only [List.length_cons, lt_add_iff_pos_left, add_pos_iff,
          zero_lt_one, or_true])).2
        simp only [Nat.add_zero, List.getD_cons_zero] at hcB
        have hsq : (mulShr x c : ℚ) ^ 2 ≤ ((x : ℚ) * c / 2 ^ 128) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (mulShr_upper x c) 2
        have hY0 : (0 : ℚ) ≤ (c : ℚ) ^ 2 * cQ ^ (2 ^ n) :=
          mul_nonneg (sq_nonneg _) (pow_nonneg cQ_pos.le _)
        calc (mulShr x c : ℚ) ^ 2 * cQ ^ (b + 2 ^ n) ≤ ((x : ℚ) * c / 2 ^ 128) ^ 2 * cQ ^ (b + 2 ^ n) :=
              mul_le_mul_of_nonneg_right hsq (pow_nonneg cQ_pos.le _)
          _ = ((x : ℚ) ^ 2 * cQ ^ b) * ((c : ℚ) ^ 2 * cQ ^ (2 ^ n)) / 2 ^ 256 := by rw [pow_add]; ring
          _ ≤ (upF ^ j * 2 ^ 256) * ((1 + 1 / 2 ^ 80) * 2 ^ 256) / 2 ^ 256 := by
              apply div_le_div_of_nonneg_right _ (by norm_num only)
              exact mul_le_mul hu hcB hY0 (le_trans hX0 hu)
          _ = upF ^ (j + 1) * 2 ^ 256 := by unfold upF; ring
      · rename_i hbit
        have : a % 2 = 0 := by omega
        rw [this, Nat.mul_zero, Nat.add_zero, pow_succ upF j]
        calc (x : ℚ) ^ 2 * cQ ^ b ≤ upF ^ j * 2 ^ 256 := hu
          _ ≤ upF ^ j * upF * 2 ^ 256 := by
              have h1 : (0 : ℚ) ≤ upF ^ j := pow_nonneg (by linarith [one_le_upF]) j
              nlinarith [one_le_upF]

theorem ratioAtAbs_antitone : ∀ d a : Nat, a + d < 2 ^ 20 → ratioAtAbs (a + d) ≤ ratioAtAbs a
  | 0, _, _ => Nat.le_refl _
  | d + 1, a, h => by
    have h1 := ratioAtAbs_succ_add_le (a := a + d) (by omega)
    have h2 := ratioAtAbs_antitone d a (by omega)
    rw [← Nat.add_assoc]; omega

theorem ratioAtAbs_maxTick : 2 ^ 64 ≤ ratioAtAbs 887272 := by decide +kernel

theorem two_pow_64_le_ratioAtAbs {a : Nat} (ha : a ≤ 887272) : 2 ^ 64 ≤ ratioAtAbs a := by
  have := ratioAtAbs_antitone (887272 - a) a (by omega)
  rw [show a + (887272 - a) = 887272 by omega] at this
  exact Nat.le_trans ratioAtAbs_maxTick this

/-- **The ratio's relative error**, squared: `R(a)^2 · c^a = 2^256 · (lowF^20 … upF^20)`. -/
theorem ratio_bounds {a : Nat} (ha : a ≤ 887272) :
    lowF ^ 20 * 2 ^ 256 ≤ (ratioAtAbs a : ℚ) ^ 2 * cQ ^ a ∧
      (ratioAtAbs a : ℚ) ^ 2 * cQ ^ a ≤ upF ^ 20 * 2 ^ 256 := by
  have hcb : ∀ i < tickConsts.length, ConstBound (0 + i) (tickConsts.getD i 0) := by
    intro i hi; rw [Nat.zero_add]; exact tickConst_bounds i (by rw [tickConsts_length] at hi; exact hi)
  have h := fold_bounds tickConsts 0 a q128 0 0 hcb tickConsts_le (two_pow_64_le_ratioAtAbs ha)
    (by unfold q128; norm_num only [pow_zero, one_mul, mul_one])
    (by unfold q128; norm_num only [pow_zero, one_mul, mul_one])
  rw [tickConsts_length, Nat.pow_zero, Nat.one_mul, Nat.zero_add, Nat.zero_add,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 20)] at h
  exact h

/-! ### The price: reciprocal and rounding up -/

/-- The forward bound's factor, `θ = 1 − 2^-56`. -/
def theta : ℚ := 1 - 1 / 2 ^ 56

theorem theta_pos : 0 < theta := by unfold theta; norm_num only

theorem theta_le_lowF20 : theta ≤ lowF ^ 20 := by
  have hy : (1 - (1 / 2 ^ 80 + 2 / 2 ^ 63) : ℚ) ≤ lowF := by unfold lowF; norm_num only
  have h0 : (0 : ℚ) ≤ 1 - (1 / 2 ^ 80 + 2 / 2 ^ 63) := by norm_num only
  have h1 := pow_le_pow_left₀ h0 hy 20
  have h2 := one_sub_pow_ge (x := 1 / 2 ^ 80 + 2 / 2 ^ 63) (by norm_num only) (by norm_num only) 20
  unfold theta
  push_cast at h2
  linarith [show (1 : ℚ) - 1 / 2 ^ 56 ≤ 1 - 20 * (1 / 2 ^ 80 + 2 / 2 ^ 63) by norm_num only]

theorem upF20_mul_le : upF ^ 20 * (1 - 20 * (1 / 2 ^ 80)) ≤ 1 := by
  have := one_add_pow_le (x := 1 / 2 ^ 80) (by norm_num only) 20 (by norm_num only)
  unfold upF; push_cast at this; exact this

theorem upF20_theta_le (r : ℚ) (hr : theta ≤ r * (1 - 20 * (1 / 2 ^ 80))) (hr0 : 0 ≤ r) :
    upF ^ 20 * theta ≤ r := by
  have hu : (0 : ℚ) ≤ upF ^ 20 := pow_nonneg (by linarith [one_le_upF]) 20
  calc upF ^ 20 * theta ≤ upF ^ 20 * (r * (1 - 20 * (1 / 2 ^ 80))) := mul_le_mul_of_nonneg_left hr hu
    _ = r * (upF ^ 20 * (1 - 20 * (1 / 2 ^ 80))) := by ring
    _ ≤ r * 1 := mul_le_mul_of_nonneg_left upF20_mul_le hr0
    _ = r := mul_one r

private theorem ceil32_ge (n : Nat) : n ≤ (n + 4294967295) / 4294967296 * 2 ^ 32 := by
  have := le_ceilDiv_mul (by norm_num only : (4294967296 : Nat) ≠ 0) n
  rw [ceilDiv_eq_add_sub_one_div (by norm_num only),
    show n + 4294967296 - 1 = n + 4294967295 by omega] at this
  rw [show (2 : Nat) ^ 32 = 4294967296 by norm_num only]
  exact this

private theorem ceil32_lt (n : Nat) : (n + 4294967295) / 4294967296 * 2 ^ 32 < n + 2 ^ 32 := by
  have := ceilDiv_mul_lt (by norm_num only : (4294967296 : Nat) ≠ 0) n
  rw [ceilDiv_eq_add_sub_one_div (by norm_num only),
    show n + 4294967296 - 1 = n + 4294967295 by omega] at this
  rw [show (2 : Nat) ^ 32 = 4294967296 by norm_num only]
  exact this

private theorem cQ_zpow_neg (a : Nat) : cQ ^ (-(a : Int)) * cQ ^ a = 1 := by
  rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos cQ_pos a).ne']

/-- The algebra of the positive-tick lower bound, with `A = 2^128`, `B = 2^32`, `U = upF^20`. -/
private theorem recip_lower_alg {A B P R C U θ : ℚ} (hA : 1 ≤ A) (hB : 0 < B) (hC : 0 < C)
    (hU : 0 < U) (hP : 0 ≤ P) (hR : 0 ≤ R)
    (hPQ : A * A ≤ P * B * R + A) (hu : R ^ 2 * C ≤ U * (A * A))
    (hut : U * θ * (A * A) ≤ (A - 1) ^ 2) :
    θ * (A * A) * C ≤ P ^ 2 * (B * B) := by
  have h0 : 0 ≤ A * A - A := by nlinarith
  have h1 : (A * A) * (A - 1) ^ 2 ≤ (P * B * R) ^ 2 := by
    calc (A * A) * (A - 1) ^ 2 = (A * A - A) ^ 2 := by ring
      _ ≤ (P * B * R) ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
  have hUA : 0 < U * (A * A) := mul_pos hU (by nlinarith)
  apply le_of_mul_le_mul_right _ hUA
  calc θ * (A * A) * C * (U * (A * A)) = (A * A) * (U * θ * (A * A)) * C := by ring
    _ ≤ (A * A) * (A - 1) ^ 2 * C :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hut (by nlinarith)) hC.le
    _ ≤ (P * B * R) ^ 2 * C := mul_le_mul_of_nonneg_right h1 hC.le
    _ = P ^ 2 * (B * B) * (R ^ 2 * C) := by ring
    _ ≤ P ^ 2 * (B * B) * (U * (A * A)) :=
        mul_le_mul_of_nonneg_left hu (mul_nonneg (sq_nonneg _) (mul_self_nonneg _))

/-- **Forward bound, below**: `2^192 · c^t · θ ≤ P(t)^2`. -/
theorem forward_lower {t : Int} (h1 : -887272 ≤ t) (h2 : t ≤ 887272) :
    2 ^ 192 * cQ ^ t * theta ≤ (sqrtPriceAtTick t : ℚ) ^ 2 := by
  have ha : t.natAbs ≤ 887272 := by omega
  obtain ⟨hl, hu⟩ := ratio_bounds ha
  set R := ratioAtAbs t.natAbs
  set C : ℚ := cQ ^ t.natAbs
  have hC : 0 < C := pow_pos cQ_pos _
  have hR : 1 ≤ R := one_le_ratioAtAbs _
  have hRq : (R : ℚ) ≤ 2 ^ 128 := by have := ratioAtAbs_le t.natAbs; unfold q128 at this; exact_mod_cast this
  have ht := theta_le_lowF20
  have hth := theta_pos
  unfold sqrtPriceAtTick
  split
  · rename_i hpos
    have hzt : cQ ^ t = C := by
      rw [show t = ((t.natAbs : Nat) : Int) by omega, zpow_natCast]
    rw [hzt]
    set Q := u256Max / R
    have hQ : u256Max - (R - 1) ≤ Q * R := by
      have := Nat.lt_div_mul_add (a := u256Max) (Nat.lt_of_lt_of_le Nat.zero_lt_one hR)
      unfold Q; omega
    have hP := ceil32_ge Q
    set P := (Q + 4294967295) / 4294967296
    have hR' : R ≤ 2 ^ 128 := by have := ratioAtAbs_le t.natAbs; unfold q128 at this; exact this
    have hn : u256Max - (R - 1) ≤ P * 2 ^ 32 * R := Nat.le_trans hQ (Nat.mul_le_mul_right R hP)
    have hPQn : 2 ^ 128 * 2 ^ 128 ≤ P * 2 ^ 32 * R + 2 ^ 128 := by unfold u256Max at hn; omega
    have hPQ : ((2 : ℚ) ^ 128) * 2 ^ 128 ≤ (P : ℚ) * 2 ^ 32 * R + 2 ^ 128 := by exact_mod_cast hPQn
    have hut0 := upF20_theta_le (((2 : ℚ) ^ 128 - 1) ^ 2 / ((2 : ℚ) ^ 128 * 2 ^ 128))
      (by unfold theta; norm_num only) (by norm_num only)
    have hut : upF ^ 20 * theta * ((2 : ℚ) ^ 128 * 2 ^ 128) ≤ ((2 : ℚ) ^ 128 - 1) ^ 2 := by
      have hpos : (0 : ℚ) < (2 : ℚ) ^ 128 * 2 ^ 128 := by norm_num only
      rw [le_div_iff₀ hpos] at hut0; exact hut0
    have hu' : (R : ℚ) ^ 2 * C ≤ upF ^ 20 * ((2 : ℚ) ^ 128 * 2 ^ 128) := by
      rw [show ((2 : ℚ) ^ 128 * 2 ^ 128) = 2 ^ 256 by norm_num only]; exact hu
    have key := recip_lower_alg (A := 2 ^ 128) (B := 2 ^ 32) (P := P) (R := R) (by norm_num only)
      (by norm_num only) hC (pow_pos (by linarith [one_le_upF]) 20) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) hPQ hu' hut
    have e : (2 : ℚ) ^ 192 * C * theta * ((2 : ℚ) ^ 32 * 2 ^ 32)
        = theta * ((2 : ℚ) ^ 128 * 2 ^ 128) * C := by norm_num only; ring
    apply le_of_mul_le_mul_right _ (by norm_num only : (0 : ℚ) < (2 : ℚ) ^ 32 * 2 ^ 32)
    rw [e]; exact key
  · rename_i hneg
    have hzt : cQ ^ t * C = 1 := by
      rw [show t = -((t.natAbs : Nat) : Int) by omega]; exact cQ_zpow_neg _
    have hP := ceil32_ge R
    set P := (R + 4294967295) / 4294967296
    have hPq : (R : ℚ) ≤ (P : ℚ) * 2 ^ 32 := by exact_mod_cast hP
    have hsq : (R : ℚ) ^ 2 ≤ ((P : ℚ) * 2 ^ 32) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hPq 2
    have hzt0 : 0 < cQ ^ t := zpow_pos cQ_pos t
    -- `2^192 · c^t · θ · (2^64 · C) ≤ θ · 2^256 ≤ R^2 C ≤ P^2 2^64 C`
    have hA : theta * 2 ^ 256 ≤ ((P : ℚ) * 2 ^ 32) ^ 2 * C := by
      calc theta * 2 ^ 256 ≤ lowF ^ 20 * 2 ^ 256 := mul_le_mul_of_nonneg_right ht (by norm_num only)
        _ ≤ (R : ℚ) ^ 2 * C := hl
        _ ≤ ((P : ℚ) * 2 ^ 32) ^ 2 * C := mul_le_mul_of_nonneg_right hsq hC.le
    have : 2 ^ 192 * cQ ^ t * theta = (theta * 2 ^ 256) * cQ ^ t / 2 ^ 64 := by ring
    rw [this, div_le_iff₀ (by norm_num only)]
    calc theta * 2 ^ 256 * cQ ^ t ≤ ((P : ℚ) * 2 ^ 32) ^ 2 * C * cQ ^ t :=
          mul_le_mul_of_nonneg_right hA hzt0.le
      _ = (P : ℚ) ^ 2 * 2 ^ 64 * (cQ ^ t * C) := by ring
      _ = (P : ℚ) ^ 2 * 2 ^ 64 := by rw [hzt, mul_one]

private theorem recip_upper_alg {A B P R C L θ : ℚ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hP : 0 ≤ P) (hR : 0 ≤ R) (hX : P * B * R ≤ A * A) (hl : L * (A * A) ≤ R ^ 2 * C)
    (hθ : θ ≤ L) (hθ0 : 0 ≤ θ) :
    P ^ 2 * θ * (B * B) ≤ A * A * C := by
  have hAA : 0 < A * A := mul_pos hA hA
  have hPB : 0 ≤ P ^ 2 * (B * B) := mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
  have h1 : (P * B * R) ^ 2 ≤ (A * A) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (mul_nonneg hP hB.le) hR) hX 2
  apply le_of_mul_le_mul_right _ hAA
  calc P ^ 2 * θ * (B * B) * (A * A) = P ^ 2 * (B * B) * (θ * (A * A)) := by ring
    _ ≤ P ^ 2 * (B * B) * (L * (A * A)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hθ hAA.le) hPB
    _ ≤ P ^ 2 * (B * B) * (R ^ 2 * C) := mul_le_mul_of_nonneg_left hl hPB
    _ = (P * B * R) ^ 2 * C := by ring
    _ ≤ (A * A) ^ 2 * C := mul_le_mul_of_nonneg_right h1 hC.le
    _ = A * A * C * (A * A) := by ring

/-- **Forward bound, above**: `(P(t) − 1)^2 · θ ≤ 2^192 · c^t`. -/
theorem forward_upper {t : Int} (h1 : -887272 ≤ t) (h2 : t ≤ 887272) :
    ((sqrtPriceAtTick t - 1 : Nat) : ℚ) ^ 2 * theta ≤ 2 ^ 192 * cQ ^ t := by
  have ha : t.natAbs ≤ 887272 := by omega
  obtain ⟨hl, hu⟩ := ratio_bounds ha
  set R := ratioAtAbs t.natAbs
  set C : ℚ := cQ ^ t.natAbs
  have hC : 0 < C := pow_pos cQ_pos _
  have hR : 1 ≤ R := one_le_ratioAtAbs _
  have ht := theta_le_lowF20
  have hth := theta_pos
  unfold sqrtPriceAtTick
  split
  · rename_i hpos
    have hzt : cQ ^ t = C := by
      rw [show t = ((t.natAbs : Nat) : Int) by omega, zpow_natCast]
    rw [hzt]
    set Q := u256Max / R
    have hP := ceil32_lt Q
    set P := (Q + 4294967295) / 4294967296
    have hQR : Q * R ≤ u256Max := Nat.div_mul_le_self _ _
    clear_value P Q
    have hX : (P - 1) * 2 ^ 32 * R ≤ 2 ^ 128 * 2 ^ 128 := by
      have h' : (P - 1) * 2 ^ 32 ≤ Q := by omega
      have := Nat.mul_le_mul_right R h'
      unfold u256Max at hQR; omega
    have hXq : ((P - 1 : Nat) : ℚ) * 2 ^ 32 * R ≤ (2 : ℚ) ^ 128 * 2 ^ 128 := by exact_mod_cast hX
    have hl' : lowF ^ 20 * ((2 : ℚ) ^ 128 * 2 ^ 128) ≤ (R : ℚ) ^ 2 * C := by
      rw [show ((2 : ℚ) ^ 128 * 2 ^ 128) = 2 ^ 256 by norm_num only]; exact hl
    have key := recip_upper_alg (A := 2 ^ 128) (B := 2 ^ 32) (by norm_num only) (by norm_num only) hC
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hXq hl' ht hth.le
    apply le_of_mul_le_mul_right _ (by norm_num only : (0 : ℚ) < (2 : ℚ) ^ 32 * 2 ^ 32)
    have e : (2 : ℚ) ^ 192 * C * ((2 : ℚ) ^ 32 * 2 ^ 32) = (2 : ℚ) ^ 128 * 2 ^ 128 * C := by
      norm_num only; ring
    rw [e]; exact key
  · rename_i hneg
    have hzt : cQ ^ t * C = 1 := by
      rw [show t = -((t.natAbs : Nat) : Int) by omega]; exact cQ_zpow_neg _
    have hP := ceil32_lt R
    set P := (R + 4294967295) / 4294967296
    have hX : (P - 1) * 2 ^ 32 ≤ R := by omega
    have hXq : ((P - 1 : Nat) : ℚ) * 2 ^ 32 ≤ R := by exact_mod_cast hX
    have hsq : (((P - 1 : Nat) : ℚ) * 2 ^ 32) ^ 2 ≤ (R : ℚ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (by norm_num only)) hXq 2
    have hut := upF20_theta_le 1 (by unfold theta; norm_num only) (by norm_num only)
    have hzt0 : 0 < cQ ^ t := zpow_pos cQ_pos t
    have hPC : ((P - 1 : Nat) : ℚ) ^ 2 * C * 2 ^ 64 ≤ upF ^ 20 * 2 ^ 256 := by
      calc ((P - 1 : Nat) : ℚ) ^ 2 * C * 2 ^ 64 = (((P - 1 : Nat) : ℚ) * 2 ^ 32) ^ 2 * C := by ring
        _ ≤ (R : ℚ) ^ 2 * C := mul_le_mul_of_nonneg_right hsq hC.le
        _ ≤ upF ^ 20 * 2 ^ 256 := hu
    -- multiply the goal by `C · 2^64`
    apply le_of_mul_le_mul_right _ (mul_pos hC (by norm_num only : (0 : ℚ) < 2 ^ 64))
    calc ((P - 1 : Nat) : ℚ) ^ 2 * theta * (C * 2 ^ 64)
        = (((P - 1 : Nat) : ℚ) ^ 2 * C * 2 ^ 64) * theta := by ring
      _ ≤ (upF ^ 20 * 2 ^ 256) * theta := mul_le_mul_of_nonneg_right hPC hth.le
      _ = (upF ^ 20 * theta) * 2 ^ 256 := by ring
      _ ≤ 1 * 2 ^ 256 := mul_le_mul_of_nonneg_right hut (by norm_num only)
      _ = 2 ^ 192 * (cQ ^ t * C) * 2 ^ 64 := by rw [hzt]; norm_num only
      _ = 2 ^ 192 * cQ ^ t * (C * 2 ^ 64) := by ring

end Blanc.CL.TickMath
