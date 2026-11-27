import Blanc.CL.TickMathInverse

/-!
# The squaring sandwich of the fixed-point logarithm

The inverse's loop squares a 128-bit register fourteen times and emits one bit per square.
Writing `e` for the fourteen emitted bits read as an integer (`ebits 14 r`) and `F` for the
final register (`freg 14 r`), floor division gives, with no logarithm anywhere:

* `2^e · F · 2^(127 (2^14 - 1)) ≤ r^(2^14)` (`pow_ge_ebits`), and with `F ≥ 2^127` the lower
  half of the sandwich `2^(e + 127 · 2^14) ≤ r^(2^14)`;
* `(r + δ)^(2^14) ≤ 2^e · (F + D) · 2^(127 (2^14 - 1))` for `D = slack 14 δ`
  (`pow_le_ebits_slack`): each floor loses less than one unit, and the error grows by a factor
  five per square.

These are the two halves of the reviewer's "14-step squaring sandwich"; `logBits n r` is
`ebits n r * 2^50` (`logBits_eq_ebits`).
-/

namespace Blanc.CL.TickMath

/-- The bits the loop emits, read as an `n`-bit integer (first bit most significant). -/
def ebits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, r => r * r / 2 ^ 127 / 2 ^ 128 * 2 ^ n +
      ebits n (r * r / 2 ^ 127 / 2 ^ (r * r / 2 ^ 127 / 2 ^ 128))

/-- The register after `n` squaring steps. -/
def freg : Nat → Nat → Nat
  | 0, r => r
  | n + 1, r => freg n (r * r / 2 ^ 127 / 2 ^ (r * r / 2 ^ 127 / 2 ^ 128))

/-- The error bound after `n` squarings from an initial error `δ`. -/
def slack : Nat → Nat → Nat
  | 0, δ => δ
  | n + 1, δ => slack n (5 * δ + 1)

theorem logBits_eq_ebits : ∀ (n r : Nat), logBits n r = ebits n r * 2 ^ 50
  | 0, _ => (Nat.zero_mul _).symm
  | n + 1, r => by
      show _ + logBits n _ = (_ + ebits n _) * 2 ^ 50
      rw [logBits_eq_ebits n, Nat.pow_add]
      ring

/-- One floor step from below: `r' · 2^f · 2^127 ≤ r^2`. -/
theorem sq_step_le (r : Nat) :
    r * r / 2 ^ 127 / 2 ^ (r * r / 2 ^ 127 / 2 ^ 128) *
      2 ^ (r * r / 2 ^ 127 / 2 ^ 128) * 2 ^ 127 ≤ r * r := by
  calc r * r / 2 ^ 127 / 2 ^ (r * r / 2 ^ 127 / 2 ^ 128) *
        2 ^ (r * r / 2 ^ 127 / 2 ^ 128) * 2 ^ 127
      ≤ r * r / 2 ^ 127 * 2 ^ 127 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ ≤ r * r := Nat.div_mul_le_self _ _

/-- One floor step from above: `r^2 < (r' + 1) · 2^f · 2^127`. -/
theorem sq_step_lt (r : Nat) :
    r * r < (r * r / 2 ^ 127 / 2 ^ (r * r / 2 ^ 127 / 2 ^ 128) + 1) *
      2 ^ (r * r / 2 ^ 127 / 2 ^ 128) * 2 ^ 127 := by
  generalize r * r = s
  generalize hq : s / 2 ^ 127 = q
  generalize q / 2 ^ 128 = f
  have h1 : s < (q + 1) * 2 ^ 127 := by
    rw [← hq]
    exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by positivity)
  have h2 : q < (q / 2 ^ f + 1) * 2 ^ f :=
    Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by positivity)
  exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ h2)

/-- **Lower half of the sandwich**: `2^e · F · 2^(127 (2^n - 1)) ≤ r^(2^n)`. -/
theorem pow_ge_ebits : ∀ (n r : Nat),
    2 ^ ebits n r * freg n r * 2 ^ (127 * (2 ^ n - 1)) ≤ r ^ (2 ^ n)
  | 0, r => by
      show 2 ^ 0 * r * 2 ^ (127 * (2 ^ 0 - 1)) ≤ r ^ 2 ^ 0
      rw [Nat.pow_zero, Nat.pow_one, Nat.sub_self, Nat.mul_zero, Nat.pow_zero, Nat.one_mul,
        Nat.mul_one]
  | n + 1, r => by
      have ih := pow_ge_ebits n (r * r / 2 ^ 127 / 2 ^ (r * r / 2 ^ 127 / 2 ^ 128))
      have hstep := sq_step_le r
      show 2 ^ (r * r / 2 ^ 127 / 2 ^ 128 * 2 ^ n +
          ebits n (r * r / 2 ^ 127 / 2 ^ (r * r / 2 ^ 127 / 2 ^ 128))) *
        freg n (r * r / 2 ^ 127 / 2 ^ (r * r / 2 ^ 127 / 2 ^ 128)) *
        2 ^ (127 * (2 ^ (n + 1) - 1)) ≤ r ^ 2 ^ (n + 1)
      generalize r * r / 2 ^ 127 / 2 ^ (r * r / 2 ^ 127 / 2 ^ 128) = r' at ih hstep ⊢
      generalize r * r / 2 ^ 127 / 2 ^ 128 = f at hstep ⊢
      have e1 : 127 * (2 ^ (n + 1) - 1) = 127 * (2 ^ n - 1) + 127 * 2 ^ n := by
        have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        rw [Nat.pow_succ]
        omega
      have e2 : r ^ 2 ^ (n + 1) = (r * r) ^ 2 ^ n := by
        rw [Nat.pow_succ, Nat.pow_mul, Nat.pow_two, Nat.mul_pow]
      rw [e1, e2]
      calc 2 ^ (f * 2 ^ n + ebits n r') * freg n r' * 2 ^ (127 * (2 ^ n - 1) + 127 * 2 ^ n)
          = (2 ^ ebits n r' * freg n r' * 2 ^ (127 * (2 ^ n - 1))) *
              (2 ^ (f * 2 ^ n) * 2 ^ (127 * 2 ^ n)) := by
            rw [Nat.pow_add, Nat.pow_add]
            ring
        _ ≤ r' ^ 2 ^ n * (2 ^ (f * 2 ^ n) * 2 ^ (127 * 2 ^ n)) := Nat.mul_le_mul_right _ ih
        _ = (r' * 2 ^ f * 2 ^ 127) ^ 2 ^ n := by
            rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm f,
              Nat.mul_comm 127, Nat.mul_assoc]
        _ ≤ (r * r) ^ 2 ^ n := Nat.pow_le_pow_left hstep _

theorem le_slack : ∀ (n δ : Nat), δ ≤ slack n δ
  | 0, _ => Nat.le_refl _
  | n + 1, δ => Nat.le_trans (by omega) (le_slack n (5 * δ + 1))

/-- One squaring step with an error `δ`: `(r + δ)^2 ≤ (r' + 5δ + 1) · 2^f · 2^127`. -/
theorem sq_step_err {r δ : Nat} (hr : r < 2 ^ 128) (hδ : δ ≤ 2 ^ 127) :
    (r + δ) ^ 2 ≤ (r * r / 2 ^ 127 / 2 ^ (r * r / 2 ^ 127 / 2 ^ 128) + (5 * δ + 1)) *
      2 ^ (r * r / 2 ^ 127 / 2 ^ 128) * 2 ^ 127 := by
  have h1 := sq_step_lt r
  generalize r * r / 2 ^ 127 / 2 ^ (r * r / 2 ^ 127 / 2 ^ 128) = r' at h1 ⊢
  generalize r * r / 2 ^ 127 / 2 ^ 128 = f at h1 ⊢
  have hF : 1 ≤ 2 ^ f := Nat.one_le_two_pow
  have h2 : 2 * r * δ ≤ 4 * δ * 2 ^ f * 2 ^ 127 := by
    have : 2 * r ≤ 4 * 2 ^ 127 := by omega
    calc 2 * r * δ ≤ 4 * 2 ^ 127 * δ := Nat.mul_le_mul_right _ this
      _ = 4 * δ * 1 * 2 ^ 127 := by ring
      _ ≤ 4 * δ * 2 ^ f * 2 ^ 127 := by
          apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_left _ hF
  have h3 : δ * δ ≤ δ * 2 ^ f * 2 ^ 127 := by
    calc δ * δ ≤ δ * 2 ^ 127 := Nat.mul_le_mul_left _ hδ
      _ = δ * 1 * 2 ^ 127 := by ring
      _ ≤ δ * 2 ^ f * 2 ^ 127 := by
          apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_left _ hF
  have e : (r + δ) ^ 2 = r * r + 2 * r * δ + δ * δ := by ring
  have e2 : (r' + (5 * δ + 1)) * 2 ^ f * 2 ^ 127 =
      (r' + 1) * 2 ^ f * 2 ^ 127 + 4 * δ * 2 ^ f * 2 ^ 127 + δ * 2 ^ f * 2 ^ 127 := by ring
  rw [e, e2]
  omega

/-- **Upper half of the sandwich**: `(r + δ)^(2^n) ≤ 2^e · (F + D) · 2^(127 (2^n - 1))`. -/
theorem pow_le_ebits_slack : ∀ (n r δ : Nat), r < 2 ^ 128 → slack n δ ≤ 2 ^ 127 →
    (r + δ) ^ (2 ^ n) ≤ 2 ^ ebits n r * (freg n r + slack n δ) * 2 ^ (127 * (2 ^ n - 1))
  | 0, r, δ, _, _ => by
      show (r + δ) ^ 2 ^ 0 ≤ 2 ^ 0 * (r + δ) * 2 ^ (127 * (2 ^ 0 - 1))
      rw [Nat.pow_zero, Nat.pow_one, Nat.sub_self, Nat.mul_zero, Nat.pow_zero, Nat.one_mul,
        Nat.mul_one]
  | n + 1, r, δ, hr, hs => by
      have hδ : δ ≤ 2 ^ 127 := Nat.le_trans (le_slack (n + 1) δ) hs
      have hstep := sq_step_err hr hδ
      obtain ⟨_, hr'⟩ := sq_step_bounds hr
      have ih := pow_le_ebits_slack n (r * r / 2 ^ 127 / 2 ^ (r * r / 2 ^ 127 / 2 ^ 128))
        (5 * δ + 1) hr' hs
      show (r + δ) ^ 2 ^ (n + 1) ≤ 2 ^ (r * r / 2 ^ 127 / 2 ^ 128 * 2 ^ n +
          ebits n (r * r / 2 ^ 127 / 2 ^ (r * r / 2 ^ 127 / 2 ^ 128))) *
        (freg n (r * r / 2 ^ 127 / 2 ^ (r * r / 2 ^ 127 / 2 ^ 128)) + slack n (5 * δ + 1)) *
        2 ^ (127 * (2 ^ (n + 1) - 1))
      generalize r * r / 2 ^ 127 / 2 ^ (r * r / 2 ^ 127 / 2 ^ 128) = r' at ih hstep ⊢
      generalize r * r / 2 ^ 127 / 2 ^ 128 = f at hstep ⊢
      generalize 5 * δ + 1 = δ' at ih hstep ⊢
      have e1 : 127 * (2 ^ (n + 1) - 1) = 127 * (2 ^ n - 1) + 127 * 2 ^ n := by
        have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        rw [Nat.pow_succ]
        omega
      have e2 : (r + δ) ^ 2 ^ (n + 1) = ((r + δ) ^ 2) ^ 2 ^ n := by
        rw [Nat.pow_succ, Nat.mul_comm, Nat.pow_mul]
      rw [e1, e2]
      calc ((r + δ) ^ 2) ^ 2 ^ n ≤ ((r' + δ') * 2 ^ f * 2 ^ 127) ^ 2 ^ n :=
            Nat.pow_le_pow_left hstep _
        _ = (r' + δ') ^ 2 ^ n * (2 ^ (f * 2 ^ n) * 2 ^ (127 * 2 ^ n)) := by
            rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc]
        _ ≤ (2 ^ ebits n r' * (freg n r' + slack n δ') * 2 ^ (127 * (2 ^ n - 1))) *
              (2 ^ (f * 2 ^ n) * 2 ^ (127 * 2 ^ n)) := Nat.mul_le_mul_right _ ih
        _ = 2 ^ (f * 2 ^ n + ebits n r') * (freg n r' + slack n δ') *
              2 ^ (127 * (2 ^ n - 1) + 127 * 2 ^ n) := by
            rw [Nat.pow_add, Nat.pow_add]
            ring

/-- The register stays in `[2^127, 2^128)`. -/
theorem freg_bounds : ∀ (n r : Nat), 2 ^ 127 ≤ r → r < 2 ^ 128 →
    2 ^ 127 ≤ freg n r ∧ freg n r < 2 ^ 128
  | 0, _, h1, h2 => ⟨h1, h2⟩
  | n + 1, r, h1, h2 => by
      obtain ⟨hf, hr'⟩ := sq_step_bounds h2
      apply freg_bounds n _ _ hr'
      have hsq : 2 ^ 127 * 2 ^ 127 ≤ r * r := Nat.mul_le_mul h1 h1
      have h3 : 2 ^ 127 ≤ r * r / 2 ^ 127 := by
        rw [Nat.le_div_iff_mul_le (by positivity)]
        exact hsq
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hf with h0 | h1'
      · rw [h0, Nat.pow_zero, Nat.div_one]; exact h3
      · rw [h1', Nat.pow_one, Nat.le_div_iff_mul_le (by decide)]
        have : 2 ^ 128 ≤ r * r / 2 ^ 127 := by
          by_contra hlt
          have : r * r / 2 ^ 127 / 2 ^ 128 = 0 := by
            rw [Nat.div_eq_zero_iff_lt (by positivity)]; omega
          omega
        calc 2 ^ 127 * 2 = 2 ^ 128 := by rw [← Nat.pow_succ]
          _ ≤ _ := this

/-- The error after fourteen squarings from an initial error of one is below `2^33`. -/
theorem slack_14_one : slack 14 1 < 2 ^ 33 := by decide

theorem normReg_ge {x : Nat} (hx : x ≠ 0) : 2 ^ 127 ≤ normReg x (Nat.log2 x) := by
  have hle : 2 ^ Nat.log2 x ≤ x := Nat.log2_self_le hx
  unfold normReg
  split
  · rw [Nat.le_div_iff_mul_le (by positivity), ← Nat.pow_add]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hle
  · calc 2 ^ 127 = 2 ^ Nat.log2 x * 2 ^ (127 - Nat.log2 x) := by
          rw [← Nat.pow_add]; congr 1; omega
      _ ≤ x * 2 ^ (127 - Nat.log2 x) := Nat.mul_le_mul_right _ hle

/-- **The squaring sandwich at the price.** For a register value `x ≠ 0` with top bit `m`
and emitted bits `e`, `2^(e + m·2^14) ≤ x^(2^14)` and
`x^(2^14) · 2^128 ≤ 2^(e + m·2^14 + 1) · (2^128 + 2^33)`: the fourteen bits are the
base-two logarithm of `x / 2^m` truncated to fourteen places, with an error below `2^-94`
relative in `x^(2^14)`. -/
theorem price_sandwich {x : Nat} (hx : x ≠ 0) :
    2 ^ (ebits 14 (normReg x (Nat.log2 x)) + Nat.log2 x * 2 ^ 14) ≤ x ^ 2 ^ 14 ∧
    x ^ 2 ^ 14 * 2 ^ 128 ≤
      2 ^ (ebits 14 (normReg x (Nat.log2 x)) + Nat.log2 x * 2 ^ 14 + 1) * (2 ^ 128 + 2 ^ 33) := by
  have hr1 := normReg_ge hx
  have hr2 := normReg_lt hx
  have hlo := pow_ge_ebits 14 (normReg x (Nat.log2 x))
  have hup := pow_le_ebits_slack 14 (normReg x (Nat.log2 x)) 1 hr2
    (Nat.le_trans (Nat.le_of_lt slack_14_one) (by decide))
  obtain ⟨hF1, hF2⟩ := freg_bounds 14 _ hr1 hr2
  have hD := slack_14_one
  have hxlt : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
  have hxge : 2 ^ Nat.log2 x ≤ x := Nat.log2_self_le hx
  generalize hm : Nat.log2 x = m at hr1 hr2 hlo hup hxlt hxge hF1 hF2 ⊢
  generalize hr : normReg x m = r at hr1 hr2 hlo hup hF1 hF2 ⊢
  generalize ebits 14 r = e at hlo hup ⊢
  generalize freg 14 r = F at hlo hup hF1 hF2 ⊢
  generalize slack 14 1 = D at hup hD ⊢
  generalize hN : (2 : Nat) ^ 14 = N at hlo hup ⊢
  have hN1 : 1 ≤ N := by rw [← hN]; decide
  -- `2^(e + 127 N) ≤ r^N` and `r^N ≤ (r + 1)^N ≤ 2^e (2^128 + 2^33) 2^(127 N - 127)`
  have hlo' : 2 ^ (e + 127 * N) ≤ r ^ N := by
    calc 2 ^ (e + 127 * N) = 2 ^ e * 2 ^ 127 * 2 ^ (127 * (N - 1)) := by
          rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      _ ≤ 2 ^ e * F * 2 ^ (127 * (N - 1)) := by
          apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_left _ hF1
      _ ≤ r ^ N := hlo
  have hup' : (r + 1) ^ N * 2 ^ 128 ≤ 2 ^ (e + 127 * N + 1) * (2 ^ 128 + 2 ^ 33) := by
    calc (r + 1) ^ N * 2 ^ 128 ≤ 2 ^ e * (F + D) * 2 ^ (127 * (N - 1)) * 2 ^ 128 :=
          Nat.mul_le_mul_right _ hup
      _ ≤ 2 ^ e * (2 ^ 128 + 2 ^ 33) * 2 ^ (127 * (N - 1)) * 2 ^ 128 := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
          exact Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ (e + 127 * N + 1) * (2 ^ 128 + 2 ^ 33) := by
          have : e + 127 * N + 1 = e + 127 * (N - 1) + 128 := by omega
          rw [this, Nat.pow_add, Nat.pow_add]
          ring
  have hrN : r ^ N ≤ (r + 1) ^ N := Nat.pow_le_pow_left (Nat.le_succ r) N
  unfold normReg at hr
  split at hr
  · -- `m ≥ 128`: `r = x / 2^(m - 127)`
    rename_i hm128
    have hk : r * 2 ^ (m - 127) ≤ x := by rw [← hr]; exact Nat.div_mul_le_self _ _
    have hk2 : x < (r + 1) * 2 ^ (m - 127) := by
      rw [← hr]; exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by positivity)
    have hexp : m * N = 127 * N + (m - 127) * N := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega : 127 ≤ m)]
    constructor
    · have ex : e + m * N = (e + 127 * N) + (m - 127) * N := by omega
      calc 2 ^ (e + m * N) = 2 ^ (e + 127 * N) * (2 ^ (m - 127)) ^ N := by
            rw [ex, Nat.pow_add 2 (e + 127 * N), Nat.pow_mul 2 (m - 127) N]
        _ ≤ r ^ N * (2 ^ (m - 127)) ^ N := Nat.mul_le_mul_right _ hlo'
        _ = (r * 2 ^ (m - 127)) ^ N := (Nat.mul_pow _ _ _).symm
        _ ≤ x ^ N := Nat.pow_le_pow_left hk N
    · calc x ^ N * 2 ^ 128 ≤ ((r + 1) * 2 ^ (m - 127)) ^ N * 2 ^ 128 :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_lt hk2) N)
        _ = (r + 1) ^ N * 2 ^ 128 * (2 ^ (m - 127)) ^ N := by rw [Nat.mul_pow]; ring
        _ ≤ 2 ^ (e + 127 * N + 1) * (2 ^ 128 + 2 ^ 33) * (2 ^ (m - 127)) ^ N :=
            Nat.mul_le_mul_right _ hup'
        _ = 2 ^ (e + m * N + 1) * (2 ^ 128 + 2 ^ 33) := by
            have ex : e + m * N + 1 = (e + 127 * N + 1) + (m - 127) * N := by omega
            rw [ex, Nat.pow_add 2 (e + 127 * N + 1), Nat.pow_mul 2 (m - 127) N]
            ring
  · -- `m < 128`: `r = x · 2^(127 - m)`
    rename_i hm128
    have hexp : 127 * N = m * N + (127 - m) * N := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega : m ≤ 127)]
    have hpos : 0 < (2 ^ (127 - m)) ^ N := by positivity
    constructor
    · refine Nat.le_of_mul_le_mul_right ?_ hpos
      have ex : e + 127 * N = (e + m * N) + (127 - m) * N := by omega
      calc 2 ^ (e + m * N) * (2 ^ (127 - m)) ^ N = 2 ^ (e + 127 * N) := by
            rw [ex, Nat.pow_add 2 (e + m * N), Nat.pow_mul 2 (127 - m) N]
        _ ≤ r ^ N := hlo'
        _ = x ^ N * (2 ^ (127 - m)) ^ N := by rw [← hr, Nat.mul_pow]
    · refine Nat.le_of_mul_le_mul_right ?_ hpos
      calc x ^ N * 2 ^ 128 * (2 ^ (127 - m)) ^ N = r ^ N * 2 ^ 128 := by
            rw [← hr, Nat.mul_pow]; ring
        _ ≤ (r + 1) ^ N * 2 ^ 128 := Nat.mul_le_mul_right _ hrN
        _ ≤ 2 ^ (e + 127 * N + 1) * (2 ^ 128 + 2 ^ 33) := hup'
        _ = 2 ^ (e + m * N + 1) * (2 ^ 128 + 2 ^ 33) * (2 ^ (127 - m)) ^ N := by
            have ex : e + 127 * N + 1 = (e + m * N + 1) + (127 - m) * N := by omega
            rw [ex, Nat.pow_add 2 (e + m * N + 1), Nat.pow_mul 2 (127 - m) N]
            ring

/-- `log_2` in terms of the emitted bits: `log2Q64 p = (m - 128) · 2^64 + e · 2^50`, so that
`log2Q64 p / 2^50 + 2^21 = e + m · 2^14`, the exponent of `price_sandwich`. -/
theorem log2Q64_eq_ebits (p : Nat) :
    log2Q64 p = ((Nat.log2 (p * 2 ^ 32) : Int) - 128) * 2 ^ 64 +
      (ebits 14 (normReg (p * 2 ^ 32) (Nat.log2 (p * 2 ^ 32))) : Int) * 2 ^ 50 := by
  unfold log2Q64
  rw [logBits_eq_ebits]
  push_cast
  ring

end Blanc.CL.TickMath
