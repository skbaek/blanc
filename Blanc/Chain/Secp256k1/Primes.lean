import Jaune.EC
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Secp256k1 Primality Infrastructure

Self-contained Pocklington primality soundness and kernel-checked primality
certificate for `Jaune.secp256k1.curveOrder`.

`Jaune.secp256k1.prime` is proved prime in `Blanc.Chain.Secp256k1.Curve` via
an elementary Goldwasser-Kilian argument using `curveOrder_prime` and the
secp256k1 curve itself (`n ≤ |E(𝔽_r)| ≤ 2r + 1`), avoiding any factoring of
`p - 1` or Mathlib `AlgebraicGeometry` imports.
-/

namespace Blanc.Chain.Secp256k1

/-- Binary modular exponentiation computing `a ^ e % m` in `O(log e)` steps. -/
def powMod (a e m : Nat) : Nat :=
  if e = 0 then
    1 % m
  else
    let half := powMod a (e / 2) m
    let sq := (half * half) % m
    if e % 2 = 0 then sq else (sq * (a % m)) % m
termination_by e

theorem powMod_cast_zmod (a e m : Nat) :
    ((powMod a e m : Nat) : ZMod m) = ((a : Nat) : ZMod m) ^ e := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    unfold powMod
    split_ifs with h0 h2
    · subst h0
      simp only [ZMod.natCast_mod, Nat.cast_one, pow_zero]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      have hrec := ih (e / 2) hlt
      have he : e = e / 2 + e / 2 := by omega
      simp only [ZMod.natCast_mod, Nat.cast_mul, hrec]
      conv_rhs => rw [he, pow_add]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      have hrec := ih (e / 2) hlt
      have he : e = e / 2 + e / 2 + 1 := by omega
      simp only [ZMod.natCast_mod, Nat.cast_mul, hrec]
      conv_rhs => rw [he, pow_succ, pow_add]

theorem powMod_cast_zmod_dvd {a e m r : Nat} (hrm : r ∣ m) :
    ((powMod a e m : Nat) : ZMod r) = ((a : Nat) : ZMod r) ^ e := by
  have h1 : ((powMod a e m : Nat) : ZMod r) =
      ZMod.castHom hrm (ZMod r) ((powMod a e m : Nat) : ZMod m) := by
    simp only [map_natCast]
  rw [h1, powMod_cast_zmod, map_pow, map_natCast]

/-- Core Pocklington divisibility step: if `r ∣ m` is prime and `a` passes the
Pocklington check at prime `q ∣ m - 1`, then `q ∣ r - 1`. -/
theorem pocklington_dvd_sub_one {m r a q : Nat}
    (hm : 2 ≤ m) (hr : Nat.Prime r) (hrm : r ∣ m)
    (hq : Nat.Prime q) (hqm : q ∣ m - 1)
    (hpow : powMod a (m - 1) m = 1)
    (hgcd : Nat.gcd (powMod a ((m - 1) / q) m + m - 1) m = 1) :
    q ∣ r - 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have ha_pow : ((a : Nat) : ZMod r) ^ (m - 1) = 1 := by
    rw [← powMod_cast_zmod_dvd hrm, hpow, Nat.cast_one]
  have ha_ne : ((a : Nat) : ZMod r) ≠ 0 := by
    intro hzero
    have hm1 : m - 1 ≠ 0 := by omega
    rw [hzero, zero_pow hm1] at ha_pow
    exact zero_ne_one ha_pow
  let u : (ZMod r)ˣ := Units.mk0 ((a : Nat) : ZMod r) ha_ne
  have hu_pow : u ^ (m - 1) = 1 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0]
    exact ha_pow
  have hu_fermat : u ^ (r - 1) = 1 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0]
    exact ZMod.pow_card_sub_one_eq_one ha_ne
  have hd_m : orderOf u ∣ m - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hd_r : orderOf u ∣ r - 1 := orderOf_dvd_of_pow_eq_one hu_fermat
  suffices hqd : q ∣ orderOf u from Nat.dvd_trans hqd hd_r
  by_contra hnot
  have hcop : Nat.Coprime q (orderOf u) := (hq.coprime_iff_not_dvd).mpr hnot
  have hmul : orderOf u ∣ q * ((m - 1) / q) := by
    rw [Nat.mul_div_cancel' hqm]
    exact hd_m
  have hd_div : orderOf u ∣ (m - 1) / q := hcop.symm.dvd_of_dvd_mul_left hmul
  have hu_div : u ^ ((m - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd_div
  have ha_div : ((a : Nat) : ZMod r) ^ ((m - 1) / q) = 1 := by
    have hval := congrArg Units.val hu_div
    simp only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0] at hval
    exact hval
  have hz : ((powMod a ((m - 1) / q) m + m - 1 : Nat) : ZMod r) = 0 := by
    have hge : 1 ≤ powMod a ((m - 1) / q) m + m := by omega
    rw [Nat.cast_sub hge, Nat.cast_add, powMod_cast_zmod_dvd hrm, ha_div,
      (ZMod.natCast_eq_zero_iff m r).mpr hrm, add_zero, Nat.cast_one, sub_self]
  have hr_dvd : r ∣ powMod a ((m - 1) / q) m + m - 1 :=
    (ZMod.natCast_eq_zero_iff _ r).mp hz
  have hr_gcd : r ∣ Nat.gcd (powMod a ((m - 1) / q) m + m - 1) m :=
    Nat.dvd_gcd hr_dvd hrm
  rw [hgcd] at hr_gcd
  exact hr.not_dvd_one hr_gcd

/-- If every prime divisor `r ∣ m` satisfies `r > F` with `F * F > m`, then `m` is prime. -/
theorem prime_of_prime_dvd_gt {m F : Nat} (hm : 2 ≤ m) (hF : m < F * F)
    (hgt : ∀ r, Nat.Prime r → r ∣ m → F < r) : Nat.Prime m := by
  by_contra hnot
  have hne1 : m ≠ 1 := by omega
  have hr_prime : Nat.Prime m.minFac := Nat.minFac_prime hne1
  have hr_dvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hr_le : m.minFac * m.minFac ≤ m := by
    have hsq := Nat.minFac_sq_le_self (by omega) hnot
    simpa only [sq] using hsq
  have hr_gt : F < m.minFac := hgt m.minFac hr_prime hr_dvd
  have hmul : F * F < m.minFac * m.minFac := Nat.mul_lt_mul'' hr_gt hr_gt
  omega

/-- Single-factor Pocklington primality criterion. -/
theorem pocklington_prime_one {m a q : Nat}
    (hm : 2 ≤ m) (hq : Nat.Prime q) (hqm : q ∣ m - 1) (hsq : m < q * q)
    (hpow : powMod a (m - 1) m = 1)
    (hgcd : Nat.gcd (powMod a ((m - 1) / q) m + m - 1) m = 1) :
    Nat.Prime m := by
  refine prime_of_prime_dvd_gt hm hsq ?_
  intro r hr hrm
  have hqd : q ∣ r - 1 := pocklington_dvd_sub_one hm hr hrm hq hqm hpow hgcd
  have hpos : 0 < r - 1 := by have := hr.two_le; omega
  have hle : q ≤ r - 1 := Nat.le_of_dvd hpos hqd
  omega

/-- Two-distinct-factor Pocklington primality criterion. -/
theorem pocklington_prime_two {m a q1 q2 : Nat}
    (hm : 2 ≤ m) (hq1 : Nat.Prime q1) (hq2 : Nat.Prime q2) (hne : q1 ≠ q2)
    (hq1m : q1 ∣ m - 1) (hq2m : q2 ∣ m - 1)
    (hsq : m < (q1 * q2) * (q1 * q2))
    (hpow : powMod a (m - 1) m = 1)
    (hgcd1 : Nat.gcd (powMod a ((m - 1) / q1) m + m - 1) m = 1)
    (hgcd2 : Nat.gcd (powMod a ((m - 1) / q2) m + m - 1) m = 1) :
    Nat.Prime m := by
  refine prime_of_prime_dvd_gt hm hsq ?_
  intro r hr hrm
  have h1 : q1 ∣ r - 1 := pocklington_dvd_sub_one hm hr hrm hq1 hq1m hpow hgcd1
  have h2 : q2 ∣ r - 1 := pocklington_dvd_sub_one hm hr hrm hq2 hq2m hpow hgcd2
  have hcop : Nat.Coprime q1 q2 := (Nat.coprime_primes hq1 hq2).mpr hne
  have hprod : q1 * q2 ∣ r - 1 := hcop.mul_dvd_of_dvd_of_dvd h1 h2
  have hpos : 0 < r - 1 := by have := hr.two_le; omega
  have hle : q1 * q2 ≤ r - 1 := Nat.le_of_dvd hpos hprod
  omega

/-- Small-prime checker by trial division up to `√n`. -/
def noDivBelow (n : Nat) : Nat → Bool
  | 0 | 1 => true
  | d + 1 => if n % (d + 1) = 0 then false else noDivBelow n d

theorem noDivBelow_sound {n d : Nat} (h : noDivBelow n d = true) :
    ∀ k, 2 ≤ k → k ≤ d → ¬ k ∣ n := by
  induction d with
  | zero => intro k hk1 hk2; omega
  | succ d ih =>
    cases d with
    | zero => intro k hk1 hk2; omega
    | succ d' =>
      simp only [noDivBelow] at h
      split_ifs at h with hmod
      intro k hk1 hk2
      by_cases hkd : k = d' + 2
      · subst hkd
        intro hdvd
        exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih h k hk1 (by omega)

theorem prime_of_noDivBelow {n d : Nat} (hn : 2 ≤ n) (hd : n < (d + 1) * (d + 1))
    (h : noDivBelow n d = true) : Nat.Prime n := by
  by_contra hnot
  have hr_prime : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
  have hr_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hr_sq : n.minFac * n.minFac ≤ n := by
    simpa only [sq] using Nat.minFac_sq_le_self (by omega) hnot
  have hr_le : n.minFac ≤ d := by
    by_contra hgt
    have hge : d + 1 ≤ n.minFac := by omega
    have hmul : (d + 1) * (d + 1) ≤ n.minFac * n.minFac := Nat.mul_le_mul hge hge
    omega
  exact noDivBelow_sound h n.minFac hr_prime.two_le hr_le hr_dvd

private theorem prime_19 : Nat.Prime 19 :=
  prime_of_noDivBelow (d := 4) (by decide) (by decide) (by decide)

private theorem prime_113 : Nat.Prime 113 :=
  prime_of_noDivBelow (d := 10) (by decide) (by decide) (by decide)

private theorem prime_1409 : Nat.Prime 1409 :=
  prime_of_noDivBelow (d := 37) (by decide) (by decide) (by decide)

private theorem prime_1871 : Nat.Prime 1871 :=
  prime_of_noDivBelow (d := 43) (by decide) (by decide) (by decide)

private theorem prime_9349 : Nat.Prime 9349 :=
  prime_of_noDivBelow (d := 96) (by decide) (by decide) (by decide)

private theorem prime_28181 : Nat.Prime 28181 :=
  pocklington_prime_one (a := 2) (q := 1409)
    (by decide) prime_1409 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem prime_120233 : Nat.Prime 120233 :=
  pocklington_prime_two (a := 2) (q1 := 113) (q2 := 19)
    (by decide) prime_113 prime_19 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_1627771 : Nat.Prime 1627771 :=
  pocklington_prime_one (a := 2) (q := 1871)
    (by decide) prime_1871 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem prime_44706919 : Nat.Prime 44706919 :=
  pocklington_prime_one (a := 2) (q := 9349)
    (by decide) prime_9349 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem prime_545358713 : Nat.Prime 545358713 :=
  pocklington_prime_one (a := 2) (q := 28181)
    (by decide) prime_28181 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem prime_297159362677 : Nat.Prime 297159362677 :=
  pocklington_prime_one (a := 2) (q := 1627771)
    (by decide) prime_1627771 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private theorem prime_174723607534414371449 : Nat.Prime 174723607534414371449 :=
  pocklington_prime_two (a := 2) (q1 := 120233) (q2 := 44706919)
    (by decide) prime_120233 prime_44706919 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_29047611873442575647497758179 :
    Nat.Prime 29047611873442575647497758179 :=
  pocklington_prime_two (a := 2) (q1 := 545358713) (q2 := 297159362677)
    (by decide) prime_545358713 prime_297159362677 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_341948486974166000522343609283189 :
    Nat.Prime 341948486974166000522343609283189 :=
  pocklington_prime_one (a := 2) (q := 29047611873442575647497758179)
    (by decide) prime_29047611873442575647497758179 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

/-- Kernel-checked primality of `Jaune.secp256k1.curveOrder`. -/
theorem curveOrder_prime : Nat.Prime Jaune.secp256k1.curveOrder := by
  change Nat.Prime 115792089237316195423570985008687907852837564279074904382605163141518161494337
  exact pocklington_prime_two (a := 2)
    (q1 := 174723607534414371449)
    (q2 := 341948486974166000522343609283189)
    (by decide) prime_174723607534414371449 prime_341948486974166000522343609283189
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

instance : Fact (Nat.Prime Jaune.secp256k1.curveOrder) := ⟨curveOrder_prime⟩

end Blanc.Chain.Secp256k1
