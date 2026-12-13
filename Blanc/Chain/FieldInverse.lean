import Jaune.EC
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

open Jaune

namespace Blanc.Chain

/-- The coefficients returned by Jaune's extended Euclidean algorithm witness Bézout's identity. -/
theorem extendedEuclidean_bezout (x y : Nat) :
    (extendedEuclidean x y).1 * x + (extendedEuclidean x y).2.1 * y = (x.gcd y : ℤ) := by
  induction x, y using extendedEuclidean.induct with
  | case1 x y hx hy lt _ cy cx d recEq ih =>
    rw [recEq, Int.natCast_emod, Int.emod_def] at ih
    rw [extendedEuclidean.eq_1, dite_eq_left hx, dite_eq_left hy, dite_eq_left lt, recEq, Nat.gcd_rec x y]
    change (cx - cy * ((y : ℤ) / x)) * x + cy * y = _
    rw [← ih]
    ring
  | case2 x y hx hy ge lt _ cy cx d recEq ih =>
    rw [recEq, Int.natCast_emod, Int.emod_def] at ih
    rw [extendedEuclidean.eq_1, dite_eq_left hx, dite_eq_left hy, dite_eq_right ge, dite_eq_left lt, recEq,
      Nat.gcd_comm x y, Nat.gcd_rec y x, Nat.gcd_comm (x % y) y]
    change cx * x + (cy - cx * ((x : ℤ) / y)) * y = _
    rw [← ih]
    ring
  | case3 x y hx hy ge le =>
    rw [extendedEuclidean.eq_1, dite_eq_left hx, dite_eq_left hy, dite_eq_right ge, dite_eq_right le]
    obtain rfl : x = y := by omega
    simp only [zero_mul, one_mul, zero_add, Nat.gcd_self]
  | case4 x y hx hy =>
    rw [extendedEuclidean.eq_1, dite_eq_left hx, dite_eq_right hy]
    obtain rfl : y = 0 := by omega
    simp only [one_mul, zero_mul, add_zero, Nat.gcd_zero_right]
  | case5 x y hx =>
    rw [extendedEuclidean.eq_1, dite_eq_right hx]
    obtain rfl : x = 0 := by omega
    simp only [zero_mul, one_mul, zero_add, Nat.gcd_zero_left]

/-- Inversion of a reduced input agrees with modular inversion for every unit. -/
theorem fieldElement_inv_ofNat {p : Nat} (hp : 0 < p) (x : Nat) (unit : x.Coprime p) :
    ((FieldElement.inv (FieldElement.ofNat x : FieldElement p)).val : ZMod p) =
      (x : ZMod p)⁻¹ := by
  have eq := extendedEuclidean_bezout (x % p) p
  have gcd : Nat.gcd (x % p) p = 1 := by
    rw [← Nat.gcd_rec p x, Nat.gcd_comm]
    exact unit
  rw [gcd] at eq
  have h := congrArg (fun a : ℤ => (a : ZMod p)) eq
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    ZMod.natCast_mod, mul_zero, add_zero, Int.cast_one, Nat.cast_one] at h
  let c := (extendedEuclidean (x % p) p).1
  change (((c % (p : ℤ)).natAbs : Nat) : ZMod p) = _
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Int.emod_nonneg c (by omega)), ZMod.intCast_mod]
  exact (ZMod.inv_eq_of_mul_eq_one p _ _ ((mul_comm _ _).trans h)).symm

end Blanc.Chain
