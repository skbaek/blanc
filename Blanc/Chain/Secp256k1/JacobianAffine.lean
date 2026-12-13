import Blanc.Chain.Secp256k1.JacobianAdd

/-! # Affine coordinates of full Jacobian sums

Relate the scaled equations used by full addition to Jaune's own conversion
functions. The affine value is specified by its exact canonical words. -/

namespace Blanc.Chain.Secp256k1.FullAdd

open Jaune Jaune.EllipticCurve.Jacobian

variable {p : Nat} {a b : FieldElement p}

/-- Zero scale ignores both other words, including noncanonical ones. -/
theorem affine_zero {P : Point (FieldElement p)} (hz : P.z = 0) :
    toAffine (a := a) (b := b) P = ⟨0, 0⟩ := by
  simp only [toAffine, isInfinity, hz, decide_true, ↓reduceIte]

variable [hp : Fact p.Prime]

private theorem unit_scale : toZMod (3 - 2 : FieldElement p) = 1 := by
  change toZMod ((FieldElement.ofNat 3 : FieldElement p) - FieldElement.ofNat 2) = 1
  rw [toZMod_sub hp.out.pos, toZMod_ofNat, toZMod_ofNat]
  ring

/-- Lifting a finite affine input to scale one preserves both coordinates. -/
theorem reads_ofAffine (Q : EllipticCurve (FieldElement p) a b)
    (hx : Q.x.val < p) (hy : Q.y.val < p) (hn : ¬ (Q.x = 0 ∧ Q.y = 0)) :
    Reads (ofAffine Q) (toZMod Q.x) (toZMod Q.y) := by
  rw [ofAffine, ite_eq_right hn]
  refine ⟨hx, hy, sub_lt hp.out.pos _ _, ?_, ?_, ?_⟩
  · change toZMod (3 - 2 : FieldElement p) ≠ 0
    rw [unit_scale]
    exact one_ne_zero
  · change toZMod Q.x = toZMod Q.x * toZMod (3 - 2 : FieldElement p) ^ 2
    rw [unit_scale, one_pow, mul_one]
  · change toZMod Q.y = toZMod Q.y * toZMod (3 - 2 : FieldElement p) ^ 3
    rw [unit_scale, one_pow, mul_one]

omit hp in
private theorem word_eq {u : FieldElement p} {x : ZMod p} (hu : u.val < p)
    (he : toZMod u = x) : u = ⟨x.val⟩ := by
  subst x
  exact congrArg FieldElement.mk (ZMod.val_natCast_of_lt hu).symm

/-- Jaune's division and final products recover the canonical affine words. -/
theorem Reads.affine {P : Point (FieldElement p)} {x y : ZMod p} (h : Reads P x y) :
    toAffine (a := a) (b := b) P = ⟨⟨x.val⟩, ⟨y.val⟩⟩ := by
  have hz : P.z ≠ 0 := fun e => h.nz (by rw [e]; exact Nat.cast_zero)
  let i : FieldElement p := (3 - 2) / P.z
  have hi : toZMod i = (toZMod P.z)⁻¹ := by
    change toZMod ((3 - 2 : FieldElement p) * P.z⁻¹) = _
    rw [toZMod_mul, unit_scale, one_mul, toZMod_inv _ h.z_lt]
  have cancel := mul_inv_cancel₀ h.nz
  simp only [toAffine, isInfinity, hz, decide_false, Bool.false_eq_true, ↓reduceIte]
  congr 1
  · apply word_eq (mul_lt hp.out.pos _ _)
    rw [toZMod_mul, toZMod_mul, hi, h.x_eq, ← sq, mul_assoc, ← mul_pow, cancel, one_pow, mul_one]
  · apply word_eq (mul_lt hp.out.pos _ _)
    rw [toZMod_mul, toZMod_mul, toZMod_mul, hi, h.y_eq, mul_assoc _ (_ * _) _,
      ← sq, ← pow_succ, mul_assoc, ← mul_pow, cancel, one_pow, mul_one]

/-- The quotient coordinates used in affine curve models supply a reading. -/
theorem reads_div (P : Point (FieldElement p)) (hx : P.x.val < p) (hy : P.y.val < p)
    (hz : P.z.val < p) (hn : toZMod P.z ≠ 0) :
    Reads P (toZMod P.x / toZMod P.z ^ 2) (toZMod P.y / toZMod P.z ^ 3) := by
  exact ⟨hx, hy, hz, hn, (div_mul_cancel₀ _ (pow_ne_zero 2 hn)).symm,
    (div_mul_cancel₀ _ (pow_ne_zero 3 hn)).symm⟩

/-- Normalize the actual sum. Coincident points use Jaune's doubling routine,
and a vertical secant produces the affine infinity sentinel. -/
theorem affine_add (two : (2 : ZMod p) ≠ 0)
    {P Q : Point (FieldElement p)} {x y u v : ZMod p}
    (hP : Reads P x y) (hQ : Reads Q u v) :
    toAffine (a := a) (b := b) (add P Q) =
      if x = u then
        if y = v then toAffine (double P) else ⟨0, 0⟩
      else
        let m := (v - y) / (u - x)
        let X := m ^ 2 - x - u
        ⟨⟨X.val⟩, ⟨(m * (x - X) - y).val⟩⟩ := by
  have h := finite two hP hQ
  by_cases e : x = u
  · rw [ite_eq_left e] at h ⊢
    rw [h]
    split
    · rfl
    · exact affine_zero rfl
  · rw [ite_eq_right e] at h ⊢
    exact h.affine

end Blanc.Chain.Secp256k1.FullAdd
