import Blanc.Chain.Secp256k1.JacobianGroup
import Batteries.Tactic.OpenPrivate

/-! # Jaune's two-scalar multiplication

The recovery routine consumes one pair of bits per step. The induction
uses exactly the fuel and the precomputed sum from the implementation. -/

open private Jaune.secp256k1.jointMulLoop from Jaune.EC

namespace Blanc.Chain.Secp256k1

open Jaune Jaune.secp256k1
open Jaune.EllipticCurve.Jacobian (add double mixedAdd)

private abbrev JointPoint := EllipticCurve.Jacobian.Point CoordinateField

private theorem loop_step (r g : Point) (rg : JointPoint) (n a b : Nat) :
    Jaune.secp256k1.jointMulLoop r g rg (n+1) a b =
      let d := double (Jaune.secp256k1.jointMulLoop r g rg n (a / 2) (b / 2))
      if a % 2 = 0 then
        if b % 2 = 0 then d else mixedAdd d g
      else
        if b % 2 = 0 then mixedAdd d r else add d rg := by
  rfl

private theorem digit (a : Nat) (R : SecpPt) :
    a • R = ((a / 2) • R + (a / 2) • R) + if a % 2 = 0 then 0 else R := by
  rw [← add_nsmul]
  split
  · rw [add_zero]
    congr 1
    omega
  · rw [← succ_nsmul]
    congr 1
    omega

private theorem pair_digits (a b : Nat) (R G : SecpPt) :
    a • R + b • G =
      let half := (a / 2) • R + (b / 2) • G
      half + half + ((if a % 2 = 0 then 0 else R) + (if b % 2 = 0 then 0 else G)) := by
  rw [digit a R, digit b G, add_add_add_comm]
  dsimp only
  rw [add_add_add_comm ((a / 2) • R) ((a / 2) • R)]

private theorem loop_sound {r g : Point} {rg : JointPoint}
    (hr : JauneAffValid r) (hg : JauneAffValid g) (hrg : JauneJacValid rg)
    (es : jauneJacToAffine rg hrg = jauneAffToAffine r hr + jauneAffToAffine g hg)
    (n a b : Nat) (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    ∃ h : JauneJacValid (Jaune.secp256k1.jointMulLoop r g rg n a b),
      jauneJacToAffine _ h = a • jauneAffToAffine r hr + b • jauneAffToAffine g hg := by
  induction n generalizing a b with
  | zero =>
    rw [pow_zero] at ha hb
    have ea : a = 0 := by omega
    have eb : b = 0 := by omega
    rw [ea, eb, zero_smul, zero_smul, add_zero]
    exact ⟨jauneJacValid_infinity, jauneJacToAffine_infinity⟩
  | succ n ih =>
    rw [pow_succ] at ha hb
    obtain ⟨hh, eh⟩ := ih (a / 2) (b / 2) ((Nat.div_lt_iff_lt_mul (by decide)).mpr ha)
      ((Nat.div_lt_iff_lt_mul (by decide)).mpr hb)
    obtain ⟨hd, ed⟩ := jaune_double_sound hh
    rw [eh] at ed
    rw [loop_step, pair_digits]
    dsimp only
    by_cases ea : a % 2 = 0 <;> by_cases eb : b % 2 = 0 <;>
      simp only [ea, eb, ↓reduceIte, zero_add, add_zero]
    · exact ⟨hd, ed⟩
    · obtain ⟨h, e⟩ := jaune_mixedAdd_sound hd hg
      exact ⟨h, e.trans (congrArg (· + _) ed)⟩
    · obtain ⟨h, e⟩ := jaune_mixedAdd_sound hd hr
      exact ⟨h, e.trans (congrArg (· + _) ed)⟩
    · obtain ⟨h, e⟩ := jaune_add_sound hd hrg
      exact ⟨h, e.trans (congrArg₂ (· + ·) ed es)⟩

/-- Jaune's 256-bit joint multiplication represents the sum of both scalar
multiples. The precomputed sum and every intermediate may be infinity. -/
theorem jaune_jointMul_sound {r g : Point} {u v : Nat}
    (hr : JauneAffValid r) (hg : JauneAffValid g) (hu : u < 2 ^ 256) (hv : v < 2 ^ 256) :
    ∃ h : JauneJacValid (jointMul r g u v),
      jauneJacToAffine _ h = u • jauneAffToAffine r hr + v • jauneAffToAffine g hg := by
  obtain ⟨hr', er⟩ := jaune_ofAffine_sound hr
  obtain ⟨hg', eg⟩ := jaune_ofAffine_sound hg
  obtain ⟨hs, es⟩ := jaune_add_sound hr' hg'
  rw [er, eg] at es
  exact loop_sound hr hg hs es 256 u v hu hv

end Blanc.Chain.Secp256k1
