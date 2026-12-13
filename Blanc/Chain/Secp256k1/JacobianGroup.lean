import Blanc.Chain.Secp256k1.Jacobian
import Blanc.Chain.Secp256k1.JacobianAffine

/-! # Full Jacobian addition and normalization in the secp256k1 group -/

namespace Blanc.Chain.Secp256k1

open Jaune Jaune.secp256k1
open Jaune.EllipticCurve.Jacobian (add infinity canonicalize double toAffine isInfinity)

private abbrev JPoint := EllipticCurve.Jacobian.Point CoordinateField

private theorem atInfinity {p : JPoint} (hp : JauneJacValid p) (hz : p.z = 0) :
    jauneJacToAffine p hp = 0 := by
  simp only [jauneJacToAffine, hz, toFp_zero, jacToAffine_zero_z, AffinePt.zero_eq_inf]

private theorem finiteReading {p : JPoint} (hp : JauneJacValid p) (hz : p.z ≠ 0) :
    ∃ (x y : Fp) (h : y ^ 2 = x ^ 3 + 7),
      FullAdd.Reads p x y ∧ jauneJacToAffine p hp = AffinePt.pt x y h := by
  have hn : toFp p.z ≠ 0 := by
    intro e
    exact hz ((toFp_eq_iff hp.1.2.2 (feCanon_ofNat 0)).mp (e.trans toFp_zero.symm))
  obtain ⟨h, he⟩ := jacToAffine_of_ne hp.2 hn
  exact ⟨_, _, h, FullAdd.reads_div p hp.1.1 hp.1.2.1 hp.1.2.2 hn, he⟩

private theorem ofReading {p : JPoint} {x y : Fp} (r : FullAdd.Reads p x y)
    (hc : y ^ 2 = x ^ 3 + 7) :
    ∃ hp : JauneJacValid p, jauneJacToAffine p hp = AffinePt.pt x y hc := by
  have hx : toFp p.x = x * toFp p.z ^ 2 := r.x_eq
  have hy : toFp p.y = y * toFp p.z ^ 3 := r.y_eq
  have hz : toFp p.z ≠ 0 := r.nz
  have hv : JacValid (toFp p.x) (toFp p.y) (toFp p.z) := by
    right
    rw [hx, hy, mul_pow, hc]
    ring
  refine ⟨⟨⟨r.x_lt, r.y_lt, r.z_lt⟩, hv⟩, ?_⟩
  obtain ⟨_, he⟩ := jacToAffine_of_ne hv hz
  change jacToAffine _ _ _ hv = _
  rw [he, AffinePt.pt_inj]
  exact ⟨(div_eq_iff (pow_ne_zero 2 hz)).mpr hx, (div_eq_iff (pow_ne_zero 3 hz)).mpr hy⟩

/-- Full projective addition preserves validity, including infinity, coincident
points and vertical secants. -/
theorem jaune_add_sound {p q : EllipticCurve.Jacobian.Point CoordinateField}
    (hp : JauneJacValid p) (hq : JauneJacValid q) :
    ∃ hr : JauneJacValid (add p q),
      jauneJacToAffine (add p q) hr = jauneJacToAffine p hp + jauneJacToAffine q hq := by
  by_cases hzp : p.z = 0
  · rw [FullAdd.zero_left hzp, atInfinity hp hzp, zero_add]
    exact jaune_canonicalize_sound hq
  by_cases hzq : q.z = 0
  · rw [FullAdd.zero_right hzq, atInfinity hq hzq, add_zero]
    exact jaune_canonicalize_sound hp
  obtain ⟨x, y, h, rp, ep⟩ := finiteReading hp hzp
  obtain ⟨u, v, k, rq, eq⟩ := finiteReading hq hzq
  have s := FullAdd.finite (NeZero.ne (2 : Fp)) rp rq
  rw [ep, eq]
  by_cases hx : x = u
  · subst u
    rw [ite_eq_left rfl] at s
    by_cases hy : y = v
    · subst v
      rw [ite_eq_left rfl] at s
      rw [s, ← ep]
      exact jaune_double_sound hp
    · rw [ite_eq_right hy] at s
      have hv := (sq_eq_sq_iff_eq_or_eq_neg.mp (k.trans h.symm)).resolve_left (Ne.symm hy)
      subst v
      rw [s]
      refine ⟨jauneJacValid_infinity, ?_⟩
      rw [jauneJacToAffine_infinity]
      exact (add_neg_cancel (AffinePt.pt x y h)).symm
  · rw [ite_eq_right hx] at s
    obtain ⟨hc, he⟩ := AffinePt.add_pt_of_not_neg (h1 := h) (h2 := k) (.inl hx)
    rw [he]
    apply ofReading _ hc
    simp only [AffinePt.slope, hx, ↓reduceIte]
    exact s

/-- A finite group result identifies the exact words used by Jaune after
normalization, and rules out its early return at infinity. -/
theorem jaune_toAffine_coords {p : EllipticCurve.Jacobian.Point CoordinateField}
    (hp : JauneJacValid p) {x y : Fp} {h : y ^ 2 = x ^ 3 + 7}
    (he : jauneJacToAffine p hp = AffinePt.pt x y h) :
    isInfinity p = false ∧ (toAffine p : Point) = ⟨⟨x.val⟩, ⟨y.val⟩⟩ := by
  by_cases hz : p.z = 0
  · rw [atInfinity hp hz, AffinePt.zero_eq_inf] at he
    contradiction
  obtain ⟨u, v, _, r, e⟩ := finiteReading hp hz
  rw [e, AffinePt.pt_inj] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨decide_eq_false hz, r.affine⟩

/-- Jaune's affine sentinel and finite normalization agree with decoding the
Jacobian triple in the group. -/
theorem jaune_toAffine_sound {p : EllipticCurve.Jacobian.Point CoordinateField}
    (hp : JauneJacValid p) :
    ∃ hq : JauneAffValid (toAffine p),
      jauneAffToAffine (toAffine p) hq = jauneJacToAffine p hp := by
  by_cases hz : p.z = 0
  · rw [FullAdd.affine_zero hz, atInfinity hp hz]
    exact ⟨⟨feCanon_ofNat 0, feCanon_ofNat 0, .inl ⟨rfl, rfl⟩⟩, rfl⟩
  obtain ⟨x, y, hc, r, e⟩ := finiteReading hp hz
  rw [r.affine, e]
  have ex : toFp ⟨x.val⟩ = x := ZMod.natCast_zmod_val x
  have ey : toFp ⟨y.val⟩ = y := ZMod.natCast_zmod_val y
  have hn : ¬ ((⟨x.val⟩ : CoordinateField) = 0 ∧ (⟨y.val⟩ : CoordinateField) = 0) := by
    rintro ⟨a, b⟩
    rw [a, toFp_zero] at ex
    rw [b, toFp_zero] at ey
    rw [← ex, ← ey, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
      zero_add] at hc
    exact NeZero.ne (7 : Fp) hc.symm
  refine ⟨⟨ZMod.val_lt x, ZMod.val_lt y, .inr ?_⟩, ?_⟩
  · change toFp ⟨y.val⟩ ^ 2 = toFp ⟨x.val⟩ ^ 3 + 7
    rw [ex, ey, hc]
  · simp only [jauneAffToAffine, hn, ↓reduceDIte, ex, ey]

end Blanc.Chain.Secp256k1
