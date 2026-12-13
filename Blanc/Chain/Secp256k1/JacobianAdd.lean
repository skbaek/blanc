import Blanc.Chain.Secp256k1.FieldBridge

/-! # Full Jacobian addition in Jaune

Bring both finite inputs to the common scale Z₁ Z₂. The branch tests then
compare ordinary affine coordinates. For distinct abscissas the output is
the affine secant formula scaled by the new Z. No nonsingularity or curve
membership hypothesis is needed for these coordinate identities. -/

namespace Blanc.Chain.Secp256k1.FullAdd

open Jaune Jaune.EllipticCurve.Jacobian

variable {p : Nat}

/-- Canonical Jaune representatives with a finite affine reading. -/
structure Reads (a : Point (FieldElement p)) (x y : ZMod p) : Prop where
  x_lt : a.x.val < p
  y_lt : a.y.val < p
  z_lt : a.z.val < p
  nz : toZMod a.z ≠ 0
  x_eq : toZMod a.x = x * toZMod a.z ^ 2
  y_eq : toZMod a.y = y * toZMod a.z ^ 3

private theorem scaled_eq [Fact p.Prime] {u v : FieldElement p} {x y t : ZMod p}
    (hu : u.val < p) (hv : v.val < p) (ut : toZMod u = x * t) (vt : toZMod v = y * t)
    (ht : t ≠ 0) : u = v ↔ x = y := by
  constructor
  · intro e
    exact mul_right_cancel₀ ht (ut.symm.trans ((congrArg toZMod e).trans vt))
  · intro e
    exact eq_of_toZMod_eq hu hv (by rw [ut, vt, e])

/-- The three output coordinates in the ordinary secant case. -/
private theorem secant [Fact p.Prime] (two : (2 : ZMod p) ≠ 0)
    (x y u v t : ZMod p) (ht : t ≠ 0) (ne : x ≠ u)
    (h r z : ZMod p)
    (hh : h = u * t ^ 2 - x * t ^ 2)
    (hr : r = (v * t ^ 3 - y * t ^ 3) + (v * t ^ 3 - y * t ^ 3))
    (hz : z = 2 * t * h) :
    let m := (v - y) / (u - x)
    let i := (h + h) * (h + h)
    let j := h * i
    let w := x * t ^ 2 * i
    let a := r * r - j - w - w
    let b := r * (w - a) - (y * t ^ 3 * j + y * t ^ 3 * j)
    let X := m ^ 2 - x - u
    z ≠ 0 ∧ a = X * z ^ 2 ∧ b = (m * (x - X) - y) * z ^ 3 := by
  intro m i j w a b X
  have du : u - x ≠ 0 := sub_ne_zero.mpr ne.symm
  have hne : h ≠ 0 := by
    rw [hh, ← sub_mul]
    exact mul_ne_zero du (pow_ne_zero 2 ht)
  have rm : r = m * z := by
    have md : m * (u - x) = v - y := div_mul_cancel₀ _ du
    calc
      r = (v - y) * (2 * t ^ 3) := by rw [hr]; ring
      _ = m * z := by rw [← md, hz, hh]; ring
  have ww : w = x * z ^ 2 := by unfold w i; rw [hz]; ring
  have jj : j = (u - x) * z ^ 2 := by unfold j i; rw [hz, hh]; ring
  have xa : a = X * z ^ 2 := by unfold a X; rw [rm, ww, jj]; ring
  refine ⟨by rw [hz]; exact mul_ne_zero (mul_ne_zero two ht) hne, xa, ?_⟩
  have yj : y * t ^ 3 * j + y * t ^ 3 * j = y * z ^ 3 := by
    unfold j i
    rw [hz]
    ring
  unfold b
  rw [yj, rm, ww, xa]
  ring

/-- A zero scale on either side returns the other argument, canonicalizing
even when both arguments represent infinity by different triples. -/
theorem zero_left {a b : Point (FieldElement p)} (ha : a.z = 0) :
    add a b = canonicalize b := by
  simp only [add, isInfinity, ha, decide_true, ↓reduceIte]

theorem zero_right {a b : Point (FieldElement p)} (hb : b.z = 0) :
    add a b = canonicalize a := by
  by_cases ha : a.z = 0
  · rw [zero_left ha]
    simp only [canonicalize, isInfinity, hb, ha, decide_true, ↓reduceIte]
  · simp only [add, isInfinity, ha, hb, decide_eq_true_eq, ↓reduceIte]

/-- Finite inputs select doubling exactly at coincident affine coordinates,
infinity at a vertical secant, and the scaled secant result otherwise. -/
theorem finite [hp : Fact p.Prime] (two : (2 : ZMod p) ≠ 0)
    {a b : Point (FieldElement p)} {x y u v : ZMod p}
    (ha : Reads a x y) (hb : Reads b u v) :
    if x = u then
      add a b = if y = v then double a else infinity
    else
      let m := (v - y) / (u - x)
      let X := m ^ 2 - x - u
      Reads (add a b) X (m * (x - X) - y) := by
  have az : a.z ≠ 0 := fun h => ha.nz (by rw [h]; exact Nat.cast_zero)
  have bz : b.z ≠ 0 := fun h => hb.nz (by rw [h]; exact Nat.cast_zero)
  let t := toZMod a.z * toZMod b.z
  have ht : t ≠ 0 := mul_ne_zero ha.nz hb.nz
  let aa := a.z * a.z
  let bb := b.z * b.z
  let u₁ := a.x * bb
  let u₂ := b.x * aa
  let s₁ := a.y * b.z * bb
  let s₂ := b.y * a.z * aa
  have e₁ : toZMod u₁ = x * t ^ 2 := by
    unfold u₁ bb t
    rw [toZMod_mul, toZMod_mul, ha.x_eq]
    ring
  have e₂ : toZMod u₂ = u * t ^ 2 := by
    unfold u₂ aa t
    rw [toZMod_mul, toZMod_mul, hb.x_eq]
    ring
  have f₁ : toZMod s₁ = y * t ^ 3 := by
    unfold s₁ bb t
    rw [toZMod_mul, toZMod_mul, toZMod_mul, ha.y_eq]
    ring
  have f₂ : toZMod s₂ = v * t ^ 3 := by
    unfold s₂ aa t
    rw [toZMod_mul, toZMod_mul, toZMod_mul, hb.y_eq]
    ring
  have eu := scaled_eq (mul_lt hp.out.pos _ _) (mul_lt hp.out.pos _ _) e₁ e₂ (pow_ne_zero 2 ht)
  have es := scaled_eq (mul_lt hp.out.pos _ _) (mul_lt hp.out.pos _ _) f₁ f₂ (pow_ne_zero 3 ht)
  dsimp only [u₁, u₂, s₁, s₂, aa, bb] at eu es
  simp only [add, isInfinity, decide_eq_true_eq, az, bz, ↓reduceIte, eu, es]
  split
  · rfl
  · rename_i ne
    let h := u₂ - u₁
    let r := (s₂ - s₁) + (s₂ - s₁)
    let z := ((a.z + b.z) * (a.z + b.z) - aa - bb) * h
    have hh : toZMod h = u * t ^ 2 - x * t ^ 2 := by
      unfold h
      rw [toZMod_sub hp.out.pos, e₂, e₁]
    have hr : toZMod r = (v * t ^ 3 - y * t ^ 3) + (v * t ^ 3 - y * t ^ 3) := by
      unfold r
      rw [toZMod_add, toZMod_sub hp.out.pos, f₂, f₁]
    have hz : toZMod z = 2 * t * toZMod h := by
      unfold z aa bb t
      rw [toZMod_mul, toZMod_sub hp.out.pos, toZMod_sub hp.out.pos, toZMod_mul,
        toZMod_mul, toZMod_mul, toZMod_add]
      ring
    obtain ⟨nz, hx, hy⟩ := secant two x y u v t ht ne _ _ _ hh hr hz
    refine ⟨sub_lt hp.out.pos _ _, sub_lt hp.out.pos _ _, mul_lt hp.out.pos _ _, nz, ?_, ?_⟩
    · rw [← e₁] at hx
      dsimp only [z, h, r, u₁, u₂, s₁, s₂, aa, bb] at hx
      simp only [toZMod_mul, toZMod_sub hp.out.pos, toZMod_add] at hx ⊢
      exact hx
    · rw [← e₁, ← f₁] at hy
      dsimp only [z, h, r, u₁, u₂, s₁, s₂, aa, bb] at hy
      simp only [toZMod_mul, toZMod_sub hp.out.pos, toZMod_add] at hy ⊢
      exact hy

end Blanc.Chain.Secp256k1.FullAdd
