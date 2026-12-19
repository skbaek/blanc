import Jaune.EC
import Blanc.Chain.Secp256k1.Primes
import Blanc.Chain.Secp256k1.Curve

/-!
# Self-Contained Secp256k1 Jacobian Soundness, `prime_prime`, and `n • G = 0`

1. Proves field-level Jacobian soundness (`jacDouble_sound`, `jacMixedAdd_sound`)
   including all exceptional branches (`Z = 0`, `Y = 0`, `P = Q`, `P = -Q`),
   matching `Jaune.EllipticCurve.Jacobian` (`dbl-2009-l` and `madd-2007-bl`).
2. Uses a kernel-checked Jacobian ladder for `(n - 1) • G = -G (mod p)` together
   with `curveOrder_prime` and `card_le_two_mul_add_one` to prove
   `prime_prime : Nat.Prime Jaune.secp256k1.prime` via an elementary
   Goldwasser-Kilian argument (no factoring of `p - 1`, no Hasse bound).
3. Lifts directly to `Jaune.EllipticCurve.Jacobian.double`, `mixedAdd`, and
   `mulLoop` on `Jaune.secp256k1.CoordinateField`, proving exceptional-case-complete
   soundness and the generator order theorem `secp256k1.curveOrder • G = 0`.
-/

namespace Blanc.Chain.Secp256k1

open Jaune

/-! ### 1. Field-level Jacobian semantics (`dbl-2009-l` and `madd-2007-bl`) -/

section FieldJacobian

variable {K : Type} [Field K]

/-- A Jacobian triple `(X, Y, Z)` over `K` represents either infinity (`Z = 0`)
or the affine point `(X / Z², Y / Z³)` on `y² = x³ + 7`. -/
def JacValid (X Y Z : K) : Prop :=
  Z = 0 ∨ Y ^ 2 = X ^ 3 + 7 * Z ^ 6

theorem jacValid_inf : JacValid (0 : K) 0 0 := Or.inl rfl

theorem jacValid_ofAffine {x y : K} (h : y ^ 2 = x ^ 3 + 7) : JacValid x y 1 := by
  right; rw [one_pow, mul_one]; exact h

variable [DecidableEq K] [NeZero (2 : K)] [NeZero (3 : K)] [NeZero (7 : K)]

/-- Decode a valid Jacobian triple to `AffinePt K`. -/
def jacToAffine (X Y Z : K) (h : JacValid X Y Z) : AffinePt K :=
  if hz : Z = 0 then
    .inf
  else
    .pt (X / Z ^ 2) (Y / Z ^ 3) (by
      have hcurve : Y ^ 2 = X ^ 3 + 7 * Z ^ 6 := h.resolve_left hz
      field_simp [hz]
      linear_combination hcurve)

omit [NeZero (2 : K)] [NeZero (3 : K)] [NeZero (7 : K)] in
theorem jacToAffine_zero_z {X Y : K} (h : JacValid X Y 0) :
    jacToAffine X Y 0 h = .inf := by
  simp only [jacToAffine, ↓reduceDIte]

omit [NeZero (2 : K)] [NeZero (3 : K)] [NeZero (7 : K)] in
theorem jacToAffine_of_ne {X Y Z : K} (h : JacValid X Y Z) (hz : Z ≠ 0) :
    ∃ hc, jacToAffine X Y Z h = .pt (X / Z ^ 2) (Y / Z ^ 3) hc := by
  refine ⟨by have hcurve := h.resolve_left hz; field_simp [hz]; linear_combination hcurve, ?_⟩
  simp only [jacToAffine, hz, ↓reduceDIte]

omit [DecidableEq K] [NeZero (2 : K)] [NeZero (3 : K)] [NeZero (7 : K)] in
private theorem jacValid_of_div {X Y Z : K} (hz : Z ≠ 0)
    (h : (Y / Z ^ 3) ^ 2 = (X / Z ^ 2) ^ 3 + 7) : JacValid X Y Z := by
  right
  have hz6 : Z ^ 6 ≠ 0 := pow_ne_zero 6 hz
  have hmul := congrArg (· * Z ^ 6) h
  rw [div_pow, div_pow, add_mul, ← pow_mul, ← pow_mul] at hmul
  change Y ^ 2 / Z ^ 6 * Z ^ 6 = X ^ 3 / Z ^ 6 * Z ^ 6 + 7 * Z ^ 6 at hmul
  rw [div_mul_cancel₀ _ hz6, div_mul_cancel₀ _ hz6] at hmul
  exact hmul

omit [NeZero (2 : K)] [NeZero (3 : K)] [NeZero (7 : K)] in
theorem jacToAffine_ofAffine {x y : K} (h : y ^ 2 = x ^ 3 + 7) :
    jacToAffine x y 1 (jacValid_ofAffine h) = .pt x y h := by
  have h1 : (1 : K) ≠ 0 := one_ne_zero
  simp only [jacToAffine, h1, ↓reduceDIte, one_pow, div_one]

/-- Pure field-level `dbl-2009-l` formula (non-exceptional case `Z ≠ 0`, `Y ≠ 0`). -/
theorem jacDouble_formula {X Y Z : K} (h : JacValid X Y Z) (hz : Z ≠ 0) (hy : Y ≠ 0) :
    let a := X * X
    let b := Y * Y
    let c := b * b
    let xPlusB := X + b
    let xPlusBSq := xPlusB * xPlusB
    let d0 := xPlusBSq - a - c
    let d := d0 + d0
    let e := 3 * a
    let f := e * e
    let x3 := f - d - d
    let c2 := c + c
    let c4 := c2 + c2
    let c8 := c4 + c4
    let y3 := e * (d - x3) - c8
    let z3 := (Y + Y) * Z
    z3 ≠ 0 ∧
    ∃ h3 : JacValid x3 y3 z3,
      jacToAffine x3 y3 z3 h3 = jacToAffine X Y Z h + jacToAffine X Y Z h := by
  dsimp only
  have hcurve : Y ^ 2 = X ^ 3 + 7 * Z ^ 6 := h.resolve_left hz
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hz3 : (Y + Y) * Z ≠ 0 := by
    have h2y : Y + Y ≠ 0 := by
      have : Y + Y = 2 * Y := by ring
      rw [this]; exact mul_ne_zero h2 hy
    exact mul_ne_zero h2y hz
  have hx_eq :
      let x := X / Z ^ 2
      let y := Y / Z ^ 3
      let lam := 3 * x ^ 2 / (2 * y)
      ((3 * (X * X)) * (3 * (X * X)) -
          (((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y)) +
            ((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y))) -
          (((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y)) +
            ((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y)))) /
        ((Y + Y) * Z) ^ 2 =
      lam ^ 2 - 2 * x := by
    dsimp only
    have h2Y : Y + Y = 2 * Y := by ring
    rw [h2Y]
    field_simp [h2, hy, hz]
    ring
  have hy_eq :
      let x := X / Z ^ 2
      let y := Y / Z ^ 3
      let lam := 3 * x ^ 2 / (2 * y)
      let x3_aff := lam ^ 2 - 2 * x
      ((3 * (X * X)) *
            ((((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y)) +
                ((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y))) -
              ((3 * (X * X)) * (3 * (X * X)) -
                (((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y)) +
                  ((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y))) -
                (((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y)) +
                  ((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y))))) -
          (((Y * Y * (Y * Y) + Y * Y * (Y * Y)) + (Y * Y * (Y * Y) + Y * Y * (Y * Y))) +
            ((Y * Y * (Y * Y) + Y * Y * (Y * Y)) + (Y * Y * (Y * Y) + Y * Y * (Y * Y))))) /
        ((Y + Y) * Z) ^ 3 =
      lam * (x - x3_aff) - y := by
    dsimp only
    have h2Y : Y + Y = 2 * Y := by ring
    rw [h2Y]
    field_simp [h2, hy, hz]
    ring
  have haff_curve : (Y / Z ^ 3) ^ 2 = (X / Z ^ 2) ^ 3 + 7 := by
    field_simp [hz]; linear_combination hcurve
  have hy_aff_ne : Y / Z ^ 3 ≠ 0 := div_ne_zero hy (pow_ne_zero 3 hz)
  have hnotneg : X / Z ^ 2 ≠ X / Z ^ 2 ∨ Y / Z ^ 3 ≠ -(Y / Z ^ 3) := by
    right; intro hneg
    have h2y : 2 * (Y / Z ^ 3) = 0 := by linear_combination hneg
    exact hy_aff_ne ((mul_eq_zero.mp h2y).resolve_left h2)
  rcases AffinePt.add_pt_of_not_neg (h1 := haff_curve) (h2 := haff_curve) hnotneg with ⟨hc3, hadd⟩
  have hsl : AffinePt.slope (X / Z ^ 2) (Y / Z ^ 3) (X / Z ^ 2) (Y / Z ^ 3) =
      3 * (X / Z ^ 2) ^ 2 / (2 * (Y / Z ^ 3)) := by
    unfold AffinePt.slope; simp only [↓reduceIte]
  have hsub2 :
      (3 * (X / Z ^ 2) ^ 2 / (2 * (Y / Z ^ 3))) ^ 2 - X / Z ^ 2 - X / Z ^ 2 =
      (3 * (X / Z ^ 2) ^ 2 / (2 * (Y / Z ^ 3))) ^ 2 - 2 * (X / Z ^ 2) := by ring
  have hc3' :
      (((3 * (X * X)) *
            ((((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y)) +
                ((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y))) -
              ((3 * (X * X)) * (3 * (X * X)) -
                (((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y)) +
                  ((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y))) -
                (((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y)) +
                  ((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y))))) -
          (((Y * Y * (Y * Y) + Y * Y * (Y * Y)) + (Y * Y * (Y * Y) + Y * Y * (Y * Y))) +
            ((Y * Y * (Y * Y) + Y * Y * (Y * Y)) + (Y * Y * (Y * Y) + Y * Y * (Y * Y))))) /
        ((Y + Y) * Z) ^ 3) ^ 2 =
      (((3 * (X * X)) * (3 * (X * X)) -
          (((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y)) +
            ((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y))) -
          (((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y)) +
            ((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y)))) /
        ((Y + Y) * Z) ^ 2) ^ 3 + 7 := by
    rw [hx_eq, hy_eq]
    simpa only [hsl, hsub2] using hc3
  have hvalid : JacValid
      ((3 * (X * X)) * (3 * (X * X)) -
        (((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y)) +
          ((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y))) -
        (((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y)) +
          ((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y))))
      ((3 * (X * X)) *
          ((((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y)) +
              ((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y))) -
            ((3 * (X * X)) * (3 * (X * X)) -
              (((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y)) +
                ((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y))) -
              (((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y)) +
                ((X + Y * Y) * (X + Y * Y) - X * X - Y * Y * (Y * Y))))) -
        (((Y * Y * (Y * Y) + Y * Y * (Y * Y)) + (Y * Y * (Y * Y) + Y * Y * (Y * Y))) +
          ((Y * Y * (Y * Y) + Y * Y * (Y * Y)) + (Y * Y * (Y * Y) + Y * Y * (Y * Y)))))
      ((Y + Y) * Z) := jacValid_of_div hz3 hc3'
  refine ⟨hz3, hvalid, ?_⟩
  simp only [jacToAffine, hz, hz3, ↓reduceDIte]
  rw [hadd]
  simp only [AffinePt.pt_inj, hsl, hsub2]
  exact ⟨hx_eq, hy_eq⟩

/-- Pure field-level `madd-2007-bl` formula (distinct-x case `Z ≠ 0`, `qx * Z² - X ≠ 0`). -/
theorem jacMixedAdd_formula {X Y Z qx qy : K}
    (hP : JacValid X Y Z) (hQ : qy ^ 2 = qx ^ 3 + 7)
    (hz : Z ≠ 0) (hh_ne : qx * (Z * Z) - X ≠ 0) :
    let z1z1 := Z * Z
    let u2 := qx * z1z1
    let s2 := (qy * Z) * z1z1
    let h := u2 - X
    let hh := h * h
    let i0 := hh + hh
    let i := i0 + i0
    let j := h * i
    let r0 := s2 - Y
    let r := r0 + r0
    let v := X * i
    let x3 := r * r - j - v - v
    let y1j2 := (Y * j) + (Y * j)
    let y3 := r * (v - x3) - y1j2
    let z1h := Z + h
    let z3 := z1h * z1h - z1z1 - hh
    z3 ≠ 0 ∧
    ∃ h3 : JacValid x3 y3 z3,
      jacToAffine x3 y3 z3 h3 = jacToAffine X Y Z hP + .pt qx qy hQ := by
  dsimp only
  have hcurve : Y ^ 2 = X ^ 3 + 7 * Z ^ 6 := hP.resolve_left hz
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  set h := qx * (Z * Z) - X
  have hz3_fac : (Z + h) * (Z + h) - Z * Z - h * h = 2 * Z * h := by ring
  have hz3 : (Z + h) * (Z + h) - Z * Z - h * h ≠ 0 := by
    rw [hz3_fac]; exact mul_ne_zero (mul_ne_zero h2 hz) hh_ne
  have hdx : qx - X / Z ^ 2 ≠ 0 := by
    intro h0
    apply hh_ne
    have hfac : qx * (Z * Z) - X = (qx - X / Z ^ 2) * Z ^ 2 := by field_simp [hz]
    dsimp only [h]
    rw [hfac, h0, zero_mul]
  have hxne : X / Z ^ 2 ≠ qx := fun heq => hdx (sub_eq_zero.mpr heq.symm)
  have hdx_eq : qx - X / Z ^ 2 = h / Z ^ 2 := by
    dsimp only [h]; field_simp [hz]
  have hx_eq :
      let x := X / Z ^ 2
      let y := Y / Z ^ 3
      let lam := (qy - y) / (qx - x)
      let hh := h * h
      let i := (hh + hh) + (hh + hh)
      let j := h * i
      let r := (qy * Z * (Z * Z) - Y) + (qy * Z * (Z * Z) - Y)
      let v := X * i
      (r * r - j - v - v) / ((Z + h) * (Z + h) - Z * Z - hh) ^ 2 =
      lam ^ 2 - x - qx := by
    dsimp only
    rw [hz3_fac, hdx_eq]
    have hh_ne' : h ≠ 0 := hh_ne
    field_simp [h2, hz, hh_ne']
    dsimp only [h]; ring
  have hy_eq :
      let x := X / Z ^ 2
      let y := Y / Z ^ 3
      let lam := (qy - y) / (qx - x)
      let x3_aff := lam ^ 2 - x - qx
      let hh := h * h
      let i := (hh + hh) + (hh + hh)
      let j := h * i
      let r := (qy * Z * (Z * Z) - Y) + (qy * Z * (Z * Z) - Y)
      let v := X * i
      let x3 := r * r - j - v - v
      (r * (v - x3) - (Y * j + Y * j)) / ((Z + h) * (Z + h) - Z * Z - hh) ^ 3 =
      lam * (x - x3_aff) - y := by
    dsimp only
    rw [hz3_fac, hdx_eq]
    have hh_ne' : h ≠ 0 := hh_ne
    field_simp [h2, hz, hh_ne']
    dsimp only [h]; ring
  have haff_curve : (Y / Z ^ 3) ^ 2 = (X / Z ^ 2) ^ 3 + 7 := by
    field_simp [hz]; linear_combination hcurve
  rcases AffinePt.add_pt_of_not_neg (h1 := haff_curve) (h2 := hQ) (Or.inl hxne) with ⟨hc3, hadd⟩
  have hsl : AffinePt.slope (X / Z ^ 2) (Y / Z ^ 3) qx qy = (qy - Y / Z ^ 3) / (qx - X / Z ^ 2) := by
    unfold AffinePt.slope; simp only [hxne, ↓reduceIte]
  have hc3' :
      ((((qy * Z * (Z * Z) - Y) + (qy * Z * (Z * Z) - Y)) *
            (X * ((h * h + h * h) + (h * h + h * h)) -
              (((qy * Z * (Z * Z) - Y) + (qy * Z * (Z * Z) - Y)) *
                  ((qy * Z * (Z * Z) - Y) + (qy * Z * (Z * Z) - Y)) -
                h * ((h * h + h * h) + (h * h + h * h)) -
                X * ((h * h + h * h) + (h * h + h * h)) -
                X * ((h * h + h * h) + (h * h + h * h)))) -
          (Y * (h * ((h * h + h * h) + (h * h + h * h))) +
            Y * (h * ((h * h + h * h) + (h * h + h * h))))) /
        ((Z + h) * (Z + h) - Z * Z - h * h) ^ 3) ^ 2 =
      ((((qy * Z * (Z * Z) - Y) + (qy * Z * (Z * Z) - Y)) *
            ((qy * Z * (Z * Z) - Y) + (qy * Z * (Z * Z) - Y)) -
          h * ((h * h + h * h) + (h * h + h * h)) -
          X * ((h * h + h * h) + (h * h + h * h)) -
          X * ((h * h + h * h) + (h * h + h * h))) /
        ((Z + h) * (Z + h) - Z * Z - h * h) ^ 2) ^ 3 + 7 := by
    rw [hx_eq, hy_eq]
    simpa only [hsl] using hc3
  have hvalid : JacValid
      (((qy * Z * (Z * Z) - Y) + (qy * Z * (Z * Z) - Y)) *
          ((qy * Z * (Z * Z) - Y) + (qy * Z * (Z * Z) - Y)) -
        h * ((h * h + h * h) + (h * h + h * h)) -
        X * ((h * h + h * h) + (h * h + h * h)) -
        X * ((h * h + h * h) + (h * h + h * h)))
      (((qy * Z * (Z * Z) - Y) + (qy * Z * (Z * Z) - Y)) *
          (X * ((h * h + h * h) + (h * h + h * h)) -
            (((qy * Z * (Z * Z) - Y) + (qy * Z * (Z * Z) - Y)) *
                ((qy * Z * (Z * Z) - Y) + (qy * Z * (Z * Z) - Y)) -
              h * ((h * h + h * h) + (h * h + h * h)) -
              X * ((h * h + h * h) + (h * h + h * h)) -
              X * ((h * h + h * h) + (h * h + h * h)))) -
        (Y * (h * ((h * h + h * h) + (h * h + h * h))) +
          Y * (h * ((h * h + h * h) + (h * h + h * h)))))
      ((Z + h) * (Z + h) - Z * Z - h * h) := jacValid_of_div hz3 hc3'
  refine ⟨hz3, hvalid, ?_⟩
  simp only [jacToAffine, hz, hz3, ↓reduceDIte]
  rw [hadd]
  simp only [AffinePt.pt_inj, hsl]
  exact ⟨hx_eq, hy_eq⟩

end FieldJacobian

/-! ### 2. Goldwasser-Kilian primality of `Jaune.secp256k1.prime` -/

private def secpP : Nat := secp256k1.prime
private def secpN : Nat := secp256k1.curveOrder
private def secpGx : Nat := 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
private def secpGy : Nat := 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

/-- Modular subtraction on `Nat` avoiding underflow: `(a + m - b % m) % m`. -/
private def modSub (a b m : Nat) : Nat := (a % m + m - b % m) % m

private theorem mod_cast_zmod {a m r : Nat} (hrm : r ∣ m) :
    ((a % m : Nat) : ZMod r) = (a : ZMod r) := by
  have : ((a % m : Nat) : ZMod r) = ZMod.castHom hrm (ZMod r) ((a % m : Nat) : ZMod m) := by
    simp only [map_natCast]
  rw [this, ZMod.natCast_mod, map_natCast]

private theorem gcd_one_ne_zero_zmod {a m r : Nat} (hr : Nat.Prime r) (hrm : r ∣ m)
    (hgcd : Nat.gcd a m = 1) : ((a : Nat) : ZMod r) ≠ 0 := by
  intro hz
  have hrd : r ∣ a := (ZMod.natCast_eq_zero_iff a r).mp hz
  have hg : r ∣ Nat.gcd a m := Nat.dvd_gcd hrd hrm
  rw [hgcd] at hg
  exact hr.not_dvd_one hg

/-- Checked `dbl-2009-l` step mod `secpP`, verifying `gcd(y, p) = 1` and `gcd(z, p) = 1`. -/
private def checkedDbl (P : Nat × Nat × Nat) : Option (Nat × Nat × Nat) :=
  let (x, y, z) := P
  if z = 0 then some (0, 0, 0)
  else if Nat.gcd z secpP ≠ 1 || Nat.gcd y secpP ≠ 1 then none
  else
    let a := (x * x) % secpP
    let b := (y * y) % secpP
    let c := (b * b) % secpP
    let xPlusB := (x + b) % secpP
    let xPlusBSq := (xPlusB * xPlusB) % secpP
    let d0 := modSub (modSub xPlusBSq a secpP) c secpP
    let d := (d0 + d0) % secpP
    let e := (3 * a) % secpP
    let f := (e * e) % secpP
    let x3 := modSub (modSub f d secpP) d secpP
    let c2 := (c + c) % secpP
    let c4 := (c2 + c2) % secpP
    let c8 := (c4 + c4) % secpP
    let y3 := modSub ((e * modSub d x3 secpP) % secpP) c8 secpP
    let z3 := (((y + y) % secpP) * z) % secpP
    some (x3, y3, z3)

/-- Checked `madd-2007-bl` step with `secp256k1.generator` mod `secpP`,
verifying `gcd(z, p) = 1` and `gcd(u2 - x, p) = 1`. -/
private def checkedMaddG (P : Nat × Nat × Nat) : Option (Nat × Nat × Nat) :=
  let (x, y, z) := P
  if z = 0 then some (secpGx, secpGy, 1)
  else if Nat.gcd z secpP ≠ 1 then none
  else
    let z1z1 := (z * z) % secpP
    let u2 := (secpGx * z1z1) % secpP
    let s2 := (((secpGy * z) % secpP) * z1z1) % secpP
    let h := modSub u2 x secpP
    if Nat.gcd h secpP ≠ 1 then none
    else
      let hh := (h * h) % secpP
      let i0 := (hh + hh) % secpP
      let i := (i0 + i0) % secpP
      let j := (h * i) % secpP
      let r0 := modSub s2 y secpP
      let r := (r0 + r0) % secpP
      let v := (x * i) % secpP
      let x3 := modSub (modSub (modSub ((r * r) % secpP) j secpP) v secpP) v secpP
      let yj := (y * j) % secpP
      let y1j2 := (yj + yj) % secpP
      let y3 := modSub ((r * modSub v x3 secpP) % secpP) y1j2 secpP
      let z1h := (z + h) % secpP
      let z3 := modSub (modSub ((z1h * z1h) % secpP) z1z1 secpP) hh secpP
      some (x3, y3, z3)

/-- Checked binary ladder computing `k • G` mod `secpP`. -/
private def checkedMulG (k : Nat) : Option (Nat × Nat × Nat) :=
  if k = 0 then
    some (0, 0, 0)
  else
    match checkedMulG (k / 2) with
    | none => none
    | some half =>
      match checkedDbl half with
      | none => none
      | some whole =>
        if k % 2 = 0 then some whole
        else checkedMaddG whole
termination_by k

/-- Kernel-checked witness: `(n - 1) • G = -G (mod p)` with all intermediate
denominators coprime to `p`. -/
private def checkOrderWitness : Bool :=
  match checkedMulG (secpN - 1) with
  | none => false
  | some (x, y, z) =>
    Nat.gcd z secpP == 1 &&
    x % secpP == (secpGx * ((z * z) % secpP)) % secpP &&
    (y + (secpGy * (((z * z) % secpP) * z % secpP)) % secpP) % secpP == 0

private theorem checkOrderWitness_true : checkOrderWitness = true := by
  decide +kernel

private theorem secpP_gt_zero : 0 < secpP := by decide
private theorem secpP_ge_two : 2 ≤ secpP := by decide
private theorem secpP_not_dvd_2 : ¬ (2 ∣ secpP) := by decide
private theorem secpP_not_dvd_3 : ¬ (3 ∣ secpP) := by decide
private theorem secpP_not_dvd_7 : ¬ (7 ∣ secpP) := by decide
private theorem secpG_onCurve_mod :
    (secpGy * secpGy) % secpP = (secpGx * secpGx * secpGx + 7) % secpP := by decide +kernel
private theorem secpP_gk_bound : 4 * secpP < (secpN - 1) * (secpN - 1) := by decide

private theorem modSub_cast_zmod_pos {a b m r : Nat} (hm : 0 < m) (hrm : r ∣ m) :
    ((modSub a b m : Nat) : ZMod r) = (a : ZMod r) - (b : ZMod r) := by
  unfold modSub
  have h1 : (((a % m + m - b % m) % m : Nat) : ZMod r) =
      ZMod.castHom hrm (ZMod r) (((a % m + m - b % m) % m : Nat) : ZMod m) := by
    simp only [map_natCast]
  rw [h1, ZMod.natCast_mod, map_natCast]
  have hlt : b % m < m := Nat.mod_lt b hm
  have hle : b % m ≤ a % m + m := by omega
  rw [Nat.cast_sub hle, Nat.cast_add, (ZMod.natCast_eq_zero_iff m r).mpr hrm, add_zero,
    mod_cast_zmod hrm, mod_cast_zmod hrm]

private theorem checkedDbl_sound {r : Nat} (hr : Nat.Prime r) [Fact r.Prime] (hrm : r ∣ secpP)
    [NeZero (2 : ZMod r)] [NeZero (3 : ZMod r)] [NeZero (7 : ZMod r)]
    {P Q : Nat × Nat × Nat} (hstep : checkedDbl P = some Q)
    (hP : JacValid (P.1 : ZMod r) (P.2.1 : ZMod r) (P.2.2 : ZMod r)) :
    ∃ hQ : JacValid (Q.1 : ZMod r) (Q.2.1 : ZMod r) (Q.2.2 : ZMod r),
      jacToAffine (Q.1 : ZMod r) (Q.2.1 : ZMod r) (Q.2.2 : ZMod r) hQ =
        jacToAffine (P.1 : ZMod r) (P.2.1 : ZMod r) (P.2.2 : ZMod r) hP +
        jacToAffine (P.1 : ZMod r) (P.2.1 : ZMod r) (P.2.2 : ZMod r) hP := by
  rcases P with ⟨x, y, z⟩
  unfold checkedDbl at hstep
  dsimp only at hstep
  by_cases hz0 : z = 0
  · simp only [hz0, ↓reduceIte] at hstep
    cases hstep
    subst hz0
    refine ⟨by simpa only [Nat.cast_zero] using jacValid_inf, ?_⟩
    simp only [Nat.cast_zero, jacToAffine_zero_z, AffinePt.inf_add]
  · simp only [hz0, ↓reduceIte] at hstep
    by_cases hgcd : (Nat.gcd z secpP ≠ 1 || Nat.gcd y secpP ≠ 1) = true
    · simp only [hgcd] at hstep; cases hstep
    · simp only [hgcd] at hstep
      cases hstep
      have hgz : Nat.gcd z secpP = 1 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_ne_iff] at hgcd
        exact hgcd.1
      have hgy : Nat.gcd y secpP = 1 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_ne_iff] at hgcd
        exact hgcd.2
      have hz_ne : (z : ZMod r) ≠ 0 := gcd_one_ne_zero_zmod hr hrm hgz
      have hy_ne : (y : ZMod r) ≠ 0 := gcd_one_ne_zero_zmod hr hrm hgy
      rcases jacDouble_formula hP hz_ne hy_ne with ⟨_, hQ', heq⟩
      simp only [modSub_cast_zmod_pos secpP_gt_zero hrm, mod_cast_zmod hrm,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      exact ⟨hQ', heq⟩

private theorem secpG_onCurve_zmod {r : Nat} (hrm : r ∣ secpP) :
    ((secpGy : ZMod r)) ^ 2 = ((secpGx : ZMod r)) ^ 3 + 7 := by
  have h : (((secpGy * secpGy) % secpP : Nat) : ZMod r) =
      (((secpGx * secpGx * secpGx + 7) % secpP : Nat) : ZMod r) := by
    rw [secpG_onCurve_mod]
  simp only [mod_cast_zmod hrm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
  linear_combination h

private theorem checkedMaddG_sound {r : Nat} (hr : Nat.Prime r) [Fact r.Prime] (hrm : r ∣ secpP)
    [NeZero (2 : ZMod r)] [NeZero (3 : ZMod r)] [NeZero (7 : ZMod r)]
    {P Q : Nat × Nat × Nat} (hstep : checkedMaddG P = some Q)
    (hP : JacValid (P.1 : ZMod r) (P.2.1 : ZMod r) (P.2.2 : ZMod r)) :
    ∃ hQ : JacValid (Q.1 : ZMod r) (Q.2.1 : ZMod r) (Q.2.2 : ZMod r),
      jacToAffine (Q.1 : ZMod r) (Q.2.1 : ZMod r) (Q.2.2 : ZMod r) hQ =
        jacToAffine (P.1 : ZMod r) (P.2.1 : ZMod r) (P.2.2 : ZMod r) hP +
        AffinePt.pt (secpGx : ZMod r) (secpGy : ZMod r) (secpG_onCurve_zmod hrm) := by
  rcases P with ⟨x, y, z⟩
  unfold checkedMaddG at hstep
  dsimp only at hstep
  by_cases hz0 : z = 0
  · simp only [hz0, ↓reduceIte] at hstep
    cases hstep
    subst hz0
    refine ⟨by simpa only [Nat.cast_one] using jacValid_ofAffine (secpG_onCurve_zmod hrm), ?_⟩
    simp only [Nat.cast_zero, Nat.cast_one, AffinePt.inf_add,
      jacToAffine, one_ne_zero, ↓reduceDIte, one_pow, div_one]
  · simp only [hz0, ↓reduceIte] at hstep
    by_cases hgz : Nat.gcd z secpP = 1
    · simp only [ne_eq, hgz, not_true_eq_false, ↓reduceIte] at hstep
      by_cases hgh : Nat.gcd (modSub (secpGx * (z * z % secpP) % secpP) x secpP) secpP = 1
      · simp only [hgh, not_true_eq_false, ↓reduceIte] at hstep
        cases hstep
        have hz_ne : (z : ZMod r) ≠ 0 := gcd_one_ne_zero_zmod hr hrm hgz
        have hh_ne_raw : ((modSub (secpGx * (z * z % secpP) % secpP) x secpP : Nat) : ZMod r) ≠ 0 :=
          gcd_one_ne_zero_zmod hr hrm hgh
        have hh_ne : (secpGx : ZMod r) * ((z : ZMod r) * z) - (x : ZMod r) ≠ 0 := by
          simpa only [modSub_cast_zmod_pos secpP_gt_zero hrm, mod_cast_zmod hrm, Nat.cast_mul] using
            hh_ne_raw
        rcases jacMixedAdd_formula hP (secpG_onCurve_zmod hrm) hz_ne hh_ne with ⟨_, hQ', heq⟩
        simp only [modSub_cast_zmod_pos secpP_gt_zero hrm, mod_cast_zmod hrm,
          Nat.cast_add, Nat.cast_mul]
        exact ⟨hQ', heq⟩
      · simp only [hgh, not_false_eq_true, ↓reduceIte] at hstep; cases hstep
    · simp only [ne_eq, hgz, not_false_eq_true, ↓reduceIte] at hstep; cases hstep

private theorem checkedMulG_sound {r : Nat} (hr : Nat.Prime r) [Fact r.Prime] (hrm : r ∣ secpP)
    [NeZero (2 : ZMod r)] [NeZero (3 : ZMod r)] [NeZero (7 : ZMod r)]
    (k : Nat) {Q : Nat × Nat × Nat} (hk : checkedMulG k = some Q) :
    ∃ hQ : JacValid (Q.1 : ZMod r) (Q.2.1 : ZMod r) (Q.2.2 : ZMod r),
      jacToAffine (Q.1 : ZMod r) (Q.2.1 : ZMod r) (Q.2.2 : ZMod r) hQ =
        k • AffinePt.pt (secpGx : ZMod r) (secpGy : ZMod r) (secpG_onCurve_zmod hrm) := by
  induction k using Nat.strong_induction_on generalizing Q with
  | ind k ih =>
    unfold checkedMulG at hk
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte] at hk
      subst hk0
      cases hk
      refine ⟨by simpa only [Nat.cast_zero] using jacValid_inf, ?_⟩
      simp only [Nat.cast_zero, jacToAffine_zero_z, zero_nsmul, AffinePt.zero_eq_inf]
    · simp only [hk0, ↓reduceIte] at hk
      have hlt : k / 2 < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk0) (by decide)
      cases hhalf : checkedMulG (k / 2) with
      | none => simp only [hhalf] at hk; cases hk
      | some half =>
        simp only [hhalf] at hk
        rcases ih (k / 2) hlt hhalf with ⟨hhalf_v, hhalf_eq⟩
        cases hdbl : checkedDbl half with
        | none => simp only [hdbl] at hk; cases hk
        | some whole =>
          simp only [hdbl] at hk
          rcases checkedDbl_sound hr hrm hdbl hhalf_v with ⟨hwhole_v, hwhole_eq⟩
          by_cases hpar : k % 2 = 0
          · simp only [hpar, ↓reduceIte] at hk
            cases hk
            refine ⟨hwhole_v, ?_⟩
            rw [hwhole_eq, hhalf_eq, ← add_nsmul]
            congr 1
            omega
          · simp only [hpar, ↓reduceIte] at hk
            rcases checkedMaddG_sound hr hrm hk hwhole_v with ⟨hQ_v, hQ_eq⟩
            refine ⟨hQ_v, ?_⟩
            rw [hQ_eq, hwhole_eq, hhalf_eq, ← add_nsmul, ← succ_nsmul]
            congr 1
            omega

/-- Kernel-checked primality of `Jaune.secp256k1.prime` via Goldwasser-Kilian
using `curveOrder_prime`, `AddCommGroup (AffinePt (ZMod r))`, and the elementary
bound `|AffinePt (ZMod r)| ≤ 2r + 1`. -/
theorem prime_prime : Nat.Prime Jaune.secp256k1.prime := by
  change Nat.Prime secpP
  have hgk : secpP < ((secpN - 3) / 2) * ((secpN - 3) / 2) := by decide
  have hN_ge : 3 ≤ secpN := by decide
  have hN_odd : (secpN - 3) % 2 = 0 := by decide
  refine prime_of_prime_dvd_gt secpP_ge_two (F := (secpN - 3) / 2) hgk ?_
  · intro r hr hrm
    have : Fact r.Prime := ⟨hr⟩
    have hne2 : r ≠ 2 := fun h => secpP_not_dvd_2 (h ▸ hrm)
    have hne3 : r ≠ 3 := fun h => secpP_not_dvd_3 (h ▸ hrm)
    have hne7 : r ≠ 7 := fun h => secpP_not_dvd_7 (h ▸ hrm)
    have : NeZero (2 : ZMod r) := ⟨by
      intro h; have hd := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa only [Nat.cast_ofNat] using h)
      exact hne2 ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 2)).mp hd)⟩
    have : NeZero (3 : ZMod r) := ⟨by
      intro h; have hd := (ZMod.natCast_eq_zero_iff 3 r).mp (by simpa only [Nat.cast_ofNat] using h)
      exact hne3 ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 3)).mp hd)⟩
    have : NeZero (7 : ZMod r) := ⟨by
      intro h; have hd := (ZMod.natCast_eq_zero_iff 7 r).mp (by simpa only [Nat.cast_ofNat] using h)
      exact hne7 ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 7)).mp hd)⟩
    have hw := checkOrderWitness_true
    unfold checkOrderWitness at hw
    cases hres : checkedMulG (secpN - 1) with
    | none => rw [hres] at hw; cases hw
    | some P =>
      rcases P with ⟨x, y, z⟩
      rw [hres] at hw
      simp only [Bool.and_eq_true, beq_iff_eq] at hw
      rcases hw with ⟨⟨hgz, hxmod⟩, hymod⟩
      rcases checkedMulG_sound hr hrm (secpN - 1) hres with ⟨hP_v, hP_eq⟩
      have hz_ne : (z : ZMod r) ≠ 0 := gcd_one_ne_zero_zmod hr hrm hgz
      set Gr : AffinePt (ZMod r) :=
        AffinePt.pt (secpGx : ZMod r) (secpGy : ZMod r) (secpG_onCurve_zmod hrm)
      have hP_negG : jacToAffine (x : ZMod r) (y : ZMod r) (z : ZMod r) hP_v = -Gr := by
        simp only [jacToAffine, hz_ne, ↓reduceDIte, Gr, AffinePt.neg_pt, AffinePt.pt_inj]
        have hx_z : (x : ZMod r) = (secpGx : ZMod r) * (z : ZMod r) ^ 2 := by
          have := congrArg (fun t : Nat => (t : ZMod r)) hxmod
          simp only [mod_cast_zmod hrm, Nat.cast_mul] at this
          linear_combination this
        have hy_z : (y : ZMod r) = -(secpGy : ZMod r) * (z : ZMod r) ^ 3 := by
          have := congrArg (fun t : Nat => (t : ZMod r)) hymod
          simp only [mod_cast_zmod hrm, Nat.cast_add, Nat.cast_mul, Nat.cast_zero] at this
          linear_combination this
        constructor
        · rw [hx_z]; field_simp [hz_ne]
        · rw [hy_z]; field_simp [hz_ne]
      have hnG : secpN • Gr = 0 := by
        have hpos : 1 ≤ secpN := by decide
        have hsplit : secpN = (secpN - 1) + 1 := by omega
        calc secpN • Gr = ((secpN - 1) + 1) • Gr := by conv_lhs => rw [hsplit]
          _ = (secpN - 1) • Gr + Gr := by rw [add_nsmul, one_nsmul]
          _ = -Gr + Gr := by rw [← hP_eq, hP_negG]
          _ = 0 := by rw [add_comm, AffinePt.add_neg_cancel]
      have hGr_ne : Gr ≠ 0 := by
        intro h; simp only [Gr, AffinePt.zero_eq_inf] at h; cases h
      have hord_dvd : addOrderOf Gr ∣ secpN := addOrderOf_dvd_of_nsmul_eq_zero hnG
      have hord_ne1 : addOrderOf Gr ≠ 1 := by
        intro h1
        have : 1 • Gr = 0 := by rw [← h1]; exact addOrderOf_nsmul_eq_zero Gr
        rw [one_nsmul] at this
        exact hGr_ne this
      have hord_eq : addOrderOf Gr = secpN :=
        (curveOrder_prime.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
      have hdvd_card : secpN ∣ Fintype.card (AffinePt (ZMod r)) := by
        rw [← hord_eq]
        exact addOrderOf_dvd_card
      have hcard_pos : 0 < Fintype.card (AffinePt (ZMod r)) :=
        Fintype.card_pos_iff.mpr ⟨0⟩
      have hle_card : secpN ≤ Fintype.card (AffinePt (ZMod r)) :=
        Nat.le_of_dvd hcard_pos hdvd_card
      have hcard_le : Fintype.card (AffinePt (ZMod r)) ≤ 2 * r + 1 := by
        simpa only [ZMod.card] using AffinePt.card_le_two_mul_add_one (K := ZMod r)
      omega

instance : Fact (Nat.Prime Jaune.secp256k1.prime) := ⟨prime_prime⟩

instance : NeZero (2 : ZMod secp256k1.prime) := ⟨by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff 2 secp256k1.prime).mp
    (by simpa only [Nat.cast_ofNat] using h)
  exact absurd (Nat.le_of_dvd (by decide) hd) (by decide)⟩

instance : NeZero (3 : ZMod secp256k1.prime) := ⟨by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff 3 secp256k1.prime).mp
    (by simpa only [Nat.cast_ofNat] using h)
  exact absurd (Nat.le_of_dvd (by decide) hd) (by decide)⟩

instance : NeZero (7 : ZMod secp256k1.prime) := ⟨by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff 7 secp256k1.prime).mp
    (by simpa only [Nat.cast_ofNat] using h)
  exact absurd (Nat.le_of_dvd (by decide) hd) (by decide)⟩

/-! ### 3. Exact bridge to `Jaune.EllipticCurve.Jacobian` on `secp256k1` -/

abbrev Fp := ZMod secp256k1.prime
abbrev SecpPt := AffinePt Fp

/-- Map `Jaune.secp256k1.CoordinateField` into `ZMod secp256k1.prime`. -/
def toFp (x : secp256k1.CoordinateField) : Fp := (x.val : Fp)

/-- Canonical `FieldElement` representative (`val < prime`). -/
def FeCanon (x : secp256k1.CoordinateField) : Prop := x.val < secp256k1.prime

/-- Canonical Jacobian point (all three coordinates `< prime`). -/
def PtCanon (p : EllipticCurve.Jacobian.Point secp256k1.CoordinateField) : Prop :=
  FeCanon p.x ∧ FeCanon p.y ∧ FeCanon p.z

theorem toFp_eq_iff {a b : secp256k1.CoordinateField} (ha : FeCanon a) (hb : FeCanon b) :
    toFp a = toFp b ↔ a = b := by
  constructor
  · intro h
    have hval := congrArg ZMod.val h
    simp only [toFp, ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
    cases a; cases b; simp only at hval; subst hval; rfl
  · intro h; subst h; rfl

theorem feCanon_ofNat (n : Nat) : FeCanon (FieldElement.ofNat n : secp256k1.CoordinateField) :=
  Nat.mod_lt n secpP_gt_zero

theorem feCanon_add (a b : secp256k1.CoordinateField) : FeCanon (a + b) :=
  Nat.mod_lt _ secpP_gt_zero

theorem feCanon_sub (a b : secp256k1.CoordinateField) : FeCanon (a - b) := by
  change Int.natAbs ((Int.ofNat a.val - Int.ofNat b.val) % (secp256k1.prime : Int)) < secp256k1.prime
  have hp : (0 : Int) < secp256k1.prime := Int.natCast_pos.mpr secpP_gt_zero
  have hlt := Int.emod_lt_of_pos (Int.ofNat a.val - Int.ofNat b.val) hp
  have hnn := Int.emod_nonneg (Int.ofNat a.val - Int.ofNat b.val) (ne_of_gt hp)
  omega

theorem feCanon_mul (a b : secp256k1.CoordinateField) : FeCanon (a * b) :=
  Nat.mod_lt _ secpP_gt_zero

theorem toFp_ofNat (n : Nat) :
    toFp (FieldElement.ofNat n : secp256k1.CoordinateField) = (n : Fp) := by
  simp only [toFp, FieldElement.ofNat, ZMod.natCast_mod]

theorem toFp_zero : toFp (0 : secp256k1.CoordinateField) = 0 := by
  change toFp (FieldElement.ofNat 0 : secp256k1.CoordinateField) = 0
  simp only [toFp_ofNat, Nat.cast_zero]

theorem toFp_two : toFp (2 : secp256k1.CoordinateField) = 2 := by
  change toFp (FieldElement.ofNat 2 : secp256k1.CoordinateField) = 2
  simp only [toFp_ofNat, Nat.cast_ofNat]

theorem toFp_three : toFp (3 : secp256k1.CoordinateField) = 3 := by
  change toFp (FieldElement.ofNat 3 : secp256k1.CoordinateField) = 3
  simp only [toFp_ofNat, Nat.cast_ofNat]

theorem toFp_add (a b : secp256k1.CoordinateField) : toFp (a + b) = toFp a + toFp b := by
  change (((a.val + b.val) % secp256k1.prime : Nat) : Fp) = (a.val : Fp) + (b.val : Fp)
  simp only [ZMod.natCast_mod, Nat.cast_add]

theorem toFp_mul (a b : secp256k1.CoordinateField) : toFp (a * b) = toFp a * toFp b := by
  change (((a.val * b.val) % secp256k1.prime : Nat) : Fp) = (a.val : Fp) * (b.val : Fp)
  simp only [ZMod.natCast_mod, Nat.cast_mul]

theorem toFp_sub (a b : secp256k1.CoordinateField) : toFp (a - b) = toFp a - toFp b := by
  change ((Int.natAbs ((Int.ofNat a.val - Int.ofNat b.val) % (secp256k1.prime : Int)) : Nat) : Fp) =
    (a.val : Fp) - (b.val : Fp)
  have hp : (0 : Int) < secp256k1.prime := Int.natCast_pos.mpr secpP_gt_zero
  have hnn : 0 ≤ (Int.ofNat a.val - Int.ofNat b.val) % (secp256k1.prime : Int) :=
    Int.emod_nonneg _ (ne_of_gt hp)
  have hcast :
      ((Int.natAbs ((Int.ofNat a.val - Int.ofNat b.val) % (secp256k1.prime : Int)) : Nat) : Fp) =
      (((Int.ofNat a.val - Int.ofNat b.val) % (secp256k1.prime : Int) : Int) : Fp) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnn]
  rw [hcast, ZMod.intCast_mod, Int.cast_sub]
  simp only [Int.ofNat_eq_natCast, Int.cast_natCast]

/-- Validity of a Jaune Jacobian point over `secp256k1.CoordinateField`. -/
def JauneJacValid (p : EllipticCurve.Jacobian.Point secp256k1.CoordinateField) : Prop :=
  PtCanon p ∧ JacValid (toFp p.x) (toFp p.y) (toFp p.z)

/-- Decode a valid Jaune Jacobian point to `SecpPt`. -/
def jauneJacToAffine (p : EllipticCurve.Jacobian.Point secp256k1.CoordinateField)
    (h : JauneJacValid p) : SecpPt :=
  jacToAffine (toFp p.x) (toFp p.y) (toFp p.z) h.2

/-- Validity of a Jaune affine point (`⟨0, 0⟩` represents infinity, otherwise on `y² = x³ + 7`). -/
def JauneAffValid (q : secp256k1.Point) : Prop :=
  FeCanon q.x ∧ FeCanon q.y ∧
  ((q.x = 0 ∧ q.y = 0) ∨ (toFp q.y) ^ 2 = (toFp q.x) ^ 3 + 7)

/-- Decode a valid Jaune affine point to `SecpPt`. -/
def jauneAffToAffine (q : secp256k1.Point) (h : JauneAffValid q) : SecpPt :=
  if h0 : q.x = 0 ∧ q.y = 0 then .inf
  else .pt (toFp q.x) (toFp q.y) (h.2.2.resolve_left h0)

theorem jauneJacValid_infinity :
    JauneJacValid (EllipticCurve.Jacobian.infinity : EllipticCurve.Jacobian.Point secp256k1.CoordinateField) := by
  refine ⟨⟨feCanon_ofNat 0, feCanon_ofNat 0, feCanon_ofNat 0⟩, ?_⟩
  simp only [EllipticCurve.Jacobian.infinity, toFp_zero, jacValid_inf]

theorem jauneJacToAffine_infinity :
    jauneJacToAffine EllipticCurve.Jacobian.infinity jauneJacValid_infinity = 0 := by
  simp only [jauneJacToAffine, EllipticCurve.Jacobian.infinity, toFp_zero, jacToAffine_zero_z,
    AffinePt.zero_eq_inf]

theorem jaune_canonicalize_sound {p : EllipticCurve.Jacobian.Point secp256k1.CoordinateField}
    (hp : JauneJacValid p) :
    ∃ hq : JauneJacValid (EllipticCurve.Jacobian.canonicalize p),
      jauneJacToAffine (EllipticCurve.Jacobian.canonicalize p) hq = jauneJacToAffine p hp := by
  unfold EllipticCurve.Jacobian.canonicalize EllipticCurve.Jacobian.isInfinity
  by_cases hz : p.z = 0
  · simp only [decide_eq_true hz, ↓reduceIte]
    refine ⟨jauneJacValid_infinity, ?_⟩
    rw [jauneJacToAffine_infinity]
    simp only [jauneJacToAffine, hz, toFp_zero, jacToAffine_zero_z, AffinePt.zero_eq_inf]
  · simp only [decide_eq_false hz, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hp, trivial⟩

theorem jaune_ofAffine_sound {q : secp256k1.Point} (hq : JauneAffValid q) :
    ∃ hJ : JauneJacValid (EllipticCurve.Jacobian.ofAffine q),
      jauneJacToAffine (EllipticCurve.Jacobian.ofAffine q) hJ = jauneAffToAffine q hq := by
  unfold EllipticCurve.Jacobian.ofAffine jauneAffToAffine
  split_ifs with h0
  · exact ⟨jauneJacValid_infinity, jauneJacToAffine_infinity⟩
  · have hcurve : (toFp q.y) ^ 2 = (toFp q.x) ^ 3 + 7 := hq.2.2.resolve_left h0
    have h1 : toFp ((3 : secp256k1.CoordinateField) - 2) = 1 := by
      rw [toFp_sub, toFp_three, toFp_two]; ring
    have hJ : JauneJacValid ⟨q.x, q.y, 3 - 2⟩ := by
      refine ⟨⟨hq.1, hq.2.1, feCanon_sub 3 2⟩, ?_⟩
      dsimp only; rw [h1]; exact jacValid_ofAffine hcurve
    refine ⟨hJ, ?_⟩
    simp only [jauneJacToAffine, jacToAffine, h1, one_ne_zero, ↓reduceDIte, one_pow, div_one]

/-- Exceptional-case-complete soundness of `Jaune.EllipticCurve.Jacobian.double`
(`dbl-2009-l`), covering `Z = 0`, `Y = 0`, and generic doubling. -/
theorem jaune_double_sound {p : EllipticCurve.Jacobian.Point secp256k1.CoordinateField}
    (hp : JauneJacValid p) :
    ∃ hq : JauneJacValid (EllipticCurve.Jacobian.double p),
      jauneJacToAffine (EllipticCurve.Jacobian.double p) hq =
        jauneJacToAffine p hp + jauneJacToAffine p hp := by
  unfold EllipticCurve.Jacobian.double EllipticCurve.Jacobian.isInfinity
  by_cases hz : p.z = 0
  · simp only [decide_eq_true hz, Bool.true_or, ↓reduceIte]
    refine ⟨jauneJacValid_infinity, ?_⟩
    rw [jauneJacToAffine_infinity]
    simp only [jauneJacToAffine, hz, toFp_zero, jacToAffine_zero_z, AffinePt.inf_add,
      AffinePt.zero_eq_inf]
  · by_cases hy : p.y = 0
    · simp only [decide_eq_false hz, decide_eq_true hy, Bool.false_or, ↓reduceIte]
      refine ⟨jauneJacValid_infinity, ?_⟩
      rw [jauneJacToAffine_infinity]
      have hz_fp : toFp p.z ≠ 0 := by
        intro h0; exact hz ((toFp_eq_iff hp.1.2.2 (feCanon_ofNat 0)).mp (h0.trans toFp_zero.symm))
      have hy_fp : toFp p.y = 0 := by rw [hy, toFp_zero]
      simp only [jauneJacToAffine, jacToAffine, hz_fp, ↓reduceDIte, hy_fp, zero_div]
      change AffinePt.inf = AffinePt.add (.pt _ 0 _) (.pt _ 0 _)
      simp only [AffinePt.add, ↓reduceDIte, neg_zero]
    · simp only [decide_eq_false hz, decide_eq_false hy, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hz_fp : toFp p.z ≠ 0 := by
        intro h0; exact hz ((toFp_eq_iff hp.1.2.2 (feCanon_ofNat 0)).mp (h0.trans toFp_zero.symm))
      have hy_fp : toFp p.y ≠ 0 := by
        intro h0; exact hy ((toFp_eq_iff hp.1.2.1 (feCanon_ofNat 0)).mp (h0.trans toFp_zero.symm))
      rcases jacDouble_formula hp.2 hz_fp hy_fp with ⟨_, hvalid, heq⟩
      have hcanon : PtCanon
          ⟨(3 * (p.x * p.x)) * (3 * (p.x * p.x)) -
              (((p.x + p.y * p.y) * (p.x + p.y * p.y) - p.x * p.x - p.y * p.y * (p.y * p.y)) +
                ((p.x + p.y * p.y) * (p.x + p.y * p.y) - p.x * p.x - p.y * p.y * (p.y * p.y))) -
              (((p.x + p.y * p.y) * (p.x + p.y * p.y) - p.x * p.x - p.y * p.y * (p.y * p.y)) +
                ((p.x + p.y * p.y) * (p.x + p.y * p.y) - p.x * p.x - p.y * p.y * (p.y * p.y))),
            (3 * (p.x * p.x)) *
              ((((p.x + p.y * p.y) * (p.x + p.y * p.y) - p.x * p.x - p.y * p.y * (p.y * p.y)) +
                  ((p.x + p.y * p.y) * (p.x + p.y * p.y) - p.x * p.x - p.y * p.y * (p.y * p.y))) -
                ((3 * (p.x * p.x)) * (3 * (p.x * p.x)) -
                  (((p.x + p.y * p.y) * (p.x + p.y * p.y) - p.x * p.x - p.y * p.y * (p.y * p.y)) +
                    ((p.x + p.y * p.y) * (p.x + p.y * p.y) - p.x * p.x - p.y * p.y * (p.y * p.y))) -
                  (((p.x + p.y * p.y) * (p.x + p.y * p.y) - p.x * p.x - p.y * p.y * (p.y * p.y)) +
                    ((p.x + p.y * p.y) * (p.x + p.y * p.y) - p.x * p.x - p.y * p.y * (p.y * p.y))))) -
              (((p.y * p.y * (p.y * p.y) + p.y * p.y * (p.y * p.y)) +
                  (p.y * p.y * (p.y * p.y) + p.y * p.y * (p.y * p.y))) +
                ((p.y * p.y * (p.y * p.y) + p.y * p.y * (p.y * p.y)) +
                  (p.y * p.y * (p.y * p.y) + p.y * p.y * (p.y * p.y)))),
            (p.y + p.y) * p.z⟩ :=
        ⟨feCanon_sub _ _, feCanon_sub _ _, feCanon_mul _ _⟩
      have hJ : JauneJacValid _ := ⟨hcanon, by
        simpa only [toFp_add, toFp_sub, toFp_mul, toFp_three] using hvalid⟩
      refine ⟨hJ, ?_⟩
      simp only [jauneJacToAffine, toFp_add, toFp_sub, toFp_mul, toFp_three] at heq ⊢
      exact heq

/-- Exceptional-case-complete soundness of `Jaune.EllipticCurve.Jacobian.mixedAdd`
(`madd-2007-bl`), covering `P = ∞`, `Q = ∞`, `P = Q`, `P = -Q`, and generic addition. -/
theorem jaune_mixedAdd_sound {p : EllipticCurve.Jacobian.Point secp256k1.CoordinateField}
    {q : secp256k1.Point} (hp : JauneJacValid p) (hq : JauneAffValid q) :
    ∃ hr : JauneJacValid (EllipticCurve.Jacobian.mixedAdd p q),
      jauneJacToAffine (EllipticCurve.Jacobian.mixedAdd p q) hr =
        jauneJacToAffine p hp + jauneAffToAffine q hq := by
  unfold EllipticCurve.Jacobian.mixedAdd EllipticCurve.Jacobian.isInfinity
  by_cases hz : p.z = 0
  · simp only [decide_eq_true hz, ↓reduceIte]
    rcases jaune_ofAffine_sound hq with ⟨hJ, heq⟩
    refine ⟨hJ, ?_⟩
    rw [heq]
    simp only [jauneJacToAffine, hz, toFp_zero, jacToAffine_zero_z, AffinePt.inf_add]
  · simp only [decide_eq_false hz, Bool.false_eq_true, ↓reduceIte]
    by_cases hq0 : q.x = 0 ∧ q.y = 0
    · simp only [hq0, and_self, ↓reduceIte]
      rcases jaune_canonicalize_sound hp with ⟨hJ, heq⟩
      refine ⟨hJ, ?_⟩
      rw [heq]
      simp only [jauneAffToAffine, hq0, and_self, ↓reduceDIte, AffinePt.add_inf]
    · simp only [hq0, ↓reduceIte]
      have hq_curve : (toFp q.y) ^ 2 = (toFp q.x) ^ 3 + 7 := hq.2.2.resolve_left hq0
      have hz_fp : toFp p.z ≠ 0 := by
        intro h0; exact hz ((toFp_eq_iff hp.1.2.2 (feCanon_ofNat 0)).mp (h0.trans toFp_zero.symm))
      by_cases hxu : p.x = q.x * (p.z * p.z)
      · simp only [hxu, ↓reduceIte]
        have hx_fp : toFp p.x / toFp p.z ^ 2 = toFp q.x := by
          have := congrArg toFp hxu
          rw [toFp_mul, toFp_mul] at this
          field_simp [hz_fp]; linear_combination this
        by_cases hys : p.y = q.y * p.z * (p.z * p.z)
        · simp only [hys, ↓reduceIte]
          have hy_fp : toFp p.y / toFp p.z ^ 3 = toFp q.y := by
            have := congrArg toFp hys
            rw [toFp_mul, toFp_mul, toFp_mul] at this
            field_simp [hz_fp]; linear_combination this
          have hpq_eq : jauneJacToAffine p hp = jauneAffToAffine q hq := by
            simp only [jauneJacToAffine, jacToAffine, hz_fp, ↓reduceDIte,
              jauneAffToAffine, hq0, AffinePt.pt_inj]
            exact ⟨hx_fp, hy_fp⟩
          rcases jaune_double_sound hp with ⟨hJ, heq⟩
          refine ⟨hJ, ?_⟩
          rw [heq, hpq_eq]
        · simp only [hys, ↓reduceIte]
          refine ⟨jauneJacValid_infinity, ?_⟩
          rw [jauneJacToAffine_infinity]
          have hy_ne : toFp p.y / toFp p.z ^ 3 ≠ toFp q.y := by
            intro heq
            apply hys
            apply (toFp_eq_iff hp.1.2.1 (feCanon_mul _ _)).mp
            rw [toFp_mul, toFp_mul, toFp_mul]
            field_simp [hz_fp] at heq
            linear_combination heq
          have hp_curve : (toFp p.y / toFp p.z ^ 3) ^ 2 = (toFp p.x / toFp p.z ^ 2) ^ 3 + 7 := by
            field_simp [hz_fp]; linear_combination hp.2.resolve_left hz_fp
          have hy_neg : toFp p.y / toFp p.z ^ 3 = -toFp q.y :=
            (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hp_curve, hx_fp, hq_curve])).resolve_left hy_ne
          have hneg_eq : jauneJacToAffine p hp = -jauneAffToAffine q hq := by
            simp only [jauneJacToAffine, jacToAffine, hz_fp, ↓reduceDIte,
              jauneAffToAffine, hq0, AffinePt.neg_pt, AffinePt.pt_inj]
            exact ⟨hx_fp, hy_neg⟩
          rw [hneg_eq, add_comm, AffinePt.add_neg_cancel]
      · simp only [hxu, ↓reduceIte]
        have hh_ne : toFp q.x * (toFp p.z * toFp p.z) - toFp p.x ≠ 0 := by
          intro h0
          apply hxu
          apply (toFp_eq_iff hp.1.1 (feCanon_mul _ _)).mp
          rw [toFp_mul, toFp_mul]
          linear_combination -h0
        rcases jacMixedAdd_formula hp.2 hq_curve hz_fp hh_ne with ⟨_, hvalid, heq⟩
        refine ⟨⟨⟨feCanon_sub _ _, feCanon_sub _ _, feCanon_sub _ _⟩, ?_⟩, ?_⟩
        · simpa only [toFp_add, toFp_sub, toFp_mul] using hvalid
        · simp only [jauneJacToAffine, jauneAffToAffine, hq0, ↓reduceDIte,
            toFp_add, toFp_sub, toFp_mul] at heq ⊢
          exact heq

private theorem mulLoop_step_sound {q : secp256k1.Point} (hq : JauneAffValid q)
    (k' : Nat) (res : EllipticCurve.Jacobian.Point secp256k1.CoordinateField × Bool)
    (hih : res.2 = false →
      ∃ hr : JauneJacValid res.1, jauneJacToAffine res.1 hr = (k'.succ / 2) • jauneAffToAffine q hq) :
    let step := match res with
      | (half, needsAffine) =>
        if needsAffine then (EllipticCurve.Jacobian.infinity, true)
        else if !EllipticCurve.Jacobian.isInfinity half && decide (half.y = 0) then
          (EllipticCurve.Jacobian.infinity, true)
        else
          let whole := EllipticCurve.Jacobian.double half
          (if k'.succ % 2 = 0 then whole else EllipticCurve.Jacobian.mixedAdd whole q, false)
    step.2 = false →
      ∃ hr : JauneJacValid step.1,
        jauneJacToAffine step.1 hr = (k' + 1) • jauneAffToAffine q hq := by
  rcases res with ⟨half, needsAffine⟩
  dsimp only
  intro hflag
  cases needsAffine with
  | true => simp only [↓reduceIte] at hflag; cases hflag
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hflag ⊢
    cases hy0 : (!EllipticCurve.Jacobian.isInfinity half && decide (half.y = 0)) with
    | true => simp only [hy0, ↓reduceIte] at hflag; cases hflag
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hih rfl with ⟨hhalf_v, hhalf_eq⟩
      dsimp only at hhalf_v hhalf_eq
      rcases jaune_double_sound hhalf_v with ⟨hwhole_v, hwhole_eq⟩
      by_cases hpar : k'.succ % 2 = 0
      · simp only [hpar, ↓reduceIte]
        refine ⟨hwhole_v, ?_⟩
        rw [hwhole_eq, hhalf_eq, ← add_nsmul]
        congr 1; omega
      · simp only [hpar, ↓reduceIte]
        rcases jaune_mixedAdd_sound hwhole_v hq with ⟨hres_v, hres_eq⟩
        refine ⟨hres_v, ?_⟩
        rw [hres_eq, hwhole_eq, hhalf_eq, ← add_nsmul, ← succ_nsmul]
        congr 1; omega

/-- Soundness of `Jaune.EllipticCurve.Jacobian.mulLoop` whenever the Jacobian path
stays off the toy-curve `Y = 0` fallback (`needsAffine = false`). -/
theorem jaune_mulLoop_sound {q : secp256k1.Point} (hq : JauneAffValid q) :
    ∀ k : Nat, (EllipticCurve.Jacobian.mulLoop q k).2 = false →
      ∃ hr : JauneJacValid (EllipticCurve.Jacobian.mulLoop q k).1,
        jauneJacToAffine (EllipticCurve.Jacobian.mulLoop q k).1 hr =
          k • jauneAffToAffine q hq := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hflag
    cases k with
    | zero =>
      simp only [EllipticCurve.Jacobian.mulLoop, zero_nsmul]
      exact ⟨jauneJacValid_infinity, jauneJacToAffine_infinity⟩
    | succ k' =>
      unfold EllipticCurve.Jacobian.mulLoop at hflag ⊢
      have hlt : k'.succ / 2 < k' + 1 := Nat.div_lt_self (Nat.succ_pos k') (by decide)
      exact mulLoop_step_sound hq k' (EllipticCurve.Jacobian.mulLoop q (k'.succ / 2))
        (ih (k'.succ / 2) hlt) hflag

/-! ### 4. Generator validity and `secp256k1.curveOrder • G = 0` -/

theorem generator_valid : JauneAffValid secp256k1.generator := by
  refine ⟨feCanon_ofNat _, feCanon_ofNat _, Or.inr ?_⟩
  simp only [secp256k1.generator, toFp_ofNat]
  exact secpG_onCurve_zmod (dvd_refl secp256k1.prime)

/-- Decoded secp256k1 generator point in `AffinePt (ZMod secp256k1.prime)`. -/
def generatorAffine : SecpPt := jauneAffToAffine secp256k1.generator generator_valid

/-- Kernel-checked `Jaune.EllipticCurve.Jacobian.mulLoop` on `secp256k1.generator`
at `secp256k1.curveOrder` returns canonical infinity with `needsAffine = false`. -/
theorem jaune_mulLoop_generator_order :
    EllipticCurve.Jacobian.mulLoop secp256k1.generator secp256k1.curveOrder =
      (EllipticCurve.Jacobian.infinity, false) := by
  decide +kernel

/-- Exact generator order theorem: `secp256k1.curveOrder • generatorAffine = 0`
in `AffinePt (ZMod secp256k1.prime)`. -/
theorem generator_order_eq : secp256k1.curveOrder • generatorAffine = 0 := by
  have hflag : (EllipticCurve.Jacobian.mulLoop secp256k1.generator secp256k1.curveOrder).2 = false := by
    rw [jaune_mulLoop_generator_order]
  rcases jaune_mulLoop_sound generator_valid secp256k1.curveOrder hflag with ⟨hr, heq⟩
  unfold generatorAffine
  rw [← heq]
  simp only [jaune_mulLoop_generator_order, jauneJacToAffine, EllipticCurve.Jacobian.infinity,
    toFp_zero, jacToAffine_zero_z, AffinePt.zero_eq_inf]

theorem generator_ne_zero : generatorAffine ≠ 0 := by
  unfold generatorAffine jauneAffToAffine
  have hne : ¬ (secp256k1.generator.x = 0 ∧ secp256k1.generator.y = 0) := by decide
  simp only [hne, ↓reduceDIte]
  intro h; cases h

theorem generator_addOrderOf : addOrderOf generatorAffine = secp256k1.curveOrder := by
  have hdvd : addOrderOf generatorAffine ∣ secp256k1.curveOrder :=
    addOrderOf_dvd_of_nsmul_eq_zero generator_order_eq
  have hne1 : addOrderOf generatorAffine ≠ 1 := by
    intro h1
    have : 1 • generatorAffine = 0 := by rw [← h1]; exact addOrderOf_nsmul_eq_zero _
    rw [one_nsmul] at this
    exact generator_ne_zero this
  exact (curveOrder_prime.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1

end Blanc.Chain.Secp256k1
