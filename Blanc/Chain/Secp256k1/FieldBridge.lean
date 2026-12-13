import Blanc.Chain.FieldInverse
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.OrderOfElement

/-! # Reading Jaune field operations in ZMod

A raw coordinate need not be reduced. We require canonical inputs at the
operations that rely on the representative, and at the passage back to
structural equality. -/

namespace Blanc.Chain.Secp256k1

open Jaune

variable {p : Nat}

/-- The residue represented by a Jaune field word. -/
def toZMod (x : FieldElement p) : ZMod p := x.val

theorem eq_of_toZMod_eq {x y : FieldElement p} (hx : x.val < p) (hy : y.val < p)
    (h : toZMod x = toZMod y) : x = y := by
  have e := congrArg ZMod.val h
  unfold toZMod at e
  rw [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at e
  exact congrArg FieldElement.mk e

private theorem emod_bound (hp : 0 < p) (a : ℤ) : (a % p).natAbs < p := by
  have := Int.emod_nonneg a (by omega : (p : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < p)
  omega

private theorem pow_val (hp : 0 < p) (x : FieldElement p) (e : Nat) :
    (x ^ e).val = x.val ^ e % p := by
  change Jaune.Nat.powMod x.val e p = _
  rw [Jaune.Nat.powMod_eq]
  split
  · have : p = 1 := by omega
    subst p
    rw [Nat.mod_one]
  · rfl

theorem ofNat_lt (hp : 0 < p) (n : Nat) : (FieldElement.ofNat n : FieldElement p).val < p :=
  Nat.mod_lt n hp

theorem add_lt (hp : 0 < p) (x y : FieldElement p) : (x + y).val < p :=
  Nat.mod_lt (x.val + y.val) hp

theorem sub_lt (hp : 0 < p) (x y : FieldElement p) : (x - y).val < p :=
  emod_bound hp ((x.val : ℤ) - y.val)

theorem mul_lt (hp : 0 < p) (x y : FieldElement p) : (x * y).val < p :=
  Nat.mod_lt (x.val * y.val) hp

theorem neg_lt (hp : 0 < p) (x : FieldElement p) : (-x).val < p :=
  ofNat_lt hp (p - x.val)

theorem pow_lt (hp : 0 < p) (x : FieldElement p) (e : Nat) : (x ^ e).val < p := by
  rw [pow_val hp]
  exact Nat.mod_lt _ hp

theorem inv_lt (hp : 0 < p) (x : FieldElement p) : x⁻¹.val < p :=
  emod_bound hp (extendedEuclidean x.val p).1

theorem toZMod_ofNat (n : Nat) : toZMod (FieldElement.ofNat n : FieldElement p) = n :=
  ZMod.natCast_mod n p

theorem toZMod_add (x y : FieldElement p) : toZMod (x + y) = toZMod x + toZMod y := by
  change (((x.val + y.val) % p : Nat) : ZMod p) = _
  rw [ZMod.natCast_mod, Nat.cast_add]
  rfl

theorem toZMod_sub (hp : 0 < p) (x y : FieldElement p) :
    toZMod (x - y) = toZMod x - toZMod y := by
  change (((((x.val : ℤ) - y.val) % p).natAbs : Nat) : ZMod p) = _
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Int.emod_nonneg _ (by omega)),
    ZMod.intCast_mod, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  rfl

theorem toZMod_mul (x y : FieldElement p) : toZMod (x * y) = toZMod x * toZMod y := by
  change (((x.val * y.val) % p : Nat) : ZMod p) = _
  rw [ZMod.natCast_mod, Nat.cast_mul]
  rfl

theorem toZMod_neg (x : FieldElement p) (hx : x.val < p) : toZMod (-x) = -toZMod x := by
  change toZMod (FieldElement.ofNat (p - x.val) : FieldElement p) = _
  rw [toZMod_ofNat, Nat.cast_sub hx.le, ZMod.natCast_self, zero_sub]
  rfl

theorem toZMod_pow (hp : 0 < p) (x : FieldElement p) (e : Nat) :
    toZMod (x ^ e) = toZMod x ^ e := by
  unfold toZMod
  rw [pow_val hp, ZMod.natCast_mod, Nat.cast_pow]

/-- Include the zero case, where Jaune's first Bézout coefficient is zero. -/
theorem toZMod_inv [hp : Fact p.Prime] (x : FieldElement p) (hx : x.val < p) :
    toZMod x⁻¹ = (toZMod x)⁻¹ := by
  by_cases h : x.val = 0
  · change ((((extendedEuclidean x.val p).1 % (p : ℤ)).natAbs : Nat) : ZMod p) =
      (x.val : ZMod p)⁻¹
    rw [h, extendedEuclidean.eq_1, dite_eq_right (by omega : ¬ 0 > 0)]
    change (((0 % (p : ℤ)).natAbs : Nat) : ZMod p) = _
    rw [Int.zero_emod, Int.natAbs_zero, Nat.cast_zero, ZMod.inv_zero]
  · have e : (FieldElement.ofNat x.val : FieldElement p) = x :=
      congrArg FieldElement.mk (Nat.mod_eq_of_lt hx)
    have unit := hp.out.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h) hx)
    have hi := fieldElement_inv_ofNat hp.out.pos x.val unit.symm
    rw [e] at hi
    exact hi

private theorem pow_prime [hp : Fact p.Prime] (x : ZMod p) : x ^ p = x := by
  by_cases h : x = 0
  · rw [h, zero_pow hp.out.ne_zero]
  have hu : (Units.mk0 x h) ^ Fintype.card (ZMod p)ˣ = 1 := pow_card_eq_one
  rw [Fintype.card_units, ZMod.card] at hu
  have he := congrArg (fun u : (ZMod p)ˣ => u.val) hu
  change ((Units.mk0 x h ^ (p - 1) : (ZMod p)ˣ) : ZMod p) = ((1 : (ZMod p)ˣ) : ZMod p) at he
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at he
  calc
    x ^ p = x ^ (p - 1 + 1) := congrArg (fun n : Nat => x ^ n) (Nat.sub_add_cancel hp.out.pos).symm
    _ = x := by rw [pow_succ, he, one_mul]

open Jaune.secp256k1

/-- The exponent chosen by Jaune yields a square root of every canonical square. -/
theorem sqrt_of_square [hp : Fact prime.Prime] (x : CoordinateField) (hx : x.val < prime)
    (y : ZMod prime) (hsq : toZMod x = y ^ 2) :
    sqrt x = some (x ^ sqrtExp) := by
  have h : (x ^ sqrtExp) * (x ^ sqrtExp) = x := by
    apply eq_of_toZMod_eq (mul_lt hp.out.pos _ _) hx
    rw [toZMod_mul, toZMod_pow hp.out.pos, hsq, ← sq, ← pow_mul, ← pow_mul,
      show 2 * (sqrtExp * 2) = prime + 1 by decide, pow_succ, pow_prime, sq]
  unfold sqrt
  exact ite_eq_left h

theorem sqrt_spec {x root : CoordinateField} (h : sqrt x = some root) :
    root.val < prime ∧ root * root = x := by
  simp only [sqrt] at h
  split at h
  · cases h
    exact ⟨pow_lt (by decide) _ _, by assumption⟩
  · contradiction

/-- The parity choice in Jaune's `recover`, including its behavior when the roots agree. -/
def selectRoot (v : Bool) (y : CoordinateField) : CoordinateField :=
  let ySnd := FieldElement.neg y
  let ⟨yOdd, yEven⟩ : CoordinateField × CoordinateField :=
    if y.val % 2 = 0 then ⟨ySnd, y⟩ else ⟨y, ySnd⟩
  if v then yOdd else yEven

theorem selectRoot_self (v : Bool) (y : CoordinateField) (hv : y.val % 2 = v.toNat) :
    selectRoot v y = y := by
  cases v <;> unfold selectRoot <;> rw [hv] <;> rfl

private theorem neg_at_zero (y : CoordinateField) (hy : y.val = 0) : -y = y := by
  change FieldElement.mk ((prime - y.val) % prime) = y
  rw [hy, Nat.sub_zero, Nat.mod_self]
  exact congrArg FieldElement.mk hy.symm

theorem selectRoot_neg (v : Bool) (y : CoordinateField) (hy : y.val < prime) :
    selectRoot v (-y) = selectRoot v y := by
  by_cases hz : y.val = 0
  · rw [neg_at_zero y hz]
  have hneg : (-y).val = prime - y.val :=
    Nat.mod_eq_of_lt (Nat.sub_lt (by decide) (Nat.pos_of_ne_zero hz))
  have hflip : (-y).val % 2 = 0 ↔ ¬ y.val % 2 = 0 := by
    rw [hneg]
    have hodd : prime % 2 = 1 := by decide
    omega
  have hnn : FieldElement.neg (-y) = y := by
    apply eq_of_toZMod_eq (neg_lt (by decide) (-y)) hy
    rw [toZMod_neg _ (neg_lt (by decide) _), toZMod_neg _ hy, neg_neg]
  simp only [selectRoot, hnn, hflip, ite_not]
  rfl

/-- Recovery chooses a given canonical witness for the square when its parity matches. -/
theorem sqrt_selectRoot [Fact prime.Prime] (x y : CoordinateField) (v : Bool)
    (hx : x.val < prime) (hy : y.val < prime) (hsq : toZMod x = toZMod y ^ 2)
    (hv : y.val % 2 = v.toNat) :
    ∃ root, sqrt x = some root ∧ selectRoot v root = y := by
  have h := sqrt_of_square x hx (toZMod y) hsq
  refine ⟨_, h, ?_⟩
  obtain ⟨hr, he⟩ := sqrt_spec h
  have heq : toZMod (x ^ sqrtExp) ^ 2 = toZMod y ^ 2 := by
    rw [sq, ← toZMod_mul, he, hsq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with hpos | hneg
  · rw [eq_of_toZMod_eq hr hy hpos, selectRoot_self v y hv]
  · rw [← toZMod_neg y hy] at hneg
    rw [eq_of_toZMod_eq hr (neg_lt (by decide) y) hneg, selectRoot_neg v y hy,
      selectRoot_self v y hv]

/-- For zero the two choices coincide, even when the requested parity is odd. -/
theorem sqrt_selectRoot_zero (v : Bool) :
    sqrt (⟨0⟩ : CoordinateField) = some ⟨0⟩ ∧ selectRoot v ⟨0⟩ = ⟨0⟩ := by
  let z : CoordinateField := ⟨0⟩
  have hz : z.val < prime := by decide
  have he : toZMod z = 0 := Nat.cast_zero
  constructor
  · change sqrt z = some z
    have hpow : z ^ sqrtExp = z := by
      apply eq_of_toZMod_eq (pow_lt (by decide) z _) hz
      rw [toZMod_pow (by decide), he, zero_pow (show sqrtExp ≠ 0 by decide)]
    have hsq : z * z = z := by
      apply eq_of_toZMod_eq (mul_lt (by decide) z z) hz
      rw [toZMod_mul, he, zero_mul]
    simp only [sqrt, hpow, hsq, ↓reduceIte]
  · change selectRoot v z = z
    have h : FieldElement.neg z = z := neg_at_zero z rfl
    simp only [selectRoot, h, ite_self]

end Blanc.Chain.Secp256k1
