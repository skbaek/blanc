import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Self-Contained Secp256k1 Affine Curve Group (`y² = x³ + 7`)

Defines `AffinePt K` on the short Weierstrass curve `y² = x³ + 7` over any
field `K` with `2 ≠ 0`, `3 ≠ 0`, `7 ≠ 0`, proves `AddCommGroup (AffinePt K)`
directly via elementary slope-polynomial identities without importing Mathlib's
`AlgebraicGeometry` hierarchy, and proves the elementary cardinality bound
`Fintype.card (AffinePt K) ≤ 2 * Fintype.card K + 1`.
-/

namespace Blanc.Chain.Secp256k1

/-- Affine points (with point at infinity) on `y² = x³ + 7`. -/
inductive AffinePt (K : Type) [Field K] where
  | inf : AffinePt K
  | pt (x y : K) (onCurve : y ^ 2 = x ^ 3 + 7) : AffinePt K

namespace AffinePt

variable {K : Type} [Field K]

theorem pt_inj {x1 y1 x2 y2 : K} {h1 : y1 ^ 2 = x1 ^ 3 + 7} {h2 : y2 ^ 2 = x2 ^ 3 + 7} :
    AffinePt.pt x1 y1 h1 = AffinePt.pt x2 y2 h2 ↔ x1 = x2 ∧ y1 = y2 := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

instance [DecidableEq K] : DecidableEq (AffinePt K)
  | .inf, .inf => isTrue rfl
  | .inf, .pt _ _ _ => isFalse (by intro h; cases h)
  | .pt _ _ _, .inf => isFalse (by intro h; cases h)
  | .pt x1 y1 h1, .pt x2 y2 h2 =>
    if hx : x1 = x2 then
      if hy : y1 = y2 then isTrue (by subst hx; subst hy; rfl)
      else isFalse (by intro h; cases h; exact hy rfl)
    else isFalse (by intro h; cases h; exact hx rfl)

instance : Zero (AffinePt K) := ⟨.inf⟩

theorem zero_eq_inf : (0 : AffinePt K) = .inf := rfl

/-- Negation on `y² = x³ + 7`: `-(x, y) = (x, -y)`. -/
def neg : AffinePt K → AffinePt K
  | .inf => .inf
  | .pt x y h => .pt x (-y) (by rw [neg_sq]; exact h)

instance : Neg (AffinePt K) := ⟨neg⟩

theorem neg_inf : -(AffinePt.inf : AffinePt K) = .inf := rfl

theorem neg_pt (x y : K) (h : y ^ 2 = x ^ 3 + 7) :
    -(AffinePt.pt x y h) = .pt x (-y) (by rw [neg_sq]; exact h) := rfl

theorem neg_neg (p : AffinePt K) : - -p = p := by
  cases p with
  | inf => rfl
  | pt x y h => simp only [neg_pt, _root_.neg_neg]

private theorem onCurve_double {x y : K} (h : y ^ 2 = x ^ 3 + 7)
    (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) :
    let lam := (3 * x ^ 2) / (2 * y)
    let x3 := lam ^ 2 - 2 * x
    let y3 := lam * (x - x3) - y
    y3 ^ 2 = x3 ^ 3 + 7 := by
  dsimp only
  have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
  field_simp [h2y]
  grind

private theorem onCurve_chord {x1 y1 x2 y2 : K}
    (h1 : y1 ^ 2 = x1 ^ 3 + 7) (h2 : y2 ^ 2 = x2 ^ 3 + 7) (hx : x1 ≠ x2) :
    let lam := (y2 - y1) / (x2 - x1)
    let x3 := lam ^ 2 - x1 - x2
    let y3 := lam * (x1 - x3) - y1
    y3 ^ 2 = x3 ^ 3 + 7 := by
  dsimp only
  have hdx : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  field_simp [hdx]
  grind

/-- Unified slope of two affine points that are not negatives of each other. -/
def slope [DecidableEq K] (x1 y1 x2 y2 : K) : K :=
  if x1 = x2 then (3 * x1 ^ 2) / (2 * y1) else (y2 - y1) / (x2 - x1)

theorem slope_spec [DecidableEq K] [NeZero (2 : K)] {x1 y1 x2 y2 : K}
    (h1 : y1 ^ 2 = x1 ^ 3 + 7) (h2 : y2 ^ 2 = x2 ^ 3 + 7)
    (hnotneg : x1 ≠ x2 ∨ y1 ≠ -y2) :
    let s := slope x1 y1 x2 y2
    s * (x2 - x1) = y2 - y1 ∧ s * (y1 + y2) = x1 ^ 2 + x1 * x2 + x2 ^ 2 := by
  dsimp only [slope]
  by_cases hx : x1 = x2
  · subst hx
    have hny : y1 ≠ -y2 := hnotneg.resolve_left (not_not.mpr rfl)
    have hyeq : y1 = y2 :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp (h1.trans h2.symm)).resolve_right hny
    subst hyeq
    have hy0 : y1 ≠ 0 := fun hz => hny (by rw [hz, neg_zero])
    have h2y : 2 * y1 ≠ 0 := mul_ne_zero (NeZero.ne (2 : K)) hy0
    simp only [↓reduceIte]
    constructor
    · ring
    · field_simp [h2y]; ring
  · simp only [hx, ↓reduceIte]
    have hdx : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    constructor
    · field_simp [hdx]
    · field_simp [hdx]
      linear_combination h2 - h1

/-- Chord-and-tangent addition on `y² = x³ + 7`. -/
def add [DecidableEq K] [NeZero (2 : K)] : AffinePt K → AffinePt K → AffinePt K
  | .inf, q => q
  | p, .inf => p
  | .pt x1 y1 h1, .pt x2 y2 h2 =>
    if hx : x1 = x2 then
      if hy : y1 = -y2 then
        .inf
      else
        have hy0 : y1 ≠ 0 := by
          intro hz
          have hy20 : y2 = 0 := sq_eq_zero_iff.mp (by rw [h2, ← hx, ← h1, hz]; ring)
          exact hy (by rw [hz, hy20, neg_zero])
        let lam := (3 * x1 ^ 2) / (2 * y1)
        let x3 := lam ^ 2 - 2 * x1
        let y3 := lam * (x1 - x3) - y1
        .pt x3 y3 (onCurve_double h1 (NeZero.ne (2 : K)) hy0)
    else
      let lam := (y2 - y1) / (x2 - x1)
      let x3 := lam ^ 2 - x1 - x2
      let y3 := lam * (x1 - x3) - y1
      .pt x3 y3 (onCurve_chord h1 h2 hx)

instance [DecidableEq K] [NeZero (2 : K)] : Add (AffinePt K) := ⟨add⟩

section GroupOps

variable [DecidableEq K] [NeZero (2 : K)]

theorem add_pt_of_not_neg {x1 y1 x2 y2 : K}
    {h1 : y1 ^ 2 = x1 ^ 3 + 7} {h2 : y2 ^ 2 = x2 ^ 3 + 7}
    (hnotneg : x1 ≠ x2 ∨ y1 ≠ -y2) :
    ∃ h3, AffinePt.pt x1 y1 h1 + AffinePt.pt x2 y2 h2 =
      AffinePt.pt (slope x1 y1 x2 y2 ^ 2 - x1 - x2)
        (slope x1 y1 x2 y2 * (x1 - (slope x1 y1 x2 y2 ^ 2 - x1 - x2)) - y1) h3 := by
  change ∃ h3, add (.pt x1 y1 h1) (.pt x2 y2 h2) = _
  unfold add slope
  by_cases hx : x1 = x2
  · subst hx
    have hny : y1 ≠ -y2 := hnotneg.resolve_left (not_not.mpr rfl)
    simp only [↓reduceDIte, hny, ↓reduceIte]
    have hy0 : y1 ≠ 0 := by
      intro hz
      have hy20 : y2 = 0 := sq_eq_zero_iff.mp (by rw [h2, ← h1, hz]; ring)
      exact hny (by rw [hz, hy20, neg_zero])
    have h3 : (3 * x1 ^ 2 / (2 * y1) * (x1 - ((3 * x1 ^ 2 / (2 * y1)) ^ 2 - x1 - x1)) - y1) ^ 2 =
        ((3 * x1 ^ 2 / (2 * y1)) ^ 2 - x1 - x1) ^ 3 + 7 := by
      have hd := onCurve_double h1 (NeZero.ne (2 : K)) hy0
      have hring : (3 * x1 ^ 2 / (2 * y1)) ^ 2 - x1 - x1 =
          (3 * x1 ^ 2 / (2 * y1)) ^ 2 - 2 * x1 := by ring
      rw [hring]
      exact hd
    refine ⟨h3, ?_⟩
    rw [pt_inj]
    constructor <;> ring
  · simp only [hx, ↓reduceDIte, ↓reduceIte]
    exact ⟨onCurve_chord h1 h2 hx, trivial⟩

theorem zero_add (p : AffinePt K) : 0 + p = p := by
  cases p <;> rfl

theorem add_zero (p : AffinePt K) : p + 0 = p := by
  cases p <;> rfl

theorem inf_add (p : AffinePt K) : AffinePt.inf + p = p := zero_add p

theorem add_inf (p : AffinePt K) : p + AffinePt.inf = p := add_zero p

theorem add_neg_cancel (p : AffinePt K) : p + -p = 0 := by
  cases p with
  | inf => rfl
  | pt x y h =>
    change add (.pt x y h) (.pt x (-y) _) = .inf
    simp only [add, ↓reduceDIte, _root_.neg_neg]

theorem add_comm (p q : AffinePt K) : p + q = q + p := by
  cases p with
  | inf => cases q <;> rfl
  | pt x1 y1 h1 =>
    cases q with
    | inf => rfl
    | pt x2 y2 h2 =>
      by_cases hneg : x1 = x2 ∧ y1 = -y2
      · rcases hneg with ⟨rfl, rfl⟩
        change add (.pt x1 (-y2) h1) (.pt x1 y2 h2) = add (.pt x1 y2 h2) (.pt x1 (-y2) h1)
        simp only [add, ↓reduceDIte, _root_.neg_neg]
      · have h12 : x1 ≠ x2 ∨ y1 ≠ -y2 := by
          by_cases hx : x1 = x2
          · right; exact fun hy => hneg ⟨hx, hy⟩
          · exact Or.inl hx
        have h21 : x2 ≠ x1 ∨ y2 ≠ -y1 := by
          rcases h12 with hx | hy
          · exact Or.inl (Ne.symm hx)
          · right; exact fun h => hy (by rw [h, _root_.neg_neg])
        rcases add_pt_of_not_neg (h1 := h1) (h2 := h2) h12 with ⟨_, hL⟩
        rcases add_pt_of_not_neg (h1 := h2) (h2 := h1) h21 with ⟨_, hR⟩
        rw [hL, hR, pt_inj]
        have hs21 := slope_spec h2 h1 h21
        have hsl : slope x1 y1 x2 y2 = slope x2 y2 x1 y1 := by
          unfold slope
          by_cases hx : x1 = x2
          · subst hx
            have hny : y1 ≠ -y2 := h12.resolve_left (not_not.mpr rfl)
            have hyeq : y1 = y2 :=
              (sq_eq_sq_iff_eq_or_eq_neg.mp (h1.trans h2.symm)).resolve_right hny
            subst hyeq; simp only [↓reduceIte]
          · have hx' : x2 ≠ x1 := Ne.symm hx
            simp only [hx, hx', ↓reduceIte]
            have hdx1 : x2 - x1 ≠ 0 := sub_ne_zero.mpr hx'
            have hdx2 : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
            field_simp [hdx1, hdx2]; ring
        rw [hsl]
        constructor
        · ring
        · linear_combination hs21.1

theorem neg_add (p q : AffinePt K) : -(p + q) = -p + -q := by
  cases p with
  | inf => cases q <;> rfl
  | pt x1 y1 h1 =>
    cases q with
    | inf => rfl
    | pt x2 y2 h2 =>
      by_cases hneg : x1 = x2 ∧ y1 = -y2
      · rcases hneg with ⟨rfl, rfl⟩
        change -(add (.pt x1 (-y2) h1) (.pt x1 y2 h2)) =
          add (.pt x1 (- -y2) _) (.pt x1 (-y2) _)
        simp only [add, ↓reduceDIte, _root_.neg_neg, neg_inf]
      · have h12 : x1 ≠ x2 ∨ y1 ≠ -y2 := by
          by_cases hx : x1 = x2
          · right; exact fun hy => hneg ⟨hx, hy⟩
          · exact Or.inl hx
        have hn12 : x1 ≠ x2 ∨ -y1 ≠ - -y2 := by
          rcases h12 with hx | hy
          · exact Or.inl hx
          · right; exact fun h => hy (neg_inj.mp h)
        rcases add_pt_of_not_neg (h1 := h1) (h2 := h2) h12 with ⟨_, hL⟩
        rcases add_pt_of_not_neg (h1 := by rw [neg_sq]; exact h1)
            (h2 := by rw [neg_sq]; exact h2) hn12 with ⟨_, hR⟩
        rw [hL, neg_pt, neg_pt, neg_pt, hR, pt_inj]
        have hsl : slope x1 (-y1) x2 (-y2) = -slope x1 y1 x2 y2 := by
          unfold slope
          by_cases hx : x1 = x2
          · subst hx
            have hny : y1 ≠ -y2 := h12.resolve_left (not_not.mpr rfl)
            have hyeq : y1 = y2 :=
              (sq_eq_sq_iff_eq_or_eq_neg.mp (h1.trans h2.symm)).resolve_right hny
            subst hyeq
            have hy0 : y1 ≠ 0 := fun hz => hny (by rw [hz, neg_zero])
            have h2y : 2 * y1 ≠ 0 := mul_ne_zero (NeZero.ne (2 : K)) hy0
            have h2ny : 2 * -y1 ≠ 0 := mul_ne_zero (NeZero.ne (2 : K)) (neg_ne_zero.mpr hy0)
            simp only [↓reduceIte]; field_simp [h2y, h2ny]
          · simp only [hx, ↓reduceIte]
            have hdx : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
            field_simp [hdx]; ring
        rw [hsl]
        constructor <;> ring

theorem neg_add_cancel_left [NeZero (3 : K)] [NeZero (7 : K)] (p q : AffinePt K) :
    -p + (p + q) = q := by
  cases p with
  | inf => simp only [neg_inf, inf_add]
  | pt x1 y1 h1 =>
    cases q with
    | inf => rw [add_inf, add_comm, add_neg_cancel, zero_eq_inf]
    | pt x2 y2 h2 =>
      by_cases hneg : x1 = x2 ∧ y1 = -y2
      · rcases hneg with ⟨rfl, rfl⟩
        have hcancel : AffinePt.pt x1 (-y2) h1 + AffinePt.pt x1 y2 h2 = 0 := by
          change add (.pt x1 (-y2) h1) (.pt x1 y2 h2) = .inf
          simp only [add, ↓reduceDIte]
        rw [hcancel, add_zero, neg_pt, pt_inj]
        exact ⟨rfl, _root_.neg_neg y2⟩
      · have h12 : x1 ≠ x2 ∨ y1 ≠ -y2 := by
          by_cases hx : x1 = x2
          · right; exact fun hy => hneg ⟨hx, hy⟩
          · exact Or.inl hx
        rcases add_pt_of_not_neg (h1 := h1) (h2 := h2) h12 with ⟨h3, hPQ⟩
        rw [hPQ, neg_pt]
        set s := slope x1 y1 x2 y2
        set x3 := s ^ 2 - x1 - x2
        set y3 := s * (x1 - x3) - y1
        have ⟨hsA, hsB⟩ := slope_spec h1 h2 h12
        by_cases hneg2 : x1 = x3 ∧ -y1 = -y3
        · exfalso
          rcases hneg2 with ⟨hx3, hy3⟩
          have hy13 : y3 = y1 := neg_inj.mp hy3.symm
          have hy3_alt : y3 = -y1 := by
            dsimp only [y3]; rw [← hx3, sub_self, mul_zero, zero_sub]
          have hy10 : y1 = 0 := by
            have : 2 * y1 = 0 := by linear_combination -hy13 + hy3_alt
            exact (mul_eq_zero.mp this).resolve_left (NeZero.ne (2 : K))
          have hs2 : s ^ 2 = 2 * x1 + x2 := by
            have hx3' : s ^ 2 - x1 - x2 = x1 := hx3.symm
            linear_combination hx3'
          have hsA' : s * (x2 - x1) = y2 - y1 := hsA
          have hsB' : s * (y1 + y2) = x1 ^ 2 + x1 * x2 + x2 ^ 2 := hsB
          have h3x1 : 3 * x1 ^ 2 = 0 := by
            have hdiff : s * (y2 - y1) = s ^ 2 * (x2 - x1) := by linear_combination -s * hsA'
            linear_combination -hsB' + hdiff + (x2 - x1) * hs2 + 2 * s * hy10
          have hx10 : x1 = 0 :=
            sq_eq_zero_iff.mp ((mul_eq_zero.mp h3x1).resolve_left (NeZero.ne (3 : K)))
          have h70 : (7 : K) = 0 := by
            linear_combination -h1 + y1 * hy10 - x1 ^ 2 * hx10
          exact NeZero.ne (7 : K) h70
        · have hn13 : x1 ≠ x3 ∨ -y1 ≠ -y3 := by
            by_cases hx : x1 = x3
            · right; exact fun hy => hneg2 ⟨hx, hy⟩
            · exact Or.inl hx
          rcases add_pt_of_not_neg (h1 := by rw [neg_sq]; exact h1) (h2 := h3) hn13 with ⟨_, hRes⟩
          rw [hRes, pt_inj]
          set t := slope x1 (-y1) x3 y3
          have ⟨htA, htB⟩ := slope_spec (by rw [neg_sq]; exact h1) h3 hn13
          have ht_eq : t = -s := by
            by_cases hx3 : x1 = x3
            · have hy3_eq : y3 = -y1 := by
                dsimp only [y3]; rw [← hx3, sub_self, mul_zero, zero_sub]
              have hny : -y1 ≠ -y3 := hn13.resolve_left (not_not.mpr hx3)
              have hy0 : y1 ≠ 0 := fun hz => hny (by rw [hy3_eq, hz, neg_zero, neg_zero])
              have h2y : 2 * y1 ≠ 0 := mul_ne_zero (NeZero.ne (2 : K)) hy0
              have hs2 : s ^ 2 = 2 * x1 + x2 := by
                have hx3' : s ^ 2 - x1 - x2 = x1 := hx3.symm
                linear_combination hx3'
              have hsA' : s * (x2 - x1) = y2 - y1 := hsA
              have hsB' : s * (y1 + y2) = x1 ^ 2 + x1 * x2 + x2 ^ 2 := hsB
              have hs_tan : s * (2 * y1) = 3 * x1 ^ 2 := by
                have hdiff : s * (y2 - y1) = s ^ 2 * (x2 - x1) := by linear_combination -s * hsA'
                linear_combination hsB' - hdiff - (x2 - x1) * hs2
              have ht_tan : t * (-2 * y1) = 3 * x1 ^ 2 := by
                have htB' : t * (-y1 + y3) = x1 ^ 2 + x1 * x3 + x3 ^ 2 := htB
                rw [← hx3, hy3_eq] at htB'
                linear_combination htB'
              have hsum : (t + s) * (2 * y1) = 0 := by linear_combination hs_tan - ht_tan
              exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hsum).resolve_right h2y)
            · have hdx3 : x3 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx3)
              have hval : (t + s) * (x3 - x1) = 0 := by
                have hyeq : y3 - -y1 = s * (x1 - x3) := by dsimp only [y3]; ring
                linear_combination htA - hyeq
              exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hval).resolve_right hdx3)
          rw [ht_eq]
          constructor
          · dsimp only [x3]; ring
          · have : x1 - ((-s) ^ 2 - x1 - x3) = x1 - x2 := by dsimp only [x3]; ring
            rw [this]
            linear_combination hsA

theorem add_neg_cancel_left [NeZero (3 : K)] [NeZero (7 : K)] (p q : AffinePt K) :
    p + (-p + q) = q := by
  have := neg_add_cancel_left (-p) q
  rwa [neg_neg] at this

theorem add_neg_cancel_right [NeZero (3 : K)] [NeZero (7 : K)] (p q : AffinePt K) :
    (p + q) + -q = p := by
  rw [add_comm (p + q) (-q), add_comm p q, neg_add_cancel_left]

theorem neg_add_cancel_right [NeZero (3 : K)] [NeZero (7 : K)] (p q : AffinePt K) :
    (p + -q) + q = p := by
  have := add_neg_cancel_right p (-q)
  rwa [neg_neg] at this

/-! ### Four pure polynomial identities for `add_assoc` -/

omit [DecidableEq K] in
/-- Case 5a: both outer additions have distinct x-coordinates (`dL ≠ 0`, `dR ≠ 0`). -/
private theorem assoc_nondeg {x1 y1 x2 y2 x3 y3 s12 s23 sL sR : K}
    (hs12a : s12 * (x2 - x1) = y2 - y1) (hs12b : s12 * (y1 + y2) = x1 ^ 2 + x1 * x2 + x2 ^ 2)
    (hs23a : s23 * (x3 - x2) = y3 - y2) (hs23b : s23 * (y2 + y3) = x2 ^ 2 + x2 * x3 + x3 ^ 2)
    (hsne : s12 ≠ s23)
    (hsLa : sL * (x3 - (s12 ^ 2 - x1 - x2)) =
      y3 - (s12 * (x1 - (s12 ^ 2 - x1 - x2)) - y1))
    (hsRa : sR * ((s23 ^ 2 - x2 - x3) - x1) =
      (s23 * (x2 - (s23 ^ 2 - x2 - x3)) - y2) - y1)
    (hdL : x3 - (s12 ^ 2 - x1 - x2) ≠ 0)
    (hdR : (s23 ^ 2 - x2 - x3) - x1 ≠ 0) :
    let x12 := s12 ^ 2 - x1 - x2
    let y12 := s12 * (x1 - x12) - y1
    let x23 := s23 ^ 2 - x2 - x3
    let xL := sL ^ 2 - x12 - x3
    let yL := sL * (x12 - xL) - y12
    let xR := sR ^ 2 - x1 - x23
    let yR := sR * (x1 - xR) - y1
    xL = xR ∧ yL = yR := by
  dsimp only
  set x12 := s12 ^ 2 - x1 - x2
  set x23 := s23 ^ 2 - x2 - x3
  set dL := x3 - x12
  set dR := x23 - x1
  have hsd : s12 - s23 ≠ 0 := sub_ne_zero.mpr hsne
  have h2y2_12 : 2 * y2 * s12 = x1 ^ 2 + x1 * x2 + x2 ^ 2 + s12 ^ 2 * (x2 - x1) := by
    linear_combination hs12b - s12 * hs12a
  have h2y2_23 : 2 * y2 * s23 = x2 ^ 2 + x2 * x3 + x3 ^ 2 - s23 ^ 2 * (x3 - x2) := by
    linear_combination hs23b + s23 * hs23a
  have h2y2 : 2 * y2 * (s12 - s23) =
      x1 ^ 2 + x1 * x2 - x2 * x3 - x3 ^ 2 + s12 ^ 2 * (x2 - x1) + s23 ^ 2 * (x3 - x2) := by
    linear_combination h2y2_12 - h2y2_23
  have h2sd : 2 * (s12 - s23) ≠ 0 := mul_ne_zero (NeZero.ne (2 : K)) hsd
  have h2y2_eq : y2 =
      (x1 ^ 2 + x1 * x2 - x2 * x3 - x3 ^ 2 + s12 ^ 2 * (x2 - x1) + s23 ^ 2 * (x3 - x2)) /
      (2 * (s12 - s23)) := by
    field_simp [h2sd]
    linear_combination h2y2
  have hy1_eq : y1 = y2 - s12 * (x2 - x1) := by linear_combination hs12a
  have hsL_num : (sL - s23) * dL = 2 * y2 - (s12 + s23) * (x2 - x12) := by
    linear_combination hsLa - hs23a + hs12a
  have hsR_num : (sR - s12) * dR = -2 * y2 + (s12 + s23) * (x2 - x23) := by
    linear_combination hsRa - hs12a
  have hsL_eq : sL = (s23 * dL + 2 * y2 - (s12 + s23) * (x2 - x12)) / dL := by
    field_simp [hdL]; linear_combination hsL_num
  have hsR_eq : sR = (s12 * dR - 2 * y2 + (s12 + s23) * (x2 - x23)) / dR := by
    field_simp [hdR]; linear_combination hsR_num
  have hx_eq : sL ^ 2 - x12 - x3 = sR ^ 2 - x1 - x23 := by
    rw [hsL_eq, hsR_eq, h2y2_eq]
    field_simp [hdL, hdR, h2sd]
    dsimp only [dL, dR, x12, x23]
    ring
  refine ⟨hx_eq, ?_⟩
  rw [← hx_eq, hsL_eq, hsR_eq, hy1_eq, h2y2_eq]
  field_simp [hdL, hdR, h2sd]
  dsimp only [dL, dR, x12, x23]
  ring

omit [DecidableEq K] in
/-- Case 5b (unified for `s12 = 0` and `s12 ≠ 0`): `P + Q = R` (`dL = 0`), `dR ≠ 0`.
Uses the exact identity `sR = sL + s12 - s23`. -/
private theorem assoc_dL_zero {x1 y1 x2 y2 s12 s23 sL sR : K}
    (hs12a : s12 * (x2 - x1) = y2 - y1)
    (hs23a : s23 * ((s12 ^ 2 - x1 - x2) - x2) =
      (s12 * (x1 - (s12 ^ 2 - x1 - x2)) - y1) - y2)
    (hs23b : s23 * (y2 + (s12 * (x1 - (s12 ^ 2 - x1 - x2)) - y1)) =
      x2 ^ 2 + x2 * (s12 ^ 2 - x1 - x2) + (s12 ^ 2 - x1 - x2) ^ 2)
    (hy12_ne : s12 * (x1 - (s12 ^ 2 - x1 - x2)) - y1 ≠ 0)
    (hsL_def : sL = 3 * (s12 ^ 2 - x1 - x2) ^ 2 / (2 * (s12 * (x1 - (s12 ^ 2 - x1 - x2)) - y1)))
    (hsRa : sR * ((s23 ^ 2 - x2 - (s12 ^ 2 - x1 - x2)) - x1) =
      (s23 * (x2 - (s23 ^ 2 - x2 - (s12 ^ 2 - x1 - x2))) - y2) - y1)
    (hdR : (s23 ^ 2 - x2 - (s12 ^ 2 - x1 - x2)) - x1 ≠ 0) :
    let x12 := s12 ^ 2 - x1 - x2
    let y12 := s12 * (x1 - x12) - y1
    let x23 := s23 ^ 2 - x2 - x12
    let xL := sL ^ 2 - x12 - x12
    let yL := sL * (x12 - xL) - y12
    let xR := sR ^ 2 - x1 - x23
    let yR := sR * (x1 - xR) - y1
    xL = xR ∧ yL = yR := by
  dsimp only
  set x12 := s12 ^ 2 - x1 - x2
  set y12 := s12 * (x1 - x12) - y1
  set x23 := s23 ^ 2 - x2 - x12
  set d := x2 - x12
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hsum : y12 + y2 = s12 * d := by
    dsimp only [y12, d]; linear_combination -hs12a
  have h2y12 : 2 * y12 = (s12 - s23) * d := by
    dsimp only [d]; linear_combination hsum - hs23a
  have h2y2 : 2 * y2 = (s12 + s23) * d := by
    dsimp only [d]; linear_combination hsum + hs23a
  have h2y12_ne : 2 * y12 ≠ 0 := mul_ne_zero h2 hy12_ne
  have hsd_d_ne : (s12 - s23) * d ≠ 0 := by rw [← h2y12]; exact h2y12_ne
  have hs23_rel : s12 * s23 * d = x2 ^ 2 + x2 * x12 + x12 ^ 2 := by
    have h1 : 2 * y2 * s23 = x2 ^ 2 + x2 * x12 + x12 ^ 2 + s23 ^ 2 * d := by
      dsimp only [d]; linear_combination hs23b + s23 * hs23a
    linear_combination h1 - s23 * h2y2
  have hdR_fac : (x23 - x1) = (s23 - s12) * (s23 + s12) := by
    dsimp only [x23, x12]; ring
  have hsum_ne : s23 + s12 ≠ 0 := by
    intro h0; apply hdR; rw [hdR_fac, h0, mul_zero]
  have hsR_cancel : sR * (s23 - s12) = x2 + 2 * x12 - (s12 ^ 2 - s12 * s23 + s23 ^ 2) := by
    have hmul : (sR * (s23 - s12) - (x2 + 2 * x12 - (s12 ^ 2 - s12 * s23 + s23 ^ 2))) * (s23 + s12) = 0 := by
      have hy23_y1 : (s23 * (x2 - x23) - y2) - y1 =
          (s12 + s23) * (x2 + 2 * x12 - (s12 ^ 2 - s12 * s23 + s23 ^ 2)) := by
        dsimp only [x23, x12, d] at h2y2 ⊢
        linear_combination -h2y2 - hs12a
      have h1 : sR * ((s23 - s12) * (s23 + s12)) =
          (s12 + s23) * (x2 + 2 * x12 - (s12 ^ 2 - s12 * s23 + s23 ^ 2)) := by
        rw [← hdR_fac, ← hy23_y1]; exact hsRa
      linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hsum_ne)
  have hsL_rel : sL * ((s12 - s23) * d) = 3 * x12 ^ 2 := by
    rw [← h2y12, hsL_def]
    field_simp [h2y12_ne]
  have hsR_eq : sR = sL + s12 - s23 := by
    have hmul : (sL - sR + (s12 - s23)) * ((s12 - s23) * d) = 0 := by
      linear_combination hsL_rel + d * hsR_cancel - hs23_rel
    have h0 := (mul_eq_zero.mp hmul).resolve_right hsd_d_ne
    linear_combination -h0
  have hx_eq : sL ^ 2 - x12 - x12 = sR ^ 2 - x1 - x23 := by
    rw [hsR_eq]
    have hmul : ((sL ^ 2 - x12 - x12) - ((sL + s12 - s23) ^ 2 - x1 - x23)) * d = 0 := by
      dsimp only [x23, x12, d] at hsL_rel hs23_rel ⊢
      linear_combination -2 * hsL_rel + 2 * hs23_rel
    have hd_ne : d ≠ 0 := (mul_ne_zero_iff.mp hsd_d_ne).2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hd_ne)
  refine ⟨hx_eq, ?_⟩
  rw [← hx_eq, hsR_eq]
  have hmul :
      ((sL * (x12 - (sL ^ 2 - x12 - x12)) - y12) -
        ((sL + s12 - s23) * (x1 - (sL ^ 2 - x12 - x12)) - y1)) * (2 * d) = 0 := by
    have h2y1 : 2 * y1 = (s12 + s23) * d - 2 * s12 * (x2 - x1) := by
      linear_combination h2y2 + 2 * hs12a
    dsimp only [x12, d] at hsL_rel hs23_rel h2y12 h2y1 ⊢
    linear_combination
      (2 * sL - 2 * s12) * hsL_rel + (-2 * sL + 2 * s12) * hs23_rel - d * h2y12 + d * h2y1
  have h2d_ne : 2 * d ≠ 0 := mul_ne_zero h2 (mul_ne_zero_iff.mp hsd_d_ne).2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right h2d_ne)

omit [DecidableEq K] in
/-- Case 5d: adding a 2-torsion point `(x2, 0)` preserves `2P`: `2(P + Q) = 2P`. -/
private theorem assoc_both_zero [NeZero (3 : K)] [NeZero (7 : K)] {x1 y1 x2 : K}
    (h1 : y1 ^ 2 = x1 ^ 3 + 7) (h2 : (0 : K) ^ 2 = x2 ^ 3 + 7)
    (hx12 : x1 ≠ x2) (hy1 : y1 ≠ 0) :
    let s12 := (0 - y1) / (x2 - x1)
    let x3 := s12 ^ 2 - x1 - x2
    let y3 := s12 * (x1 - x3) - y1
    y3 ≠ 0 ∧
    (let sL := (3 * x3 ^ 2) / (2 * y3)
     let xL := sL ^ 2 - 2 * x3
     let yL := sL * (x3 - xL) - y3
     let sR := (3 * x1 ^ 2) / (2 * y1)
     let xR := sR ^ 2 - 2 * x1
     let yR := sR * (x1 - xR) - y1
     xL = xR ∧ yL = yR) := by
  dsimp only
  have hdx : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx12)
  have hdx' : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx12
  have hy1sq : y1 ^ 2 = x1 ^ 3 - x2 ^ 3 := by linear_combination h1 - h2
  have hx2_ne : x2 ≠ 0 := by
    intro h0
    have : (7 : K) = 0 := by rw [h0] at h2; linear_combination -h2
    exact NeZero.ne (7 : K) this
  have hx3_eq : ((0 - y1) / (x2 - x1)) ^ 2 - x1 - x2 = (x1 * x2 + 2 * x2 ^ 2) / (x1 - x2) := by
    field_simp [hdx, hdx']
    linear_combination (x1 - x2) * hy1sq
  have hy3_eq : (0 - y1) / (x2 - x1) * (x1 - (((0 - y1) / (x2 - x1)) ^ 2 - x1 - x2)) - y1 =
      -(3 * x2 ^ 2 * y1) / (x1 - x2) ^ 2 := by
    rw [hx3_eq]
    field_simp [hdx, hdx']
    ring
  have hy3_ne : (0 - y1) / (x2 - x1) * (x1 - (((0 - y1) / (x2 - x1)) ^ 2 - x1 - x2)) - y1 ≠ 0 := by
    rw [hy3_eq]
    refine div_ne_zero (neg_ne_zero.mpr ?_) (pow_ne_zero 2 hdx')
    exact mul_ne_zero (mul_ne_zero (NeZero.ne (3 : K)) (pow_ne_zero 2 hx2_ne)) hy1
  refine ⟨hy3_ne, ?_⟩
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h3 : (3 : K) ≠ 0 := NeZero.ne (3 : K)
  have h2y1 : 2 * y1 ≠ 0 := mul_ne_zero h2 hy1
  have hsL_eq : 3 * (((0 - y1) / (x2 - x1)) ^ 2 - x1 - x2) ^ 2 /
      (2 * ((0 - y1) / (x2 - x1) * (x1 - (((0 - y1) / (x2 - x1)) ^ 2 - x1 - x2)) - y1)) =
      -(x1 + 2 * x2) ^ 2 / (2 * y1) := by
    rw [hy3_eq, hx3_eq]
    field_simp [h2, h3, hx2_ne, hy1, hdx']
  rw [hsL_eq, hy3_eq, hx3_eq]
  have hx_eq :
      (-(x1 + 2 * x2) ^ 2 / (2 * y1)) ^ 2 - 2 * ((x1 * x2 + 2 * x2 ^ 2) / (x1 - x2)) =
      (3 * x1 ^ 2 / (2 * y1)) ^ 2 - 2 * x1 := by
    field_simp [h2y1, hdx']
    linear_combination (8 * x1 ^ 2 - 16 * x1 * x2 - 16 * x2 ^ 2) * hy1sq
  refine ⟨hx_eq, ?_⟩
  rw [hx_eq]
  field_simp [h2y1, hdx']
  have hy1_4 : y1 ^ 4 = (x1 ^ 3 - x2 ^ 3) ^ 2 := by
    linear_combination (y1 ^ 2 + x1 ^ 3 - x2 ^ 3) * hy1sq
  have hgoal_num :
      -((x1 + 2 * x2) ^ 2 * ((x1 * x2 + 2 * x2 ^ 2) * (2 * y1) ^ 2 * (x1 - x2) -
          ((3 * x1 ^ 2) ^ 2 - 2 * x1 * (2 * y1) ^ 2) * (x1 - x2) ^ 2)) +
        3 * x2 ^ 2 * (2 * y1) ^ 3 * y1 =
      3 * x1 ^ 2 * (x1 * (2 * y1) ^ 2 - ((3 * x1 ^ 2) ^ 2 - 2 * x1 * (2 * y1) ^ 2)) * (x1 - x2) ^ 2 -
        y1 * (2 * y1) ^ 3 * (x1 - x2) ^ 2 := by
    linear_combination
      8 * (x1 ^ 2 - 2 * x1 * x2 + 4 * x2 ^ 2) * hy1_4 +
      (-(x1 + 2 * x2) ^ 2 * (4 * (x1 * x2 + 2 * x2 ^ 2) * (x1 - x2) + 8 * x1 * (x1 - x2) ^ 2) -
        36 * x1 ^ 3 * (x1 - x2) ^ 2) * hy1sq
  linear_combination hgoal_num

theorem add_assoc [NeZero (3 : K)] [NeZero (7 : K)] (p q r : AffinePt K) :
    (p + q) + r = p + (q + r) := by
  cases p with
  | inf => simp only [inf_add]
  | pt x1 y1 h1 =>
    cases q with
    | inf => simp only [add_inf, inf_add]
    | pt x2 y2 h2 =>
      cases r with
      | inf => simp only [add_inf]
      | pt x3 y3 h3 =>
        set P : AffinePt K := .pt x1 y1 h1
        set Q : AffinePt K := .pt x2 y2 h2
        set R : AffinePt K := .pt x3 y3 h3
        by_cases hPQ : P = -Q
        · rw [hPQ, add_comm (-Q) Q, add_neg_cancel, zero_add, neg_add_cancel_left]
        by_cases hQR : Q = -R
        · rw [hQR, add_comm (-R) R, add_neg_cancel, add_zero, neg_add_cancel_right]
        by_cases hPR : P = R
        · rw [hPR, add_comm (R + Q) R, add_comm R Q]
        by_cases hPnR : P = -R
        · rw [hPnR, add_comm (-R) Q, neg_add_cancel_right, add_comm Q R, neg_add_cancel_left]
        by_cases hPQ_nR : P + Q = -R
        · have hLHS : (P + Q) + R = 0 := by
            rw [hPQ_nR, add_comm (-R) R, add_neg_cancel]
          have hQR_eq : Q + R = -P := by
            have h1' : -(P + Q) = R := by rw [hPQ_nR, neg_neg]
            rw [← h1', neg_add, add_comm (-P) (-Q), add_neg_cancel_left]
          rw [hLHS, hQR_eq, add_neg_cancel]
        by_cases hQR_nP : Q + R = -P
        · have hRHS : P + (Q + R) = 0 := by rw [hQR_nP, add_neg_cancel]
          have hPQ_eq : P + Q = -R := by
            have h1' : -(Q + R) = P := by rw [hQR_nP, neg_neg]
            rw [← h1', neg_add, add_comm (-Q) (-R), neg_add_cancel_right]
          rw [hRHS, hPQ_eq, add_comm (-R) R, add_neg_cancel]
        have h12 : x1 ≠ x2 ∨ y1 ≠ -y2 := by
          by_cases hx : x1 = x2
          · right; intro hy; apply hPQ; dsimp only [P, Q]; rw [neg_pt, pt_inj]; exact ⟨hx, hy⟩
          · exact Or.inl hx
        have h23 : x2 ≠ x3 ∨ y2 ≠ -y3 := by
          by_cases hx : x2 = x3
          · right; intro hy; apply hQR; dsimp only [Q, R]; rw [neg_pt, pt_inj]; exact ⟨hx, hy⟩
          · exact Or.inl hx
        rcases add_pt_of_not_neg (h1 := h1) (h2 := h2) h12 with ⟨h12c, hPQ_eq⟩
        rcases add_pt_of_not_neg (h1 := h2) (h2 := h3) h23 with ⟨h23c, hQR_eq⟩
        set s12 := slope x1 y1 x2 y2
        set s23 := slope x2 y2 x3 y3
        set x12 := s12 ^ 2 - x1 - x2
        set y12 := s12 * (x1 - x12) - y1
        set x23 := s23 ^ 2 - x2 - x3
        set y23 := s23 * (x2 - x23) - y2
        have ⟨hs12a, hs12b⟩ := slope_spec h1 h2 h12
        have ⟨hs23a, hs23b⟩ := slope_spec h2 h3 h23
        have hLne : x12 ≠ x3 ∨ y12 ≠ -y3 := by
          by_cases hx : x12 = x3
          · right; intro hy; apply hPQ_nR
            dsimp only [P, Q, R]; rw [hPQ_eq, neg_pt, pt_inj]; exact ⟨hx, hy⟩
          · exact Or.inl hx
        have hRne : x1 ≠ x23 ∨ y1 ≠ -y23 := by
          by_cases hx : x1 = x23
          · right; intro hy; apply hQR_nP
            dsimp only [P, Q, R]; rw [hQR_eq, neg_pt, pt_inj]
            exact ⟨hx.symm, by rw [hy, _root_.neg_neg]⟩
          · exact Or.inl hx
        rcases add_pt_of_not_neg (h1 := h12c) (h2 := h3) hLne with ⟨hLHS_c, hLHS_eq⟩
        rcases add_pt_of_not_neg (h1 := h1) (h2 := h23c) hRne with ⟨hRHS_c, hRHS_eq⟩
        have hsne : s12 ≠ s23 := by
          intro hseq
          have hx13 : x1 ≠ x3 := by
            intro hxe
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [h1, h3, hxe] : y1 ^ 2 = y3 ^ 2) with h | h
            · exact hPR (by dsimp only [P, R]; rw [pt_inj]; exact ⟨hxe, h⟩)
            · exact hPnR (by dsimp only [P, R]; rw [neg_pt, pt_inj]; exact ⟨hxe, h⟩)
          have h2y2_12 : 2 * y2 * s12 = x1 ^ 2 + x1 * x2 + x2 ^ 2 + s12 ^ 2 * (x2 - x1) := by
            linear_combination hs12b - s12 * hs12a
          have h2y2_23 : 2 * y2 * s23 = x2 ^ 2 + x2 * x3 + x3 ^ 2 - s23 ^ 2 * (x3 - x2) := by
            linear_combination hs23b + s23 * hs23a
          have hfac : (x3 - x1) * (x12 - x3) = 0 := by
            dsimp only [x12]
            rw [hseq] at h2y2_12 ⊢
            linear_combination -(h2y2_12 - h2y2_23)
          have hx12_3 : x12 = x3 :=
            sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (Ne.symm hx13)))
          have hy12_3 : y12 = -y3 := by
            have hs12a' : s12 * (x2 - x1) = y2 - y1 := hs12a
            have hs23a' : s23 * (x3 - x2) = y3 - y2 := hs23a
            dsimp only [y12]
            rw [hx12_3]
            rw [hseq] at hs12a' ⊢
            linear_combination -hs12a' - hs23a'
          exact hPQ_nR (by dsimp only [P, Q, R]; rw [hPQ_eq, neg_pt, pt_inj]; exact ⟨hx12_3, hy12_3⟩)
        by_cases hdL : x3 - x12 = 0
        · by_cases hdR : x23 - x1 = 0
          · -- Case 5d: P + Q = R and Q + R = P -> Q = -Q -> y2 = 0 -> 2R = 2P
            have hx12_3 : x12 = x3 := (sub_eq_zero.mp hdL).symm
            have hx23_1 : x23 = x1 := sub_eq_zero.mp hdR
            have hy12_3 : y12 = y3 :=
              (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [h12c, h3, hx12_3])).resolve_right
                (hLne.resolve_left (not_not.mpr hx12_3))
            have hy23_1 : y23 = y1 :=
              (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [h23c, h1, hx23_1])).resolve_right
                (fun h => (hRne.resolve_left (not_not.mpr hx23_1.symm)) (by rw [h, _root_.neg_neg]))
            have hPQ_R : P + Q = R := by
              dsimp only [P, Q, R]; rw [hPQ_eq, pt_inj]; exact ⟨hx12_3, hy12_3⟩
            have hQR_P : Q + R = P := by
              dsimp only [P, Q, R]; rw [hQR_eq, pt_inj]; exact ⟨hx23_1, hy23_1⟩
            have hQ1 : Q = -P + R := by rw [← hPQ_R, neg_add_cancel_left]
            have hQ2 : Q = -R + P := by rw [← hQR_P, add_comm Q R, neg_add_cancel_left]
            have hQnQ : Q = -Q := by
              calc Q = -P + R := hQ1
                _ = -P + - -R := by rw [neg_neg]
                _ = -(P + -R) := (neg_add P (-R)).symm
                _ = -(-R + P) := by rw [add_comm]
                _ = -Q := by rw [← hQ2]
            have hy2_0 : y2 = 0 := by
              have hyeq : y2 = -y2 := by
                have := hQnQ
                dsimp only [Q] at this
                rw [neg_pt, pt_inj] at this
                exact this.2
              have h2y : 2 * y2 = 0 := by linear_combination hyeq
              exact (mul_eq_zero.mp h2y).resolve_left (NeZero.ne (2 : K))
            have hx12_ne : x1 ≠ x2 := by
              intro hxe
              have hy1_sq : y1 ^ 2 = 0 := by rw [h1, hxe, ← h2, hy2_0]; ring
              have hy1_0 : y1 = 0 := sq_eq_zero_iff.mp hy1_sq
              exact hPQ (by dsimp only [P, Q]; rw [neg_pt, pt_inj]; exact ⟨hxe, by rw [hy1_0, hy2_0, neg_zero]⟩)
            have hy1_ne : y1 ≠ 0 := by
              intro hy10
              have hy12_ne : y12 ≠ 0 := by
                intro hz
                exact (hLne.resolve_left (not_not.mpr hx12_3)) (by rw [hz, ← hy12_3, hz, neg_zero])
              have hs12_0 : s12 = 0 := by
                dsimp only [s12, slope]
                simp only [hx12_ne, ↓reduceIte, hy2_0, hy10, sub_self, zero_div]
              apply hy12_ne
              dsimp only [y12]; rw [hs12_0, hy10]; ring
            have h2_0 : (0 : K) ^ 2 = x2 ^ 3 + 7 := by rw [← hy2_0]; exact h2
            have ⟨hy3_ne, h2eq⟩ := assoc_both_zero h1 h2_0 hx12_ne hy1_ne
            have hs12_val : s12 = (0 - y1) / (x2 - x1) := by
              dsimp only [s12, slope]; simp only [hx12_ne, ↓reduceIte, hy2_0]
            have hsL_val : slope x12 y12 x3 y3 = 3 * x12 ^ 2 / (2 * y12) := by
              unfold slope; simp only [hx12_3, ↓reduceIte]
            have hsR_val : slope x1 y1 x23 y23 = 3 * x1 ^ 2 / (2 * y1) := by
              unfold slope; simp only [hx23_1, ↓reduceIte]
            change (P + Q) + R = P + (Q + R)
            rw [hPQ_eq, hQR_eq, hLHS_eq, hRHS_eq, pt_inj, hsL_val, hsR_val, ← hx12_3, hx23_1]
            have h1x : (3 * x12 ^ 2 / (2 * y12)) ^ 2 - x12 - x12 =
                (3 * x12 ^ 2 / (2 * y12)) ^ 2 - 2 * x12 := by ring
            have h2x : (3 * x1 ^ 2 / (2 * y1)) ^ 2 - x1 - x1 =
                (3 * x1 ^ 2 / (2 * y1)) ^ 2 - 2 * x1 := by ring
            rw [h1x, h2x]
            dsimp only [x12, y12]
            rw [hs12_val]
            exact h2eq
          · -- Case 5b: dL = 0, dR ≠ 0
            have hx12_3 : x12 = x3 := (sub_eq_zero.mp hdL).symm
            have hy12_3 : y12 = y3 :=
              (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [h12c, h3, hx12_3])).resolve_right
                (hLne.resolve_left (not_not.mpr hx12_3))
            have hy12_ne : y12 ≠ 0 := by
              intro hz
              exact (hLne.resolve_left (not_not.mpr hx12_3)) (by rw [hz, ← hy12_3, hz, neg_zero])
            have hsL_def : slope x12 y12 x3 y3 = 3 * x12 ^ 2 / (2 * y12) := by
              unfold slope; simp only [hx12_3, ↓reduceIte]
            have ⟨hsRa, _⟩ := slope_spec h1 h23c hRne
            change (P + Q) + R = P + (Q + R)
            rw [hPQ_eq, hQR_eq, hLHS_eq, hRHS_eq, pt_inj]
            subst hx12_3; subst hy12_3
            exact assoc_dL_zero hs12a hs23a hs23b hy12_ne hsL_def hsRa hdR
        · by_cases hdR : x23 - x1 = 0
          · -- Case 5c: mirror of Case 5b via add_comm (swap P and R)
            have hx23_1 : x23 = x1 := sub_eq_zero.mp hdR
            have hy23_1 : y23 = y1 :=
              (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [h23c, h1, hx23_1])).resolve_right
                (fun h => (hRne.resolve_left (not_not.mpr hx23_1.symm)) (by rw [h, _root_.neg_neg]))
            have hy1_ne : y1 ≠ 0 := by
              intro hz
              exact (hRne.resolve_left (not_not.mpr hx23_1.symm))
                (by rw [hy23_1, hz, neg_zero])
            have hmirror : (R + Q) + P = R + (Q + P) := by
              have hRQ_eq : R + Q = AffinePt.pt x1 y1 h1 := by
                rw [add_comm R Q, hQR_eq, pt_inj]; exact ⟨hx23_1, hy23_1⟩
              have hQP_eq : Q + P = AffinePt.pt x12 y12 h12c := by
                rw [add_comm Q P]; exact hPQ_eq
              have hLne' : x1 ≠ x1 ∨ y1 ≠ -y1 := by
                right; intro h
                exact hy1_ne ((mul_eq_zero.mp (show 2 * y1 = 0 by linear_combination h)).resolve_left
                  (NeZero.ne (2 : K)))
              have hRne' : x3 ≠ x12 ∨ y3 ≠ -y12 := Or.inl (sub_ne_zero.mp hdL)
              rcases add_pt_of_not_neg (h1 := h1) (h2 := h1) hLne' with ⟨_, hLm⟩
              rcases add_pt_of_not_neg (h1 := h3) (h2 := h12c) hRne' with ⟨_, hRm⟩
              rw [hRQ_eq, hQP_eq, hLm, hRm, pt_inj]
              have hs32a : s23 * (x2 - x3) = y2 - y3 := by linear_combination -hs23a
              have hs32b : s23 * (y3 + y2) = x3 ^ 2 + x3 * x2 + x2 ^ 2 := by linear_combination hs23b
              have hx1_eq : x1 = s23 ^ 2 - x3 - x2 := by rw [← hx23_1]; dsimp only [x23]; ring
              have hy1_eq : y1 = s23 * (x3 - (s23 ^ 2 - x3 - x2)) - y3 := by
                rw [← hy23_1]; dsimp only [y23]; linear_combination -hs23a
              have hs21a' : s12 * ((s23 ^ 2 - x3 - x2) - x2) =
                  (s23 * (x3 - (s23 ^ 2 - x3 - x2)) - y3) - y2 := by
                rw [← hy1_eq, ← hx1_eq]; linear_combination -hs12a
              have hs21b' : s12 * (y2 + (s23 * (x3 - (s23 ^ 2 - x3 - x2)) - y3)) =
                  x2 ^ 2 + x2 * (s23 ^ 2 - x3 - x2) + (s23 ^ 2 - x3 - x2) ^ 2 := by
                rw [← hy1_eq, ← hx1_eq]; linear_combination hs12b
              have hx12_eq' : s12 ^ 2 - x2 - (s23 ^ 2 - x3 - x2) = x12 := by
                rw [← hx1_eq]; dsimp only [x12]; ring
              have hy12_eq' : s12 * (x2 - x12) - y2 = y12 := by
                dsimp only [y12]; linear_combination hs12a
              have ⟨hsRm_a, _⟩ := slope_spec h3 h12c hRne'
              have hsRm_a' : slope x3 y3 x12 y12 * ((s12 ^ 2 - x2 - (s23 ^ 2 - x3 - x2)) - x3) =
                  (s12 * (x2 - (s12 ^ 2 - x2 - (s23 ^ 2 - x3 - x2))) - y2) - y3 := by
                rw [hx12_eq', hy12_eq']; exact hsRm_a
              have hdRm' : (s12 ^ 2 - x2 - (s23 ^ 2 - x3 - x2)) - x3 ≠ 0 := by
                rw [hx12_eq']; intro h0; exact hdL (by linear_combination -h0)
              have hLm_eq : slope x1 y1 x1 y1 = 3 * x1 ^ 2 / (2 * y1) := by
                unfold slope; simp only [↓reduceIte]
              have hres :
                  let x23' := s23 ^ 2 - x3 - x2
                  let y23' := s23 * (x3 - x23') - y3
                  let x12' := s12 ^ 2 - x2 - x23'
                  let xLm := slope x1 y1 x1 y1 ^ 2 - x23' - x23'
                  let yLm := slope x1 y1 x1 y1 * (x23' - xLm) - y23'
                  let xRm := slope x3 y3 x12 y12 ^ 2 - x3 - x12'
                  let yRm := slope x3 y3 x12 y12 * (x3 - xRm) - y3
                  xLm = xRm ∧ yLm = yRm := by
                have hLm_def' : slope x1 y1 x1 y1 =
                    3 * (s23 ^ 2 - x3 - x2) ^ 2 /
                    (2 * (s23 * (x3 - (s23 ^ 2 - x3 - x2)) - y3)) := by
                  rw [← hy1_eq, ← hx1_eq]; exact hLm_eq
                have hy1_ne'' : s23 * (x3 - (s23 ^ 2 - x3 - x2)) - y3 ≠ 0 := by
                  rw [← hy1_eq]; exact hy1_ne
                exact assoc_dL_zero hs32a hs21a' hs21b' hy1_ne'' hLm_def' hsRm_a' hdRm'
              dsimp only at hres
              rw [hx12_eq', ← hy1_eq, ← hx1_eq] at hres
              exact hres
            change (P + Q) + R = P + (Q + R)
            calc (P + Q) + R = R + (P + Q) := add_comm _ _
              _ = R + (Q + P) := by rw [add_comm P Q]
              _ = (R + Q) + P := hmirror.symm
              _ = P + (R + Q) := add_comm _ _
              _ = P + (Q + R) := by rw [add_comm R Q]
          · -- Case 5a: dL ≠ 0, dR ≠ 0
            have ⟨hsLa, _⟩ := slope_spec h12c h3 hLne
            have ⟨hsRa, _⟩ := slope_spec h1 h23c hRne
            change (P + Q) + R = P + (Q + R)
            rw [hPQ_eq, hQR_eq, hLHS_eq, hRHS_eq, pt_inj]
            exact assoc_nondeg hs12a hs12b hs23a hs23b hsne hsLa hsRa hdL hdR

instance [NeZero (3 : K)] [NeZero (7 : K)] : AddCommGroup (AffinePt K) where
  add := add
  add_assoc := add_assoc
  zero := .inf
  zero_add := zero_add
  add_zero := add_zero
  nsmul := nsmulRec
  neg := neg
  zsmul := zsmulRec
  neg_add_cancel := fun p => by
    change -p + p = 0
    rw [add_comm, add_neg_cancel]
  add_comm := add_comm

end GroupOps

/-! ### Elementary cardinality bound `|AffinePt K| ≤ 2 * |K| + 1` -/

private def toOptionSub (p : AffinePt K) : Option { q : K × K // q.2 ^ 2 = q.1 ^ 3 + 7 } :=
  match p with
  | .inf => none
  | .pt x y h => some ⟨(x, y), h⟩

private def ofOptionSub : Option { q : K × K // q.2 ^ 2 = q.1 ^ 3 + 7 } → AffinePt K
  | none => .inf
  | some ⟨(x, y), h⟩ => .pt x y h

private def equivOptionSub :
    AffinePt K ≃ Option { q : K × K // q.2 ^ 2 = q.1 ^ 3 + 7 } where
  toFun := toOptionSub
  invFun := ofOptionSub
  left_inv := fun p => by cases p <;> rfl
  right_inv := fun o => by
    cases o with
    | none => rfl
    | some v => rcases v with ⟨⟨x, y⟩, h⟩; rfl

noncomputable instance [Fintype K] [DecidableEq K] : Fintype (AffinePt K) :=
  Fintype.ofEquiv _ equivOptionSub.symm

/-- Elementary bound: every `x : K` has at most 2 square roots `y`, so
`|AffinePt K| ≤ 2 * |K| + 1` (no Hasse bound needed). -/
theorem card_le_two_mul_add_one [Fintype K] [DecidableEq K] :
    Fintype.card (AffinePt K) ≤ 2 * Fintype.card K + 1 := by
  classical
  rw [Fintype.card_congr equivOptionSub, Fintype.card_option]
  suffices h : Fintype.card { q : K × K // q.2 ^ 2 = q.1 ^ 3 + 7 } ≤ 2 * Fintype.card K by
    omega
  rw [Fintype.card_subtype]
  have hsum :
      (Finset.univ.filter (fun q : K × K => q.2 ^ 2 = q.1 ^ 3 + 7)).card ≤
      ∑ x : K, (Finset.univ.filter (fun y : K => y ^ 2 = x ^ 3 + 7)).card := by
    have hsub : Finset.univ.filter (fun q : K × K => q.2 ^ 2 = q.1 ^ 3 + 7) ⊆
        Finset.univ.biUnion (fun x : K =>
          (Finset.univ.filter (fun y : K => y ^ 2 = x ^ 3 + 7)).image (fun y => (x, y))) := by
      intro ⟨x, y⟩ hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_filter, Prod.mk.injEq]
      exact ⟨x, y, hq, rfl, rfl⟩
    calc (Finset.univ.filter (fun q : K × K => q.2 ^ 2 = q.1 ^ 3 + 7)).card
        ≤ (Finset.univ.biUnion (fun x : K =>
            (Finset.univ.filter (fun y : K => y ^ 2 = x ^ 3 + 7)).image (fun y => (x, y)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ x : K, ((Finset.univ.filter (fun y : K => y ^ 2 = x ^ 3 + 7)).image
            (fun y => (x, y))).card := Finset.card_biUnion_le
      _ ≤ ∑ x : K, (Finset.univ.filter (fun y : K => y ^ 2 = x ^ 3 + 7)).card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
  have hle2 : ∀ x : K, (Finset.univ.filter (fun y : K => y ^ 2 = x ^ 3 + 7)).card ≤ 2 := by
    intro x
    by_cases hemp : (Finset.univ.filter (fun y : K => y ^ 2 = x ^ 3 + 7)).Nonempty
    · rcases hemp with ⟨y0, hy0⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy0
      have hsub : Finset.univ.filter (fun y : K => y ^ 2 = x ^ 3 + 7) ⊆ ({y0, -y0} : Finset K) := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact sq_eq_sq_iff_eq_or_eq_neg.mp (hy.trans hy0.symm)
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]
      omega
  calc (Finset.univ.filter (fun q : K × K => q.2 ^ 2 = q.1 ^ 3 + 7)).card
      ≤ ∑ x : K, (Finset.univ.filter (fun y : K => y ^ 2 = x ^ 3 + 7)).card := hsum
    _ ≤ ∑ _x : K, 2 := Finset.sum_le_sum (fun x _ => hle2 x)
    _ = 2 * Fintype.card K := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

end AffinePt

end Blanc.Chain.Secp256k1
