import Blanc.CL.Width

/-!
# `TickBitmap` and `BitMath` (v4-core `v4.0.0`): integer specification

`TickBitmap.nextInitializedTickWithinOneWord`, which a swap uses to find the next tick it may
cross, over a bitmap given as a function from word positions (`int16`) to `uint256` words.
`int24` arithmetic that the contract leaves unchecked wraps (`wrapI 24`); `sdiv`/`smod` round
toward zero (`Int.tdiv`, `Int.tmod`), as the EVM does.

`BitMath.mostSignificantBit` is `Nat.log2` (proved on words by the spike, `msbW_toNat`);
`BitMath.leastSignificantBit` is the index of the lowest set bit, `lsb`. Both revert on zero in
the contract; the callers here only apply them to nonzero words.
-/

namespace Blanc.CL

namespace BitMath

/-- The index of the lowest set bit, looking at most `n` bits up. -/
def lsbGo : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => if x % 2 = 1 then 0 else lsbGo n (x / 2) + 1

/-- `BitMath.leastSignificantBit` on a nonzero word. -/
def lsb (x : Nat) : Nat := lsbGo 256 x

/-- `BitMath.mostSignificantBit` on a nonzero word. -/
def msb (x : Nat) : Nat := Nat.log2 x

end BitMath

namespace TickBitmap

/-- `TickBitmap.compress`: `sdiv(tick, spacing) − slt(smod(tick, spacing), 0)` with the EVM's
`sdiv` and `smod` (a zero divisor gives zero, so a spacing of zero compresses every tick to 0, as
the contract does), the floor of `tick / spacing` for a positive spacing (`compress_of_pos`). -/
def compress (tick spacing : Int) : Int :=
  evmSDiv tick spacing - if evmSMod tick spacing < 0 then 1 else 0

/-- A spacing of zero compresses every tick to zero, as the EVM does (`sdiv` and `smod` by zero
give zero). The contract never reaches it: a pool's spacing is at least 1. -/
theorem compress_zero (tick : Int) : compress tick 0 = 0 := by
  unfold compress evmSDiv evmSMod
  rw [ite_eq_left rfl, ite_eq_left rfl]
  rfl

/-- For a positive spacing, `compress` is the floor of `tick / spacing`. -/
theorem compress_of_pos (tick : Int) {spacing : Int} (h : 0 < spacing) :
    compress tick spacing = tick / spacing := by
  have hs : spacing ≠ 0 := ne_of_gt h
  simp only [compress, evmSDiv, evmSMod, ite_eq_right hs]
  rw [Int.tdiv_eq_ediv, Int.tmod_eq_emod]
  have h1 := Int.emod_nonneg tick hs
  have h2 := Int.emod_lt_of_pos tick h
  by_cases ht : 0 ≤ tick
  · simp only [ht, true_or, ite_true]
    omega
  · by_cases hd : spacing ∣ tick
    · simp only [ht, hd, or_true, ite_true]
      omega
    · simp only [ht, hd, or_self, ite_false, Int.sign_eq_one_of_pos h]
      have h3 : tick % spacing ≠ 0 := fun e => hd (Int.dvd_of_emod_eq_zero e)
      omega

/-- `TickBitmap.position`: `(sar(8, tick), and(tick, 0xff))`. -/
def position (t : Int) : Int × Nat := (t >>> 8, (t % 256).toNat)

/-- `TickBitmap.nextInitializedTickWithinOneWord(tick, tickSpacing, lte)`: the next
initialised tick at or below (`lte`) or strictly above `tick` within one bitmap word, or the
word's last tick in that direction, with whether it is initialised. -/
def nextInitializedTickWithinOneWord (bitmap : Int → Nat) (tick spacing : Int) (lte : Bool) :
    Int × Bool :=
  let compressed := compress tick spacing
  if lte then
    let (wordPos, bitPos) := position compressed
    let mask := 2 ^ (bitPos + 1) - 1            -- `type(uint256).max >> (255 - bitPos)`
    let masked := bitmap wordPos &&& mask
    let initialized : Bool := masked != 0
    let off : Int := if initialized then (bitPos - BitMath.msb masked : Nat) else bitPos
    (wrapI 24 (wrapI 24 (compressed - off) * spacing), initialized)
  else
    let c := wrapI 24 (compressed + 1)
    let (wordPos, bitPos) := position c
    let mask := 2 ^ 256 - 2 ^ bitPos             -- `~((1 << bitPos) - 1)`
    let masked := bitmap wordPos &&& mask
    let initialized : Bool := masked != 0
    let off : Int := if initialized then (BitMath.lsb masked - bitPos : Nat) else (255 - bitPos : Nat)
    (wrapI 24 (wrapI 24 (c + off) * spacing), initialized)

end TickBitmap

/-! ### The bits of a word, and the `int24` arithmetic of the search does not wrap -/

theorem foldBits_spec (c : Nat → Prop) [DecidablePred c] : ∀ n : Nat,
    (List.range n).foldl (fun acc b => if c b then acc + 2 ^ b else acc) 0 < 2 ^ n ∧
    ∀ j < n, ((List.range n).foldl (fun acc b => if c b then acc + 2 ^ b else acc) 0).testBit j
      = decide (c j)
  | 0 => ⟨by simp only [List.range_zero, List.foldl_nil, pow_zero, Nat.lt_one_iff],
      fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := foldBits_spec c n
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range n).foldl (fun acc b => if c b then acc + 2 ^ b else acc) 0 = F at ih1 ih2
    have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    by_cases hc : c n
    · rw [if_pos hc]
      refine ⟨by omega, fun j hj => ?_⟩
      rw [Nat.add_comm]
      rcases Nat.lt_or_ge j n with h | h
      · rw [Nat.testBit_two_pow_add_gt h, ih2 j h]
      · have : j = n := by omega
        subst this
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow ih1, decide_eq_true hc]
        rfl
    · rw [if_neg hc]
      refine ⟨by omega, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j n with h | h
      · exact ih2 j h
      · have : j = n := by omega
        subst this
        rw [Nat.testBit_lt_two_pow ih1, decide_eq_false hc]

theorem lsbGo_spec : ∀ (n x : Nat), x ≠ 0 → x < 2 ^ n →
    BitMath.lsbGo n x < n ∧ x.testBit (BitMath.lsbGo n x) = true ∧
      ∀ j < BitMath.lsbGo n x, x.testBit j = false
  | 0, x, h0, h1 => absurd (by rw [pow_zero] at h1; omega) h0
  | n + 1, x, h0, h1 => by
    unfold BitMath.lsbGo
    by_cases hx : x % 2 = 1
    · rw [if_pos hx]
      exact ⟨by omega, by rw [Nat.testBit_zero, decide_eq_true hx],
        fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    · rw [if_neg hx]
      have h0' : x / 2 ≠ 0 := by omega
      have h1' : x / 2 < 2 ^ n := by rw [pow_succ] at h1; omega
      obtain ⟨a, b, c⟩ := lsbGo_spec n (x / 2) h0' h1'
      refine ⟨by omega, by rw [Nat.testBit_succ]; exact b, fun j hj => ?_⟩
      cases j with
      | zero => rw [Nat.testBit_zero, decide_eq_false hx]
      | succ j => rw [Nat.testBit_succ]; exact c j (by omega)

theorem mask_gt_testBit {b : Nat} (hb : b ≤ 256) (j : Nat) :
    (2 ^ 256 - 2 ^ b).testBit j = decide (b ≤ j ∧ j < 256) := by
  have e : 2 ^ 256 - 2 ^ b = (2 ^ (256 - b) - 1) <<< b := by
    rw [Nat.shiftLeft_eq, Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hb]
  rw [e, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases h : b ≤ j
  · have h1 : decide (j ≥ b) = true := decide_eq_true h
    rw [h1, Bool.true_and]
    by_cases h2 : j < 256
    · rw [decide_eq_true (by omega : j - b < 256 - b), decide_eq_true ⟨h, h2⟩]
    · rw [decide_eq_false (by omega : ¬ j - b < 256 - b), decide_eq_false (by omega)]
  · rw [decide_eq_false (by omega : ¬ j ≥ b), Bool.false_and, decide_eq_false (by omega)]

theorem lte_eq {t s c m off : Int} (hs1 : 1 ≤ s) (hs2 : s ≤ 32767) (ht1 : -887273 ≤ t)
    (ht2 : t ≤ 887272) (e1 : s * c + m = t) (e2 : 0 ≤ m) (e3 : m < s) (h0 : 0 ≤ off)
    (hb : off ≤ c % 256) :
    wrapI 24 (wrapI 24 (c - off) * s) = (c - off) * s := by
  have hs0 : 0 < s := by omega
  have f1 := Int.mul_ediv_add_emod c 256
  have f2 := Int.emod_nonneg c (by norm_num only : (256 : Int) ≠ 0)
  have f3 := Int.emod_lt_of_pos c (by norm_num only : (0 : Int) < 256)
  generalize c / 256 = k at *
  generalize c % 256 = r at *
  have hc1 : -887273 ≤ c := by nlinarith
  have hc2 : c ≤ 887272 := by nlinarith
  rw [wrapI24_of_bounds (x := c - off) (by omega) (by omega)]
  have hsr : s * r ≤ 255 * s := by nlinarith
  have hso : 0 ≤ off * s := by nlinarith
  have hlow : -8388608 ≤ (c - off) * s := by
    have h256 : 256 * k * s ≤ (c - off) * s := by nlinarith
    by_cases hk1 : -1 ≤ k
    · nlinarith
    · have : s * 256 * k ≥ -887273 - 256 * s := by nlinarith
      nlinarith
  have hup : (c - off) * s ≤ t := by nlinarith
  rw [wrapI24_of_bounds hlow (by omega)]

theorem gt_eq {t s c m off : Int} (hs1 : 1 ≤ s) (hs2 : s ≤ 32767) (ht1 : -887273 ≤ t)
    (ht2 : t ≤ 887272) (e1 : s * c + m = t) (e2 : 0 ≤ m) (e3 : m < s) (h0 : 0 ≤ off)
    (hb : off ≤ 256 - (c + 1) % 256) :
    wrapI 24 (wrapI 24 (c + 1 + off) * s) = (c + 1 + off) * s := by
  have hs0 : 0 < s := by omega
  have f1 := Int.mul_ediv_add_emod (c + 1) 256
  have f2 := Int.emod_nonneg (c + 1) (by norm_num only : (256 : Int) ≠ 0)
  have f3 := Int.emod_lt_of_pos (c + 1) (by norm_num only : (0 : Int) < 256)
  generalize (c + 1) / 256 = k at *
  generalize (c + 1) % 256 = r at *
  have hc1 : -887273 ≤ c := by nlinarith
  have hc2 : c ≤ 887272 := by nlinarith
  rw [wrapI24_of_bounds (x := c + 1 + off) (by omega) (by omega)]
  have hso : 0 ≤ off * s := by nlinarith
  have hup : (c + 1 + off) * s < 8388608 := by
    have h256 : (c + 1 + off) * s ≤ (256 * k + 256) * s := by nlinarith
    by_cases hk1 : k ≤ 0
    · nlinarith
    · have : 255 * s ≤ s * c := by nlinarith
      nlinarith
  have hlow : -8388608 ≤ (c + 1 + off) * s := by nlinarith
  rw [wrapI24_of_bounds hlow hup]

/-! ### The search against a bitmap read from the gross liquidity of the ticks

`nextInitializedTickWithinOneWord`, run on a bitmap whose bit for compressed index `256·w + j` is set
exactly when the tick `(256·w + j)·spacing` has gross liquidity, with every tick that has gross
liquidity a multiple of the spacing, returns:

* searching at or below (`lte`): a tick `tn ≤ τ` such that no tick in `(tn, τ]` has gross
  liquidity, and the flag is set exactly when `tn` has gross liquidity (`nextInit_lte_spec`);
* searching above: a tick `tn > τ` such that no tick in `(τ, tn)` has gross liquidity, and the
  flag is set exactly when `tn` has (`nextInit_gt_spec`). -/

section Search

variable (W G : Int → Nat) {sp τ : Int}

/-- **Searching at or below.** -/
theorem nextInit_lte_spec (hs1 : 1 ≤ sp) (hs2 : sp ≤ 32767)
    (hτ1 : -887273 ≤ τ) (hτ2 : τ ≤ 887272)
    (hW : ∀ w (j : Nat), j < 256 → (W w).testBit j = decide (0 < G ((w * 256 + j) * sp)))
    (hal : ∀ t, 0 < G t → t % sp = 0) :
    (TickBitmap.nextInitializedTickWithinOneWord W τ sp true).1 ≤ τ ∧
    (∀ t, (TickBitmap.nextInitializedTickWithinOneWord W τ sp true).1 < t → t ≤ τ → G t = 0) ∧
    ((TickBitmap.nextInitializedTickWithinOneWord W τ sp true).2 = true ↔
      0 < G (TickBitmap.nextInitializedTickWithinOneWord W τ sp true).1) := by
  have hs0 : (0 : Int) < sp := by omega
  have hle : ∀ u, u * sp ≤ τ → u ≤ τ / sp := fun u h => (Int.le_ediv_iff_mul_le hs0).mpr h
  have hdec : ∀ t, 0 < G t → t = t / sp * sp := fun t h => by
    have := hal t h; have := Int.mul_ediv_add_emod t sp; rw [Int.mul_comm] at this; omega
  have e1 := Int.mul_ediv_add_emod τ sp
  have e2 := Int.emod_nonneg τ (ne_of_gt hs0)
  have e3 := Int.emod_lt_of_pos τ hs0
  have hsh : (τ / sp) >>> 8 = τ / sp / 256 := by rw [Int.shiftRight_eq_div_pow]; norm_num only
  unfold TickBitmap.nextInitializedTickWithinOneWord TickBitmap.position
  rw [TickBitmap.compress_of_pos τ hs0]
  simp only [ite_true]
  rw [hsh]
  generalize τ % sp = m at e1 e2 e3
  generalize τ / sp = c at *
  have f1 := Int.mul_ediv_add_emod c 256
  have f2 := Int.emod_nonneg c (by norm_num only : (256 : Int) ≠ 0)
  have f3 := Int.emod_lt_of_pos c (by norm_num only : (0 : Int) < 256)
  generalize hbp : (c % 256).toNat = bp
  have hbpv : (bp : Int) = c % 256 := by rw [← hbp]; omega
  generalize c / 256 = wp at f1
  generalize hM : W wp &&& (2 ^ (bp + 1) - 1) = M
  have hbitT : ∀ u, wp * 256 ≤ u → u ≤ c → M.testBit (u - wp * 256).toNat = decide (0 < G (u * sp)) := by
    intro u h1 h2
    rw [← hM, Nat.testBit_and, Nat.testBit_two_pow_sub_one, hW wp _ (by omega),
      decide_eq_true (by omega : (u - wp * 256).toNat < bp + 1), Bool.and_true]
    have : wp * 256 + ((u - wp * 256).toNat : Int) = u := by omega
    rw [this]
  have hcs : sp * c ≤ τ := by omega
  by_cases hM0 : M = 0
  · have hb : (M != 0) = false := by rw [hM0]; rfl
    simp only [hb, Bool.false_eq_true, ite_false]
    rw [lte_eq hs1 hs2 hτ1 hτ2 e1 e2 e3 (by omega) (by omega)]
    refine ⟨by nlinarith, fun t h1 h2 => ?_, ⟨fun h => absurd h (by decide), fun h => ?_⟩⟩
    · by_contra hG
      have hG' : 0 < G t := Nat.pos_of_ne_zero hG
      have ht := hdec t hG'
      have hu1 : t / sp ≤ c := hle _ (by rw [← ht]; exact h2)
      have hu2 : c - bp < t / sp := Int.lt_of_mul_lt_mul_right (by rw [← ht]; exact h1) (by omega)
      have := hbitT (t / sp) (by omega) hu1
      rw [← ht, decide_eq_true hG', hM0, Nat.zero_testBit] at this
      exact Bool.false_ne_true this
    · have := hbitT (c - bp) (by omega) (by omega)
      rw [decide_eq_true h, hM0, Nat.zero_testBit] at this
      exact absurd this Bool.false_ne_true
  · have hb : (M != 0) = true := by simp only [bne_iff_ne, ne_eq, hM0, not_false_eq_true]
    simp only [hb, ite_true]
    have hmb := Nat.testBit_log2 hM0
    have hgt : ∀ j, Nat.log2 M < j → M.testBit j = false := fun j hj =>
      Nat.testBit_lt_two_pow (lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by norm_num only) hj))
    have hmle : Nat.log2 M ≤ bp := by
      by_contra hc
      have hx : M.testBit (Nat.log2 M)
          = ((W wp).testBit (Nat.log2 M) && decide (Nat.log2 M < bp + 1)) := by
        rw [← Nat.testBit_two_pow_sub_one, ← Nat.testBit_and, hM]
      rw [hmb, decide_eq_false (by omega : ¬ Nat.log2 M < bp + 1), Bool.and_false] at hx
      exact Bool.false_ne_true hx.symm
    unfold BitMath.msb
    rw [lte_eq hs1 hs2 hτ1 hτ2 e1 e2 e3 (by omega) (by omega)]
    have hu0 : c - ((bp - Nat.log2 M : Nat) : Int) = wp * 256 + (Nat.log2 M : Int) := by omega
    rw [hu0]
    refine ⟨by nlinarith, fun t h1 h2 => ?_, ⟨fun _ => ?_, fun _ => by first | rfl | trivial⟩⟩
    · by_contra hG
      have hG' : 0 < G t := Nat.pos_of_ne_zero hG
      have ht := hdec t hG'
      have hu1 : t / sp ≤ c := hle _ (by rw [← ht]; exact h2)
      have hu2 : wp * 256 + (Nat.log2 M : Int) < t / sp :=
        Int.lt_of_mul_lt_mul_right (by rw [← ht]; exact h1) (by omega)
      have := hbitT (t / sp) (by omega) hu1
      rw [← ht, decide_eq_true hG', hgt _ (by omega)] at this
      exact Bool.false_ne_true this
    · have := hbitT (wp * 256 + (Nat.log2 M : Int)) (by omega) (by omega)
      have e : (wp * 256 + (Nat.log2 M : Int) - wp * 256).toNat = Nat.log2 M := by omega
      rw [e, hmb] at this
      exact of_decide_eq_true this.symm

/-- **Searching above.** -/
theorem nextInit_gt_spec (hs1 : 1 ≤ sp) (hs2 : sp ≤ 32767)
    (hτ1 : -887273 ≤ τ) (hτ2 : τ ≤ 887272) (hWlt : ∀ w, W w < 2 ^ 256)
    (hW : ∀ w (j : Nat), j < 256 → (W w).testBit j = decide (0 < G ((w * 256 + j) * sp)))
    (hal : ∀ t, 0 < G t → t % sp = 0) :
    τ < (TickBitmap.nextInitializedTickWithinOneWord W τ sp false).1 ∧
    (∀ t, τ < t → t < (TickBitmap.nextInitializedTickWithinOneWord W τ sp false).1 → G t = 0) ∧
    ((TickBitmap.nextInitializedTickWithinOneWord W τ sp false).2 = true ↔
      0 < G (TickBitmap.nextInitializedTickWithinOneWord W τ sp false).1) := by
  have hs0 : (0 : Int) < sp := by omega
  have hlt : ∀ u, τ < u * sp → τ / sp < u := fun u h => (Int.ediv_lt_iff_lt_mul hs0).mpr h
  have hdec : ∀ t, 0 < G t → t = t / sp * sp := fun t h => by
    have := hal t h; have := Int.mul_ediv_add_emod t sp; rw [Int.mul_comm] at this; omega
  have e1 := Int.mul_ediv_add_emod τ sp
  have e2 := Int.emod_nonneg τ (ne_of_gt hs0)
  have e3 := Int.emod_lt_of_pos τ hs0
  have hc1 : -887273 ≤ τ / sp := by nlinarith
  have hc2 : τ / sp ≤ 887272 := by nlinarith
  unfold TickBitmap.nextInitializedTickWithinOneWord TickBitmap.position
  rw [TickBitmap.compress_of_pos τ hs0]
  simp only [Bool.false_eq_true, ite_false]
  rw [wrapI24_of_bounds (x := τ / sp + 1) (by omega) (by omega)]
  have hsh : (τ / sp + 1) >>> 8 = (τ / sp + 1) / 256 := by
    rw [Int.shiftRight_eq_div_pow]; norm_num only
  rw [hsh]
  generalize τ % sp = m at e1 e2 e3
  generalize τ / sp = c at *
  have f1 := Int.mul_ediv_add_emod (c + 1) 256
  have f2 := Int.emod_nonneg (c + 1) (by norm_num only : (256 : Int) ≠ 0)
  have f3 := Int.emod_lt_of_pos (c + 1) (by norm_num only : (0 : Int) < 256)
  generalize hbp : ((c + 1) % 256).toNat = bp
  have hbpv : (bp : Int) = (c + 1) % 256 := by rw [← hbp]; omega
  generalize (c + 1) / 256 = wp at f1
  generalize hM : W wp &&& (2 ^ 256 - 2 ^ bp) = M
  have hMlt : M < 2 ^ 256 := by rw [← hM]; exact lt_of_le_of_lt Nat.and_le_left (hWlt wp)
  have hbits : ∀ j, M.testBit j = true → bp ≤ j ∧ j < 256 := by
    intro j hj
    rw [← hM, Nat.testBit_and, mask_gt_testBit (by omega)] at hj
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp hj).2
  have hbitT : ∀ u, c + 1 ≤ u → u ≤ wp * 256 + 255 →
      M.testBit (u - wp * 256).toNat = decide (0 < G (u * sp)) := by
    intro u h1 h2
    rw [← hM, Nat.testBit_and, mask_gt_testBit (by omega), hW wp _ (by omega),
      decide_eq_true (by omega : bp ≤ (u - wp * 256).toNat ∧ (u - wp * 256).toNat < 256),
      Bool.and_true]
    have : wp * 256 + ((u - wp * 256).toNat : Int) = u := by omega
    rw [this]
  have hcs : τ < sp * c + sp := by omega
  by_cases hM0 : M = 0
  · have hb : (M != 0) = false := by rw [hM0]; rfl
    simp only [hb, Bool.false_eq_true, ite_false]
    rw [gt_eq hs1 hs2 hτ1 hτ2 e1 e2 e3 (by omega) (by omega)]
    have hu0 : c + 1 + ((255 - bp : Nat) : Int) = wp * 256 + 255 := by omega
    rw [hu0]
    refine ⟨by nlinarith, fun t h1 h2 => ?_, ⟨fun h => absurd h (by decide), fun h => ?_⟩⟩
    · by_contra hG
      have hG' : 0 < G t := Nat.pos_of_ne_zero hG
      have ht := hdec t hG'
      have hu1 : c < t / sp := hlt _ (by rw [← ht]; exact h1)
      have hu2 : t / sp < wp * 256 + 255 :=
        Int.lt_of_mul_lt_mul_right (by rw [← ht]; exact h2) (by omega)
      have := hbitT (t / sp) (by omega) (by omega)
      rw [← ht, decide_eq_true hG', hM0, Nat.zero_testBit] at this
      exact Bool.false_ne_true this
    · have := hbitT (wp * 256 + 255) (by omega) (le_refl _)
      rw [decide_eq_true h, hM0, Nat.zero_testBit] at this
      exact absurd this Bool.false_ne_true
  · have hb : (M != 0) = true := by simp only [bne_iff_ne, ne_eq, hM0, not_false_eq_true]
    simp only [hb, ite_true]
    obtain ⟨hl1, hl2, hl3⟩ := lsbGo_spec 256 M hM0 hMlt
    unfold BitMath.lsb
    have hlb := hbits _ hl2
    rw [gt_eq hs1 hs2 hτ1 hτ2 e1 e2 e3 (by omega) (by omega)]
    have hu0 : c + 1 + ((BitMath.lsbGo 256 M - bp : Nat) : Int)
        = wp * 256 + (BitMath.lsbGo 256 M : Int) := by omega
    rw [hu0]
    refine ⟨by nlinarith, fun t h1 h2 => ?_, ⟨fun _ => ?_, fun _ => by first | rfl | trivial⟩⟩
    · by_contra hG
      have hG' : 0 < G t := Nat.pos_of_ne_zero hG
      have ht := hdec t hG'
      have hu1 : c < t / sp := hlt _ (by rw [← ht]; exact h1)
      have hu2 : t / sp < wp * 256 + (BitMath.lsbGo 256 M : Int) :=
        Int.lt_of_mul_lt_mul_right (by rw [← ht]; exact h2) (by omega)
      have := hbitT (t / sp) (by omega) (by omega)
      rw [← ht, decide_eq_true hG', hl3 _ (by omega)] at this
      exact Bool.false_ne_true this
    · have := hbitT (wp * 256 + (BitMath.lsbGo 256 M : Int)) (by omega) (by omega)
      have e : (wp * 256 + (BitMath.lsbGo 256 M : Int) - wp * 256).toNat = BitMath.lsbGo 256 M := by
        omega
      rw [e, hl2] at this
      exact of_decide_eq_true this.symm

end Search

end Blanc.CL
