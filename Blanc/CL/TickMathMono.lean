import Blanc.CL.TickMath

/-!
# The tick price is strictly increasing

`sqrtPriceAtTick t < sqrtPriceAtTick (t + 1)` for every tick `t` with
`-887272 ≤ t < 887272` (`sqrtPriceAtTick_strictMono_step`), and hence strict monotonicity on the
whole tick range (`sqrtPriceAtTick_lt`).

Route. `ratioAtAbs a` multiplies a Q128.128 register by one constant per set bit of `a`, lowest
bit first, truncating after each step. Going from `a` to `a + 1` clears the trailing ones of `a`
and sets the next bit `k`, and leaves the bits above `k` alone. Up to bit `k` the two registers
are the product of the constants below `k` (for `a`) and the constant of bit `k` (for `a + 1`);
the bits above apply the same monotone truncated multiplications to both, and the gap between
two registers shrinks under one of them no faster than the truncated product of the gap itself
(`mulShr_add_le`). The worst case over the bits above is to apply all of them (`ratioAll`), so
twenty evaluations, folded into `worstGap`, bound the drop of the ratio below for every `a`:
`ratioAtAbs (a + 1) + 2^33 ≤ ratioAtAbs a` (`ratioAtAbs_succ_add_le`). The two roundings of the
price (the reciprocal for positive ticks and the division by `2^32` rounding up) lose less
than that.
-/

namespace Blanc.CL.TickMath

/-- Apply every constant of `cs`: the least the bits above a position can leave of a register. -/
def ratioAll : List Nat → Nat → Nat
  | [], x => x
  | c :: cs, x => ratioAll cs (mulShr x c)

/-- The least drop of the ratio from `m` to `m + 1` over the constants `cs`, from registers `x`
(for `m`) and `y` (for `m + 1`). The empty list is the impossible case `m + 1 ≥ 2^0`, given
the value `q128` so that it never decides the minimum. -/
def worstGap : List Nat → Nat → Nat → Nat
  | [], _, _ => q128
  | c :: cs, x, y => min (ratioAll cs (x - mulShr y c)) (worstGap cs (mulShr x c) y)

theorem ratioGo_nil (a x : Nat) : ratioGo [] a x = x := rfl

theorem ratioGo_cons (c : Nat) (cs : List Nat) (a x : Nat) :
    ratioGo (c :: cs) a x = ratioGo cs (a / 2) (if a % 2 = 1 then mulShr x c else x) := rfl

theorem mulShr_mono {x y : Nat} (c : Nat) (h : x ≤ y) : mulShr x c ≤ mulShr y c :=
  Nat.div_le_div_right (Nat.mul_le_mul_right c h)

theorem mulShr_le (x : Nat) {c : Nat} (hc : c ≤ q128) : mulShr x c ≤ x := by
  unfold mulShr
  calc x * c / q128 ≤ x * q128 / q128 := Nat.div_le_div_right (Nat.mul_le_mul_left x hc)
    _ = x := Nat.mul_div_cancel x (by decide)

theorem mulShr_add_le (x d c : Nat) : mulShr x c + mulShr d c ≤ mulShr (x + d) c := by
  unfold mulShr
  rw [Nat.add_mul]
  exact Nat.div_add_div_le_add_div

theorem mulShr_zero (c : Nat) : mulShr 0 c = 0 := by
  unfold mulShr
  rw [Nat.zero_mul, Nat.zero_div]

theorem mulShr_q128 (c : Nat) : mulShr q128 c = c := by
  unfold mulShr
  rw [Nat.mul_comm]
  exact Nat.mul_div_cancel c (by decide)

theorem ratioAll_zero : ∀ cs : List Nat, ratioAll cs 0 = 0
  | [] => rfl
  | c :: cs => by
      show ratioAll cs (mulShr 0 c) = 0
      rw [mulShr_zero]
      exact ratioAll_zero cs

theorem ratioAll_mono : ∀ (cs : List Nat) {x y : Nat}, x ≤ y → ratioAll cs x ≤ ratioAll cs y
  | [], _, _, h => h
  | c :: cs, _, _, h => ratioAll_mono cs (mulShr_mono c h)

theorem ratioGo_mono :
    ∀ (cs : List Nat) (a : Nat) {x y : Nat}, x ≤ y → ratioGo cs a x ≤ ratioGo cs a y
  | [], _, _, _, h => h
  | c :: cs, a, x, y, h => by
      rw [ratioGo_cons, ratioGo_cons]
      apply ratioGo_mono cs
      split
      · exact mulShr_mono c h
      · exact h

theorem ratioGo_le :
    ∀ (cs : List Nat), (∀ c ∈ cs, c ≤ q128) → ∀ (a x : Nat), ratioGo cs a x ≤ x
  | [], _, _, _ => Nat.le_refl _
  | c :: cs, hcs, a, x => by
      rw [ratioGo_cons]
      have hc : c ≤ q128 := hcs c (List.mem_cons_self ..)
      have ht : ∀ c' ∈ cs, c' ≤ q128 := fun c' h => hcs c' (List.mem_cons_of_mem _ h)
      refine Nat.le_trans (ratioGo_le cs ht _ _) ?_
      split
      · exact mulShr_le x hc
      · exact Nat.le_refl _

theorem ratioAll_le_ratioGo :
    ∀ (cs : List Nat), (∀ c ∈ cs, c ≤ q128) → ∀ (a x : Nat), ratioAll cs x ≤ ratioGo cs a x
  | [], _, _, _ => Nat.le_refl _
  | c :: cs, hcs, a, x => by
      rw [ratioGo_cons]
      have hc : c ≤ q128 := hcs c (List.mem_cons_self ..)
      have ht : ∀ c' ∈ cs, c' ≤ q128 := fun c' h => hcs c' (List.mem_cons_of_mem _ h)
      show ratioAll cs (mulShr x c) ≤ _
      split
      · exact ratioAll_le_ratioGo cs ht _ _
      · exact Nat.le_trans (ratioAll_mono cs (mulShr_le x hc)) (ratioAll_le_ratioGo cs ht _ _)

/-- The gap between two registers survives the remaining bits at least as the worst-case product
of the gap itself. -/
theorem ratioGo_add_ratioAll_le :
    ∀ (cs : List Nat), (∀ c ∈ cs, c ≤ q128) → ∀ (a : Nat) {x y d : Nat}, y + d ≤ x →
      ratioGo cs a y + ratioAll cs d ≤ ratioGo cs a x
  | [], _, _, _, _, _, h => h
  | c :: cs, hcs, a, x, y, d, h => by
      rw [ratioGo_cons, ratioGo_cons]
      have hc : c ≤ q128 := hcs c (List.mem_cons_self ..)
      have ht : ∀ c' ∈ cs, c' ≤ q128 := fun c' h => hcs c' (List.mem_cons_of_mem _ h)
      show _ + ratioAll cs (mulShr d c) ≤ _
      split
      · apply ratioGo_add_ratioAll_le cs ht
        exact Nat.le_trans (mulShr_add_le y d c) (mulShr_mono c h)
      · apply ratioGo_add_ratioAll_le cs ht
        have := mulShr_le d hc
        omega

/-- The drop from `m` to `m + 1`. -/
theorem ratioGo_succ_add_worstGap_le :
    ∀ (cs : List Nat), (∀ c ∈ cs, c ≤ q128) → ∀ (m x y : Nat), m + 1 < 2 ^ cs.length →
      1 ≤ worstGap cs x y → ratioGo cs (m + 1) y + worstGap cs x y ≤ ratioGo cs m x
  | [], _, _, _, _, hm, _ => by
      have : (2 : Nat) ^ ([] : List Nat).length = 1 := rfl
      omega
  | c :: cs, hcs, m, x, y, hm, hw => by
      have ht : ∀ c' ∈ cs, c' ≤ q128 := fun c' h => hcs c' (List.mem_cons_of_mem _ h)
      have hw' : worstGap (c :: cs) x y =
          min (ratioAll cs (x - mulShr y c)) (worstGap cs (mulShr x c) y) := rfl
      rw [ratioGo_cons, ratioGo_cons, hw']
      rw [hw'] at hw
      have hlen : (2 : Nat) ^ (c :: cs).length = 2 * 2 ^ cs.length := by
        rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]
      rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2
      · -- bit 0 of `m` clear: `m + 1` sets it, the bits above agree
        have h1 : (m + 1) % 2 = 1 := by omega
        have h2 : (m + 1) / 2 = m / 2 := by omega
        rw [ite_eq_left h1, ite_eq_right (by omega), h2]
        have hpos : 1 ≤ ratioAll cs (x - mulShr y c) := Nat.le_trans hw (Nat.min_le_left _ _)
        have hle : mulShr y c ≤ x := by
          by_contra hlt
          have h0 : x - mulShr y c = 0 := by omega
          rw [h0, ratioAll_zero] at hpos
          omega
        have key := ratioGo_add_ratioAll_le cs ht (m / 2)
          (x := x) (y := mulShr y c) (d := x - mulShr y c) (by omega)
        have := Nat.min_le_left (ratioAll cs (x - mulShr y c)) (worstGap cs (mulShr x c) y)
        omega
      · -- bit 0 of `m` set: the carry moves up
        have h1 : ¬ (m + 1) % 2 = 1 := by omega
        have h2 : (m + 1) / 2 = m / 2 + 1 := by omega
        rw [ite_eq_right h1, ite_eq_left hm2, h2]
        have hm' : m / 2 + 1 < 2 ^ cs.length := by omega
        have hpos : 1 ≤ worstGap cs (mulShr x c) y := Nat.le_trans hw (Nat.min_le_right _ _)
        have key := ratioGo_succ_add_worstGap_le cs ht (m / 2) (mulShr x c) y hm' hpos
        have := Nat.min_le_right (ratioAll cs (x - mulShr y c)) (worstGap cs (mulShr x c) y)
        omega

/-! ## The twenty evaluations -/

theorem tickConsts_le : ∀ c ∈ tickConsts, c ≤ q128 := by decide

theorem tickConsts_length : tickConsts.length = 20 := rfl

/-- The least drop of the ratio over all twenty bit positions (it is `290014808618`, about
`2^38`, at bit 0). -/
theorem worstGap_tickConsts : 2 ^ 33 ≤ worstGap tickConsts q128 q128 := by decide

/-- The least the ratio can be (all twenty constants applied; about `2^52`). -/
theorem one_le_ratioAll_tickConsts : 1 ≤ ratioAll tickConsts q128 := by decide

theorem ratioAtAbs_le (a : Nat) : ratioAtAbs a ≤ q128 :=
  ratioGo_le tickConsts tickConsts_le a q128

theorem one_le_ratioAtAbs (a : Nat) : 1 ≤ ratioAtAbs a :=
  Nat.le_trans one_le_ratioAll_tickConsts (ratioAll_le_ratioGo tickConsts tickConsts_le a q128)

/-- The ratio drops by at least `2^33` at every step of `|tick|` within the bit width. -/
theorem ratioAtAbs_succ_add_le {a : Nat} (ha : a + 1 < 2 ^ 20) :
    ratioAtAbs (a + 1) + 2 ^ 33 ≤ ratioAtAbs a := by
  have h := ratioGo_succ_add_worstGap_le tickConsts tickConsts_le a q128 q128
    (by rw [tickConsts_length]; exact ha)
    (Nat.le_trans (by decide) worstGap_tickConsts)
  unfold ratioAtAbs
  have := worstGap_tickConsts
  omega

/-! ## The two roundings -/

theorem ceilDiv32_lt {x y : Nat} (h : x + 2 ^ 32 ≤ y) :
    (x + 4294967295) / 4294967296 < (y + 4294967295) / 4294967296 := by
  have : (2 : Nat) ^ 32 = 4294967296 := rfl
  omega

/-- The reciprocal `(2^256 - 1) / r` keeps a drop of `2^33` in `r ≤ 2^128` as a rise of at
least `2^32`. -/
theorem recip_add_le {x y : Nat} (hy : 1 ≤ y) (hxy : y + 2 ^ 33 ≤ x) (hx : x ≤ q128) :
    u256Max / x + 2 ^ 32 ≤ u256Max / y := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have hM : u256Max = q128 * q128 - 1 := rfl
  have hxpos : 0 < x := by omega
  set q := u256Max / x with hq
  have hq1 : q * x ≤ u256Max := Nat.div_mul_le_self _ _
  have hq2 : u256Max < (q + 1) * x := by
    have h1 := Nat.div_add_mod u256Max x
    have h2 := Nat.mod_lt u256Max hxpos
    rw [← hq] at h1
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  -- `q + 1 ≥ 2^128`: otherwise `(q + 1) * x ≤ (2^128 - 1) * 2^128 < u256Max`
  have hq3 : q128 ≤ q + 1 := by
    by_contra hlt
    have h1 : (q + 1) * x ≤ (q128 - 1) * q128 :=
      Nat.mul_le_mul (by omega) hx
    have h2 : (q128 - 1) * q128 < u256Max := by decide
    omega
  -- `(q + 2^32) * y ≤ (q + 2^32) * (x - 2^33) ≤ q * x ≤ u256Max`
  have hyx : y ≤ x - 2 ^ 33 := by omega
  have h4 : (q + 2 ^ 32) * y ≤ (q + 2 ^ 32) * (x - 2 ^ 33) := Nat.mul_le_mul_left _ hyx
  have h5 : (q + 2 ^ 32) * (x - 2 ^ 33) ≤ q * x := by
    have hx33 : 2 ^ 33 ≤ x := by omega
    obtain ⟨e, rfl⟩ : ∃ e, x = e + 2 ^ 33 := ⟨x - 2 ^ 33, by omega⟩
    rw [Nat.add_sub_cancel]
    -- `(q + 2^32) * e ≤ q * (e + 2^33)` iff `2^32 * e ≤ 2^33 * q`, and `e ≤ 2^128 ≤ q + 1`
    nlinarith
  omega

/-! ## Strict monotonicity -/

theorem natAbs_le_maxTick_lt {t : Int} (h1 : -887272 ≤ t) (h2 : t ≤ 887272) :
    t.natAbs < 2 ^ 20 := by
  omega

/-- **The tick price rises at every tick**: for `-887272 ≤ t < 887272`,
`getSqrtPriceAtTick t < getSqrtPriceAtTick (t + 1)`. -/
theorem sqrtPriceAtTick_strictMono_step {t : Int} (h1 : -887272 ≤ t) (h2 : t < 887272) :
    sqrtPriceAtTick t < sqrtPriceAtTick (t + 1) := by
  unfold sqrtPriceAtTick
  rcases lt_trichotomy t 0 with ht | ht | ht
  · -- both non-positive: `|t| = |t + 1| + 1`
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have ha : t.natAbs = (t + 1).natAbs + 1 := by omega
    rw [ha]
    exact ceilDiv32_lt (by
      have := ratioAtAbs_succ_add_le (a := (t + 1).natAbs) (by omega)
      omega)
  · -- `t = 0`
    subst ht
    decide
  · -- both positive: `|t + 1| = |t| + 1`
    rw [ite_eq_left ht, ite_eq_left (by omega)]
    have ha : (t + 1).natAbs = t.natAbs + 1 := by omega
    rw [ha]
    apply ceilDiv32_lt
    exact recip_add_le (one_le_ratioAtAbs _)
      (ratioAtAbs_succ_add_le (a := t.natAbs) (by omega)) (ratioAtAbs_le _)

/-- **Strict monotonicity of the tick price** over `[-887272, 887272]`. -/
theorem sqrtPriceAtTick_lt {s t : Int} (hs : -887272 ≤ s) (hst : s < t) (ht : t ≤ 887272) :
    sqrtPriceAtTick s < sqrtPriceAtTick t := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, t = s + (n + 1) := ⟨(t - s - 1).toNat, by omega⟩
  clear hst
  induction n with
  | zero =>
      have := sqrtPriceAtTick_strictMono_step hs (by omega)
      simpa only [Nat.cast_zero, zero_add] using this
  | succ n ih =>
      have h1 := ih (by omega)
      have h2 := sqrtPriceAtTick_strictMono_step (t := s + (n + 1)) (by omega) (by omega)
      have e : s + ((n + 1 : Nat) + 1 : Int) = s + ((n : Nat) + 1 : Int) + 1 := by push_cast; ring
      rw [e]
      exact h1.trans h2

/-! ### Monotonicity, non-strict -/

theorem sqrtPriceAtTick_le {a b : Int} (ha : -887272 ≤ a) (hab : a ≤ b) (hb : b ≤ 887272) :
    sqrtPriceAtTick a ≤ sqrtPriceAtTick b := by
  rcases Int.lt_or_eq_of_le hab with h | h
  · exact le_of_lt (sqrtPriceAtTick_lt ha h hb)
  · rw [h]

/-- Below a tick price, the tick is below. -/
theorem lt_of_sqrtPriceAtTick_lt {a b : Int} (ha : a ≤ 887272) (hb : -887272 ≤ b)
    (h : sqrtPriceAtTick a < sqrtPriceAtTick b) : a < b := by
  by_contra hc
  have := sqrtPriceAtTick_le hb (show b ≤ a by omega) ha
  omega

end Blanc.CL.TickMath
