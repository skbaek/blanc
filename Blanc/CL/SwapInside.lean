import Blanc.CL.Swap
import Blanc.CL.TickMathBracket
import Blanc.CL.TickMathMono
import Blanc.CL.TickMathRevert
import Blanc.CL.TickMathWord
import Blanc.CL.StepLaws
import Blanc.CL.Principal
import Mathlib.Data.ZMod.Basic

/-!
# A swap raises the fee growth inside a range by exactly its step credits in the range (H11)

Goal `blanc-uniswap-line-v1`, unit hist-e (C1 arithmetic for F11). For `swap v q = .ok res` and
two ticks `lo < hi` whose bits are set in `v`'s bitmap (each a multiple of the spacing), the fee
growth inside `[lo, hi)` (`getFeeGrowthInside`, wrapping) of `res.view` on the side paid in is
that of `v` plus the growth of every step credit whose tick lies in `[lo, hi)`, modulo `2^256`;
on the other side it is unchanged.

**Why on the specification's view, not on the model.** The swap hypothesis of the interface
(`Blanc.V4.Proof.SwapRefines`) computes the swap on the raw stored words at the update place,
and no C2 model pool refines the raw words (risk R1: an unhashed word may collide with a written
slot); the interface states no fact that the swap reads only hashed words, so the swap on the raw
view cannot be moved to the masked view the ghost refines. The statement therefore asks of the
view only what the history can supply from the masked view on the hashed preimages: the stored
tick and price agree (`tickPrice`), both in range, the spacing valid, the active liquidity a
`uint128`, and the bits of `lo` and `hi` set (`BitSet`). Every other bitmap word and tick record
may be arbitrary: a crossing of any other tick changes neither outside growth of `lo` or `hi`.

* `BitSet bm sp t`: `t` is a multiple of `sp` and its bit is set in `bm`;
* `insideAt`: the fee growth inside `[lo, hi)` of a view on a side;
* `creditsIn lo hi cs`: the sum of the growth of the credits of `cs` whose tick lies in `[lo, hi)`;
* `SwapInsideStatement`: H11.
-/

namespace Blanc.CL

open TickMath SqrtPriceMath SwapMath

/-- **The bit of tick `t` is set** in the bitmap `bm` at spacing `sp`: `t` is a multiple of `sp`
and the bit of its compressed index `t / sp` (word `t / sp / 256`, bit `(t / sp) % 256`) is set. -/
def BitSet (bm : Int → Nat) (sp t : Int) : Prop :=
  t % sp = 0 ∧ (bm (t / sp / 256)).testBit ((t / sp) % 256).toNat = true

/-- The side a swap pays in: side 0 for `zeroForOne`, side 1 otherwise. -/
def paidSide (zf : Bool) : Fin 2 := if zf then 0 else 1

/-- **The fee growth inside `[lo, hi)`** of a view on side `i` (`Pool.getFeeGrowthInside`). -/
def insideAt (v : PoolView) (lo hi : Int) (i : Fin 2) : Nat :=
  getFeeGrowthInside v.tick lo hi (v.feeGrowthGlobal i) ((v.ticks lo).outside i) ((v.ticks hi).outside i)

/-- The credits of `cs` at a tick in `[lo, hi)`, summed. -/
def creditsIn (lo hi : Int) (cs : List StepCredit) : Nat :=
  ((cs.filter fun c => decide (lo ≤ c.tick ∧ c.tick < hi)).map (·.growth.toNat)).sum

/-- **H11, `swap_inside`.** A returning swap from a view whose stored tick and price agree, whose
spacing is valid, whose active liquidity is a `uint128` and every bitmap word a `uint256`, and in
whose bitmap the bits of `lo < hi` are set: on the side paid in, the growth inside `[lo, hi)`
after is the growth before plus the step credits at ticks in `[lo, hi)`, modulo `2^256`; on the
other side it is unchanged. -/
def SwapInsideStatement : Prop :=
  ∀ (v : PoolView) (q : SwapParams) (res : SwapResult) (lo hi : Int),
    swap v q = .ok res → lo < hi →
    1 ≤ v.tickSpacing → v.tickSpacing ≤ 32767 → (∀ w, v.bitmap w < 2 ^ 256) →
    BitSet v.bitmap v.tickSpacing lo → BitSet v.bitmap v.tickSpacing hi →
    -887272 ≤ v.tick → v.tick < 887272 →
    minSqrtPrice ≤ v.sqrtPrice → v.sqrtPrice < maxSqrtPrice →
    sqrtPriceAtTick v.tick ≤ v.sqrtPrice → v.sqrtPrice ≤ sqrtPriceAtTick (v.tick + 1) →
    v.liquidity < 2 ^ 128 →
    ∀ i : Fin 2, insideAt res.view lo hi i =
      (insideAt v lo hi i + if i = paidSide q.zeroForOne then creditsIn lo hi res.credits else 0) % 2 ^ 256

/-! ### Wrapping arithmetic, read in `ZMod (2^256)` -/

theorem subW_cast (a b : Nat) : ((subW a b : Nat) : ZMod (2 ^ 256)) = (a : ZMod (2 ^ 256)) - b := by
  unfold subW wrapU
  have h : (0 : Int) ≤ ((a : Int) - b) % (2 ^ 256 : Int) := Int.emod_nonneg _ (by norm_num only)
  have e : (((((a : Int) - b) % (2 ^ 256 : Int)).toNat : Nat) : Int) = ((a : Int) - b) % ((2 ^ 256 : Nat) : Int) := by
    rw [Int.toNat_of_nonneg h]; norm_num only
  rw [← Int.cast_natCast, e, ZMod.intCast_mod]
  push_cast
  ring

theorem addW_cast (a b : Nat) : ((addW a b : Nat) : ZMod (2 ^ 256)) = (a : ZMod (2 ^ 256)) + b := by
  unfold addW
  rw [ZMod.natCast_mod]
  push_cast
  ring

/-- The growth inside, read in `ZMod (2^256)`: the three cases of `getFeeGrowthInside`. -/
def insideZ (τ lo hi : Int) (g oL oH : ZMod (2 ^ 256)) : ZMod (2 ^ 256) :=
  if τ < lo then oL - oH else if hi ≤ τ then oH - oL else g - oL - oH

theorem getFeeGrowthInside_cast (τ lo hi : Int) (g oL oH : Nat) :
    ((getFeeGrowthInside τ lo hi g oL oH : Nat) : ZMod (2 ^ 256)) = insideZ τ lo hi g oL oH := by
  unfold getFeeGrowthInside insideZ
  split_ifs <;> simp only [subW_cast]

theorem getFeeGrowthInside_lt (τ lo hi : Int) (g oL oH : Nat) :
    getFeeGrowthInside τ lo hi g oL oH < 2 ^ 256 := by
  unfold getFeeGrowthInside subW
  split_ifs <;> exact wrapU_lt 256 _

theorem nat_eq_of_cast {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256)
    (h : (a : ZMod (2 ^ 256)) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

/-- **A stretch**: the stored tick stays on the same side of both ends, the growth rises by `x`;
the growth inside rises by `x` exactly when the tick is in the range. -/
theorem insideZ_stretch {τ τ' lo hi : Int} (e1 : τ < lo ↔ τ' < lo) (e2 : hi ≤ τ ↔ hi ≤ τ')
    (g x oL oH : ZMod (2 ^ 256)) :
    insideZ τ' lo hi (g + x) oL oH = insideZ τ lo hi g oL oH + if lo ≤ τ ∧ τ < hi then x else 0 := by
  unfold insideZ
  by_cases a : τ < lo
  · rw [if_pos (e1.mp a), if_pos a, if_neg (by omega), add_zero]
  · rw [if_neg (fun h => a (e1.mpr h)), if_neg a]
    by_cases b : hi ≤ τ
    · rw [if_pos (e2.mp b), if_pos b, if_neg (by omega), add_zero]
    · rw [if_neg (fun h => b (e2.mpr h)), if_neg b, if_pos ⟨by omega, by omega⟩]
      ring

/-- **A crossing of `T`** from `τc` to `τ'`, the outside growth at `T` flipped against `g`. -/
theorem insideZ_cross {τc τ' T lo hi : Int} (hlh : lo < hi)
    (hc : (τc = T ∧ τ' = T - 1) ∨ (τc = T - 1 ∧ τ' = T)) (g oL oH : ZMod (2 ^ 256)) :
    insideZ τ' lo hi g (if lo = T then g - oL else oL) (if hi = T then g - oH else oH)
      = insideZ τc lo hi g oL oH := by
  unfold insideZ
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 h2 <;> split_ifs <;>
    first | ring1 | (exfalso; omega)

/-- **A donation-shaped rise**: the growth on one side raised by `c` (wrapping), the tick fixed;
the growth inside rises by `c` exactly when the tick is in the range. -/
theorem getFeeGrowthInside_add (τ lo hi : Int) (G c oL oH : Nat) :
    getFeeGrowthInside τ lo hi ((G + c) % 2 ^ 256) oL oH =
      (getFeeGrowthInside τ lo hi G oL oH + if lo ≤ τ ∧ τ < hi then c else 0) % 2 ^ 256 := by
  apply nat_eq_of_cast (getFeeGrowthInside_lt _ _ _ _ _ _) (Nat.mod_lt _ (by norm_num only))
  rw [getFeeGrowthInside_cast, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add,
    insideZ_stretch Iff.rfl Iff.rfl, getFeeGrowthInside_cast]
  by_cases h : lo ≤ τ ∧ τ < hi
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, Nat.cast_zero]

/-! ### One step of the specification's loop, read off -/

/-- The next tick clamped to the tick domain (`swapStep`'s `tickNext`). -/
def clampNext (t : Int) : Int := if t ≤ -887272 then -887272 else if 887272 ≤ t then 887272 else t

/-- The global growth a loop state carries on side `i`: the running growth on the side paid in,
the stored one on the other. -/
def sideGrowth (v : PoolView) (q : SwapParams) (s : SwapState) (i : Fin 2) : Nat :=
  if i = paidSide q.zeroForOne then s.feeGrowth else v.feeGrowthGlobal i

/-- The growth inside `[lo, hi)` of a loop state on side `i`. -/
def insideOf (v : PoolView) (q : SwapParams) (lo hi : Int) (s : SwapState) (i : Fin 2) : Nat :=
  getFeeGrowthInside s.tick lo hi (sideGrowth v q s i) ((s.ticks lo).outside i) ((s.ticks hi).outside i)

/-- What one step does to the tick, the active liquidity and the tick records: a crossing of an
initialised next tick (its outside growths flipped against the state's growths after the step),
a reach of an uninitialised one, or a stop short of it. -/
def StepTicks (v : PoolView) (q : SwapParams) (s s' : SwapState) (T : Int) (init : Bool)
    (pNext p' : Nat) : Prop :=
  (p' = pNext ∧ init = true ∧ s'.tick = (if q.zeroForOne then wrapI 24 (T - 1) else T) ∧
    (∃ d, LiquidityMath.addDelta s.liquidity d = some s'.liquidity) ∧
    ∀ t i, (s'.ticks t).outside i =
      if t = T then subW (sideGrowth v q s' i) ((s.ticks t).outside i) else (s.ticks t).outside i) ∨
  (p' = pNext ∧ init = false ∧ s'.tick = (if q.zeroForOne then wrapI 24 (T - 1) else T) ∧
    s'.liquidity = s.liquidity ∧ s'.ticks = s.ticks) ∨
  (p' ≠ pNext ∧ s'.liquidity = s.liquidity ∧ s'.ticks = s.ticks ∧
    (p' ≠ s.sqrtPrice → getTickAtSqrtPrice p' = some s'.tick) ∧ (p' = s.sqrtPrice → s'.tick = s.tick))

theorem crossed_outside (v : PoolView) (q : SwapParams) (s s' : SwapState) (T : Int) (F : Nat)
    (hF : s'.feeGrowth = F) (t : Int) (i : Fin 2) :
    ((if t = T then
        ({ liquidityGross := (s.ticks T).liquidityGross, liquidityNet := (s.ticks T).liquidityNet,
           feeGrowthOutside0 := crossOutside (if q.zeroForOne = true then F else v.feeGrowthGlobal0)
             (s.ticks T).feeGrowthOutside0,
           feeGrowthOutside1 := crossOutside (if q.zeroForOne = true then v.feeGrowthGlobal1 else F)
             (s.ticks T).feeGrowthOutside1 } : TickInfo)
      else s.ticks t).outside i) =
      if t = T then subW (sideGrowth v q s' i) ((s.ticks t).outside i) else (s.ticks t).outside i := by
  by_cases ht : t = T
  · subst ht
    rw [if_pos rfl, if_pos rfl]
    unfold TickInfo.outside sideGrowth paidSide crossOutside PoolView.feeGrowthGlobal
    rw [hF]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with h | h <;> subst h <;> cases q.zeroForOne <;> rfl
  · rw [if_neg ht, if_neg ht]

theorem swapStep_view_spec {v : PoolView} {q : SwapParams} {pf sf : Nat} {s s' : SwapState}
    (h : swapStep v q pf sf s = some s') :
    ∃ tn init pNext st,
      TickBitmap.nextInitializedTickWithinOneWord v.bitmap s.tick v.tickSpacing q.zeroForOne = (tn, init) ∧
      getSqrtPriceAtTick (clampNext tn) = some pNext ∧
      computeSwapStep s.sqrtPrice (getSqrtPriceTarget q.zeroForOne pNext q.sqrtPriceLimit)
        s.liquidity s.remaining sf = some st ∧
      s'.sqrtPrice = st.sqrtPriceNext ∧
      (∃ g : Jaune.U256, ((s'.feeGrowth : Nat) : ZMod (2 ^ 256)) = (s.feeGrowth : ZMod (2 ^ 256)) + g.toNat ∧
        s'.credits = ⟨s.tick, g⟩ :: s.credits) ∧
      StepTicks v q s s' (clampNext tn) init pNext st.sqrtPriceNext := by
  rcases hN : TickBitmap.nextInitializedTickWithinOneWord v.bitmap s.tick v.tickSpacing
    q.zeroForOne with ⟨tn, init⟩
  unfold swapStep at h
  dsimp only at h
  rw [hN] at h
  dsimp only at h
  have hc : (if tn ≤ -887272 then -887272 else if 887272 ≤ tn then 887272 else tn)
    = clampNext tn := rfl
  rw [hc] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨pNext, hp, st, hst, h⟩ := h
  refine ⟨tn, init, pNext, st, rfl, hp, hst, ?_⟩
  generalize lpPart pf sf st.amountIn st.feeAmount = fee at h
  generalize hG : (if 0 < s.liquidity then growthCredit fee s.liquidity else 0) = g at h
  generalize hF : (if 0 < s.liquidity then addW s.feeGrowth g else s.feeGrowth) = F at h
  have hFg : ((F : Nat) : ZMod (2 ^ 256)) = (s.feeGrowth : ZMod (2 ^ 256)) + g := by
    rw [← hF, ← hG]
    by_cases hl : 0 < s.liquidity
    · rw [if_pos hl, if_pos hl, addW_cast]
    · rw [if_neg hl, if_neg hl]; push_cast; ring
  have hg : g < 2 ^ 256 := by
    rw [← hG]
    split
    · exact growthCredit_lt _ _
    · exact Nat.two_pow_pos 256
  have hword : ((F : Nat) : ZMod (2 ^ 256)) =
      (s.feeGrowth : ZMod (2 ^ 256)) + (Jaune.Nat.toU256 g).toNat := by
    rw [Jaune.U256.toNat_toU256_of_lt hg]
    exact hFg
  clear hG hF
  generalize clampNext tn = T at h ⊢
  by_cases hpos : 0 < q.amountSpecified
  all_goals first | rw [if_pos hpos] at h | rw [if_neg hpos] at h
  on_goal 1 => iterate 5 obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  on_goal 2 => iterate 4 obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  all_goals
    by_cases hc : st.sqrtPriceNext = pNext
    · rw [if_pos hc] at h
      cases init
      · rw [if_neg Bool.false_ne_true, Option.bind_some, Option.some.injEq] at h
        subst h
        exact ⟨rfl, ⟨Jaune.Nat.toU256 g, hword, rfl⟩, Or.inr (Or.inl ⟨hc, rfl, rfl, rfl, rfl⟩)⟩
      · rw [if_pos rfl] at h
        obtain ⟨liq, hliq, h⟩ := Option.bind_eq_some_iff.mp h
        rw [Option.bind_some, Option.some.injEq] at h
        subst h
        exact ⟨rfl, ⟨Jaune.Nat.toU256 g, hword, rfl⟩, Or.inl ⟨hc, rfl, rfl, ⟨_, hliq⟩,
          fun t i => crossed_outside v q s _ T F rfl t i⟩⟩
    · rw [if_neg hc] at h
      by_cases hm : st.sqrtPriceNext ≠ s.sqrtPrice
      · rw [if_pos hm] at h
        obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
        rw [Option.some.injEq] at h
        subst h
        exact ⟨rfl, ⟨Jaune.Nat.toU256 g, hword, rfl⟩, Or.inr (Or.inr ⟨hc, rfl, rfl, fun _ => ht, fun e => absurd e hm⟩)⟩
      · rw [if_neg hm, Option.some.injEq] at h
        subst h
        exact ⟨rfl, ⟨Jaune.Nat.toU256 g, hword, rfl⟩, Or.inr (Or.inr ⟨hc, rfl, rfl, fun e => absurd e hm, fun _ => rfl⟩)⟩

/-! ### The bitmap search, against the ticks whose bits are set -/

/-- The gross liquidity a bitmap implies: `1` at a multiple of the spacing whose bit is set. -/
def bitGross (bm : Int → Nat) (sp t : Int) : Nat :=
  if t % sp = 0 ∧ (bm (t / sp / 256)).testBit ((t / sp) % 256).toNat = true then 1 else 0

theorem bitGross_spec {bm : Int → Nat} {sp : Int} (hsp : 0 < sp) (w : Int) (j : Nat) (hj : j < 256) :
    (bm w).testBit j = decide (0 < bitGross bm sp ((w * 256 + j) * sp)) := by
  have e1 : (w * 256 + j) * sp % sp = 0 := Int.mul_emod_left _ _
  have e2 : (w * 256 + j) * sp / sp = w * 256 + j := Int.mul_ediv_cancel _ (ne_of_gt hsp)
  have e3 : (w * 256 + (j : Int)) / 256 = w := by omega
  have e4 : ((w * 256 + (j : Int)) % 256).toNat = j := by omega
  unfold bitGross
  rw [e2, e3, e4]
  by_cases hb : (bm w).testBit j = true
  · rw [if_pos ⟨e1, hb⟩, hb]; rfl
  · rw [if_neg (fun h => hb h.2)]
    rw [Bool.not_eq_true] at hb
    rw [hb]; rfl

theorem bitGross_aligned {bm : Int → Nat} {sp t : Int} (h : 0 < bitGross bm sp t) : t % sp = 0 := by
  unfold bitGross at h
  by_cases hc : t % sp = 0 ∧ (bm (t / sp / 256)).testBit ((t / sp) % 256).toNat = true
  · exact hc.1
  · rw [if_neg hc] at h; exact absurd h (Nat.lt_irrefl 0)

theorem bitGross_pos {bm : Int → Nat} {sp t : Int} (h : BitSet bm sp t) : 0 < bitGross bm sp t := by
  unfold BitSet at h; unfold bitGross; rw [if_pos h]; exact Nat.one_pos

/-! ### The loop's invariant -/

/-- What a swap fixes: the range, the spacing, the bitmap's word width and the range's two bits,
and the price limit's side of the domain (from `swapWith`'s checks). -/
structure InsideCtx (v : PoolView) (q : SwapParams) (lo hi : Int) : Prop where
  lohi : lo < hi
  sp1 : 1 ≤ v.tickSpacing
  sp2 : v.tickSpacing ≤ 32767
  bm : ∀ w, v.bitmap w < 2 ^ 256
  bitLo : BitSet v.bitmap v.tickSpacing lo
  bitHi : BitSet v.bitmap v.tickSpacing hi
  lim : if q.zeroForOne then minSqrtPrice < q.sqrtPriceLimit else q.sqrtPriceLimit < maxSqrtPrice

/-- What the loop keeps: the stored tick and price agree and lie in range, the price has not
passed the limit, the active liquidity is a `uint128`, and the growth inside is the start's plus
the credits so far in the range on the side paid in. -/
structure InsideInv (v : PoolView) (q : SwapParams) (lo hi : Int) (s : SwapState) : Prop where
  tick : -887272 ≤ s.tick ∧ s.tick < 887272
  price : minSqrtPrice ≤ s.sqrtPrice ∧ s.sqrtPrice < maxSqrtPrice
  tickPrice : sqrtPriceAtTick s.tick ≤ s.sqrtPrice ∧ s.sqrtPrice ≤ sqrtPriceAtTick (s.tick + 1)
  lim : if q.zeroForOne then q.sqrtPriceLimit ≤ s.sqrtPrice else s.sqrtPrice ≤ q.sqrtPriceLimit
  liq : s.liquidity < 2 ^ 128
  inside : ∀ i, ((insideOf v q lo hi s i : Nat) : ZMod (2 ^ 256)) = (insideAt v lo hi i : ZMod (2 ^ 256)) +
    if i = paidSide q.zeroForOne then ((creditsIn lo hi s.credits : Nat) : ZMod (2 ^ 256)) else 0

theorem creditsIn_cons (lo hi : Int) (c : StepCredit) (cs : List StepCredit) :
    creditsIn lo hi (c :: cs) = (if lo ≤ c.tick ∧ c.tick < hi then c.growth.toNat else 0) + creditsIn lo hi cs := by
  unfold creditsIn
  by_cases h : lo ≤ c.tick ∧ c.tick < hi
  · rw [List.filter_cons_of_pos (by rw [decide_eq_true_eq]; exact h), if_pos h, List.map_cons, List.sum_cons]
  · rw [List.filter_cons_of_neg (by rw [decide_eq_true_eq]; exact h),
      if_neg h, Nat.zero_add]

theorem creditsIn_reverse (lo hi : Int) (cs : List StepCredit) :
    creditsIn lo hi cs.reverse = creditsIn lo hi cs := by
  unfold creditsIn
  rw [List.filter_reverse, List.map_reverse, List.sum_reverse]

/-- **One step's effect on the growth inside**: the growth on the side paid in rises by `g`, the
credit `⟨tick, g⟩` is recorded, and the tick moves from `s.tick` to `s'.tick` either without
passing an end of the range (`τc = s'.tick`, the two ends' records kept), or to a tick `τc` on
the same side of both ends and then across one tick `T` whose outside growths are flipped. -/
theorem inside_step {v : PoolView} {q : SwapParams} {lo hi : Int} {s s' : SwapState} {g : Jaune.U256}
    (hF : ((s'.feeGrowth : Nat) : ZMod (2 ^ 256)) = (s.feeGrowth : ZMod (2 ^ 256)) + g.toNat)
    (hcr : s'.credits = ⟨s.tick, g⟩ :: s.credits) (τc : Int)
    (e1 : s.tick < lo ↔ τc < lo) (e2 : hi ≤ s.tick ↔ hi ≤ τc)
    (hmove : ((∀ i, (s'.ticks lo).outside i = (s.ticks lo).outside i ∧
          (s'.ticks hi).outside i = (s.ticks hi).outside i) ∧ τc = s'.tick) ∨
      ∃ T, ((τc = T ∧ s'.tick = T - 1) ∨ (τc = T - 1 ∧ s'.tick = T)) ∧
        ∀ t i, (s'.ticks t).outside i =
          if t = T then subW (sideGrowth v q s' i) ((s.ticks t).outside i) else (s.ticks t).outside i)
    (hlh : lo < hi) {A : Fin 2 → ZMod (2 ^ 256)}
    (I : ∀ i, ((insideOf v q lo hi s i : Nat) : ZMod (2 ^ 256)) = A i +
      if i = paidSide q.zeroForOne then ((creditsIn lo hi s.credits : Nat) : ZMod (2 ^ 256)) else 0) :
    ∀ i, ((insideOf v q lo hi s' i : Nat) : ZMod (2 ^ 256)) = A i +
      if i = paidSide q.zeroForOne then ((creditsIn lo hi s'.credits : Nat) : ZMod (2 ^ 256)) else 0 := by
  intro i
  have hG : ((sideGrowth v q s' i : Nat) : ZMod (2 ^ 256)) =
      (sideGrowth v q s i : ZMod (2 ^ 256)) + if i = paidSide q.zeroForOne then (g.toNat : ZMod (2 ^ 256)) else 0 := by
    unfold sideGrowth
    by_cases hp : i = paidSide q.zeroForOne
    · rw [if_pos hp, if_pos hp, if_pos hp, hF]
    · rw [if_neg hp, if_neg hp, if_neg hp, add_zero]
  have Is := I i
  unfold insideOf at Is ⊢
  rw [getFeeGrowthInside_cast] at Is ⊢
  have key : insideZ s'.tick lo hi (sideGrowth v q s' i) ((s'.ticks lo).outside i) ((s'.ticks hi).outside i)
      = insideZ τc lo hi ((sideGrowth v q s i : ZMod (2 ^ 256)) +
          if i = paidSide q.zeroForOne then (g.toNat : ZMod (2 ^ 256)) else 0)
          ((s.ticks lo).outside i) ((s.ticks hi).outside i) := by
    rcases hmove with ⟨ho, hτ⟩ | ⟨T, hc, ho⟩
    · rw [(ho i).1, (ho i).2, hG, hτ]
    · have cL : (((s'.ticks lo).outside i : Nat) : ZMod (2 ^ 256)) =
          if lo = T then (sideGrowth v q s' i : ZMod (2 ^ 256)) - (s.ticks lo).outside i
          else (s.ticks lo).outside i := by
        rw [ho lo i]; by_cases h : lo = T
        · rw [if_pos h, if_pos h, subW_cast]
        · rw [if_neg h, if_neg h]
      have cH : (((s'.ticks hi).outside i : Nat) : ZMod (2 ^ 256)) =
          if hi = T then (sideGrowth v q s' i : ZMod (2 ^ 256)) - (s.ticks hi).outside i
          else (s.ticks hi).outside i := by
        rw [ho hi i]; by_cases h : hi = T
        · rw [if_pos h, if_pos h, subW_cast]
        · rw [if_neg h, if_neg h]
      rw [cL, cH, insideZ_cross hlh hc, hG]
  rw [key, insideZ_stretch e1 e2, Is, hcr, creditsIn_cons]
  dsimp only
  by_cases hp : i = paidSide q.zeroForOne
  · rw [if_pos hp, if_pos hp, if_pos hp]
    by_cases hr : lo ≤ s.tick ∧ s.tick < hi
    · rw [if_pos hr, if_pos hr]; push_cast; ring
    · rw [if_neg hr, if_neg hr]; push_cast; ring
  · rw [if_neg hp, if_neg hp, if_neg hp]
    by_cases hr : lo ≤ s.tick ∧ s.tick < hi
    · rw [if_pos hr]; ring
    · rw [if_neg hr]; ring

/-! ### One step keeps the invariant -/

theorem step_left {v : PoolView} {q : SwapParams} {lo hi : Int} {pf sf : Nat} {s s' : SwapState}
    (C : InsideCtx v q lo hi) (hz : q.zeroForOne = true) (I : InsideInv v q lo hi s)
    (h : swapStep v q pf sf s = some s') : InsideInv v q lo hi s' := by
  obtain ⟨tn, init, pNext, st, hN, hp, hst, hpr, ⟨g, hF, hcr⟩, htick⟩ := swapStep_view_spec h
  have hlim0 : q.sqrtPriceLimit ≤ s.sqrtPrice := by
    have := I.lim; rw [hz, if_pos rfl] at this; exact this
  have hlimC : minSqrtPrice < q.sqrtPriceLimit := by
    have := C.lim; rw [hz, if_pos rfl] at this; exact this
  rw [hz] at hN hst
  have hτ := I.tick
  have htp := I.tickPrice
  have hpr0 := I.price
  have hmin := sqrtPriceAtTick_minTick
  have hsp1 := C.sp1
  obtain ⟨b1, b2, b3⟩ := nextInit_lte_spec (sp := v.tickSpacing) (τ := s.tick) v.bitmap
    (bitGross v.bitmap v.tickSpacing) C.sp1 C.sp2 (by omega) (by omega)
    (fun w j hj => bitGross_spec (by omega) w j hj) (fun t ht => bitGross_aligned ht)
  rw [hN] at b1 b2 b3
  dsimp only at b1 b2 b3
  have gLo := bitGross_pos C.bitLo
  have gHi := bitGross_pos C.bitHi
  have hlh := C.lohi
  have hT : clampNext tn = if tn ≤ -887272 then -887272 else tn := by
    unfold clampNext; split_ifs <;> omega
  have hT1 : -887272 ≤ clampNext tn := by rw [hT]; split_ifs <;> omega
  have hT2 : clampNext tn ≤ s.tick := by rw [hT]; split_ifs <;> omega
  have hT3 : tn ≤ clampNext tn := by rw [hT]; split_ifs <;> omega
  have hT4 : -887272 < clampNext tn → clampNext tn = tn := by rw [hT]; split_ifs <;> omega
  clear hT
  generalize clampNext tn = T at *
  have nLo : T < lo → s.tick < lo := fun h1 => by
    by_contra h2
    have := b2 lo (by omega) (by omega); omega
  have nHi : T < hi → s.tick < hi := fun h1 => by
    by_contra h2
    have := b2 hi (by omega) (by omega); omega
  rw [getSqrtPriceAtTick_some hT1 (by omega), Option.some.injEq] at hp
  subst hp
  generalize htgd : getSqrtPriceTarget true (sqrtPriceAtTick T) q.sqrtPriceLimit = tg at hst
  rw [target_left] at htgd
  have hPT : sqrtPriceAtTick T ≤ s.sqrtPrice :=
    le_trans (sqrtPriceAtTick_le hT1 hT2 (by omega)) htp.1
  have htg1 : q.sqrtPriceLimit ≤ tg ∧ sqrtPriceAtTick T ≤ tg ∧ tg ≤ s.sqrtPrice := by
    rw [← htgd]; split_ifs <;> omega
  have htg0 : 0 < tg := by unfold minSqrtPrice at hlimC; omega
  have hp160 : s.sqrtPrice < 2 ^ 160 := by have := hpr0.2; unfold maxSqrtPrice at this; omega
  obtain ⟨l1, l2, -, -⟩ := computeSwapStep_laws_left hp160 htg0 htg1.2.2 I.liq hst
  have hprice : minSqrtPrice ≤ st.sqrtPriceNext ∧ st.sqrtPriceNext < maxSqrtPrice :=
    ⟨by omega, by omega⟩
  have hlim' : if q.zeroForOne then q.sqrtPriceLimit ≤ s'.sqrtPrice else s'.sqrtPrice ≤ q.sqrtPriceLimit := by
    rw [hz, if_pos rfl, hpr]; omega
  unfold StepTicks at htick
  rw [hz] at htick
  rcases htick with ⟨hc, hi', htk, ⟨d, hliq⟩, hout⟩ | ⟨hc, hi', htk, hliq, htks⟩ |
    ⟨hc, hliq, htks, hmv1, hmv2⟩
  · -- crossing an initialised tick
    have hTm : -887272 < T := by
      by_contra hcon
      have : T = -887272 := by omega
      subst this; omega
    rw [if_pos rfl, wrapI24_of_bounds (by omega) (by omega)] at htk
    obtain ⟨-, hL2⟩ := LiquidityMath.addDelta_eq hliq
    refine ⟨⟨by omega, by omega⟩, by rw [hpr]; exact hprice, ?_, hlim', hL2,
      inside_step hF hcr T ⟨fun a => by omega, fun a => by omega⟩ ⟨fun a => by omega, fun a => by omega⟩
        (Or.inr ⟨T, Or.inl ⟨rfl, htk⟩, hout⟩) C.lohi I.inside⟩
    rw [htk, hpr, hc, sub_add_cancel]
    exact ⟨sqrtPriceAtTick_le (by omega) (by omega) (by omega), le_refl _⟩
  · -- reaching an uninitialised tick
    have hTm : -887272 < T := by
      by_contra hcon
      have : T = -887272 := by omega
      subst this; omega
    have hTt := hT4 hTm
    rw [if_pos rfl, wrapI24_of_bounds (by omega) (by omega)] at htk
    have hgT : bitGross v.bitmap v.tickSpacing T = 0 := by
      rw [hi'] at b3
      by_contra hcon
      exact absurd (b3.mpr (by rw [← hTt]; exact Nat.pos_of_ne_zero hcon)) Bool.false_ne_true
    have neL : lo ≠ T := fun e => by rw [e] at gLo; omega
    have neH : hi ≠ T := fun e => by rw [e] at gHi; omega
    refine ⟨⟨by omega, by omega⟩, by rw [hpr]; exact hprice, ?_, hlim', by rw [hliq]; exact I.liq,
      inside_step hF hcr (T - 1) ⟨fun a => by omega, fun a => by omega⟩
        ⟨fun a => by omega, fun a => by omega⟩
        (Or.inl ⟨fun i => by rw [htks]; exact ⟨rfl, rfl⟩, htk.symm⟩) C.lohi I.inside⟩
    rw [htk, hpr, hc, sub_add_cancel]
    exact ⟨sqrtPriceAtTick_le (by omega) (by omega) (by omega), le_refl _⟩
  · -- stopping short of the next tick
    have ht' : -887272 ≤ s'.tick ∧ s'.tick < 887272 ∧ T ≤ s'.tick ∧ s'.tick ≤ s.tick ∧
        sqrtPriceAtTick s'.tick ≤ st.sqrtPriceNext ∧
        st.sqrtPriceNext ≤ sqrtPriceAtTick (s'.tick + 1) := by
      by_cases hm : st.sqrtPriceNext = s.sqrtPrice
      · rw [hmv2 hm, hm]
        exact ⟨hτ.1, hτ.2, hT2, le_refl _, htp.1, htp.2⟩
      · obtain ⟨g1, g2, g3, g4⟩ := getTickAtSqrtPrice_spec (hmv1 hm)
        have a1 : T < s'.tick + 1 := lt_of_sqrtPriceAtTick_lt (by omega) (by omega) (by omega)
        have a2 : s'.tick < s.tick + 1 :=
          lt_of_sqrtPriceAtTick_lt (by omega) (by omega) (by omega)
        exact ⟨g1, g2, by omega, by omega, g3, by omega⟩
    refine ⟨⟨ht'.1, ht'.2.1⟩, by rw [hpr]; exact hprice, by rw [hpr]; exact ht'.2.2.2.2,
      hlim', by rw [hliq]; exact I.liq,
      inside_step hF hcr s'.tick ⟨fun a => by omega, fun a => by omega⟩
        ⟨fun a => by omega, fun a => by omega⟩
        (Or.inl ⟨fun i => by rw [htks]; exact ⟨rfl, rfl⟩, rfl⟩) C.lohi I.inside⟩

theorem step_right {v : PoolView} {q : SwapParams} {lo hi : Int} {pf sf : Nat} {s s' : SwapState}
    (C : InsideCtx v q lo hi) (hz : q.zeroForOne = false) (I : InsideInv v q lo hi s)
    (h : swapStep v q pf sf s = some s') : InsideInv v q lo hi s' := by
  obtain ⟨tn, init, pNext, st, hN, hp, hst, hpr, ⟨g, hF, hcr⟩, htick⟩ := swapStep_view_spec h
  have hlim0 : s.sqrtPrice ≤ q.sqrtPriceLimit := by
    have := I.lim; rw [hz, if_neg Bool.false_ne_true] at this; exact this
  have hlimC : q.sqrtPriceLimit < maxSqrtPrice := by
    have := C.lim; rw [hz, if_neg Bool.false_ne_true] at this; exact this
  rw [hz] at hN hst
  have hτ := I.tick
  have htp := I.tickPrice
  have hpr0 := I.price
  have hmax := sqrtPriceAtTick_maxTick
  have hsp1 := C.sp1
  obtain ⟨b1, b2, b3⟩ := nextInit_gt_spec (sp := v.tickSpacing) (τ := s.tick) v.bitmap
    (bitGross v.bitmap v.tickSpacing) C.sp1 C.sp2 (by omega) (by omega) C.bm
    (fun w j hj => bitGross_spec (by omega) w j hj) (fun t ht => bitGross_aligned ht)
  rw [hN] at b1 b2 b3
  dsimp only at b1 b2 b3
  have gLo := bitGross_pos C.bitLo
  have gHi := bitGross_pos C.bitHi
  have hlh := C.lohi
  have hT : clampNext tn = if 887272 ≤ tn then 887272 else tn := by
    unfold clampNext; split_ifs <;> omega
  have hT1 : s.tick < clampNext tn := by rw [hT]; split_ifs <;> omega
  have hT2 : clampNext tn ≤ 887272 := by rw [hT]; split_ifs <;> omega
  have hT3 : clampNext tn ≤ tn := by rw [hT]; split_ifs <;> omega
  have hT4 : clampNext tn < 887272 → clampNext tn = tn := by rw [hT]; split_ifs <;> omega
  clear hT
  generalize clampNext tn = T at *
  have nLo : s.tick < lo → T ≤ lo := fun h1 => by
    by_contra h2
    have := b2 lo h1 (by omega); omega
  have nHi : s.tick < hi → T ≤ hi := fun h1 => by
    by_contra h2
    have := b2 hi h1 (by omega); omega
  rw [getSqrtPriceAtTick_some (by omega) hT2, Option.some.injEq] at hp
  subst hp
  generalize htgd : getSqrtPriceTarget false (sqrtPriceAtTick T) q.sqrtPriceLimit = tg at hst
  rw [target_right] at htgd
  have hPT : s.sqrtPrice ≤ sqrtPriceAtTick T :=
    le_trans htp.2 (sqrtPriceAtTick_le (by omega) (by omega) hT2)
  have htg1 : tg ≤ q.sqrtPriceLimit ∧ tg ≤ sqrtPriceAtTick T ∧ s.sqrtPrice ≤ tg := by
    rw [← htgd]; split_ifs <;> omega
  have hp0 : 0 < s.sqrtPrice := by have := hpr0.1; unfold minSqrtPrice at this; omega
  have htg160 : tg < 2 ^ 160 := by unfold maxSqrtPrice at hlimC; omega
  have hp160 : s.sqrtPrice < 2 ^ 160 := by omega
  have hpb : s.sqrtPrice ≤ st.sqrtPriceNext ∧ st.sqrtPriceNext ≤ tg := by
    rcases Nat.lt_or_eq_of_le htg1.2.2 with hlt | heq
    · obtain ⟨l1, l2, -, -⟩ := computeSwapStep_laws_right hp0 hlt htg160 I.liq hst
      exact ⟨l1, l2⟩
    · rw [← heq] at hst
      obtain ⟨l1, l2, -, -⟩ := computeSwapStep_laws_left hp160 hp0 (le_refl _) I.liq hst
      omega
  have hprice : minSqrtPrice ≤ st.sqrtPriceNext ∧ st.sqrtPriceNext < maxSqrtPrice :=
    ⟨by omega, by omega⟩
  have hlim' : if q.zeroForOne then q.sqrtPriceLimit ≤ s'.sqrtPrice else s'.sqrtPrice ≤ q.sqrtPriceLimit := by
    rw [hz, if_neg Bool.false_ne_true, hpr]; omega
  unfold StepTicks at htick
  rw [hz] at htick
  rcases htick with ⟨hc, hi', htk, ⟨d, hliq⟩, hout⟩ | ⟨hc, hi', htk, hliq, htks⟩ |
    ⟨hc, hliq, htks, hmv1, hmv2⟩
  · -- crossing an initialised tick
    have hTm : T < 887272 := by
      by_contra hcon
      have : T = 887272 := by omega
      subst this; omega
    rw [if_neg Bool.false_ne_true] at htk
    obtain ⟨-, hL2⟩ := LiquidityMath.addDelta_eq hliq
    refine ⟨⟨by omega, by omega⟩, by rw [hpr]; exact hprice, ?_, hlim', hL2,
      inside_step hF hcr (T - 1) ⟨fun a => by omega, fun a => by omega⟩
        ⟨fun a => by omega, fun a => by omega⟩
        (Or.inr ⟨T, Or.inr ⟨rfl, htk⟩, hout⟩) C.lohi I.inside⟩
    rw [htk, hpr, hc]
    exact ⟨le_refl _, sqrtPriceAtTick_le (by omega) (by omega) (by omega)⟩
  · -- reaching an uninitialised tick
    have hTm : T < 887272 := by
      by_contra hcon
      have : T = 887272 := by omega
      subst this; omega
    have hTt := hT4 hTm
    rw [if_neg Bool.false_ne_true] at htk
    have hgT : bitGross v.bitmap v.tickSpacing T = 0 := by
      rw [hi'] at b3
      by_contra hcon
      exact absurd (b3.mpr (by rw [← hTt]; exact Nat.pos_of_ne_zero hcon)) Bool.false_ne_true
    have neL : lo ≠ T := fun e => by rw [e] at gLo; omega
    have neH : hi ≠ T := fun e => by rw [e] at gHi; omega
    refine ⟨⟨by omega, by omega⟩, by rw [hpr]; exact hprice, ?_, hlim', by rw [hliq]; exact I.liq,
      inside_step hF hcr T ⟨fun a => by omega, fun a => by omega⟩
        ⟨fun a => by omega, fun a => by omega⟩
        (Or.inl ⟨fun i => by rw [htks]; exact ⟨rfl, rfl⟩, htk.symm⟩) C.lohi I.inside⟩
    rw [htk, hpr, hc]
    exact ⟨le_refl _, sqrtPriceAtTick_le (by omega) (by omega) (by omega)⟩
  · -- stopping short of the next tick
    have ht' : -887272 ≤ s'.tick ∧ s'.tick < 887272 ∧ s.tick ≤ s'.tick ∧ s'.tick ≤ T - 1 ∧
        sqrtPriceAtTick s'.tick ≤ st.sqrtPriceNext ∧
        st.sqrtPriceNext ≤ sqrtPriceAtTick (s'.tick + 1) := by
      by_cases hm : st.sqrtPriceNext = s.sqrtPrice
      · rw [hmv2 hm, hm]
        exact ⟨hτ.1, hτ.2, le_refl _, by omega, htp.1, htp.2⟩
      · obtain ⟨g1, g2, g3, g4⟩ := getTickAtSqrtPrice_spec (hmv1 hm)
        have a1 : s'.tick < T := lt_of_sqrtPriceAtTick_lt (by omega) (by omega) (by omega)
        have a2 : s.tick < s'.tick + 1 :=
          lt_of_sqrtPriceAtTick_lt (by omega) (by omega) (by omega)
        exact ⟨g1, g2, by omega, by omega, g3, by omega⟩
    refine ⟨⟨ht'.1, ht'.2.1⟩, by rw [hpr]; exact hprice, by rw [hpr]; exact ht'.2.2.2.2,
      hlim', by rw [hliq]; exact I.liq,
      inside_step hF hcr s'.tick ⟨fun a => by omega, fun a => by omega⟩
        ⟨fun a => by omega, fun a => by omega⟩
        (Or.inl ⟨fun i => by rw [htks]; exact ⟨rfl, rfl⟩, rfl⟩) C.lohi I.inside⟩

/-! ### The loop, and H11 -/

theorem loop_inside {v : PoolView} {q : SwapParams} {lo hi : Int} {pf sf : Nat}
    (C : InsideCtx v q lo hi) :
    ∀ (n : Nat) (s s' : SwapState), InsideInv v q lo hi s → swapLoop v q pf sf n s = .ok s' →
      InsideInv v q lo hi s'
  | 0, s, s', I, h => by
    unfold swapLoop at h
    by_cases hc : s.remaining = 0 ∨ s.sqrtPrice = q.sqrtPriceLimit
    · rw [if_pos hc] at h; cases h; exact I
    · rw [if_neg hc] at h; cases h
  | n + 1, s, s', I, h => by
    unfold swapLoop at h
    by_cases hc : s.remaining = 0 ∨ s.sqrtPrice = q.sqrtPriceLimit
    · rw [if_pos hc] at h; cases h; exact I
    · rw [if_neg hc] at h
      rcases hs : swapStep v q pf sf s with _ | s''
      · rw [hs] at h; cases h
      · rw [hs] at h
        have I' : InsideInv v q lo hi s'' := by
          cases hz : q.zeroForOne
          · exact step_right C hz I hs
          · exact step_left C hz I hs
        exact loop_inside C n s'' s' I' h

theorem insideOf_init (v : PoolView) (q : SwapParams) (lo hi : Int) (i : Fin 2) :
    insideOf v q lo hi (SwapState.mk q.amountSpecified 0 v.sqrtPrice v.tick v.liquidity
      (if q.zeroForOne then v.feeGrowthGlobal0 else v.feeGrowthGlobal1) 0 v.ticks []) i
      = insideAt v lo hi i := by
  unfold insideOf insideAt sideGrowth paidSide PoolView.feeGrowthGlobal
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with h | h <;> subst h <;> cases q.zeroForOne <;> rfl

/-- The view `swapWith` writes back from the loop's final state. -/
def finalView (v : PoolView) (q : SwapParams) (s : SwapState) : PoolView :=
  { v with sqrtPrice := s.sqrtPrice, tick := s.tick, liquidity := s.liquidity, ticks := s.ticks,
           feeGrowthGlobal0 := (if q.zeroForOne then s.feeGrowth else v.feeGrowthGlobal0),
           feeGrowthGlobal1 := (if q.zeroForOne then v.feeGrowthGlobal1 else s.feeGrowth) }

theorem insideAt_final (v : PoolView) (q : SwapParams) (lo hi : Int) (s : SwapState) (i : Fin 2) :
    insideAt (finalView v q s) lo hi i = insideOf v q lo hi s i := by
  unfold insideOf insideAt sideGrowth paidSide PoolView.feeGrowthGlobal finalView
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with h | h <;> subst h <;> cases q.zeroForOne <;> rfl

/-- **H11.** -/
theorem swap_inside : SwapInsideStatement := by
  intro v q res lo hi h hlh hs1 hs2 hbm hbL hbH ht1 ht2 hp1 hp2 htp1 htp2 hL i
  unfold swap swapWith at h
  rcases hF : swapFees v.protocolFee q.zeroForOne v.lpFee q.lpFeeOverride with _ | ⟨pf, lp, sf⟩
  · rw [hF] at h; cases h
  rw [hF] at h
  dsimp only at h
  by_cases h1 : maxSwapFee ≤ sf ∧ 0 < q.amountSpecified
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  by_cases h2 : q.amountSpecified = 0
  · rw [if_pos h2] at h
    cases h
    show insideAt v lo hi i =
      (insideAt v lo hi i + if i = paidSide q.zeroForOne then creditsIn lo hi [] else 0) % 2 ^ 256
    have e : creditsIn lo hi [] = 0 := rfl
    rw [e, ite_self, Nat.add_zero, Nat.mod_eq_of_lt (by unfold insideAt; exact getFeeGrowthInside_lt _ _ _ _ _ _)]
  rw [if_neg h2] at h
  by_cases h3 : q.zeroForOne = true ∧ (v.sqrtPrice ≤ q.sqrtPriceLimit ∨ q.sqrtPriceLimit ≤ minSqrtPrice)
  · rw [if_pos h3] at h; cases h
  rw [if_neg h3] at h
  by_cases h4 : (!q.zeroForOne) = true ∧
      (q.sqrtPriceLimit ≤ v.sqrtPrice ∨ maxSqrtPrice ≤ q.sqrtPriceLimit)
  · rw [if_pos h4] at h; cases h
  rw [if_neg h4] at h
  have hlims : (if q.zeroForOne then minSqrtPrice < q.sqrtPriceLimit else q.sqrtPriceLimit < maxSqrtPrice) ∧
      (if q.zeroForOne then q.sqrtPriceLimit ≤ v.sqrtPrice else v.sqrtPrice ≤ q.sqrtPriceLimit) := by
    cases hz : q.zeroForOne
    · rw [hz] at h4
      rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
      have : ¬ (q.sqrtPriceLimit ≤ v.sqrtPrice ∨ maxSqrtPrice ≤ q.sqrtPriceLimit) :=
        fun hh => h4 ⟨rfl, hh⟩
      omega
    · rw [hz] at h3
      rw [if_pos rfl, if_pos rfl]
      have : ¬ (v.sqrtPrice ≤ q.sqrtPriceLimit ∨ q.sqrtPriceLimit ≤ minSqrtPrice) :=
        fun hh => h3 ⟨rfl, hh⟩
      omega
  have C : InsideCtx v q lo hi := ⟨hlh, hs1, hs2, hbm, hbL, hbH, hlims.1⟩
  have I0 : InsideInv v q lo hi (SwapState.mk q.amountSpecified 0 v.sqrtPrice v.tick v.liquidity
      (if q.zeroForOne then v.feeGrowthGlobal0 else v.feeGrowthGlobal1) 0 v.ticks []) :=
    ⟨⟨ht1, ht2⟩, ⟨hp1, hp2⟩, ⟨htp1, htp2⟩, hlims.2, hL, fun i => by
      rw [insideOf_init]
      have e : creditsIn lo hi [] = 0 := rfl
      dsimp only
      rw [e, Nat.cast_zero, ite_self, add_zero]⟩
  generalize SwapState.mk q.amountSpecified 0 v.sqrtPrice v.tick v.liquidity
    (if q.zeroForOne then v.feeGrowthGlobal0 else v.feeGrowthGlobal1) 0 v.ticks [] = s0 at h I0
  rcases hl : swapLoop v q pf sf swapFuel s0 with s | _ | _
  · rw [hl] at h
    have Is := (loop_inside C swapFuel s0 s I0 hl).inside i
    dsimp only at h
    split at h
    · cases h
    · cases h
      apply nat_eq_of_cast (by unfold insideAt; exact getFeeGrowthInside_lt _ _ _ _ _ _) (Nat.mod_lt _ (by norm_num only))
      rw [ZMod.natCast_mod]
      push_cast
      show ((insideAt (finalView v q s) lo hi i : Nat) : ZMod (2 ^ 256)) = _
      rw [insideAt_final, Is, creditsIn_reverse]
  · rw [hl] at h; cases h
  · rw [hl] at h; cases h

end Blanc.CL
