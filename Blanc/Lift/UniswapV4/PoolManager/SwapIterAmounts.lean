import Blanc.Lift.UniswapV4.PoolManager.SwapIterFees

/-!
# Slice 3 (`swap`), the iteration: the step's results and amounts (`c97`)

`c97` (pc `0x4d02`) stores `computeSwapStep`'s four results (`step.feeAmount`, `step.amountOut`,
`step.amountIn`, `result.sqrtPriceX96`) and updates the remaining and calculated amounts: for an
exact output `remaining -= amountOut` (unchecked) and `calculated -= amountIn + feeAmount`
(checked, `c124` then a signed check); for an exact input `remaining += amountIn + feeAmount`
(unchecked) and `calculated += amountOut` (`c173`); each `toInt256` reverts with `0x93dafdf1`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation
open Blanc.CL Blanc.CL.SwapMath

variable [origin : SpineOrigin]

theorem seg97 {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {fee y1 y2 aout ain price y6 rem cal f0 f1 f2 f5 f6 f7 f8 f9 f10 f11 : U256}
    {rest : List U256} {mv : MemView}
    (hs : SFunc.RunSpine cert nd t_4d02_c97 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      fee :: y1 :: y2 :: aout :: ain :: price :: y6 :: rem :: f1 :: f2 :: cal :: f0 :: f5 :: f6 ::
        f7 :: f8 :: f9 :: f10 :: f11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (L : IterLayout f2 f9 f11) (hM : MemHas M f2 f9 f11 mv)
    (hy1 : y1 = f9) (hy2 : y2 = Bytes.toU256 [160]) (hy6 : y6 = mask160W)
    (k : ∀ nx (M' : Memory) (rem' cal' : U256),
      SFunc.RunSpine cert nx t_4d52_c98 endN → nx.start.context = ctx →
      nx.start.state.stack =
        f0 :: f1 :: f2 :: rem' :: cal' :: f5 :: f6 :: f7 :: f8 :: f9 :: f10 :: f11 :: rest →
      nx.start.state.memory.ByteEq M' → nx.start.state.world = W →
      MemHas M' f2 f9 f11 { mv with fee := fee, aout := aout, ain := ain, price := price.and mask160W } →
      (∀ (q : SwapParams) (r : StepResult) (s : SwapState), q.amountSpecified = mv.amt.toInt →
        r.amountIn = ain.toNat → r.amountOut = aout.toNat → r.feeAmount = fee.toNat →
        s.remaining = rem.toInt → s.calculated = cal.toInt →
        stepAmounts q r s = some (rem'.toInt, cal'.toInt)) →
      SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  have hA := L.addrs
  have L0 := L
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := L
  subst hy1 hy2 hy6
  dsimp only [t_4d02_c97] at hs
  step_w_all
  rd
  have hM1 := (((hM.write_fee L0 fee).write_aout L0 aout).write_ain L0 ain).write_price L0
    (price.and mask160W)
  apply cpsW_branch hs hc hst hm hw
  · intro nx hz hs hc hst hm hw
    -- exact output
    have hpos : 0 < mv.amt.toInt := by
      have := hz
      rw [eqCheck_zero_left] at this
      by_contra hn
      have h0 : mv.amt.sgtCheck (Bytes.toU256 []) = 0 := U256.sgtCheck_eq_zero_iff.mpr (by
        rw [toInt_zero]; omega)
      rw [if_pos h0] at this
      exact absurd this (by decide)
    try dsimp only [t_4d1c_c97] at hs
    step_w_all
    rd
    apply cpsW_branch hs hc hst hm hw
    swap
    · intro nx _ hs _ _ _ _
      exact SpineSegAt.of_at fun _ => spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs
    intro nx hz1 hs hc hst hm hw
    have haout : aout.toNat < 2 ^ 255 := by
      have h1 := U256.sltCheck_eq_zero_iff.mp hz1
      rw [toInt_zero] at h1
      exact toNat_lt_of_toInt_nonneg (not_lt.mp h1)
    try dsimp only [t_4d29_c97] at hs
    step_w_all
    rd
    refine cpsW_call2 c124_rule trivial nw_ok rfl hs hc hst hm hw ?_
    intro nx r hr hs hc hst hm hw
    try dsimp only [t_4d3d_c97] at hs
    step_w_all
    apply cpsW_branch hs hc hst hm hw
    swap
    · intro nx _ hs _ _ _ _
      exact SpineSegAt.of_at fun _ => spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs
    intro nx hz2 hs hc hst hm hw
    have hr255 : r.toNat < 2 ^ 255 := by
      have h1 := U256.sltCheck_eq_zero_iff.mp hz2
      rw [toInt_zero] at h1
      exact toNat_lt_of_toInt_nonneg (not_lt.mp h1)
    try dsimp only [t_4d45_c97] at hs
    step_w_all
    norm_stack hst
    have hrI : r.toInt = (r.toNat : Int) := toInt_of_toNat_lt hr255
    have hcl1 := U256.le_toInt cal
    have hcl2 := U256.toInt_lt cal
    have hsub : (cal - r).toInt = if cal.toInt - r.toNat < -2 ^ 255 then cal.toInt - r.toNat + 2 ^ 256
        else cal.toInt - r.toNat := by
      rw [U256.toInt_sub, hrI, Int.bmod_def]
      norm_num only at hcl1 hcl2 hr255 ⊢
      split_ifs <;> omega
    apply cpsW_branch hs hc hst hm hw
    swap
    · intro nx _ hs _ _ _ _
      exact SpineSegAt.of_at fun _ => spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs
    intro nx hz3 hs hc hst hm hw
    have hnov : ¬ (cal.toInt - r.toNat < -2 ^ 255) := by
      intro hlt
      rw [sgtCheck_eq, if_pos (by rw [hsub, if_pos hlt]; norm_num only at hr255 ⊢; omega)] at hz3
      exact absurd hz3 (by decide)
    try dsimp only [t_4d51_c97] at hs
    step_w
    norm_stack hst
    refine k nx _ _ _ hs hc hst hm hw hM1 ?_
    intro q r' s hq hin hout hfe hrm hcl
    unfold stepAmounts
    rw [if_pos (by rw [hq]; exact hpos), hout]
    unfold toInt256
    rw [if_pos haout]
    show (Blanc.CL.checkedAddW r'.amountIn r'.feeAmount).bind _ = _
    rw [hin, hfe, hr]
    show (if r.toNat < 2 ^ 255 then some (r.toNat : Int) else none).bind _ = _
    rw [if_pos hr255]
    show (checkedI 256 (s.calculated - r.toNat)).bind _ = _
    unfold checkedI InI
    rw [hcl, if_pos (by norm_num only at hcl1 hcl2 hr255 hnov ⊢; omega)]
    show some (wrapI 256 (s.remaining - aout.toNat), cal.toInt - r.toNat) = _
    rw [hrm, U256.toInt_sub, toInt_of_toNat_lt haout, wrapI_eq_bmod (by decide), hsub, if_neg hnov]
  · intro nx hnz hs hc hst hm hw
    -- exact input
    have hpos : ¬ 0 < mv.amt.toInt := by
      intro hp
      apply hnz
      rw [eqCheck_zero_left, if_neg (U256.sgtCheck_ne_zero_iff.mpr (by rw [toInt_zero]; exact hp))]
    try dsimp only [t_4f60_c97] at hs
    step_w_all
    rd
    apply cpsW_branch hs hc hst hm hw
    swap
    · intro nx _ hs _ _ _ _
      exact SpineSegAt.of_at fun _ => spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs
    intro nx hz1 hs hc hst hm hw
    try dsimp only [t_4f74_c97] at hs
    step_w_all
    rd
    apply cpsW_branch hs hc hst hm hw
    swap
    · intro nx _ hs _ _ _ _
      exact SpineSegAt.of_at fun _ => spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs
    intro nx hz2 hs hc hst hm hw
    have haout : aout.toNat < 2 ^ 255 := by
      have h1 := U256.sltCheck_eq_zero_iff.mp hz2
      rw [toInt_zero] at h1
      exact toNat_lt_of_toInt_nonneg (not_lt.mp h1)
    have hpaid : (fee + ain).toNat < 2 ^ 255 := by
      have h1 := U256.sltCheck_eq_zero_iff.mp hz1
      rw [toInt_zero] at h1
      exact toNat_lt_of_toInt_nonneg (not_lt.mp h1)
    try dsimp only [t_4f82_c97] at hs
    step_w_all
    norm_stack hst
    refine cpsW_call2 c173_rule trivial nw_ok rfl hs hc hst hm hw ?_
    intro nx r hr hs hc hst hm hw
    try dsimp only [t_4f8a_c97] at hs
    step_w_all
    apply cpsW_jump hs hc hst hm hw
    intro nx g hg hs hc hst hm hw
    rw [show cert.prog[98]? = some t_4d52_c98 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    norm_stack hst
    refine k nx _ _ _ hs hc hst hm hw hM1 ?_
    intro q r' s hq hin hout hfe hrm hcl
    unfold stepAmounts
    rw [if_neg (by rw [hq]; exact hpos), hin, hfe, hout]
    have hpw : addW ain.toNat fee.toNat = (fee + ain).toNat := by
      rw [toNat_add_eq_addW]; unfold addW; rw [Nat.add_comm]
    rw [hpw]
    unfold toInt256
    rw [if_pos hpaid]
    show (if aout.toNat < 2 ^ 255 then some (aout.toNat : Int) else none).bind _ = _
    rw [if_pos haout]
    show (checkedI 256 (s.calculated + aout.toNat)).bind _ = _
    rw [hcl, ← toInt_of_toNat_lt haout, hr]
    show some (wrapI 256 (s.remaining + (fee + ain).toNat), r.toInt) = _
    rw [hrm, U256.toInt_add, toInt_of_toNat_lt hpaid, wrapI_eq_bmod (by decide)]

end Blanc.Lift.UniswapV4.PoolManager
