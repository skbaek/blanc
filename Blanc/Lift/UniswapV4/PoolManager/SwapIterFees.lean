import Blanc.Lift.UniswapV4.PoolManager.SwapIterCross

/-!
# Slice 3 (`swap`), the iteration: the protocol's part (`c98`) and the positions' credit (`c99`)

`c98` (pc `0x4d52`): when the protocol fee is on, the protocol's part `delta` of the step's fee is
the whole fee when the LP fee is zero (`swapFee == protocolFee`), else `(amountIn + feeAmount) ·
protocolFee / 10^6` (unchecked); `feeAmount -= delta` and `amountToProtocol += delta`.
`c99` (pc `0x4d5c`): with active liquidity `L > 0`, `feeGrowthGlobalX128 += (feeAmount << 128) / L`
(`UnsafeMath.simpleMulDiv`, unchecked).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation
open Blanc.CL Blanc.CL.SwapMath

variable [origin : SpineOrigin]

theorem toNat_add_eq_addW (a b : U256) : (a + b).toNat = addW a.toNat b.toNat := by
  rw [toNat_add_lt]; rfl

theorem toNat_mul_eq_mulW (a b : U256) : (a * b).toNat = mulW a.toNat b.toNat := by
  rw [U256.toNat_mul]; rfl

theorem toNat_masked_eq {x y : U256} {m : U256} (h : (x.and m).toNat = (y.and m).toNat) :
    x.and m = y.and m := U256.toNat_inj _ _ h

/-- **`c98`: the protocol's part of the step's fee.** -/
theorem seg98 {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 : U256} {rest : List U256} {mv : MemView}
    {pf sf ain fee atp : Nat}
    (hs : SFunc.RunSpine cert nd t_4d52_c98 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      f0 :: f1 :: f2 :: f3 :: f4 :: f5 :: f6 :: f7 :: f8 :: f9 :: f10 :: f11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (L : IterLayout f2 f9 f11) (hM : MemHas M f2 f9 f11 mv)
    (hpf : (f6.and (Bytes.toU256 [255, 255])).toNat = pf)
    (hsf : (f5.and (Bytes.toU256 [255, 255, 255])).toNat = sf)
    (hain : mv.ain.toNat = ain) (hfee : mv.fee.toNat = fee) (hatp : f7.toNat = atp)
    (k : ∀ nx (M' : Memory) (f7' fee' : U256),
      SFunc.RunSpine cert nx t_4d5c_c99 endN → nx.start.context = ctx →
      nx.start.state.stack =
        f0 :: f1 :: f2 :: f3 :: f4 :: f5 :: f6 :: f7' :: f8 :: f9 :: f10 :: f11 :: rest →
      nx.start.state.memory.ByteEq M' → nx.start.state.world = W →
      MemHas M' f2 f9 f11 { mv with fee := fee' } →
      f7'.toNat = addW atp (protocolPart pf sf ain fee) →
      fee'.toNat = lpPart pf sf ain fee →
      SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  have hA := L.addrs
  have L0 := L
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := L
  dsimp only [t_4d52_c98] at hs
  step_w_all
  apply cpsW_branch hs hc hst hm hw
  · intro nx hz hs hc hst hm hw
    have hpf0 : pf = 0 := by rw [← hpf, hz]; rfl
    refine k nx M f7 mv.fee hs hc hst hm hw hM ?_ ?_
    · unfold protocolPart addW; rw [if_pos hpf0, ← hatp, Nat.add_zero, Nat.mod_eq_of_lt (U256.toNat_lt _)]
    · rw [hfee]; unfold lpPart protocolPart; rw [if_pos hpf0]
      unfold subW wrapU; have := U256.toNat_lt mv.fee; omega
  · intro nx hnz hs hc hst hm hw
    have hpf0 : pf ≠ 0 := by
      intro h; apply hnz; apply U256.toNat_inj; rw [hpf, h]; rfl
    try dsimp only [t_4f18_c98] at hs
    step_w_all
    apply cpsW_branch hs hc hst hm hw
    · intro nx hz hs hc hst hm hw
      have hps : sf = pf := by
        rw [← hpf, ← hsf, (U256.sub_eq_zero_iff'.mp hz)]
      try dsimp only [t_4f2a_c98] at hs
      step_w_all
      rd
      have hM' := hM.write_fee L0 (mv.fee - mv.fee)
      apply cpsW_jump hs hc hst hm hw
      intro nx g hg hs hc hst hm hw
      rw [show cert.prog[99]? = some t_4d5c_c99 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      norm_stack hst
      refine k nx _ _ _ hs hc hst hm hw hM' ?_ ?_
      · rw [toNat_add_eq_addW, hatp, hfee]; unfold protocolPart; rw [if_neg hpf0, if_pos hps]
      · rw [toNat_sub_eq_subW, hfee]; unfold lpPart protocolPart; rw [if_neg hpf0, if_pos hps]
    · intro nx hnz2 hs hc hst hm hw
      have hps : sf ≠ pf := by
        intro h; apply hnz2; rw [U256.sub_eq_zero_iff']; apply U256.toNat_inj; rw [hpf, hsf, h]
      try dsimp only [t_4f43_c98] at hs
      step_w_all
      apply cpsW_jump hs hc hst hm hw
      intro nx g hg hs hc hst hm hw
      rw [show cert.prog[107]? = some t_4f30_c107 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      step_w_all
      rd
      apply cpsW_jump hs hc hst hm hw
      intro nx g hg hs hc hst hm hw
      rw [show cert.prog[99]? = some t_4d5c_c99 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      norm_stack hst
      have hD : ((mv.fee + mv.ain) * f6.and (Bytes.toU256 [255, 255]) / Bytes.toU256 [15, 66, 64]).toNat =
          protocolPart pf sf ain fee := by
        rw [U256.toNat_div (by decide), toNat_mul_eq_mulW, toNat_add_eq_addW, hfee, hain, hpf,
          show (Bytes.toU256 [15, 66, 64]).toNat = 1000000 by decide]
        unfold protocolPart
        rw [if_neg hpf0, if_neg hps]
        unfold addW
        rw [Nat.add_comm]
        rfl
      refine k nx _ _ _ hs hc hst hm hw (hM.write_fee L0 _) ?_ ?_
      · rw [toNat_add_eq_addW, hatp, hD]
      · rw [toNat_sub_eq_subW, hfee, hD]; rfl

/-- **`c99`: the positions' credit** `feeGrowthGlobalX128 += simpleMulDiv(feeAmount, 2^128, L)`
when the active liquidity `L` is positive. -/
theorem seg99 {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 : U256} {rest : List U256} {mv : MemView}
    {Lq fee fg : Nat}
    (hs : SFunc.RunSpine cert nd t_4d5c_c99 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      f0 :: f1 :: f2 :: f3 :: f4 :: f5 :: f6 :: f7 :: f8 :: f9 :: f10 :: f11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (L : IterLayout f2 f9 f11) (hM : MemHas M f2 f9 f11 mv)
    (hliq : mv.liq.toNat = Lq) (hLq : Lq < 2 ^ 128) (hfee : mv.fee.toNat = fee)
    (hfg : mv.fg.toNat = fg)
    (k : ∀ nx (M' : Memory) (lq fg' : U256),
      SFunc.RunSpine cert nx t_4d79_c100 endN → nx.start.context = ctx →
      nx.start.state.stack =
        lq :: f0 :: f1 :: f2 :: f3 :: f4 :: f5 :: f6 :: f7 :: f8 :: f9 :: f10 :: f11 :: rest →
      nx.start.state.memory.ByteEq M' → nx.start.state.world = W →
      MemHas M' f2 f9 f11 { mv with fg := fg' } →
      fg'.toNat = (if 0 < Lq then addW fg (growthCredit fee Lq) else fg) →
      SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  have hA := L.addrs
  have L0 := L
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := L
  dsimp only [t_4d5c_c99] at hs
  step_w_all
  rd
  have el : mv.liq.and mask128W = mv.liq := and_mask128_of_lt (by omega)
  rw [el] at hst
  apply cpsW_branch hs hc hst hm hw
  · intro nx hz hs hc hst hm hw
    have h0 : Lq = 0 := by rw [← hliq, hz]; rfl
    refine k nx M _ mv.fg hs hc hst hm hw hM ?_
    rw [if_neg (by omega), hfg]
  · intro nx hnz hs hc hst hm hw
    have h0 : 0 < Lq := by
      rcases Nat.eq_zero_or_pos Lq with h | h
      · exact absurd (U256.toNat_inj _ _ (by rw [hliq, h]; rfl)) hnz
      · exact h
    try dsimp only [t_4efe_c99] at hs
    step_w_all
    rd
    apply cpsW_jump hs hc hst hm hw
    intro nx g hg hs hc hst hm hw
    rw [show cert.prog[100]? = some t_4d79_c100 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    refine k nx _ _ _ hs hc hst hm hw (hM.write_fg L0 _) ?_
    rw [if_pos h0, toNat_add_eq_addW, hfg, U256.toNat_div hnz, U256.toNat_shiftLeft, hfee, hliq,
      show (Bytes.toU256 [128]).toNat = 128 by decide]
    unfold growthCredit UnsafeMath.simpleMulDiv evmDiv mulW
    rw [if_neg (by omega), Nat.shiftLeft_eq]

end Blanc.Lift.UniswapV4.PoolManager
