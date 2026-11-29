import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityModel
import Blanc.Lift.UniswapV4.PoolManager.SwapExit

/-!
# The deployed `modifyLiquidity` caller delta and event

From the delta join `t_179e_c21`: the `BalanceDelta` sum of the principal and the fees (both
halves through `SafeCast.toInt128`, `c160`), its packing, the `ModifyLiquidity` event (`LOG3`),
up to the call of the after-liquidity hook helper `c167`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation Blanc.Chain

/-- From the delta join to the after-hook decision, for a free pointer `f` past the position's
temporary record. -/
theorem liquidity_delta_toAfterB {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World} {M : Memory}
    {x y z pd pid fees off len : U256} {f : Nat}
    (hs : SFunc.RunSpine cert nd t_179e_c21 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: z :: pd :: amountsTail pid fees off len)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (free : M.wordAt 0x40 = Nat.toU256 f) (flo : 0x160 ≤ f) (fhi : f < 2 ^ 64)
    (k : ∀ nx (N : Memory), SFunc.RunSpine cert nx (.callNext 167 t_184e_c21) none → nx.start.context = ctx →
      nx.start.state.stack = [Bytes.toU256 [0x38, 0x5b], (M.wordAt 0x120).and mask160W, Nat.toU256 0xa0,
        Nat.toU256 0x140,
        feesDeltaWord (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
            fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat)
          ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees),
        fees, off, len, Bytes.toU256 [0x18, 0x4e], Bytes.toU256 [0x18, 0x60], fees, Nat.toU256 0xa0,
        Bytes.toU256 [0x40], Nat.toU256 0x5a6bcfda] →
      nx.start.state.memory.ByteEq N → N.AgreeOn 0 f M → nx.start.state.world = W →
      Blanc.CL.toInt128 (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt =
        some (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt →
      Blanc.CL.toInt128 ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt =
        some ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt →
      SwapInputWalk F m G nx none) :
    SwapInputWalk F m G nd none := by
  dsimp only [t_179e_c21] at hs
  dsimp only [amountsTail] at hst
  step_spine_all
  refine WithQuietPrefix.readCall (g := t_3785_c160) (entry := fun _ => false) (fun _ _ h _ => by cases h)
    rfl (by decide +kernel) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => (c160_spec (P := fun _ => True) run cx st mem).2 _ rfl) ?_
  intro nx hs hc data hw
  obtain ⟨r0, ⟨rfl, cast0⟩, hst, hm⟩ := data
  dsimp only [t_17b5_c21] at hs
  step_spine_all
  refine WithQuietPrefix.readCall (g := t_3785_c160) (entry := fun _ => false) (fun _ _ h _ => by cases h)
    rfl (by decide +kernel) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => (c160_spec (P := fun _ => True) run cx st mem).2 _ rfl) ?_
  intro nx hs hc data hw
  obtain ⟨r1, ⟨rfl, cast1⟩, hst, hm⟩ := data
  dsimp only [t_17c4_c21] at hs
  step_spine_all
  try norm_stack hst
  cases hs with
  | next hop run hn _ tail =>
    obtain ⟨stack, mem, world⟩ := step_log (topics := [_, _, _]) hst rfl run
    have hc := (Blanc.Lift.parentNext_context hn).1.trans hc
    have hm := mem.trans hm
    have hw := world.trans hw
    apply SpineStep.step hop rfl (by intro h; cases h) hn
    have hs := tail
    have hst := stack
    step_spine_all
    rw [show (Bytes.toU256 [64]).toNat = 64 by decide, free] at hst hm
    generalize hN : (((M.write (Nat.toU256 f).toNat _).write _ _).write _ _).write _ _ = N at hst hm
    have agree : N.AgreeOn 0 f M := by
      rw [← hN]
      have e0 : (Nat.toU256 f).toNat = f := U256.toNat_toU256_of_lt (by omega)
      have e32 : (Nat.toU256 f + Bytes.toU256 [32]).toNat = f + 32 := toU256_off (c := 32) rfl rfl (by omega)
      have e64 : (Nat.toU256 f + Bytes.toU256 [64]).toNat = f + 64 := toU256_off (c := 64) rfl rfl (by omega)
      have e96 : (Nat.toU256 f + Bytes.toU256 [96]).toNat = f + 96 := toU256_off (c := 96) rfl rfl (by omega)
      refine (Memory.agreeOn_write_of_ge _ _ _ _ _ (by omega)).trans ?_
      refine (Memory.agreeOn_write_of_ge _ _ _ _ _ (by omega)).trans ?_
      refine (Memory.agreeOn_write_of_ge _ _ _ _ _ (by omega)).trans ?_
      exact Memory.agreeOn_write_of_ge _ _ _ _ _ (by omega)
    rw [show (Nat.toU256 160 + Bytes.toU256 [128]).toNat = 0x120 by decide,
      Memory.wordAt_eq_of_agreeOn_off agree (by decide) (by omega)] at hst
    exact k nx N hs hc hst hm agree hw cast0 cast1

theorem liquidity_delta_toAfter {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World} {M : Memory}
    {x y z pd pid fees off len : U256}
    (hs : SFunc.RunSpine cert nd t_179e_c21 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: z :: pd :: amountsTail pid fees off len)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (free : M.wordAt 0x40 = Nat.toU256 0x300)
    (k : ∀ nx (N : Memory), SFunc.RunSpine cert nx (.callNext 167 t_184e_c21) none → nx.start.context = ctx →
      nx.start.state.stack = [Bytes.toU256 [0x38, 0x5b], (M.wordAt 0x120).and mask160W, Nat.toU256 0xa0,
        Nat.toU256 0x140,
        feesDeltaWord (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
            fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat)
          ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees),
        fees, off, len, Bytes.toU256 [0x18, 0x4e], Bytes.toU256 [0x18, 0x60], fees, Nat.toU256 0xa0,
        Bytes.toU256 [0x40], Nat.toU256 0x5a6bcfda] →
      nx.start.state.memory.ByteEq N → N.AgreeOn 0 0x300 M → nx.start.state.world = W →
      Blanc.CL.toInt128 (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt =
        some (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt →
      Blanc.CL.toInt128 ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt =
        some ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt →
      SwapInputWalk F m G nx none) :
    SwapInputWalk F m G nd none :=
  liquidity_delta_toAfterB (f := 0x300) hs hc hst hm hw free (by decide) (by decide) k

/-- The after-liquidity hook flag for a change `amount`: `afterAddLiquidity` (`0x400`) for a
positive change, `afterRemoveLiquidity` (`0x100`) otherwise. -/
def liquidityAfterFlag (amount : U256) : U256 := if 0 < amount.toInt then 0x400 else 0x100

/-- Masking an address word to 160 bits twice is masking it once. -/
theorem mask160_twice (hooks : U256) : (hooks.and mask160W).and (Bytes.toU256
    [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]) =
    hooks.and mask160W := by
  apply U256.toNat_inj
  change ((hooks.and mask160W).and mask160W).toNat = _
  rw [toNat_and_mask160, toNat_and_mask160, Nat.mod_mod]

/-- The empty push is the zero word. -/
theorem empty_word : Bytes.toU256 [] = (0 : U256) := by decide

private theorem params_delta_word : (Nat.toU256 320 + Bytes.toU256 [64]).toNat = 0x180 := by decide

private theorem afterSkip_flag_pos {caller hooks d : U256}
    (skip : caller = hooks.and mask160W ∨ (hooks.and mask160W).and (liquidityAfterFlag d) = 0)
    (other : caller.eqCheck ((hooks.and mask160W).and (Bytes.toU256
      [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255])) = 0)
    (pos : (Bytes.toU256 []).eqCheck (d.sgtCheck (Bytes.toU256 [])) = 0) :
    (hooks.and mask160W).and 0x400 = 0 := by
  rw [mask160_twice] at other
  have flagOff := skip.resolve_left (U256.eqCheck_eq_zero_iff.mp other)
  have positive : 0 < d.toInt := by
    have ne := U256.eqCheck_eq_zero_iff.mp pos
    rw [sgtCheck_eq, empty_word, show (0 : U256).toInt = 0 by decide] at ne
    by_contra h
    exact ne (by rw [ite_eq_right h])
  rwa [liquidityAfterFlag, ite_eq_left positive] at flagOff

private theorem afterSkip_flag_neg {caller hooks d : U256}
    (skip : caller = hooks.and mask160W ∨ (hooks.and mask160W).and (liquidityAfterFlag d) = 0)
    (other : caller.eqCheck ((hooks.and mask160W).and (Bytes.toU256
      [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255])) = 0)
    (neg : (Bytes.toU256 []).eqCheck (d.sgtCheck (Bytes.toU256 [])) ≠ 0) :
    (hooks.and mask160W).and 0x100 = 0 := by
  rw [mask160_twice] at other
  have flagOff := skip.resolve_left (U256.eqCheck_eq_zero_iff.mp other)
  have notPositive : ¬ 0 < d.toInt := by
    have e := U256.eqCheck_ne_zero_iff.mp neg
    rw [sgtCheck_eq, empty_word, show (0 : U256).toInt = 0 by decide] at e
    intro h
    rw [ite_eq_left h] at e
    exact absurd e (by decide)
  rwa [liquidityAfterFlag, ite_eq_right notPositive] at flagOff

/-- `c167` (`Hooks.afterModifyLiquidity`) when the hook is the caller or lacks the after flag:
it returns the caller's delta unchanged and a zero hook delta, moving nothing. -/
theorem liquidity_afterSkip_walk {F m nd : Frame.Run.Node} {G : Prop} (ek : Option Frame.Run.Node)
    {ctx : CallContext} {W : World} {M : Memory} {hooks delta fees off len ret : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_385b_c167 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = hooks.and mask160W :: Nat.toU256 0xa0 :: Nat.toU256 0x140 :: delta :: fees ::
      off :: len :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (skip : ctx.caller.toU256 = hooks.and mask160W ∨
      (hooks.and mask160W).and (liquidityAfterFlag (M.wordAt 0x180)) = 0)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = 0 :: delta :: rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → SwapInputWalk F m G mid ek) :
    SwapInputWalk F m G nd ek := by
  dsimp only [t_385b_c167] at hs
  step_spine_all
  try norm_stack hst
  refine cpsStep_branch (R := SwapInputWalk F m G) hs hc hst hm hw ?_ ?_
  · intro nx other hs hc hst hm hw
    dsimp only [t_3882_c167] at hs
    step_spine_all
    rw [params_delta_word] at hst
    refine cpsStep_branch (R := SwapInputWalk F m G) hs hc hst hm hw ?_ ?_
    · intro nx pos hs hc hst hm hw
      dsimp only [t_3890_c167] at hs
      step_spine_all
      refine cpsStep_branch (R := SwapInputWalk F m G) hs hc hst hm hw ?_ ?_
      · intro nx _ hs hc hst hm hw
        dsimp only [t_3899_c46] at hs
        step_spine_all
        rw [empty_word] at hst
        exact cpsStep_ret hs hc hst hm hw (fun mid he cx st mem w => k mid he cx st mem w)
      · intro nx on hs hc hst hm hw
        exact absurd (afterSkip_flag_pos skip other pos) (by
          rw [show Bytes.toU256 [4, 0] = (0x400 : U256) by decide] at on; exact on)
    · intro nx neg hs hc hst hm hw
      dsimp only [t_393b_c167] at hs
      step_spine_all
      try norm_stack hst
      refine cpsStep_branch (R := SwapInputWalk F m G) hs hc hst hm hw ?_ ?_
      · intro nx _ hs hc hst hm hw
        dsimp only [t_394b_c167] at hs
        step_spine_all
        rw [empty_word] at hst
        exact cpsStep_ret hs hc hst hm hw (fun mid he cx st mem w => k mid he cx st mem w)
      · intro nx on hs hc hst hm hw
        exact absurd (afterSkip_flag_neg skip other neg) (by
          rw [show Bytes.toU256 [1, 0] = (0x100 : U256) by decide] at on; exact on)
  · intro nx _ hs hc hst hm hw
    dsimp only [t_39ac_c167] at hs
    step_spine_all
    try norm_stack hst
    rw [empty_word] at hst
    exact cpsStep_ret hs hc hst hm hw (fun mid he cx st mem w => k mid he cx st mem w)

end Blanc.Lift.UniswapV4.PoolManager
