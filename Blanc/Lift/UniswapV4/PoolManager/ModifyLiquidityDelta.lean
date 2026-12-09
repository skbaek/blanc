import Blanc.Lift.UniswapV4.PoolManager.AccountDeltaCall
import Blanc.Lift.UniswapV4.PoolManager.GasModifyKit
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

namespace Blanc.Lift.UniswapV4.PoolManager.GasModify

open Jaune Blanc.Lift Blanc.Lift.WordBits
open Blanc.Lift.UniswapV4.PoolManager.GasUnlock (nextAt_trie jumpAt_trie)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- On the zero-delta arm, the principal calculation reaches the join
with principal word zero. Memory and world are unchanged. -/
theorem principal_zero_walk {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {head lo up d pid fees off len : U256}
    {P : Frame.Running → Prop}
    (hc : ctx.code = code)
    (h : Sh W s (head :: lo :: up :: d :: 0 :: amountsTail pid fees off len) m G c)
    (zero : U256.signextend 0xf d = 0) (gas : c + 27 ≤ G)
    (k : ∀ t, Sh W t (lo :: up :: d :: 0 :: amountsTail pid fees off len) m G (c + 27) →
      Reach ⟨0x179e, ctx, t⟩ P) :
    Reach ⟨0x1794, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x1794) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  refine h1.pop hc (pc := 0x1795) (nextAt_trie (by decide +kernel))
    (by omega) (c + 3) (by omega) fun _ h3 => ?_
  refine h3.dup hc (pc := 0x1796) 2 (v := d) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 15 < 1024; decide) (c + 6) (by omega) fun _ h6 => ?_
  refine h6.push hc (pc := 0x1797) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 16 < 1024; decide)
    0xf (c + 9) rfl (by omega) fun _ h9 => ?_
  refine h9.binLow hc (pc := 0x1799) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 15 < 1024; decide) 0 zero (c + 14) (by omega) fun _ h14 => ?_
  refine h14.push hc (pc := 0x179a) [0x18, 0x98] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 16 < 1024; decide)
    0x1898 (c + 17) rfl (by omega) fun _ h17 => ?_
  exact h17.jumpi_fall hc (pc := 0x179d) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 27) (by omega) k

/-- The signed `SafeCast.toInt128(int256)` at `0x3785` returns a sign-extended word as is. -/
theorem signed_cast128_forward {s : Frame.State} {m : Memory} {G c : Nat} {S : List U256}
    {v ret : U256} (hc : ctx.code = code) (h : Sh W s (v :: ret :: S) m G c)
    (fits : U256.signextend 0xf v = v)
    (dest : jumpdestOk code ret.toNat = true) (gas : c + 45 ≤ G)
    (room : S.length + 4 < 1024)
    (k : ∀ t, Sh W t (v :: S) m G (c + 45) → Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨0x3785, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x3785) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  refine h1.swap hc 0 (S' := ret :: v :: S) rfl (pc := 0x3786) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 4) (by omega) fun _ h4 => ?_
  refine h4.dup hc 1 (v := v) rfl (pc := 0x3787) (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 2 < 1024; omega)
    (c + 7) (by omega) fun _ h7 => ?_
  refine h7.push hc (pc := 0x3788) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 3 < 1024; omega) 0x0f
    (c + 10) rfl (by omega) fun _ h10 => ?_
  refine h10.binLow hc (pc := 0x378a) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 2 < 1024; omega) v fits
    (c + 15) (by omega) fun _ h15 => ?_
  refine h15.swap hc 1 (S' := v :: ret :: v :: S) rfl (pc := 0x378b) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 18) (by omega) fun _ h18 => ?_
  refine h18.dup hc 2 (v := v) rfl (pc := 0x378c) (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 3 < 1024; omega)
    (c + 21) (by omega) fun _ h21 => ?_
  refine h21.bin hc (pc := 0x378d) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 2 < 1024; omega) 0 (U256.sub_eq_zero_iff'.mpr rfl)
    (c + 24) (by omega) fun _ h24 => ?_
  refine h24.push hc (pc := 0x378e) [0x30, 0xc8] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 3 < 1024; omega) 0x30c8
    (c + 27) rfl (by omega) fun _ h27 => ?_
  refine h27.jumpi_fall hc (pc := 0x3791) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 37) (by omega) fun _ h37 => ?_
  exact h37.jump hc (pc := 0x3792) (jumpAt_trie (by decide +kernel)) dest (by omega) ret.toNat
    (c + 45) rfl (by omega) k

/-- Join the two deployed signed principal and fee lanes when both casts succeed. -/
theorem principal_fee_join_amounts_forward {s : Frame.State} {m : Memory} {G c : Nat}
    {x y z pd pid fees off len : U256}
    (hc : ctx.code = code) (fork : ctx.block.fork ∈ Blanc.Chain.forks)
    (h : Sh W s (x :: y :: z :: pd :: amountsTail pid fees off len) m G c)
    (hiFit : U256.signextend 0xf (pd.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128) =
      pd.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128)
    (loFit : U256.signextend 0xf (U256.signextend 0xf pd + U256.signextend 0xf fees) =
      U256.signextend 0xf pd + U256.signextend 0xf fees)
    (gas : c + 175 ≤ G)
    (k : ∀ t, Sh W t
      ((U256.signextend 0xf pd + U256.signextend 0xf fees) ::
        (pd.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128) ::
        amountsTail pid fees off len) m G (c + 175) →
      Reach ⟨0x17c4, ctx, t⟩ P) :
    Reach ⟨0x179e, ctx, s⟩ P := by
  have shifts := (forks_opcodes _ fork).2
  let tail := amountsTail pid fees off len
  let hi := fees.arithmeticShiftRight 128
  let lo := U256.signextend 0xf fees
  let principalHi := pd.arithmeticShiftRight 128
  let principalLo := U256.signextend 0xf pd
  let hiCombined := principalHi + hi
  let loCombined := principalLo + lo
  refine h.jumpdest hc (pc := 0x179e) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  refine h1.pop hc (pc := 0x179f) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 3) (by omega) fun _ h3 => ?_
  refine h3.pop hc (pc := 0x17a0) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 5) (by omega) fun _ h5 => ?_
  refine h5.pop hc (pc := 0x17a1) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 7) (by omega) fun _ h7 => ?_
  refine h7.push hc (pc := 0x17a2) [0x17, 0xc4] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 12 < 1024; decide) 0x17c4
    (c + 10) rfl (by omega) fun _ h10 => ?_
  refine h10.push hc (pc := 0x17a5) [0x17, 0xb5] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 13 < 1024; decide) 0x17b5
    (c + 13) rfl (by omega) fun _ h13 => ?_
  refine h13.dup hc 5 (v := fees) rfl (pc := 0x17a8) (nextAt_trie (by decide +kernel))
    (by omega) (by change 14 < 1024; decide)
    (c + 16) (by omega) fun _ h16 => ?_
  refine h16.push hc (pc := 0x17a9) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 15 < 1024; decide) 0x80
    (c + 19) rfl (by omega) fun _ h19 => ?_
  refine h19.sar hc (pc := 0x17ab) (nextAt_trie (by decide +kernel)) shifts (by omega) (by change 14 < 1024; decide)
    hi rfl
    (c + 22) (by omega) fun _ h22 => ?_
  refine h22.dup hc 3 (v := pd) rfl (pc := 0x17ac) (nextAt_trie (by decide +kernel))
    (by omega) (by change 15 < 1024; decide)
    (c + 25) (by omega) fun _ h25 => ?_
  refine h25.push hc (pc := 0x17ad) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 16 < 1024; decide) 0x80
    (c + 28) rfl (by omega) fun _ h28 => ?_
  refine h28.sar hc (pc := 0x17af) (nextAt_trie (by decide +kernel)) shifts (by omega) (by change 15 < 1024; decide)
    principalHi rfl
    (c + 31) (by omega) fun _ h31 => ?_
  refine h31.bin hc (pc := 0x17b0) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 14 < 1024; decide) hiCombined rfl
    (c + 34) (by omega) fun _ h34 => ?_
  refine h34.push hc (pc := 0x17b1) [0x37, 0x85] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 15 < 1024; decide) 0x3785
    (c + 37) rfl (by omega) fun _ h37 => ?_
  refine h37.jump hc (pc := 0x17b4) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega) 0x3785
    (c + 45) rfl (by omega) fun _ h45 => ?_
  refine signed_cast128_forward hc h45 hiFit (by decide +kernel) (by omega)
    (by change 13 + 4 < 1024; decide) fun _ h90 => ?_
  refine h90.jumpdest hc (pc := 0x17b5) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 91) (by omega) fun _ h91 => ?_
  refine h91.swap hc 1 (S' := pd :: 0x17c4 :: hiCombined :: tail) rfl (pc := 0x17b6) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 94) (by omega) fun _ h94 => ?_
  refine h94.dup hc 5 (v := fees) rfl (pc := 0x17b7) (nextAt_trie (by decide +kernel))
    (by omega) (by change 14 < 1024; decide)
    (c + 97) (by omega) fun _ h97 => ?_
  refine h97.push hc (pc := 0x17b8) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 15 < 1024; decide) 0x0f
    (c + 100) rfl (by omega) fun _ h100 => ?_
  refine h100.binLow hc (pc := 0x17ba) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 14 < 1024; decide) lo rfl
    (c + 105) (by omega) fun _ h105 => ?_
  refine h105.swap hc 0 (S' := pd :: lo :: 0x17c4 :: hiCombined :: tail) rfl (pc := 0x17bb) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 108) (by omega) fun _ h108 => ?_
  refine h108.push hc (pc := 0x17bc) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 15 < 1024; decide) 0x0f
    (c + 111) rfl (by omega) fun _ h111 => ?_
  refine h111.binLow hc (pc := 0x17be) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 14 < 1024; decide) principalLo rfl
    (c + 116) (by omega) fun _ h116 => ?_
  refine h116.bin hc (pc := 0x17bf) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 13 < 1024; decide) loCombined rfl
    (c + 119) (by omega) fun _ h119 => ?_
  refine h119.push hc (pc := 0x17c0) [0x37, 0x85] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 14 < 1024; decide) 0x3785
    (c + 122) rfl (by omega) fun _ h122 => ?_
  refine h122.jump hc (pc := 0x17c3) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega) 0x3785
    (c + 130) rfl (by omega) fun _ h130 => ?_
  refine signed_cast128_forward hc h130 loFit (by decide +kernel) (by omega)
    (by change 12 + 4 < 1024; decide) fun t done => ?_
  exact k t (done.regas (G' := G) (c' := c + 175) (by omega) (by omega))

/-- The zero-principal join from `0x179e` through the two signed checked sums. The continuation
at `0x17c4` gets the low fee lane and then the high fee lane, ready for packing. -/
theorem principal_fee_join_forward {s : Frame.State} {m : Memory} {G c : Nat}
    {x y z pid fees off len : U256}
    (hc : ctx.code = code) (fork : ctx.block.fork ∈ Blanc.Chain.forks)
    (h : Sh W s (x :: y :: z :: 0 :: amountsTail pid fees off len) m G c)
    (gas : c + 175 ≤ G)
    (k : ∀ t, Sh W t
      (U256.signextend 0xf fees :: U256.arithmeticShiftRight fees (U256.toNat 0x80) ::
        amountsTail pid fees off len) m G (c + 175) →
      Reach ⟨0x17c4, ctx, t⟩ P) :
    Reach ⟨0x179e, ctx, s⟩ P := by
  have hiZero : (0 : U256).arithmeticShiftRight 128 = 0 := by decide
  have loZero : U256.signextend 0xf 0 = 0 := by decide
  have addZero (word : U256) : 0 + word = word :=
    (U256.add_comm (xs := 0) (ys := word)).trans (U256.add_zero word)
  refine principal_fee_join_amounts_forward (pd := 0) hc fork h ?_ ?_ gas ?_
  · rw [hiZero, addZero]
    exact signextend_sar128 fees
  · rw [loZero, addZero]
    exact signextend_15_idem fees
  · intro t joined
    apply k t
    simpa only [hiZero, loZero, addZero, show (0x80 : U256).toNat = 128 by decide] using joined

/-- From the position update to the event code on a zero-delta call. The caller delta is the
two signed lanes of the packed fee delta, and the fee checkpoint world is handed on. -/
theorem positionZeroToEvent {s : Frame.State} {m : Memory} {G c : Nat}
    {liq in0 in1 slot pid off len up lo tp : U256} (R : Req ctx)
    (h : Sh W s [liq, in1, slot, 0x1769, 0x176f, in0, up, 0, 0, 0x140, pid, tp, off, len,
      0x184e, 0x1860, lo, 0xa0, 0x40, 0x5a6bcfda] m G c)
    (fits0 : (in0 - sget W ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127)
    (fits1 : (in1 - sget W ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127)
    (gas : c + 49126 ≤ G)
    (k : ∀ t G' f0 f1, G ≤ G' → G' ≤ G + 48200 →
      let fees := feesDeltaWord f0 f1
      let written := positionCheckpointWorld W ctx.recipient slot in0 in1
      FeesOwedAt ctx.recipient slot liq in0 in1 f0 f1 W written →
      Sh written t (U256.signextend 0xf fees :: U256.arithmeticShiftRight fees (U256.toNat 0x80) ::
        amountsTail pid fees off len) m G' (c + 49126) → Reach ⟨0x17c4, ctx, t⟩ P) :
    Reach ⟨0x173e, ctx, s⟩ P := by
  have zeroFits : Blanc.CL.InI 128 (0 : U256).toInt := by decide
  refine position_fees_forward R.code R.fork R.notStatic h fits0 fits1 zeroFits (by omega)
    fun _ G' f0 f1 lower upper owed fees => ?_
  change Reach ⟨0x1794, ctx, _⟩ P
  refine principal_zero_walk R.code fees (by decide) (by omega) fun _ principal => ?_
  refine principal_fee_join_forward R.code R.fork principal (by omega) fun t joined => ?_
  exact k t G' f0 f1 lower upper owed
    (joined.regas (G' := G') (c' := c + 49126) (by omega) (by omega))

/-- The memory used for the deployed position modification event. -/
def modifyEventMemory (m : Memory) : Memory :=
  (((m.write 0x300 (U256.signextend 2 (m.wordAt 0x140)).toBytes).write
    0x320 (U256.signextend 2 (m.wordAt 0x160)).toBytes).write 0x340 (m.wordAt 0x180).toBytes).write
    0x360 (m.wordAt 0x1a0).toBytes

/-- The last word of the event payload is the only one above the previously paid memory. -/
theorem modifyEventMemory_size {m : Memory} (paid : m.size = 864) :
    (modifyEventMemory m).size = 896 := by
  have first := (size_mstore paid (by decide) 0x300 (U256.signextend 2 (m.wordAt 0x140))).trans
    (by decide : memorySizeAfterAccess 864 0x300 32 = 864)
  have second := (size_mstore first (by decide) 0x320 (U256.signextend 2 (m.wordAt 0x160))).trans
    (by decide : memorySizeAfterAccess 864 0x320 32 = 864)
  have third := (size_mstore second (by decide) 0x340 (m.wordAt 0x180)).trans
    (by decide : memorySizeAfterAccess 864 0x340 32 = 864)
  exact (size_mstore third (by decide) 0x360 (m.wordAt 0x1a0)).trans (by decide)

/-- The event payload begins at the free pointer, above the key and params words. -/
theorem modifyEventMemory_wordAt (m : Memory) (i : Nat) (before : i + 32 ≤ 0x300) :
    (modifyEventMemory m).wordAt i = m.wordAt i := by
  unfold modifyEventMemory
  rw [wordAt_mstore_ne _ i 0x360 _ (Or.inr (by omega)),
    wordAt_mstore_ne _ i 0x340 _ (Or.inr (by omega)),
    wordAt_mstore_ne _ i 0x320 _ (Or.inr (by omega)),
    wordAt_mstore_ne _ i 0x300 _ (Or.inr before)]

/-- Pack the signed caller lanes, emit the modification event and enter the after-hook dispatch. -/
theorem modifyEvent_walk {s : Frame.State} {m : Memory} {G c : Nat}
    {f0 f1 pid fees off len : U256} (R : Req ctx)
    (h : Sh W s (f1 :: f0 :: amountsTail pid fees off len) m G c)
    (paid : m.size = 864) (free : m.wordAt 0x40 = 0x300) (gas : c + 2707 ≤ G)
    (k : ∀ t, Sh W t [(m.wordAt 0x120).and mask160W, 0xa0, 0x140, feesDeltaWord f0 f1,
        fees, off, len, 0x184e, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda]
      (modifyEventMemory m) G (c + 2707) → Reach ⟨0x385b, ctx, t⟩ P) :
    Reach ⟨0x17c4, ctx, s⟩ P := by
  let lowerWord := m.wordAt 0x140
  let upperWord := m.wordAt 0x160
  let d := m.wordAt 0x180
  let salt := m.wordAt 0x1a0
  let hookWord := m.wordAt 0x120
  let low := mask128W.and f1
  let high := f0 <<< (128 : Nat)
  let joined := feesDeltaWord f0 f1
  let hooks := hookWord.and mask160W
  let eventTopic : U256 := 0xf208f4912782fd25c7f114ca3723a2d5dd6f3bcc3ac8db5af63baa85f711d5ec
  let m1 := m.write 0x300 (U256.signextend 2 lowerWord).toBytes
  let m2 := m1.write 0x320 (U256.signextend 2 upperWord).toBytes
  let m3 := m2.write 0x340 d.toBytes
  let eventMemory := modifyEventMemory m
  have m1Size : m1.size = 864 := (size_mstore paid (by decide) 0x300 _).trans (by decide)
  have m2Size : m2.size = 864 := (size_mstore m1Size (by decide) 0x320 _).trans (by decide)
  have m3Size : m3.size = 864 := (size_mstore m2Size (by decide) 0x340 _).trans (by decide)
  have eventMemorySize : eventMemory.size = 896 := (size_mstore m3Size (by decide) 0x360 _).trans (by decide)
  have hookRead : eventMemory.wordAt 0x120 = hookWord := by
    change (modifyEventMemory m).wordAt 0x120 = hookWord
    unfold modifyEventMemory
    iterate 4 rw [wordAt_mstore_ne _ 0x120 _ _ (by decide)]
  refine h.jumpdest R.code (pc := 0x17c4) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  refine h1.push R.code (pc := 0x17c5) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 13 < 1024; decide) mask128W
    (c + 4) rfl (by omega) fun _ h4 => ?_
  refine h4.bin R.code (pc := 0x17d6) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 12 < 1024; decide) low rfl (c + 7) (by omega) fun _ h7 => ?_
  refine h7.swap R.code (pc := 0x17d7) 0
    (S' := [f0, low, 0x140, pid, fees, off, len, 0x184e, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 10) (by omega) fun _ h10 => ?_
  refine h10.push R.code (pc := 0x17d8) [0x80] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 13 < 1024; decide) 0x80
    (c + 13) rfl (by omega) fun _ h13 => ?_
  refine h13.shl R.code (pc := 0x17da) (nextAt_trie (by decide +kernel)) (forks_opcodes _ R.fork).2
    (by omega) (by change 12 < 1024; decide) high rfl (c + 16) (by omega) fun _ h16 => ?_
  refine h16.bin R.code (pc := 0x17db) (op := .or) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 11 < 1024; decide) joined rfl (c + 19) (by omega) fun _ h19 => ?_
  refine h19.swap R.code (pc := 0x17dc) 1
    (S' := [pid, 0x140, joined, fees, off, len, 0x184e, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 22) (by omega) fun _ h22 => ?_
  refine h22.dup R.code (pc := 0x17dd) 1 (v := 0x140) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 12 < 1024; decide) (c + 25) (by omega) fun _ h25 => ?_
  refine h25.mload R.code (pc := 0x17de) (nextAt_trie (by decide +kernel)) (by rw [paid]; decide)
    (by omega) (by change 12 < 1024; decide) lowerWord rfl (c + 28) (by omega) fun _ h28 => ?_
  refine h28.push R.code (pc := 0x17df) [0x02] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 13 < 1024; decide) 0x2
    (c + 31) rfl (by omega) fun _ h31 => ?_
  refine h31.binLow R.code (pc := 0x17e1) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 12 < 1024; decide) (U256.signextend 2 lowerWord) rfl (c + 36) (by omega) fun _ h36 => ?_
  refine h36.swap R.code (pc := 0x17e2) 0
    (S' := [pid, (U256.signextend 2 lowerWord), 0x140, joined, fees, off, len, 0x184e, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 39) (by omega) fun _ h39 => ?_
  refine h39.push R.code (pc := 0x17e3) [0x20] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 13 < 1024; decide) 0x20
    (c + 42) rfl (by omega) fun _ h42 => ?_
  refine h42.dup R.code (pc := 0x17e5) 3 (v := 0x140) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 14 < 1024; decide) (c + 45) (by omega) fun _ h45 => ?_
  refine h45.bin R.code (pc := 0x17e6) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 13 < 1024; decide) 0x160 rfl (c + 48) (by omega) fun _ h48 => ?_
  refine h48.mload R.code (pc := 0x17e7) (nextAt_trie (by decide +kernel)) (by rw [paid]; decide)
    (by omega) (by change 13 < 1024; decide) upperWord rfl (c + 51) (by omega) fun _ h51 => ?_
  refine h51.push R.code (pc := 0x17e8) [0x02] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 14 < 1024; decide) 0x2
    (c + 54) rfl (by omega) fun _ h54 => ?_
  refine h54.binLow R.code (pc := 0x17ea) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 13 < 1024; decide) (U256.signextend 2 upperWord) rfl (c + 59) (by omega) fun _ h59 => ?_
  refine h59.dup R.code (pc := 0x17eb) 12 (v := 0x40) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 14 < 1024; decide) (c + 62) (by omega) fun _ h62 => ?_
  refine h62.dup R.code (pc := 0x17ec) 4 (v := 0x140) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 15 < 1024; decide) (c + 65) (by omega) fun _ h65 => ?_
  refine h65.bin R.code (pc := 0x17ed) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 14 < 1024; decide) 0x180 rfl (c + 68) (by omega) fun _ h68 => ?_
  refine h68.mload R.code (pc := 0x17ee) (nextAt_trie (by decide +kernel)) (by rw [paid]; decide)
    (by omega) (by change 14 < 1024; decide) d rfl (c + 71) (by omega) fun _ h71 => ?_
  refine h71.push R.code (pc := 0x17ef) [0x60] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 15 < 1024; decide) 0x60
    (c + 74) rfl (by omega) fun _ h74 => ?_
  refine h74.dup R.code (pc := 0x17f1) 5 (v := 0x140) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 16 < 1024; decide) (c + 77) (by omega) fun _ h77 => ?_
  refine h77.bin R.code (pc := 0x17f2) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 15 < 1024; decide) 0x1a0 rfl (c + 80) (by omega) fun _ h80 => ?_
  refine h80.mload R.code (pc := 0x17f3) (nextAt_trie (by decide +kernel)) (by rw [paid]; decide)
    (by omega) (by change 15 < 1024; decide) salt rfl (c + 83) (by omega) fun _ h83 => ?_
  refine h83.swap R.code (pc := 0x17f4) 1
    (S' := [(U256.signextend 2 upperWord), d, salt, pid, (U256.signextend 2 lowerWord), 0x140, joined, fees, off, len, 0x184e, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 86) (by omega) fun _ h86 => ?_
  refine h86.dup R.code (pc := 0x17f5) 14 (v := 0x40) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 16 < 1024; decide) (c + 89) (by omega) fun _ h89 => ?_
  refine h89.mload R.code (pc := 0x17f6) (nextAt_trie (by decide +kernel)) (by rw [paid]; decide)
    (by omega) (by change 16 < 1024; decide) 0x300 (show m.wordAt 0x40 = 0x300 from free) (c + 92) (by omega) fun _ h92 => ?_
  refine h92.swap R.code (pc := 0x17f7) 4
    (S' := [(U256.signextend 2 lowerWord), (U256.signextend 2 upperWord), d, salt, pid, 0x300, 0x140, joined, fees, off, len, 0x184e, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 95) (by omega) fun _ h95 => ?_
  refine h95.dup R.code (pc := 0x17f8) 5 (v := 0x300) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 17 < 1024; decide) (c + 98) (by omega) fun _ h98 => ?_
  change Sh W _ [0x300, (U256.signextend 2 lowerWord), (U256.signextend 2 upperWord), d, salt, pid, 0x300, 0x140, joined, fees, off, len, 0x184e, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda] m G (c + 98) at h98
  refine h98.mstore R.code (pc := 0x17f9) (k := 3) (nextAt_trie (by decide +kernel))
    (by rw [paid]; decide) (by omega) (c + 101) (by omega) fun _ h101 => ?_
  refine h101.push R.code (pc := 0x17fa) [0x20] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 16 < 1024; decide) 0x20
    (c + 104) rfl (by omega) fun _ h104 => ?_
  refine h104.dup R.code (pc := 0x17fc) 5 (v := 0x300) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 17 < 1024; decide) (c + 107) (by omega) fun _ h107 => ?_
  refine h107.bin R.code (pc := 0x17fd) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 16 < 1024; decide) 0x320 rfl (c + 110) (by omega) fun _ h110 => ?_
  change Sh W _ [0x320, (U256.signextend 2 upperWord), d, salt, pid, 0x300, 0x140, joined, fees, off, len, 0x184e, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda] m1 G (c + 110) at h110
  refine h110.mstore R.code (pc := 0x17fe) (k := 3) (nextAt_trie (by decide +kernel))
    (by rw [m1Size]; decide) (by omega) (c + 113) (by omega) fun _ h113 => ?_
  refine h113.dup R.code (pc := 0x17ff) 13 (v := 0x40) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 15 < 1024; decide) (c + 116) (by omega) fun _ h116 => ?_
  refine h116.dup R.code (pc := 0x1800) 4 (v := 0x300) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 16 < 1024; decide) (c + 119) (by omega) fun _ h119 => ?_
  refine h119.bin R.code (pc := 0x1801) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 15 < 1024; decide) 0x340 rfl (c + 122) (by omega) fun _ h122 => ?_
  change Sh W _ [0x340, d, salt, pid, 0x300, 0x140, joined, fees, off, len, 0x184e, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda] m2 G (c + 122) at h122
  refine h122.mstore R.code (pc := 0x1802) (k := 3) (nextAt_trie (by decide +kernel))
    (by rw [m2Size]; decide) (by omega) (c + 125) (by omega) fun _ h125 => ?_
  refine h125.push R.code (pc := 0x1803) [0x60] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 14 < 1024; decide) 0x60
    (c + 128) rfl (by omega) fun _ h128 => ?_
  refine h128.dup R.code (pc := 0x1805) 3 (v := 0x300) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 15 < 1024; decide) (c + 131) (by omega) fun _ h131 => ?_
  refine h131.bin R.code (pc := 0x1806) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 14 < 1024; decide) 0x360 rfl (c + 134) (by omega) fun _ h134 => ?_
  change Sh W _ [0x360, salt, pid, 0x300, 0x140, joined, fees, off, len, 0x184e, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda] m3 G (c + 134) at h134
  refine h134.mstore R.code (pc := 0x1807) (k := 6) (nextAt_trie (by decide +kernel))
    (by rw [m3Size]; decide) (by omega) (c + 140) (by omega) fun _ h140 => ?_
  refine h140.push R.code (pc := 0x1808) [0xf2, 0x08, 0xf4, 0x91, 0x27, 0x82, 0xfd, 0x25, 0xc7, 0xf1, 0x14, 0xca, 0x37, 0x23, 0xa2, 0xd5, 0xdd, 0x6f, 0x3b, 0xcc, 0x3a, 0xc8, 0xdb, 0x5a, 0xf6, 0x3b, 0xaa, 0x85, 0xf7, 0x11, 0xd5, 0xec] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 13 < 1024; decide) eventTopic
    (c + 143) rfl (by omega) fun _ h143 => ?_
  refine h143.push R.code (pc := 0x1829) [0x80] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 14 < 1024; decide) 0x80
    (c + 146) rfl (by omega) fun _ h146 => ?_
  refine h146.caller R.code (pc := 0x182b) (nextAt_trie (by decide +kernel)) (by omega) (by change 15 < 1024; decide)
    (c + 148) (by omega) fun _ h148 => ?_
  refine h148.swap R.code (pc := 0x182c) 3
    (S' := [0x300, 0x80, eventTopic, pid, ctx.caller.toU256, 0x140, joined, fees, off, len, 0x184e, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 151) (by omega) fun _ h151 => ?_
  change Sh W _ [0x300, 0x80, eventTopic, pid, ctx.caller.toU256, 0x140, joined, fees, off, len, 0x184e, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda] eventMemory G (c + 151) at h151
  refine h151.log_paid R.code (pc := 0x182d) (count := 3) (cost := 2524)
    (topics := [eventTopic, pid, ctx.caller.toU256])
    (nextAt_trie (by decide +kernel)) R.notStatic rfl (by rw [eventMemorySize]; decide) (by decide) (by omega)
    (c + 2675) (by omega) fun _ h2675 => ?_
  refine h2675.dup R.code (pc := 0x182e) 8 (v := 0xa0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 11 < 1024; decide) (c + 2678) (by omega) fun _ h2678 => ?_
  refine h2678.push R.code (pc := 0x182f) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 12 < 1024; decide) mask160W
    (c + 2681) rfl (by omega) fun _ h2681 => ?_
  refine h2681.push R.code (pc := 0x1844) [0x80] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 13 < 1024; decide) 0x80
    (c + 2684) rfl (by omega) fun _ h2684 => ?_
  refine h2684.dup R.code (pc := 0x1846) 2 (v := 0xa0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 14 < 1024; decide) (c + 2687) (by omega) fun _ h2687 => ?_
  refine h2687.bin R.code (pc := 0x1847) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 13 < 1024; decide) 0x120 rfl (c + 2690) (by omega) fun _ h2690 => ?_
  change Sh W _ [0x120, mask160W, 0xa0, 0x140, joined, fees, off, len, 0x184e, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda] eventMemory G (c + 2690) at h2690
  refine h2690.mload R.code (pc := 0x1848) (nextAt_trie (by decide +kernel)) (by rw [eventMemorySize]; decide)
    (by omega) (by change 13 < 1024; decide) hookWord (show eventMemory.wordAt 0x120 = hookWord from hookRead) (c + 2693) (by omega) fun _ h2693 => ?_
  refine h2693.bin R.code (pc := 0x1849) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 12 < 1024; decide) hooks rfl (c + 2696) (by omega) fun _ h2696 => ?_
  refine h2696.push R.code (pc := 0x184a) [0x38, 0x5b] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 13 < 1024; decide) 0x385b
    (c + 2699) rfl (by omega) fun _ h2699 => ?_
  exact h2699.jump R.code (pc := 0x184d) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x385b (c + 2707) rfl (by omega) k

end Blanc.Lift.UniswapV4.PoolManager.GasModify
