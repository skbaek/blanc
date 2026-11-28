import Blanc.Lift.UniswapV4.PoolManager.SwapBitmap

/-!
# Slice 3 (`swap`): one iteration of the swap loop on the bytes

The `while` of `Pool.swap` tests its condition at `c190` (pc `0x4ad3`): the remaining amount, then
the price against the limit (`c190`'s `0x557a` tree), joined at `c89` (pc `0x4adc`), which either
leaves the loop (pc `0x5420`) or runs the body from pc `0x4ae1`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation

/-- Jump-free stepping with the world: `cpsW_jump`. -/
theorem cpsW_jump {c : Cert} {nd : Frame.Run.Node} {jIdx : Nat} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {d : U256} {rest : List U256} {mem : Memory}
    {W : Jaune.World}
    (hs : SFunc.RunSpine c nd (.jump jIdx) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx g, c.prog[jIdx]? = some g → SFunc.RunSpine c nx g endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | jump d' hg hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).trans hctx
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hs1 : _ := (List.cons.inj hpb).2.symm
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn
      (k _ _ hg hs' hc' hs1 hm1 ((PopBurn.world_eq pb).trans hw))

theorem eqCheck_eq_zero_iff (x y : U256) : U256.eqCheck x y = 0 ↔ x ≠ y := by
  unfold U256.eqCheck
  by_cases h : x = y
  · rw [if_pos h]; exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h h'⟩
  · rw [if_neg h]; exact ⟨fun _ => h, fun _ => rfl⟩

/-- **The loop test at `c190`**: `while (!(amountSpecifiedRemaining == 0 ||
result.sqrtPriceX96 == params.sqrtPriceLimitX96))`. From the header the run either leaves the loop
(pc `0x5420`) when the remaining amount `s0` is zero or the price at `s11` equals the limit, or
enters the body (pc `0x4ae1`) with the frame unchanged. -/
theorem loopHeader_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {mem : Memory} {W : Jaune.World}
    {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_4ad3_c190 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (kExit : ∀ nx, SFunc.RunSpine cert nx t_5420_c89 endN → nx.start.context = ctx →
      nx.start.state.stack =
        s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = W →
      (s0 = 0 ∨ U256.and (mem.wordAt s11.toNat) mask160W =
        U256.and (mem.wordAt (s2 + Bytes.toU256 [96]).toNat) mask160W) → SpineSeg P Q nx endN)
    (kBody : ∀ nx, SFunc.RunSpine cert nx t_4ae1_c89 endN → nx.start.context = ctx →
      nx.start.state.stack =
        s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = W →
      s0 ≠ 0 → U256.and (mem.wordAt s11.toNat) mask160W ≠
        U256.and (mem.wordAt (s2 + Bytes.toU256 [96]).toNat) mask160W → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  dsimp only [t_4ad3_c190] at hs
  step_cpsw_all
  apply cpsW_branch hs hc hst hm hw
  · intro nx h0 hs hc hst hm hw
    have hs0 : s0 = 0 := by
      have h1 := (eqCheck_eq_zero_iff _ _).mp h0
      by_contra h
      exact h1 (by unfold U256.eqCheck; rw [if_neg h])
    dsimp only [t_4adc_c89] at hs
    step_cpsw_all
    apply cpsW_branch hs hc hst hm hw
    · intro nx hz _ _ _ _ _
      exact absurd hz (by rw [hs0]; decide)
    · intro nx _ hs hc hst hm hw
      exact kExit nx hs hc hst hm hw (Or.inl hs0)
  · intro nx h0 hs hc hst hm hw
    have hs0 : s0 ≠ 0 := by
      intro h; apply h0; rw [h]; decide
    dsimp only [t_557a_c190] at hs
    step_cpsw_all
    apply cpsW_jump hs hc hst hm hw
    intro nx g hg hs hc hst hm hw
    rw [show cert.prog[89]? = some t_4adc_c89 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    dsimp only [t_4adc_c89] at hs
    step_cpsw_all
    apply cpsW_branch hs hc hst hm hw
    · intro nx hz hs hc hst hm hw
      exact kBody nx hs hc hst hm hw hs0 (Ne.symm ((eqCheck_eq_zero_iff _ _).mp hz))
    · intro nx hnz hs hc hst hm hw
      refine kExit nx hs hc hst hm hw (Or.inr ?_)
      by_contra h
      exact hnz ((eqCheck_eq_zero_iff _ _).mpr (Ne.symm h))

end Blanc.Lift.UniswapV4.PoolManager
