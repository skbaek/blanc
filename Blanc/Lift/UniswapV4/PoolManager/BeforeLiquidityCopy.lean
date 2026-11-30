import Blanc.Lift.SpineStep
import Blanc.Lift.UniswapV4.PoolManager.HookPacketRead
import Blanc.Lift.UniswapV4.PoolManager.HookPacketRuns
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityHelpers

/-! # Dynamic before-liquidity arguments on the actual frame spine -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private theorem c205_copy_length {nd final : Frame.Run.Node} {dst rel len off ret : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_3777_c205 (some final))
    (hst : nd.start.state.stack = dst :: rel :: len :: off :: ret :: rest) :
    CopyLengthBound len nd (some final) := by
  have hc : nd.start.context = nd.start.context := rfl
  have hm := Memory.ByteEq.refl nd.start.state.memory
  have hw : nd.start.state.world = nd.start.state.world := rfl
  dsimp only [t_3777_c205] at hs
  step_spine_all
  try norm_stack hst
  refine cpsStep_jump (show cert.prog[44]? = some t_306c_c44 from rfl) hs hc hst hm hw ?_
  intro inner run _ stack _ _ potential
  exact (c44_bounds_of_potential run stack potential).2

private theorem c200_copy_length {nd final : Frame.Run.Node}
    {params expected dst rel len off retInner ret : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_3748_c200 (some final))
    (hst : nd.start.state.stack = params :: expected :: dst :: rel :: len :: off :: retInner :: ret :: rest) :
    CopyLengthBound len nd (some final) := by
  have hc : nd.start.context = nd.start.context := rfl
  have hm := Memory.ByteEq.refl nd.start.state.memory
  have hw : nd.start.state.world = nd.start.state.world := rfl
  dsimp only [t_3748_c200] at hs
  step_spine_all
  try norm_stack hst
  cases hs with
  | callRet _ _ checked _ next popped body _ _ =>
    rw [show cert.prog[205]? = some t_3777_c205 from rfl, Option.some.injEq] at checked
    subst checked
    have args := popped.stack_eq
    rw [hst, List.singleton_append] at args
    intro potential
    exact c205_copy_length body (List.cons.inj args).2.symm
      (fun z hz => potential z (spine_mem_spine_trans (hookPacketNext_mem next) hz))

/-- The actual arguments and calldata copy preserve the before-liquidity
selector and key while producing the final encoded packet length. -/
theorem beforeLiquidityCopy_of_run {first final : Frame.Run.Node} {ptr params off len ret : U256}
    {rest : List U256}
    (encoder : SFunc.RunSpine cert first t_3748_c200 (some final))
    (stack : first.start.state.stack = params :: Bytes.toU256 [0x37, 0x77] :: (ptr + Bytes.toU256 [0x24]) ::
      Bytes.toU256 [0x01, 0x60] :: len :: off :: Bytes.toU256 [0x36, 0x4f] :: ret :: rest)
    (lo : 0x140 ≤ ptr.toNat) (hi : ptr.toNat < 2 ^ 64)
    (potential : ∀ z ∈ Frame.Run.spine first.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) :
    ∃ last, final.start.state.stack = last :: rest ∧
      ptr.toNat + 0x164 ≤ last.toNat ∧ last.toNat < 2 ^ 101 + 64 ∧
      final.start.state.memory.AgreeOn (ptr.toNat + 32) (ptr.toNat + 0xe4) first.start.state.memory := by
  have lenBound := c200_copy_length encoder stack potential
  have dstNat : (ptr + Bytes.toU256 [0x24]).toNat = ptr.toNat + 0x24 := by
    rw [WordBits.toNat_add_lt, show (Bytes.toU256 [0x24]).toNat = 0x24 by decide,
      Nat.mod_eq_of_lt (by omega)]
  have relNat : (Bytes.toU256 [0x01, 0x60]).toNat = 0x160 := by decide
  obtain ⟨last, returned, copyLo, copyHi, kept⟩ :=
    (c200_preserves_prefix (P := fun _ => True) encoder rfl stack (Memory.ByteEq.refl _)
      (by rw [dstNat]; omega) (by decide) (by omega) (ptr.toNat + 0xe4)
      (by rw [dstNat]) (by rw [dstNat, relNat]; omega)).2 final rfl
  rw [dstNat, relNat] at copyLo copyHi
  exact ⟨last, returned, by omega, by omega, kept.mono (by omega) (Nat.le_refl _)⟩

end Blanc.Lift.UniswapV4.PoolManager
