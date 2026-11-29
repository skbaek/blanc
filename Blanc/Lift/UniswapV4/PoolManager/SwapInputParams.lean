import Blanc.Lift.UniswapV4.PoolManager.SwapInputKey

/-! # Parameter records and hook data decoded by swap

The liquidity-change parameters are in `ModifyLiquidityEntry`. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

def swapInputMemory (M : Memory) (cd : Bytes) : Memory :=
  let allocated := M.write 64 (Nat.toU256 0x1a0).toBytes
  let dir := allocated.write 0x140 (calldataWord cd 0xa4).toBytes
  let amount := dir.write 0x160 (calldataWord cd 0xc4).toBytes
  amount.write 0x180 (calldataWord cd 0xe4).toBytes

structure SwapInputWords (cd : Bytes) (M : Memory) : Prop extends SwapInputKey cd M where
  free : M.wordAt 64 = Nat.toU256 0x1a0
  direction : (M.wordAt 0x140).toNat = Blanc.Chain.calldataWord cd 5
  amount : (M.wordAt 0x160).toNat = Blanc.Chain.calldataWord cd 6
  limit : (M.wordAt 0x180).toNat = Blanc.Chain.calldataWord cd 7

theorem SwapInputKey.of_agreeOn {M N : Memory} {cd : Bytes} (key : SwapInputKey cd M)
    (bytes : N.AgreeOn 0xa0 0x140 M) : SwapInputKey cd N := by
  have word := fun i (lo : 0xa0 ≤ i) (hi : i + 32 ≤ 0x140) => Memory.wordAt_eq_of_agreeOn (bytes.mono lo hi)
  exact ⟨(Memory.read_eq_of_agreeOn bytes).trans key.encoded,
    (word _ (by decide) (by decide)).trans key.currency0, (word _ (by decide) (by decide)).trans key.currency1,
    (word _ (by decide) (by decide)).trans key.fee, (word _ (by decide) (by decide)).trans key.spacing,
    (word _ (by decide) (by decide)).trans key.hooks, key.cleanSpacing⟩

theorem swapInputMemory_words {cd : Bytes} {M : Memory} (key : SwapInputKey cd M) :
    SwapInputWords cd (swapInputMemory M cd) := by
  unfold swapInputMemory
  refine ⟨key.of_agreeOn ?_, ?_, ?_, ?_, ?_⟩
  · exact (Memory.agreeOn_write_of_ge _ _ _ _ _ (by decide)).trans
      ((Memory.agreeOn_write_of_ge _ _ _ _ _ (by decide)).trans
        ((Memory.agreeOn_write_of_ge _ _ _ _ _ (by decide)).trans
          (Memory.agreeOn_write_of_lt _ _ _ _ _ (by rw [U256.length_toBytes]; decide))))
  · rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide)), Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide)),
      Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide)), Memory.wordAt_write_self]
  · rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide)), Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide)),
      Memory.wordAt_write_self]
    exact calldataWord_eq cd 5
  · rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide)), Memory.wordAt_write_self]
    exact calldataWord_eq cd 6
  · rw [Memory.wordAt_write_self]
    exact calldataWord_eq cd 7

/-- From the returned key to the checked dynamic hook-data length and start offset. -/
theorem swapEntry_decodeParams {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World}
    {M : Memory} {rest : List U256} (hs : SFunc.RunSpine cert nd t_0538_c236 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Nat.toU256 0xa0 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (free : M.wordAt 64 = Nat.toU256 0x140)
    (k : ∀ nx len off, SFunc.RunSpine cert nx t_05d0_c236 none → nx.start.context = ctx →
      nx.start.state.stack = len :: off :: Nat.toU256 0xa0 :: Nat.toU256 0x180 :: Nat.toU256 0x160 :: Nat.toU256 0x140 :: rest →
      nx.start.state.memory.ByteEq (swapInputMemory M ctx.calldata) → len.toNat < 2^64 → nx.start.state.world = W →
      SwapInputWalk F m G nx none) : SwapInputWalk F m G nd none := by
  dsimp only [t_0538_c236] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
  intro nx _ hs hc hst hm hw
  dsimp only [t_0563_c236] at hs
  repeat step_spine_input
  rw [show (Bytes.toU256 [64]).toNat = 64 by decide, free] at hst
  try norm_stack hst
  refine WithQuietPrefix.readCall (g := t_2df6_c151) swapDecoder_closed rfl (by decide +kernel)
    swapDecoder_world (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => (c151_spec (P := fun _ => True) run cx st mem).2 _ rfl) ?_
  intro mid hs hc result hw
  obtain ⟨hst, hm, _, _⟩ := result
  dsimp only [t_056f_c236] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
  intro nx _ hs hc hst hm hw
  dsimp only [t_057c_c236] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
  intro nx _ hs hc hst hm hw
  dsimp only [t_05a9_c236] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
  intro nx _ hs hc hst hm hw
  dsimp only [t_05c3_c236] at hs
  repeat step_spine_input
  try norm_stack hst
  refine WithQuietPrefix.readCall (g := t_2f4d_c134) swapDecoder_closed rfl (by decide +kernel)
    swapDecoder_world (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => (c134_spec (P := fun _ => True) run cx st mem).2 _ rfl) ?_
  intro mid run cx result world
  obtain ⟨st, mem, lt⟩ := result
  exact k mid _ _ run cx st mem lt world

end Blanc.Lift.UniswapV4.PoolManager
