import Blanc.Lift.UniswapV4.PoolManager.SwapProtocolCredit

/-! # The swap event and the outer call to afterSwap -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private theorem event_store {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R]
    {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {f : SFunc} {ctx : CallContext} {N M : Memory}
    {off x free : U256} {rest : List U256} {W : World}
    (hs : SFunc.RunSpine cert nd (.next (.plain .mstore) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = off :: x :: rest) (hm : nd.start.state.memory.ByteEq N) (hw : nd.start.state.world = W)
    (kept : N.AgreeOn 0 free.toNat M) (hi : free.toNat ≤ off.toNat)
    (k : ∀ nx N', SFunc.RunSpine cert nx f endN → nx.start.context = ctx → nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq N' → nx.start.state.world = W → N'.AgreeOn 0 free.toNat M → R nx endN) : R nd endN := by
  apply cpsStep_mstore_opaque hs hc hst hm hw
  intro nx N' hs hc hst hm hw eq
  exact k nx N' hs hc hst hm hw ((Memory.agreeOn_of_byteEq_left eq (Memory.agreeOn_write_of_ge _ _ _ _ _ hi)).trans kept)

private theorem event_offset (free n : U256) (bound : free.toNat + 192 < 2^256) (small : n.toNat ≤ 192) :
    free.toNat ≤ (free + n).toNat := by
  rw [Blanc.Lift.WordBits.toNat_add_lt, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The six event fields are written into the free memory region. The LOG3 step
preserves storage and the manager then enters its afterSwap helper with the pool delta. -/
theorem swapEvent_toAfter {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [walk : SpineStep R]
    {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    {a : SwapCallerResult} {x y free : U256} (hs : SFunc.RunSpine cert nd t_06e6_c7 endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = x :: y :: a.eventStack)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (freeWord : M.wordAt 64 = free) (bound : free.toNat + 192 < 2^256)
    (k : ∀ nx N, SFunc.RunSpine cert nx (.callNext 156 t_078f_c7) endN → nx.start.context = ctx →
      nx.start.state.stack = Bytes.toU256 [0x3d,0x81] :: (N.wordAt a.hookPtr.toNat).and mask160W ::
        a.keyPtr :: a.params :: a.delta :: a.dataOff :: a.dataLen :: a.beforeDelta :: Bytes.toU256 [0x07,0x8f] ::
        a.keyPtr :: Bytes.toU256 [0x07,0xa2] :: a.hookPtr :: Bytes.toU256 [32] :: a.rest →
      nx.start.state.memory.ByteEq N → nx.start.state.world = W → N.AgreeOn 0 free.toNat M → R nx endN) : R nd endN := by
  dsimp only [t_06e6_c7] at hs
  dsimp only [SwapCallerResult.eventStack] at hst
  iterate 23 step_spine
  rw [show (Bytes.toU256 [64]).toNat = 64 by decide, freeWord] at hst
  have kept : M.AgreeOn 0 free.toNat M := fun _ _ _ => rfl
  iterate 7 step_spine
  refine event_store hs hc hst hm hw kept (Nat.le_refl _) ?_
  intro nx N hs hc hst hm hw kept
  iterate 6 step_spine
  refine event_store hs hc hst hm hw kept (event_offset _ _ bound (by decide)) ?_
  intro nx N hs hc hst hm hw kept
  iterate 3 step_spine
  refine event_store hs hc hst hm hw kept (event_offset _ _ bound (by decide)) ?_
  intro nx N hs hc hst hm hw kept
  iterate 3 step_spine
  refine event_store hs hc hst hm hw kept (event_offset _ _ bound (by decide)) ?_
  intro nx N hs hc hst hm hw kept
  iterate 3 step_spine
  refine event_store hs hc hst hm hw kept (event_offset _ _ bound (by decide)) ?_
  intro nx N hs hc hst hm hw kept
  iterate 4 step_spine
  refine event_store hs hc hst hm hw kept (event_offset _ _ bound (by decide)) ?_
  intro nx N hs hc hst hm hw kept
  iterate 4 step_spine
  try norm_stack hst
  cases hs with
  | next hop run hn _ tail =>
    obtain ⟨stack, mem, world⟩ := step_log (topics := [_, _, _]) hst rfl run
    have hc := (Blanc.Lift.parentNext_context hn).1.trans hc
    have hm := mem.trans hm
    have hw := world.trans hw
    apply walk.step hop rfl (by intro h; cases h) hn
    have hs := tail
    have hst := stack
    step_spine_all
    try norm_stack hst
    exact k _ N hs hc hst hm hw kept

end Blanc.Lift.UniswapV4.PoolManager
