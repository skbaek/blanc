import Blanc.Uniswap.V4.Proof.SegmentPriorHashes
import Blanc.Lift.UniswapV4.PoolManager.SwapStoreOrigin

/-! Apply swap's persistent store provenance to the actual history prefix. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain

/-- The swap persistent-frame clause on the actual rooted prefix at a located segment. -/
theorem LocatedSegment.swap_persistentFrame_span {hist : History} {p a b entry : hist.Place}
    {v : Frame.Run.Visit} {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    (h : LocatedSegment hist p a b entry v prev n m)
    (hf : ManagerFrame v.node)
    (hs : calldataSelector v.node.start.context.calldata = selSwap) (hc : ManagerCoded hist a) :
    ∀ k < 2 ^ 256, ¬ StoreOrigin (spanPre manager hist p a ++ segPreN n m) k →
      sload manager (nodeWorldN m) k = sload manager (nodeWorldN n) k := by
  apply Blanc.Lift.UniswapV4.PoolManager.swap_segment_persistentFrame hf h.rawFinished hs h.start h.finish
    h.priorSpineHashes
  rw [← h.link.worldA]
  exact hc.size_ne

/-- The same clause for the seeded prefix used to relate the segment's ghost and book. -/
theorem LocatedSegment.swap_persistentFrame_seeded {hist : History} {p a b entry : hist.Place}
    {v : Frame.Run.Visit} {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    (h : LocatedSegment hist p a b entry v prev n m)
    (hf : ManagerFrame v.node)
    (hs : calldataSelector v.node.start.context.calldata = selSwap) (hc : ManagerCoded hist a)
    (L : Finset Bytes) :
    ∀ k < 2 ^ 256, ¬ StoreOrigin (seeded hist p L a ++ segPreN n m) k →
      sload manager (nodeWorldN m) k = sload manager (nodeWorldN n) k := by
  apply Blanc.Lift.UniswapV4.PoolManager.swap_segment_persistentFrame hf h.rawFinished hs h.start h.finish
    (h.priorSpineHashes_seeded L)
  rw [← h.link.worldA]
  exact hc.size_ne

end Blanc.V4.Proof
