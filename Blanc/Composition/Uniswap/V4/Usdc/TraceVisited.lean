import Blanc.Chain.FrameInProgress
import Blanc.Chain.VisitNodes
import Blanc.Composition.Uniswap.V4.Usdc.TraceSlots

/-! # Hash tracking for a visited frame -/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.V4.Headline

/-- The root's attempted trace records the hashes from what a visited frame did. -/
theorem Tracks.of_visit {hist : History} {root : TopLevel.Execution} {F : Frame.Run.Node}
    {items : List Item} (v : VisitIn (rootNode root) F) :
    Tracks hist (items ++ [allTried root]) F := by
  intro pre hashed
  obtain ⟨item, listed, input⟩ := List.mem_filterMap.mp hashed
  cases item with
  | call => cases input
  | step before =>
    have attempted := v.everywhere_tried (step_did_tried F.run before listed)
    have seen : Item.step before ∈ everywhere [allTried root] := by
      rw [allTried, topCall, everywhere, everywhere, List.append_nil]
      exact List.mem_cons_of_mem _ attempted
    exact List.mem_append_right _ (List.mem_filterMap.mpr
      ⟨Item.step before, mem_everywhere_append.mpr (Or.inr seen), input⟩)

end Blanc.V4.Usdc.Trace
