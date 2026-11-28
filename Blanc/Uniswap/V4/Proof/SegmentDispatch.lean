import Blanc.Lift.UniswapV4.PoolManager.DispatchCoverage
import Blanc.Uniswap.V4.Proof.SegmentQuietAccountingGetterRule

/-! Assemble manager accounting from the selectors permitted by the actual runtime. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Lift.UniswapV4.PoolManager

/-- The remaining accounting cases after discharging the deployed supportsInterface function. -/
def remainingSegmentSelectors : List U256 :=
  managerSelectors.filter (fun sel => sel != Nat.toU256 0x01ffc9a7)

/-- Accounting for every remaining accepted selector suffices for every manager frame. -/
theorem segmentRules_of_remaining
    (remaining : ∀ F : Frame.Run.Node, ManagerFrame F → Frame.rawFinished F.exit = true → FrameSized F →
      managerSelectorWord F.start.context ∈ remainingSegmentSelectors → SegmentRulesAt F) :
    SegmentRulesDone := by
  intro F S prev n m G frame ok static sized start stop prior code apart fresh parse related
  by_cases getter : SupportsInterfaceSelector F.start.context
  · exact supportsInterface_segmentRules getter S prev n m G frame ok static sized start stop prior code apart fresh parse related
  · have ne : managerSelectorWord F.start.context ≠ Nat.toU256 0x01ffc9a7 := getter
    have mem := (manager_frame_dispatch frame ok sized).2
    have rest : managerSelectorWord F.start.context ∈ remainingSegmentSelectors :=
      List.mem_filter.mpr ⟨mem, bne_iff_ne.mpr ne⟩
    exact remaining F frame ok sized rest S prev n m G frame ok static sized start stop prior code apart fresh parse related

end Blanc.V4.Proof
