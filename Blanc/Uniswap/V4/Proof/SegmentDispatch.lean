import Blanc.Lift.UniswapV4.PoolManager.DispatchCoverage
import Blanc.Uniswap.V4.Proof.SegmentQuietAccountingGetterRule
import Blanc.Uniswap.V4.Proof.SegmentClearDeployed

/-! Assemble manager accounting from the selectors permitted by the actual runtime. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Lift.UniswapV4.PoolManager

/-- The remaining accounting cases after discharging supportsInterface and clear. -/
def remainingSegmentSelectors : List U256 :=
  managerSelectors.filter (fun sel => sel != Nat.toU256 0x01ffc9a7 && sel != Nat.toU256 0x80f0b44c)

/-- Accounting for every remaining accepted selector suffices for every manager frame. -/
theorem segmentRules_of_remaining
    (remaining : ∀ F : Frame.Run.Node, ManagerFrame F → Frame.rawFinished F.exit = true → FrameSized F →
      managerSelectorWord F.start.context ∈ remainingSegmentSelectors → SegmentRulesAt F) :
    SegmentRulesDone := by
  intro F S prev n m G frame ok static sized start stop prior code apart fresh parse related
  by_cases getter : SupportsInterfaceSelector F.start.context
  · exact supportsInterface_segmentRules getter S prev n m G frame ok static sized start stop prior code apart fresh parse related
  · have ne : managerSelectorWord F.start.context ≠ Nat.toU256 0x01ffc9a7 := getter
    by_cases clear : managerSelectorWord F.start.context = Nat.toU256 0x80f0b44c
    · exact segmentRulesAt_clear clear S prev n m G frame ok static sized start stop prior code apart fresh parse related
    · have mem := (manager_frame_dispatch frame ok sized).2
      have rest : managerSelectorWord F.start.context ∈ remainingSegmentSelectors :=
        List.mem_filter.mpr ⟨mem, Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr ne, bne_iff_ne.mpr clear⟩⟩
      exact remaining F frame ok sized rest S prev n m G frame ok static sized start stop prior code apart fresh parse related

end Blanc.V4.Proof
