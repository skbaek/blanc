import Blanc.Uniswap.V4.Proof.FeeAccrualHistoryFacts
import Blanc.Uniswap.V4.Proof.FeeHopClassComposition
import Blanc.Uniswap.V4.Proof.DonateReadback
import Blanc.Uniswap.V4.Proof.SwapEndpoint
import Blanc.Uniswap.V4.Proof.GrowthFrame
import Blanc.Uniswap.V4.Proof.GrowthFrameSwap
import Blanc.Uniswap.V4.Proof.GrowthFrameModify

/-! Fee accrual from deployed manager segment accounting and fee updates. -/

namespace Blanc.V4.Proof

open Jaune Blanc.V4 Blanc.Lift.UniswapV4.PoolManager

/-- The execution history supplies every step between fee observations. -/
theorem fees_accrue_of_walks (growth : GrowthFrame) (segments : SegmentRulesDone) : v4_fees_accrue :=
  fees_accrue_of_segments_and_hops swapRefines donateRefines growth segments feeHop

/-- Fee accrual from the completed segment accounting and the three growth-frame cases still
owed: `swap`, `modifyLiquidity` and `unlock`. Every other selector's growth frame is proved. -/
theorem fees_accrue_of_cases
    (swapCase : ∀ F : Frame.Run.Node, managerSelectorWord F.start.context = Nat.toU256 0xf3cd914c →
      GrowthFrameAt F)
    (modifyCase : ∀ F : Frame.Run.Node, managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda →
      GrowthFrameAt F)
    (unlockCase : ∀ F : Frame.Run.Node, managerSelectorWord F.start.context = Nat.toU256 0x48c89491 →
      GrowthFrameAt F)
    (segments : SegmentRulesDone) : v4_fees_accrue :=
  fees_accrue_of_walks (growthFrame_of_cases swapCase modifyCase unlockCase) segments

/-- Fee accrual from the completed segment accounting and the two growth-frame cases still owed:
`swap` and `modifyLiquidity`. -/
theorem fees_accrue_of_swap_modify
    (swapCase : ∀ F : Frame.Run.Node, managerSelectorWord F.start.context = Nat.toU256 0xf3cd914c →
      GrowthFrameAt F)
    (modifyCase : ∀ F : Frame.Run.Node, managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda →
      GrowthFrameAt F)
    (segments : SegmentRulesDone) : v4_fees_accrue :=
  fees_accrue_of_walks (growthFrame_of_swap_modify swapCase modifyCase) segments

/-- Fee accrual from the completed segment accounting and the one growth-frame case still owed,
`modifyLiquidity`; the swap case is `growthFrameAt_swapCase`. -/
theorem fees_accrue_of_modify
    (modifyCase : ∀ F : Frame.Run.Node, managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda →
      GrowthFrameAt F)
    (segments : SegmentRulesDone) : v4_fees_accrue :=
  fees_accrue_of_swap_modify growthFrameAt_swapCase modifyCase segments

/-- Fee accrual from the completed segment accounting and the resumed segments of a
`modifyLiquidity` frame whose before hook runs (`ModifyLiquidityResumeGrowth`); every other
segment of every selector has its growth frame (`growthFrameAt_modifyCase_of`). -/
theorem fees_accrue_of_resume
    (resume : ∀ F : Frame.Run.Node, managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda →
      ModifyLiquidityResumeGrowth F)
    (segments : SegmentRulesDone) : v4_fees_accrue :=
  fees_accrue_of_modify (fun F sel => growthFrameAt_modifyCase_of (resume F sel) sel) segments

/-- **Fee accrual from the completed segment accounting**: every selector's growth frame is
proved, `modifyLiquidity`'s by `growthFrameAt_modifyCase`. -/
theorem fees_accrue_of_segments (segments : SegmentRulesDone) : v4_fees_accrue :=
  fees_accrue_of_modify growthFrameAt_modifyCase segments

end Blanc.V4.Proof
