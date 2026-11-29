import Blanc.Uniswap.V4.Proof.FeeAccrualHistoryFacts
import Blanc.Uniswap.V4.Proof.FeeHopClassComposition
import Blanc.Uniswap.V4.Proof.DonateReadback
import Blanc.Uniswap.V4.Proof.SwapEndpoint

/-! Fee accrual from deployed manager segment accounting and fee updates. -/

namespace Blanc.V4.Proof

open Blanc.V4

/-- The execution history supplies every step between fee observations. -/
theorem fees_accrue_of_walks (growth : GrowthFrame) (segments : SegmentRulesDone) : v4_fees_accrue :=
  fees_accrue_of_segments_and_hops swapRefines donateRefines growth segments feeHop

end Blanc.V4.Proof
