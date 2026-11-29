import Blanc.Uniswap.V4.Proof.SegmentDispatch
import Blanc.Uniswap.V4.Proof.SolvencyWalks
import Blanc.Uniswap.V4.Proof.FeeAccrualWalks

/-!
# The frozen v4 headline statements, proved

`v4_solvent` and `v4_solvent_ether` (frozen by the user on 2026-11-28, record SHA-256
`882c49e7…2126`) and the frozen fee-accrual statement `v4_fees_accrue` hold for the deployed PoolManager: the history side reduces
each to `SegmentRulesDone` (fee accrual also to every selector's growth frame, all proved), and
`segmentRulesDone` proves it for every selector the runtime accepts.
-/

namespace Blanc.V4.Proof

open Blanc.V4

/-- **Token solvency** (frozen statement `v4_solvent`). -/
theorem v4_solvent_holds : v4_solvent :=
  solvent_of_segments segmentRulesDone

/-- **Ether solvency** (frozen statement `v4_solvent_ether`). -/
theorem v4_solvent_ether_holds : v4_solvent_ether :=
  solvent_ether_of_segments segmentRulesDone

/-- **Fee accrual** (frozen statement `v4_fees_accrue`). -/
theorem v4_fees_accrue_holds : Blanc.V4.v4_fees_accrue :=
  fees_accrue_of_segments segmentRulesDone

end Blanc.V4.Proof
