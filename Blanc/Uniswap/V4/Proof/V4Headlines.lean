import Blanc.Uniswap.V4.Proof.SegmentDispatch
import Blanc.Uniswap.V4.Proof.SolvencyWalks

/-!
# The frozen v4 solvency statements, proved

`v4_solvent` and `v4_solvent_ether` (frozen by the user on 2026-11-28, record SHA-256
`882c49e7…2126`) hold for the deployed PoolManager: the history side reduces each to
`SegmentRulesDone`, and `segmentRulesDone` proves it for every selector the runtime accepts.
-/

namespace Blanc.V4.Proof

open Blanc.V4

/-- **Token solvency** (frozen statement `v4_solvent`). -/
theorem v4_solvent_holds : v4_solvent :=
  solvent_of_segments segmentRulesDone

/-- **Ether solvency** (frozen statement `v4_solvent_ether`). -/
theorem v4_solvent_ether_holds : v4_solvent_ether :=
  solvent_ether_of_segments segmentRulesDone

end Blanc.V4.Proof
