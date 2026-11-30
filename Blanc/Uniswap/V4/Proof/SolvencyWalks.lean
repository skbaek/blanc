import Blanc.Uniswap.V4.Proof.EtherNextHistory
import Blanc.Uniswap.V4.Proof.OuterReturnLock
import Blanc.Uniswap.V4.Proof.OuterReturnLockCalls
import Blanc.Lift.UniswapV4.PoolManager.LockFlag

/-! Solvency of the deployed pool manager from its segment accounting. -/

namespace Blanc.V4.Proof

open Blanc.V4

/-- The deployed manager locks at each finishing node of a kept frame that entered locked. -/
theorem manager_finishes_locked : HistoryFinishLocked := by
  intro hist hcov p entry F rooted hp hv hs hk hm hl
  exact finishing_manager_locked_in_history
    (fun _ frame finished locked calls =>
      Blanc.Lift.UniswapV4.PoolManager.managerFrame_finishLocked frame finished locked calls)
    hcov rooted hp hv hs hk hm hl

/-- The frozen token headline follows directly from the deployed segment accounting. -/
theorem solvent_of_segments (segments : SegmentRulesDone) : v4_solvent :=
  solvent_of_history_walks segments manager_finishes_locked

/-- The frozen native headline follows from the same deployed segment accounting. -/
theorem solvent_ether_of_segments (segments : SegmentRulesDone) : v4_solvent_ether :=
  solvent_ether_of_history_walks segments manager_finishes_locked etherNext_history

end Blanc.V4.Proof
