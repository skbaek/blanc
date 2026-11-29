import Blanc.Lift.UniswapV4.PoolManager.TransferBranchIn0

/-! Batches of the jump-in census at `0x32ea` (`TransferBranchIn0`). -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

theorem transferIn_b3 :
    scanClosedOnB cert transferIn allEntries (List.range' 85 2) = true := by
  decide +kernel

theorem transferIn_b4 :
    scanClosedOnB cert transferIn allEntries (List.range' 87 2) = true := by
  decide +kernel

theorem transferIn_b5 :
    scanClosedOnB cert transferIn allEntries (List.range' 89 3) = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager
