import Blanc.Lift.UniswapV4.PoolManager.TransferBranchIn1

/-! Batches of the jump-in census at `0x32ea` (`TransferBranchIn0`). -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

theorem transferIn_b6 :
    scanClosedOnB cert transferIn allEntries (List.range' 92 7) = true := by
  decide +kernel

theorem transferIn_b7 :
    scanClosedOnB cert transferIn allEntries (List.range' 99 55) = true := by
  decide +kernel

theorem transferIn_b8 :
    scanClosedOnB cert transferIn allEntries (List.range' 154 21) = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager
