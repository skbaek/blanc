import Blanc.Lift.UniswapV4.PoolManager.TransferBranchIn2

/-! Batches of the jump-in census at `0x32ea` (`TransferBranchIn0`). -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

theorem transferIn_b9 :
    scanClosedOnB cert transferIn allEntries (List.range' 175 15) = true := by
  decide +kernel

theorem transferIn_b10 :
    scanClosedOnB cert transferIn allEntries (List.range' 190 32) = true := by
  decide +kernel

theorem transferIn_b11 :
    scanClosedOnB cert transferIn allEntries (List.range' 222 16) = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager
