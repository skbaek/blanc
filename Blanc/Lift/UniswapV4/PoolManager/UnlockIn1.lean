import Blanc.Lift.UniswapV4.PoolManager.UnlockIn0

/-! Batches of the unlock census (`UnlockIn0`). -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

theorem unlockIn_b3 :
    scanClosedOnB cert (unlockIn false) allEntries (List.range' 85 2) = true := by
  decide +kernel

theorem unlockIn_b4 :
    scanClosedOnB cert (unlockIn false) allEntries (List.range' 87 2) = true := by
  decide +kernel

theorem unlockIn_b5 :
    scanClosedOnB cert (unlockIn false) allEntries (List.range' 89 3) = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager
