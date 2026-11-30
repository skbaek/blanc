import Blanc.Lift.UniswapV4.PoolManager.UnlockIn1

/-! Batches of the unlock census (`UnlockIn0`). -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

theorem unlockIn_b6 :
    scanClosedOnB cert (unlockIn false) allEntries (List.range' 92 7) = true := by
  decide +kernel

theorem unlockIn_b7 :
    scanClosedOnB cert (unlockIn false) allEntries (List.range' 99 55) = true := by
  decide +kernel

theorem unlockIn_b8 :
    scanClosedOnB cert (unlockIn false) allEntries (List.range' 154 21) = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager
