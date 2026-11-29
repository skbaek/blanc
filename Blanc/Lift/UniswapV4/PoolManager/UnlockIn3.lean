import Blanc.Lift.UniswapV4.PoolManager.UnlockIn2

/-! Batches of the unlock census (`UnlockIn0`). -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

theorem unlockIn_b9 :
    scanClosedOnB cert (unlockIn false) allEntries (List.range' 175 15) = true := by
  decide +kernel

theorem unlockIn_b10 :
    scanClosedOnB cert (unlockIn false) allEntries (List.range' 190 32) = true := by
  decide +kernel

theorem unlockIn_b11 :
    scanClosedOnB cert (unlockIn false) allEntries (List.range' 222 16) = true := by
  decide +kernel

/-- The mode-`true` closure: the encoder's entry. -/
theorem unlockIn_true :
    scanClosedOnB cert (unlockIn true) [44] [44] = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager
