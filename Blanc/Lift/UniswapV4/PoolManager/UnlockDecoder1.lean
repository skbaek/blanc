import Blanc.Lift.UniswapV4.PoolManager.UnlockDecoder0

/-! # Unlock decoder certificate batches 3 to 6 -/

namespace Blanc.Lift.UniswapV4.PoolManager.UnlockForward

open Jaune Blanc.Lift Blanc.Chain

theorem decIn_b3 : scanClosedOnB cert (decIn false) allEntries (List.range' 85 2) = true := by
  decide +kernel

theorem decIn_b4 : scanClosedOnB cert (decIn false) allEntries (List.range' 87 2) = true := by
  decide +kernel

theorem decIn_b5 : scanClosedOnB cert (decIn false) allEntries (List.range' 89 3) = true := by
  decide +kernel

theorem decIn_b6 : scanClosedOnB cert (decIn false) allEntries (List.range' 92 7) = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager.UnlockForward
