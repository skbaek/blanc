import Blanc.Lift.UniswapV4.PoolManager.UnlockDecoder1

/-! # Unlock decoder certificate batches 7 to 9 -/

namespace Blanc.Lift.UniswapV4.PoolManager.UnlockForward

open Jaune Blanc.Lift Blanc.Chain

theorem decIn_b7 : scanClosedOnB cert (decIn false) allEntries (List.range' 99 55) = true := by
  decide +kernel

theorem decIn_b8 : scanClosedOnB cert (decIn false) allEntries (List.range' 154 21) = true := by
  decide +kernel

theorem decIn_b9 : scanClosedOnB cert (decIn false) allEntries (List.range' 175 15) = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager.UnlockForward
