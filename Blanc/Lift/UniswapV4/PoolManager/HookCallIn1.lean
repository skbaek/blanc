import Blanc.Lift.UniswapV4.PoolManager.HookCallIn0

/-! # Hook helper predecessor census, batches 3–6 -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

theorem hookIn_b3 :
    scanClosedOnB cert hookIn allEntries (List.range' 85 2) = true := by
  decide +kernel

theorem hookIn_b4 :
    scanClosedOnB cert hookIn allEntries (List.range' 87 2) = true := by
  decide +kernel

theorem hookIn_b5 :
    scanClosedOnB cert hookIn allEntries (List.range' 89 3) = true := by
  decide +kernel

theorem hookIn_b6 :
    scanClosedOnB cert hookIn allEntries (List.range' 92 7) = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager
