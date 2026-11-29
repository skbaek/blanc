import Blanc.Lift.UniswapV4.PoolManager.HookCallIn2

/-! # Hook helper predecessor census, batches 9–11 -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

theorem hookIn_b9 :
    scanClosedOnB cert hookIn allEntries (List.range' 175 15) = true := by
  decide +kernel

theorem hookIn_b10 :
    scanClosedOnB cert hookIn allEntries (List.range' 190 32) = true := by
  decide +kernel

theorem hookIn_b11 :
    scanClosedOnB cert hookIn allEntries (List.range' 222 16) = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager
