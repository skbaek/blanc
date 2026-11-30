import Blanc.Lift.UniswapV4.PoolManager.HookCallIn1

/-! # Hook helper predecessor census, batches 7–8 -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

theorem hookIn_b7 :
    scanClosedOnB cert hookIn allEntries (List.range' 99 55) = true := by
  decide +kernel

theorem hookIn_b8 :
    scanClosedOnB cert hookIn allEntries (List.range' 154 21) = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager
