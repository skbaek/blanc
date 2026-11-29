import Blanc.Lift.UniswapV4.PoolManager.HookOriginIn1

/-! # Hook origin censuses, batches 7–8 -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

theorem origin38ef_b7 :
    callOriginClosedOnB cert 0x38ef origin38efSites allEntries (List.range' 99 55) = true := by
  decide +kernel

theorem origin38ef_b8 :
    callOriginClosedOnB cert 0x38ef origin38efSites allEntries (List.range' 154 21) = true := by
  decide +kernel

theorem origin1f36_b7 :
    callOriginClosedOnB cert 0x1f36 origin1f36Sites allEntries (List.range' 99 55) = true := by
  decide +kernel

theorem origin1f36_b8 :
    callOriginClosedOnB cert 0x1f36 origin1f36Sites allEntries (List.range' 154 21) = true := by
  decide +kernel

theorem originJump_b7 :
    scanClosedOnB cert hookOriginJumpIn allEntries (List.range' 99 55) = true := by
  decide +kernel

theorem originJump_b8 :
    scanClosedOnB cert hookOriginJumpIn allEntries (List.range' 154 21) = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager
