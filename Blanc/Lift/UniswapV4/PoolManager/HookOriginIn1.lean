import Blanc.Lift.UniswapV4.PoolManager.HookOriginIn0

/-! # Hook origin censuses, batches 3–6 -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

theorem origin38ef_b3 :
    callOriginClosedOnB cert 0x38ef origin38efSites allEntries (List.range' 85 2) = true := by
  decide +kernel

theorem origin38ef_b4 :
    callOriginClosedOnB cert 0x38ef origin38efSites allEntries (List.range' 87 2) = true := by
  decide +kernel

theorem origin38ef_b5 :
    callOriginClosedOnB cert 0x38ef origin38efSites allEntries (List.range' 89 3) = true := by
  decide +kernel

theorem origin38ef_b6 :
    callOriginClosedOnB cert 0x38ef origin38efSites allEntries (List.range' 92 7) = true := by
  decide +kernel

theorem origin1f36_b3 :
    callOriginClosedOnB cert 0x1f36 origin1f36Sites allEntries (List.range' 85 2) = true := by
  decide +kernel

theorem origin1f36_b4 :
    callOriginClosedOnB cert 0x1f36 origin1f36Sites allEntries (List.range' 87 2) = true := by
  decide +kernel

theorem origin1f36_b5 :
    callOriginClosedOnB cert 0x1f36 origin1f36Sites allEntries (List.range' 89 3) = true := by
  decide +kernel

theorem origin1f36_b6 :
    callOriginClosedOnB cert 0x1f36 origin1f36Sites allEntries (List.range' 92 7) = true := by
  decide +kernel

theorem originJump_b3 :
    scanClosedOnB cert hookOriginJumpIn allEntries (List.range' 85 2) = true := by
  decide +kernel

theorem originJump_b4 :
    scanClosedOnB cert hookOriginJumpIn allEntries (List.range' 87 2) = true := by
  decide +kernel

theorem originJump_b5 :
    scanClosedOnB cert hookOriginJumpIn allEntries (List.range' 89 3) = true := by
  decide +kernel

theorem originJump_b6 :
    scanClosedOnB cert hookOriginJumpIn allEntries (List.range' 92 7) = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager
