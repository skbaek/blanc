import Blanc.Lift.UniswapV4.PoolManager.HookOriginIn2

/-! # Hook origin censuses, batches 9–11 and mode-`true` check for `0x12aa` -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

theorem origin38ef_b9 :
    callOriginClosedOnB cert 0x38ef origin38efSites allEntries (List.range' 175 15) = true := by
  decide +kernel

theorem origin38ef_b10 :
    callOriginClosedOnB cert 0x38ef origin38efSites allEntries (List.range' 190 32) = true := by
  decide +kernel

theorem origin38ef_b11 :
    callOriginClosedOnB cert 0x38ef origin38efSites allEntries (List.range' 222 16) = true := by
  decide +kernel

theorem origin1f36_b9 :
    callOriginClosedOnB cert 0x1f36 origin1f36Sites allEntries (List.range' 175 15) = true := by
  decide +kernel

theorem origin1f36_b10 :
    callOriginClosedOnB cert 0x1f36 origin1f36Sites allEntries (List.range' 190 32) = true := by
  decide +kernel

theorem origin1f36_b11 :
    callOriginClosedOnB cert 0x1f36 origin1f36Sites allEntries (List.range' 222 16) = true := by
  decide +kernel

theorem originJump_b9 :
    scanClosedOnB cert hookOriginJumpIn allEntries (List.range' 175 15) = true := by
  decide +kernel

theorem originJump_b10 :
    scanClosedOnB cert hookOriginJumpIn allEntries (List.range' 190 32) = true := by
  decide +kernel

theorem originJump_b11 :
    scanClosedOnB cert hookOriginJumpIn allEntries (List.range' 222 16) = true := by
  decide +kernel

theorem origin12aa_true :
    scanClosedOnB cert (fun pc a =>
      jumpInAtM decT 0x12aa [] [0x2e6e] true pc a &&
      retModeOkAt cert decT 0x12aa [0x2e2e] pc a) [138] [138] = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager
