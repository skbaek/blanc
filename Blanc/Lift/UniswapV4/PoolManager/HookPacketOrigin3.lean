import Blanc.Lift.UniswapV4.PoolManager.HookPacketOrigin2

/-! # Additional hook-packet jump-in and allocator censuses, batches 9–11 and mode-`true` checks -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

theorem packetOrigin_b9 :
    scanClosedOnB cert hookPacketOriginIn allEntries (List.range' 175 15) = true := by
  decide +kernel

theorem packetOrigin_b10 :
    scanClosedOnB cert hookPacketOriginIn allEntries (List.range' 190 32) = true := by
  decide +kernel

theorem packetOrigin_b11 :
    scanClosedOnB cert hookPacketOriginIn allEntries (List.range' 222 16) = true := by
  decide +kernel

theorem packetOrigin_3efc_true :
    scanClosedOnB cert (fun pc a =>
      jumpInAtM decT 0x3efc [] [0x2e6e] true pc a &&
      retModeOkAt cert decT 0x3efc [0x2e2e] pc a) [138] [138] = true := by
  decide +kernel

theorem packetOrigin_391b_true :
    scanClosedOnB cert (fun pc a =>
      jumpInAtM decT 0x391b [] [0x2e6e] true pc a &&
      retModeOkAt cert decT 0x391b [0x2e2e] pc a) [138] [138] = true := by
  decide +kernel

theorem packetOrigin_39a0_true :
    scanClosedOnB cert (fun pc a =>
      jumpInAtM decT 0x39a0 [] [0x2e6e] true pc a &&
      retModeOkAt cert decT 0x39a0 [0x2e2e] pc a) [138] [138] = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager
