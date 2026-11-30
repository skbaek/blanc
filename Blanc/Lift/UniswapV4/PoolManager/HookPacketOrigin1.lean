import Blanc.Lift.UniswapV4.PoolManager.HookPacketOrigin0

/-! # Additional hook-packet jump-in and allocator censuses, batches 3–6 -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

theorem packetOrigin_b3 :
    scanClosedOnB cert hookPacketOriginIn allEntries (List.range' 85 2) = true := by
  decide +kernel

theorem packetOrigin_b4 :
    scanClosedOnB cert hookPacketOriginIn allEntries (List.range' 87 2) = true := by
  decide +kernel

theorem packetOrigin_b5 :
    scanClosedOnB cert hookPacketOriginIn allEntries (List.range' 89 3) = true := by
  decide +kernel

theorem packetOrigin_b6 :
    scanClosedOnB cert hookPacketOriginIn allEntries (List.range' 92 7) = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager
