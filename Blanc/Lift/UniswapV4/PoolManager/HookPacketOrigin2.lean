import Blanc.Lift.UniswapV4.PoolManager.HookPacketOrigin1

/-! # Additional hook-packet jump-in and allocator censuses, batches 7–8 -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

theorem packetOrigin_b7 :
    scanClosedOnB cert hookPacketOriginIn allEntries (List.range' 99 55) = true := by
  decide +kernel

theorem packetOrigin_b8 :
    scanClosedOnB cert hookPacketOriginIn allEntries (List.range' 154 21) = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager
