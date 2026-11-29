import Blanc.Lift.UniswapV4.PoolManager.BeforeSwapAllocatorIn1

/-! # BeforeSwap allocator predecessor census -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

theorem beforeSwapAllocator_b7 :
    scanClosedOnB cert (beforeSwapAllocatorIn false) allEntries (List.range' 99 55) = true := by
  decide +kernel

theorem beforeSwapAllocator_b8 :
    scanClosedOnB cert (beforeSwapAllocatorIn false) allEntries (List.range' 154 21) = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager
