import Blanc.Lift.UniswapV4.PoolManager.BeforeSwapAllocatorIn0

/-! # BeforeSwap allocator predecessor census -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

theorem beforeSwapAllocator_b3 :
    scanClosedOnB cert (beforeSwapAllocatorIn false) allEntries (List.range' 85 2) = true := by
  decide +kernel

theorem beforeSwapAllocator_b4 :
    scanClosedOnB cert (beforeSwapAllocatorIn false) allEntries (List.range' 87 2) = true := by
  decide +kernel

theorem beforeSwapAllocator_b5 :
    scanClosedOnB cert (beforeSwapAllocatorIn false) allEntries (List.range' 89 3) = true := by
  decide +kernel

theorem beforeSwapAllocator_b6 :
    scanClosedOnB cert (beforeSwapAllocatorIn false) allEntries (List.range' 92 7) = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager
