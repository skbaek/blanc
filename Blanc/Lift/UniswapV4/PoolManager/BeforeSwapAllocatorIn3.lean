import Blanc.Lift.UniswapV4.PoolManager.BeforeSwapAllocatorIn2

/-! # BeforeSwap allocator predecessor census -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

theorem beforeSwapAllocator_b9 :
    scanClosedOnB cert (beforeSwapAllocatorIn false) allEntries (List.range' 175 15) = true := by
  decide +kernel

theorem beforeSwapAllocator_b10 :
    scanClosedOnB cert (beforeSwapAllocatorIn false) allEntries (List.range' 190 32) = true := by
  decide +kernel

theorem beforeSwapAllocator_b11 :
    scanClosedOnB cert (beforeSwapAllocatorIn false) allEntries (List.range' 222 16) = true := by
  decide +kernel

theorem beforeSwapAllocator_true :
    scanClosedOnB cert (beforeSwapAllocatorIn true) [138] [138] = true := by
  decide +kernel

end Blanc.Lift.UniswapV4.PoolManager
