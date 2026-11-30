import Blanc.Lift.UniswapV4.PoolManager.HookFreePtrData0

/-! # Free-pointer and stack-pointer certificate checks, batches 3–6 -/

namespace Blanc.Lift.UniswapV4.PoolManager

theorem mem64_b3 : (List.range' 85 2).all checkMem64Entry = true := by decide +kernel
theorem mem64_b4 : (List.range' 87 2).all checkMem64Entry = true := by decide +kernel
theorem mem64_b5 : (List.range' 89 3).all checkMem64Entry = true := by decide +kernel
theorem mem64_b6 : (List.range' 92 7).all checkMem64Entry = true := by decide +kernel

end Blanc.Lift.UniswapV4.PoolManager
