import Blanc.Lift.UniswapV4.PoolManager.HookFreePtrData1

/-! # Free-pointer and stack-pointer certificate checks, batches 7–8 -/

namespace Blanc.Lift.UniswapV4.PoolManager

theorem mem64_b7 : (List.range' 99 55).all checkMem64Entry = true := by decide +kernel
theorem mem64_b8 : (List.range' 154 21).all checkMem64Entry = true := by decide +kernel

end Blanc.Lift.UniswapV4.PoolManager
