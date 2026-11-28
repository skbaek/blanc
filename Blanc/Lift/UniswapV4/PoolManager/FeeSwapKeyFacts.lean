import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Uniswap.V4.Proof.FeeAccrual

/-!
# `SwapKeyHashedStatement` (F11), as stated

The bytecode proof in `SwapKeyHashed` supplies the fee-accrual interface.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.V4.Proof

/-- **`SwapKeyHashedStatement`** (F11, value identity), as stated: a finished swap frame of the
manager hashes its calldata key's id preimage before its update segment ends. -/
theorem fee_swapKeyHashed : SwapKeyHashedStatement :=
  fun _ _ _ _ hF hfin _ _ hsel hst hend => managerFrame_swapKey_hashed_seg hF hfin hsel hst hend

end Blanc.Lift.UniswapV4.PoolManager
