import Blanc.Uniswap.V4.Layout

/-!
# The selector of the manager's liquidity call

`Layout.lean` holds the selectors of `swap`, `donate` and the hooks' callbacks. This one is used by
the fee statements and by the withdrawal vocabulary, neither of which imports the other, so it has
a file of its own.
-/

namespace Blanc.V4

open Jaune Blanc.Chain

/-- `modifyLiquidity(PoolKey,ModifyLiquidityParams,bytes)`: the manager's liquidity call. -/
def selModifyLiquidity : Nat :=
  selector ("modifyLiquidity(" ++ keySig ++ ",(int24,int24,int256,bytes32),bytes)")

end Blanc.V4
