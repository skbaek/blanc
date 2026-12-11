import Blanc.Lift.UniswapV4.PoolManager.LayoutBridge

/-! Normalizing signed tick words in position-manager calls. -/

namespace Blanc.V4

open Jaune Blanc.Lift.UniswapV4.PoolManager

/-- `SIGNEXTEND 2` of a word that is already an `int24`'s word. -/
theorem signextend_two_idem (x : U256) :
    U256.signextend 2 (U256.signextend 2 x) = U256.signextend 2 x := by
  rw [← intW_tickOf x, ← intW_tickOf (intW (tickOf x).val), tickOf_intW]

end Blanc.V4
