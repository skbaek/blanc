import Blanc.Composition.Uniswap.V4.Usdc.FrameInterface
import Blanc.Composition.Uniswap.V4.Proof.TokenBalanceBound

/-! # USDC balance coverage across the packed-balance cutover -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4.Headline Blanc.V4.Usdc

/-- Passing from the raw V2.1 word to the V2.2 packed balance preserves coverage
at the same world and supply. -/
theorem usdc_cutover : Blanc.V4.Usdc.UsdcCutover := by
  intro w s covered
  change BalancesWithin usdcRawToken w s at covered
  change BalancesWithin usdcToken w s
  exact covered.of_nonincrease (fun _ => Nat.mod_le _ _)

end Blanc.V4.Proof
