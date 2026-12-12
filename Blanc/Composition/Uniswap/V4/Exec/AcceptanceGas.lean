import Blanc.Composition.Uniswap.V4.Exec.AcceptancePrestate
import Blanc.Composition.Uniswap.V4.Exec.WidenedRequestCheck
import Blanc.Composition.Uniswap.V4.Headline.GasFigure
import Blanc.Composition.Uniswap.V4.Headline.TokenTheorems

/-!
# The gas premise on transaction 115's traced prestate

Read the position, ticks, recipient status and signed gas limit through the
headline's functions. The fresh-recipient USDC budget permits this comparison
without inspecting the recipient's USDC balance. Relating the traced prestate
to the application history remains a separate obligation.
-/

namespace Blanc.V4.Witness.Acceptance

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline

private def tracedGasFigure : Nat :=
  let ask := { WidenedRequest.ask with gas := ⟨0, usdcTransferGasFresh⟩ }
  Lp.walkFigure blockCtx.fork (stateWorld preState) WidenedRequest.held ask

private def availableGas : Nat :=
  let intrinsic := Transaction.intrinsicGas blockCtx.rules tx txFrom
  (allocateEvmGas blockCtx.rules tx.gasLimit intrinsic.1).executionGas

#eval (tracedGasFigure, availableGas)
#guard tracedGasFigure ≤ availableGas

end Blanc.V4.Witness.Acceptance
