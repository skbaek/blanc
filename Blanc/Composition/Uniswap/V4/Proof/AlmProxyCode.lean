import Blanc.Composition.Uniswap.V4.Proof.AlmProxyLines
import Blanc.Lift.AlmProxy.Cert

/-! # The deployed runtime matches the ALMProxy walk byte for byte -/

namespace Blanc.V4

open Jaune Headline

private theorem decodedCode : AlmProxyLines.allC.flatten = Blanc.Lift.AlmProxy.code.data.toList := by
  decide +kernel

theorem almProxy_bytes : almProxyCode = Blanc.Lift.AlmProxy.code := by
  unfold almProxyCode
  rw [AlmProxyLines.code_bytes, Option.getD_some, decodedCode]

end Blanc.V4
