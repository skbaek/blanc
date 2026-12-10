import Blanc.Lift.Usdc.Proxy.Check
import Blanc.Lift.Sound

/-!
# Deployed USDC FiatTokenProxy lifting theorem

The registered certificate is checked against the mainnet runtime at
`0xA0b86991c6218b36c1d19D4a2e9Eb0cE3606eB48`, pinned at block `21,688,329` (2,186 bytes, keccak-256
codehash `0xd80d4b7c890cb9d6a4893e6b52bc34b56b25335cb13716e0d1d31383e6b41505`, read from two
providers and authenticated by an account proof). `code` (`Cert.lean`) is that runtime as a byte
literal.
-/

namespace Blanc.Lift.Usdc.Proxy

open Jaune Blanc.Lift

/-- Every execution of the deployed USDC FiatTokenProxy runtime from pc `0` that finishes or
reverts is a located run of the certified program. -/
theorem lift {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (t : Frame.Run r (.exit (.ok ex))) :
    SProg.RunP (StepIn ⟨r, .ok ex, t⟩) cert.prog r.context r.state ex :=
  lift_sound_located cert_check ProgMessageLaw.of_all hcode hpc hstops t

end Blanc.Lift.Usdc.Proxy
