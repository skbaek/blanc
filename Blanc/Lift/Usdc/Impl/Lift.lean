import Blanc.Lift.Usdc.Impl.Check
import Blanc.Lift.Sound

/-!
# Deployed USDC FiatTokenV2_2 implementation lifting theorem

The registered certificate is checked against the mainnet runtime at
`0x43506849d7c04f9138d1a2050bbf3a0c054402dd`, pinned at block `21,688,329` (23,464 bytes, keccak-256
codehash `0xcdfb7d322961af3acae7a8f7ee8b69c205b36f576cc5b077f170c7eb8ecbe3ea`, read from two
providers and authenticated by an account proof). `code` (`Cert.lean`) is that runtime as a byte
literal.
-/

namespace Blanc.Lift.Usdc.Impl

open Jaune Blanc.Lift

/-- Every execution of the deployed USDC FiatTokenV2_2 implementation runtime from pc `0` that
finishes or reverts is a located run of the certified program. -/
theorem lift {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (t : Frame.Run r (.exit (.ok ex))) :
    SProg.RunP (StepIn ⟨r, .ok ex, t⟩) cert.prog r.context r.state ex :=
  lift_sound_located cert_check ProgMessageLaw.of_all hcode hpc hstops t

end Blanc.Lift.Usdc.Impl
