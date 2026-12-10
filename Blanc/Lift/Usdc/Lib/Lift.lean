import Blanc.Lift.Usdc.Lib.Check
import Blanc.Lift.Sound

/-!
# Deployed USDC SignatureChecker library lifting theorem

The registered certificate is checked against the mainnet runtime at
`0x800C32EaA2a6c93cF4CB51794450ED77fBfbB172`, pinned at block `21,688,329` (1,741 bytes, keccak-256
codehash `0x76cfc2ce63b1f05cb58ae553090665c2aabf2e13cf8a0e6da755c096fc5295dd`, read from two
providers and authenticated by an account proof). `code` (`Cert.lean`) is that runtime as a byte
literal.
-/

namespace Blanc.Lift.Usdc.Lib

open Jaune Blanc.Lift

/-- Every execution of the deployed USDC SignatureChecker library runtime from pc `0` that
finishes or reverts is a located run of the certified program. -/
theorem lift {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (t : Frame.Run r (.exit (.ok ex))) :
    SProg.RunP (StepIn ⟨r, .ok ex, t⟩) cert.prog r.context r.state ex :=
  lift_sound_located cert_check ProgMessageLaw.of_all hcode hpc hstops t

end Blanc.Lift.Usdc.Lib
