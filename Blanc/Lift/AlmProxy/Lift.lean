import Blanc.Lift.AlmProxy.Check
import Blanc.Lift.Sound

/-!
# Deployed `ALMProxy` lifting theorem

The registered certificate is checked against the mainnet runtime at
`0x1601843c5e9bc251a3272907010afa41fa18347e` (2,373 bytes, keccak-256 codehash
`0xb1265d0c701f7f2892e7cf370fadbdc3e48cd4585acf8b89a2f9fe69f38e6331`), the bytes of
`Blanc.V4.Headline.almProxyRuntimeHex`. `code` (`Cert.lean`) is that runtime as a byte literal.
-/

namespace Blanc.Lift.AlmProxy

open Jaune Blanc.Lift

/-- Every execution of the deployed `ALMProxy` runtime from pc `0` that finishes or reverts is a
located run of the certified program. -/
theorem lift {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (t : Frame.Run r (.exit (.ok ex))) :
    SProg.RunP (StepIn ⟨r, .ok ex, t⟩) cert.prog r.context r.state ex :=
  lift_sound_located_checked AlmProxy.cert_check hcode hpc hstops t

end Blanc.Lift.AlmProxy
