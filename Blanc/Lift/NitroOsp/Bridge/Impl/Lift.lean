import Blanc.Lift.NitroOsp.Bridge.Impl.Check
import Blanc.Lift.StaticCallRoute

/-!
# Deployed Arbitrum One Bridge implementation lifting theorems

The registered certificate is checked against the Ethereum mainnet runtime at
`0xfE4749061Fb052c354aaC65b9Fb0cCD7e20D2418` (6,952 bytes, keccak-256 codehash
`0xbe6d14e88a4d0ca2304016e46ef22d2bb334f727fac37d5fa100b036e29a1408`; provenance in
`scripts/lift/certificates.json`). `code` (`Cert.lean`) is that runtime as a byte literal.
It is `Bridge` of `nitro-contracts`, run through the proxy.
-/

namespace Blanc.Lift.NitroOsp.Bridge.Impl

open Jaune Blanc.Lift

/-- Every execution of the deployed implementation runtime from pc `0` that finishes or reverts is a
located run of the certified program. -/
theorem lift {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (t : Frame.Run r (.exit (.ok ex))) :
    SProg.RunP (StepIn ⟨r, .ok ex, t⟩) cert.prog r.context r.state ex :=
  lift_sound_located_checked Bridge.Impl.cert_check hcode hpc hstops t

theorem code_size : Bridge.Impl.code.size = 6952 := by decide +kernel

/-- The runtime does not begin with the EIP-7702 marker `0xef0100`, so no fork reads it as a
delegation. -/
theorem not_delegation : getDelegatedCodeAddress Bridge.Impl.code = none :=
  getDelegatedCodeAddress_of_prefix (by decide +kernel)

end Blanc.Lift.NitroOsp.Bridge.Impl
