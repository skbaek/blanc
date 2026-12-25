import Blanc.Lift.NitroOsp.Bridge.Proxy.Check
import Blanc.Lift.StaticCallRoute

/-!
# Deployed Arbitrum One Bridge proxy lifting theorems

The registered certificate is checked against the Ethereum mainnet runtime at
`0x8315177aB297bA92A06054cE80a67Ed4DBd7ed3a` (2,147 bytes, keccak-256 codehash
`0x8736329b580cfc0c0c39ee6700515e0bc51652afb614640db9e34a5d784933e8`; provenance in
`scripts/lift/certificates.json`). `code` (`Cert.lean`) is that runtime as a byte literal.
It is an OpenZeppelin `TransparentUpgradeableProxy`.
-/

namespace Blanc.Lift.NitroOsp.Bridge.Proxy

open Jaune Blanc.Lift

/-- Every execution of the deployed proxy runtime from pc `0` that finishes or reverts is a
located run of the certified program. -/
theorem lift {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (t : Frame.Run r (.exit (.ok ex))) :
    SProg.RunP (StepIn ⟨r, .ok ex, t⟩) cert.prog r.context r.state ex :=
  lift_sound_located_checked Bridge.Proxy.cert_check hcode hpc hstops t

theorem code_size : Bridge.Proxy.code.size = 2147 := by decide +kernel

/-- The runtime does not begin with the EIP-7702 marker `0xef0100`, so no fork reads it as a
delegation. -/
theorem not_delegation : getDelegatedCodeAddress Bridge.Proxy.code = none :=
  getDelegatedCodeAddress_of_prefix (by decide +kernel)

end Blanc.Lift.NitroOsp.Bridge.Proxy
