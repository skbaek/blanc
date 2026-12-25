import Blanc.Lift.NitroOsp.Math.Check
import Blanc.Lift.StaticReadCert

/-!
# Deployed `OneStepProverMath` lifting theorems

The registered certificate is checked against the Ethereum mainnet runtime at
`0xaB9596a0aaF28bc798c453434EC2DC0F8F0bF921` (10,238 bytes, keccak-256 codehash
`0xef5ffd3264fdb33d01c0fd0473eac32555067dbc6812d367fa0f69079f671af9`; provenance in
`scripts/lift/certificates.json`). `code` (`Cert.lean`) is that runtime as a byte literal.
It sends no message.
-/

namespace Blanc.Lift.NitroOsp.Math

open Jaune Blanc.Lift

/-- Every execution of the deployed `OneStepProverMath` runtime from pc `0` that finishes or
reverts is a located run of the certified program. -/
theorem lift {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (t : Frame.Run r (.exit (.ok ex))) :
    SProg.RunP (StepIn ⟨r, .ok ex, t⟩) cert.prog r.context r.state ex :=
  lift_sound_located_checked NitroOsp.Math.cert_check hcode hpc hstops t

theorem code_size : NitroOsp.Math.code.size = 10238 := by decide +kernel

/-- The runtime does not begin with the EIP-7702 marker `0xef0100`, so no fork reads it as a
delegation. -/
theorem not_delegation : ¬ isValidDelegation NitroOsp.Math.code := fun valid =>
  (by decide +kernel : NitroOsp.Math.code.sliceD 0 3 (0 : UInt8) ≠ eoaDelegationMarker) valid.2

private theorem ops_checked : entriesOpsOk staticReadOp NitroOsp.Math.cert.prog
    (List.replicate NitroOsp.Math.cert.prog.length true) = true := by
  decide +kernel

/-- No instruction of a `OneStepProverMath` frame is `SSTORE`, `TSTORE`, `LOG`, `SELFDESTRUCT`,
`CREATE`, `CREATE2`, `CALL`, `CALLCODE` or `DELEGATECALL`, whatever way the frame ends. -/
theorem spine_staticReadOp {F : Frame.Run.Node} (hcode : F.start.context.code = NitroOsp.Math.code)
    (hpc : F.start.pc = 0) : SpineAll (fun n => staticReadOp n.start.getOp = true) F :=
  lift_spine_admitted NitroOsp.Math.cert_check ops_checked (by decide +kernel) hcode hpc

/-- The premise of `reads_of_static_frame`: a successful `OneStepProverMath` frame keeps every
account's storage. -/
theorem spine_staticRead {F : Frame.Run.Node} (hcode : F.start.context.code = NitroOsp.Math.code)
    (hpc : F.start.pc = 0) : SpineAll StaticRead F :=
  fun x member => .of_op (NitroOsp.Math.spine_staticReadOp hcode hpc x member)

end Blanc.Lift.NitroOsp.Math
