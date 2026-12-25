import Blanc.Lift.NitroOsp.Prover0.Check
import Blanc.Lift.StaticReadCert

/-!
# Deployed `OneStepProver0` lifting theorems

The registered certificate is checked against the Ethereum mainnet runtime at
`0x35FBC5F03d86E88973B06Fb9C5a913D54AbdF731` (13,400 bytes, keccak-256 codehash
`0xf964fc92d09bf8097aefb37b91ab3963b4486649fccc7c0bb8ee6564e3612570`; provenance in
`scripts/lift/certificates.json`). `code` (`Cert.lean`) is that runtime as a byte literal.
It sends no message.
-/

namespace Blanc.Lift.NitroOsp.Prover0

open Jaune Blanc.Lift

/-- Every execution of the deployed `OneStepProver0` runtime from pc `0` that finishes or
reverts is a located run of the certified program. -/
theorem lift {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (t : Frame.Run r (.exit (.ok ex))) :
    SProg.RunP (StepIn ⟨r, .ok ex, t⟩) cert.prog r.context r.state ex :=
  lift_sound_located_checked NitroOsp.Prover0.cert_check hcode hpc hstops t

theorem code_size : NitroOsp.Prover0.code.size = 13400 := by decide +kernel

/-- The runtime does not begin with the EIP-7702 marker `0xef0100`, so no fork reads it as a
delegation. -/
theorem not_delegation : ¬ isValidDelegation NitroOsp.Prover0.code := fun valid =>
  (by decide +kernel : NitroOsp.Prover0.code.sliceD 0 3 (0 : UInt8) ≠ eoaDelegationMarker) valid.2

private theorem ops_checked : entriesOpsOk staticReadOp NitroOsp.Prover0.cert.prog
    (List.replicate NitroOsp.Prover0.cert.prog.length true) = true := by
  decide +kernel

/-- No instruction of a `OneStepProver0` frame is `SSTORE`, `TSTORE`, `LOG`, `SELFDESTRUCT`,
`CREATE`, `CREATE2`, `CALL`, `CALLCODE` or `DELEGATECALL`, whatever way the frame ends. -/
theorem spine_staticReadOp {F : Frame.Run.Node} (hcode : F.start.context.code = NitroOsp.Prover0.code)
    (hpc : F.start.pc = 0) : SpineAll (fun n => staticReadOp n.start.getOp = true) F :=
  lift_spine_admitted NitroOsp.Prover0.cert_check ops_checked (by decide +kernel) hcode hpc

/-- The premise of `reads_of_static_frame`: a successful `OneStepProver0` frame keeps every
account's storage. -/
theorem spine_staticRead {F : Frame.Run.Node} (hcode : F.start.context.code = NitroOsp.Prover0.code)
    (hpc : F.start.pc = 0) : SpineAll StaticRead F :=
  fun x member => .of_op (NitroOsp.Prover0.spine_staticReadOp hcode hpc x member)

end Blanc.Lift.NitroOsp.Prover0
