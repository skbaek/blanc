import Blanc.Lift.NitroOsp.HostIo.Check
import Blanc.Lift.StaticReadCert

/-!
# Deployed `OneStepProverHostIo` lifting theorems

The registered certificate is checked against the Ethereum mainnet runtime at
`0xa07cD154340CC74EcF156FFB9fb378Ee29Ca71Cf` (16,960 bytes, keccak-256 codehash
`0xa4eb0a3832d8ee067ce0581d344a6df6ae27198a487d746e43cbdf7282467bb7`; provenance in
`scripts/lift/certificates.json`). `code` (`Cert.lean`) is that runtime as a byte literal.
Its message operations are `STATICCALL`s: to `MODEXP`, SHA-256, the point-evaluation precompile
and the bridge.
-/

namespace Blanc.Lift.NitroOsp.HostIo

open Jaune Blanc.Lift

/-- Every execution of the deployed `OneStepProverHostIo` runtime from pc `0` that finishes or
reverts is a located run of the certified program. -/
theorem lift {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (t : Frame.Run r (.exit (.ok ex))) :
    SProg.RunP (StepIn ⟨r, .ok ex, t⟩) cert.prog r.context r.state ex :=
  lift_sound_located_checked NitroOsp.HostIo.cert_check hcode hpc hstops t

theorem code_size : NitroOsp.HostIo.code.size = 16960 := by decide +kernel

/-- The runtime does not begin with the EIP-7702 marker `0xef0100`, so no fork reads it as a
delegation. -/
theorem not_delegation : ¬ isValidDelegation NitroOsp.HostIo.code := fun valid =>
  (by decide +kernel : NitroOsp.HostIo.code.sliceD 0 3 (0 : UInt8) ≠ eoaDelegationMarker) valid.2

private theorem ops_checked : entriesOpsOk staticReadOp NitroOsp.HostIo.cert.prog
    (List.replicate NitroOsp.HostIo.cert.prog.length true) = true := by
  decide +kernel

/-- No instruction of a `OneStepProverHostIo` frame is `SSTORE`, `TSTORE`, `LOG`, `SELFDESTRUCT`,
`CREATE`, `CREATE2`, `CALL`, `CALLCODE` or `DELEGATECALL`, whatever way the frame ends. -/
theorem spine_staticReadOp {F : Frame.Run.Node} (hcode : F.start.context.code = NitroOsp.HostIo.code)
    (hpc : F.start.pc = 0) : SpineAll (fun n => staticReadOp n.start.getOp = true) F :=
  lift_spine_admitted NitroOsp.HostIo.cert_check ops_checked (by decide +kernel) hcode hpc

/-- The premise of `reads_of_static_frame`: a successful `OneStepProverHostIo` frame keeps every
account's storage. -/
theorem spine_staticRead {F : Frame.Run.Node} (hcode : F.start.context.code = NitroOsp.HostIo.code)
    (hpc : F.start.pc = 0) : SpineAll StaticRead F :=
  fun x member => .of_op (NitroOsp.HostIo.spine_staticReadOp hcode hpc x member)

end Blanc.Lift.NitroOsp.HostIo
