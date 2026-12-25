import Blanc.Lift.NitroOsp.Memory.Check
import Blanc.Lift.StaticReadCert

/-!
# Deployed `OneStepProverMemory` lifting theorems

The registered certificate is checked against the Ethereum mainnet runtime at
`0xe0ba77e0E24de5369e3B268Ea79fDe716e2EC48b` (8,416 bytes, keccak-256 codehash
`0x02dd10c573aac6c12d3ebd6b4dea2891ac96061e0cdec0a6a4285583e4288780`; provenance in
`scripts/lift/certificates.json`). `code` (`Cert.lean`) is that runtime as a byte literal.
It sends no message.
-/

namespace Blanc.Lift.NitroOsp.Memory

open Jaune Blanc.Lift

/-- Every execution of the deployed `OneStepProverMemory` runtime from pc `0` that finishes or
reverts is a located run of the certified program. -/
theorem lift {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (t : Frame.Run r (.exit (.ok ex))) :
    SProg.RunP (StepIn ⟨r, .ok ex, t⟩) cert.prog r.context r.state ex :=
  lift_sound_located_checked NitroOsp.Memory.cert_check hcode hpc hstops t

theorem code_size : NitroOsp.Memory.code.size = 8416 := by decide +kernel

/-- The runtime does not begin with the EIP-7702 marker `0xef0100`, so no fork reads it as a
delegation. -/
theorem not_delegation : ¬ isValidDelegation NitroOsp.Memory.code := fun valid =>
  (by decide +kernel : NitroOsp.Memory.code.sliceD 0 3 (0 : UInt8) ≠ eoaDelegationMarker) valid.2

private theorem ops_checked : entriesOpsOk staticReadOp NitroOsp.Memory.cert.prog
    (List.replicate NitroOsp.Memory.cert.prog.length true) = true := by
  decide +kernel

/-- No instruction of a `OneStepProverMemory` frame is `SSTORE`, `TSTORE`, `LOG`, `SELFDESTRUCT`,
`CREATE`, `CREATE2`, `CALL`, `CALLCODE` or `DELEGATECALL`, whatever way the frame ends. -/
theorem spine_staticReadOp {F : Frame.Run.Node} (hcode : F.start.context.code = NitroOsp.Memory.code)
    (hpc : F.start.pc = 0) : SpineAll (fun n => staticReadOp n.start.getOp = true) F :=
  lift_spine_admitted NitroOsp.Memory.cert_check ops_checked (by decide +kernel) hcode hpc

/-- The premise of `reads_of_static_frame`: a successful `OneStepProverMemory` frame keeps every
account's storage. -/
theorem spine_staticRead {F : Frame.Run.Node} (hcode : F.start.context.code = NitroOsp.Memory.code)
    (hpc : F.start.pc = 0) : SpineAll StaticRead F :=
  fun x member => .of_op (NitroOsp.Memory.spine_staticReadOp hcode hpc x member)

end Blanc.Lift.NitroOsp.Memory
