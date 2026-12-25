import Blanc.Lift.NitroOsp.Entry.Check
import Blanc.Lift.StaticReadCert

/-!
# Deployed `OneStepProofEntry` lifting theorems

The registered certificate is checked against the Ethereum mainnet runtime at
`0x4397fE1E959Ba81B9D5f1A9679Ddd891955A42d6` (13,443 bytes, keccak-256 codehash
`0xbd3421cba999e00bc85a6d8da26f30b7ebbea21d37551ca2845cef2f55d7d2b0`; provenance in
`scripts/lift/certificates.json`). `code` (`Cert.lean`) is that runtime as a byte literal.
Its one message operation is the `STATICCALL` to a prover; it reads storage slots `0` to `3` and
writes none.
-/

namespace Blanc.Lift.NitroOsp.Entry

open Jaune Blanc.Lift

/-- Every execution of the deployed `OneStepProofEntry` runtime from pc `0` that finishes or
reverts is a located run of the certified program. -/
theorem lift {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (t : Frame.Run r (.exit (.ok ex))) :
    SProg.RunP (StepIn ⟨r, .ok ex, t⟩) cert.prog r.context r.state ex :=
  lift_sound_located_checked NitroOsp.Entry.cert_check hcode hpc hstops t

theorem code_size : NitroOsp.Entry.code.size = 13443 := by decide +kernel

/-- The runtime does not begin with the EIP-7702 marker `0xef0100`, so no fork reads it as a
delegation. -/
theorem not_delegation : ¬ isValidDelegation NitroOsp.Entry.code := fun valid =>
  (by decide +kernel : NitroOsp.Entry.code.sliceD 0 3 (0 : UInt8) ≠ eoaDelegationMarker) valid.2

private theorem ops_checked : entriesOpsOk staticReadOp NitroOsp.Entry.cert.prog
    (List.replicate NitroOsp.Entry.cert.prog.length true) = true := by
  decide +kernel

/-- No instruction of a `OneStepProofEntry` frame is `SSTORE`, `TSTORE`, `LOG`, `SELFDESTRUCT`,
`CREATE`, `CREATE2`, `CALL`, `CALLCODE` or `DELEGATECALL`, whatever way the frame ends. -/
theorem spine_staticReadOp {F : Frame.Run.Node} (hcode : F.start.context.code = NitroOsp.Entry.code)
    (hpc : F.start.pc = 0) : SpineAll (fun n => staticReadOp n.start.getOp = true) F :=
  lift_spine_admitted NitroOsp.Entry.cert_check ops_checked (by decide +kernel) hcode hpc

/-- The premise of `reads_of_static_frame`: a successful `OneStepProofEntry` frame keeps every
account's storage. -/
theorem spine_staticRead {F : Frame.Run.Node} (hcode : F.start.context.code = NitroOsp.Entry.code)
    (hpc : F.start.pc = 0) : SpineAll StaticRead F :=
  fun x member => .of_op (NitroOsp.Entry.spine_staticReadOp hcode hpc x member)

end Blanc.Lift.NitroOsp.Entry
