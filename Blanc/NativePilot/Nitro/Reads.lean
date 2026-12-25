import Blanc.Lift.StaticReadBytes
import Blanc.NativePilot.Nitro.Code

/-!
# The native verifier only reads

No instruction of a frame that runs the native verifier stores, logs, destroys, creates, or calls
otherwise than by `STATICCALL`, whatever its input is and however it ends.
-/

namespace Blanc.NativePilot.Nitro

open Jaune Blanc.Lift

private theorem startClosed : StartClosed code :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem spine_staticRead {F : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) : SpineAll StaticRead F :=
  spine_staticRead_of_bytes startClosed (by decide +kernel) hcode hpc

/-- The code does not begin with the EIP-7702 marker, so no fork reads it as a delegation. -/
theorem not_delegation : ¬ isValidDelegation code := fun valid =>
  (by decide +kernel : code.sliceD 0 3 (0 : UInt8) ≠ eoaDelegationMarker) valid.2

end Blanc.NativePilot.Nitro
