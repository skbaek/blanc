import Blanc.Lift.Usdc.ImplV2_1.Check
import Blanc.Lift.Sound

/-! # Historical USDC FiatTokenV2_1 runtime -/

namespace Blanc.Lift.Usdc.ImplV2_1

open Jaune Blanc.Lift

/-- A stopping run from the entry of FiatTokenV2_1 follows the certified program. -/
theorem lift {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (t : Frame.Run r (.exit (.ok ex))) :
    SProg.RunP (StepIn ⟨r, .ok ex, t⟩) cert.prog r.context r.state ex :=
  lift_sound_located_checked Usdc.ImplV2_1.cert_check hcode hpc hstops t

end Blanc.Lift.Usdc.ImplV2_1
