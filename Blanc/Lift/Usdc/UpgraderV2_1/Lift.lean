import Blanc.Lift.Usdc.UpgraderV2_1.Check
import Blanc.Lift.Sound

/-! # Historical USDC V2_1Upgrader runtime -/

namespace Blanc.Lift.Usdc.UpgraderV2_1

open Jaune Blanc.Lift

/-- A stopping run from the entry of V2_1Upgrader follows the certified program. -/
theorem lift {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (t : Frame.Run r (.exit (.ok ex))) :
    SProg.RunP (StepIn ⟨r, .ok ex, t⟩) cert.prog r.context r.state ex :=
  lift_sound_located_checked Usdc.UpgraderV2_1.cert_check hcode hpc hstops t

end Blanc.Lift.Usdc.UpgraderV2_1
