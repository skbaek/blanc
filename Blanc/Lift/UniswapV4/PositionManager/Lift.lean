import Blanc.Lift.UniswapV4.PositionManager.Check
import Blanc.Lift.Sound

/-!
# Deployed Uniswap v4 PositionManager lifting theorem

The registered certificate is checked against the mainnet runtime at
`0xbD216513d74C8cf14cf4747E6AaA6420FF64ee9e`, pinned at block `26,507,640`.
-/

namespace Blanc.Lift.UniswapV4.PositionManager

open Jaune Blanc.Lift

/-- Every execution of the deployed PositionManager runtime from pc `0` that finishes or
reverts is a located run of the certified program. -/
theorem lift {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (t : Frame.Run r (.exit (.ok ex))) :
    SProg.RunP (StepIn ⟨r, .ok ex, t⟩) cert.prog r.context r.state ex :=
  lift_sound_located_checked UniswapV4.PositionManager.cert_check hcode hpc hstops t

end Blanc.Lift.UniswapV4.PositionManager
