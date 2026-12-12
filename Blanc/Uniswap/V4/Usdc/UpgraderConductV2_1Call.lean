import Blanc.Uniswap.V4.Usdc.UpgraderConductCall
import Blanc.Lift.Usdc.UpgraderV2_1.Check

/-! # The V2.1 upgrader's checked CALL packets -/

namespace Blanc.V4.Usdc.UpgraderConduct

open Jaune Blanc.Lift Blanc.Lift.CallDataTrack Blanc.Lift.FreePtr
open Blanc.Lift.Usdc.UpgraderV2_1 (cert code cert_check)

private theorem v21_packets : check accepts cert = true := by
  decide +kernel

/-- The report at every V2.1 CALL on the upgrader's own spine. -/
theorem upgraderV2_1_callConduct {F : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hfp : SpineAll FpNodeObs F) (hok : SpineAll NodeOk F) {event : Frame.Run.Call} (he : event ∈ Frame.Run.calls F.run)
    (hsite : event.site.node ∈ Frame.Run.spine F.run)
    (hop : event.site.node.start.getOp = some (.next (.message .call))) :
    CallConductAt event.site.node.start event.child.message.context :=
  callConduct_of_check cert_check v21_packets hcode hpc hfp hok
    (fun _ _ _ _ h => by cases h) he hsite hop

end Blanc.V4.Usdc.UpgraderConduct
