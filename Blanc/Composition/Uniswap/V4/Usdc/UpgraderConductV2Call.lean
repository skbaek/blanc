import Blanc.Composition.Uniswap.V4.Usdc.UpgraderConductOrder
import Blanc.Lift.Usdc.UpgraderV2.Check

/-! # The V2 upgrader's checked CALL packets

The copy of the initialization string has one back edge, to entry 39. Its write cursor starts
at least 68 bytes above the packet header. Entry 5 joins the zero-length, short, and long copies
with only their common four header bytes.
-/

namespace Blanc.V4.Usdc.UpgraderConduct

open Jaune Blanc.Lift Blanc.Lift.CallDataTrack Blanc.Lift.FreePtr
open Blanc.Lift.Usdc.UpgraderV2 (cert code cert_check)

private def v2InitHeader : Bytes := [0xd6, 0x08, 0xea, 0x64]

private def v2PacketConfig : Config where
  entry
    | 5 => ⟨[], some v2InitHeader, .unknown, false⟩
    | 39 => ⟨[.above 68 (2 ^ 256 - 2 ^ 31)], some v2InitHeader, .unknown, false⟩
    | _ => Packet.init

private theorem v2_packets : check accepts cert v2PacketConfig = true := by
  decide +kernel

/-- The report at every V2 CALL, including the one after the string copy. -/
theorem upgraderV2_callConduct {F : Frame.Run.Node} (hcode : F.start.context.code = Blanc.Lift.Usdc.UpgraderV2.code)
    (hpc : F.start.pc = 0) (hfp : SpineAll FpNodeObs F) (hok : SpineAll NodeOk F)
    {event : Frame.Run.Call} (he : event ∈ Frame.Run.calls F.run)
    (hsite : event.site.node ∈ Frame.Run.spine F.run)
    (hop : event.site.node.start.getOp = some (.next (.message .call))) :
    CallConductAt event.site.node.start event.child.message.context :=
  callConduct_of_check cert_check v2_packets hcode hpc hfp hok
    (fun _ _ _ _ h => by cases h) he hsite hop

private def v2AfterHandback (entry : Nat) : Bool :=
  ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
    25, 39, 40, 41, 42, 43, 44, 45, 49, 50] : List Nat).contains entry

private theorem v2_order : orderCheck v2PacketConfig wantedHandback v2AfterHandback cert = true := by
  decide +kernel

/-- Every SELFDESTRUCT in this upgrader follows a successful handback. -/
theorem upgraderV2_handback {F : Frame.Run.Node} (hcode : F.start.context.code = Blanc.Lift.Usdc.UpgraderV2.code)
    (hpc : F.start.pc = 0) (hfp : SpineAll FpNodeObs F) (hok : SpineAll NodeOk F)
    {x : Frame.Run.Node} (hx : x ∈ Frame.Run.spine F.run)
    (hop : x.start.getOp = some (.halt .selfdestruct)) : HandbackBefore F x :=
  handback_of_check cert_check v2_packets v2_order hcode hpc hfp hok (fun _ _ _ _ h => by cases h) hx hop

end Blanc.V4.Usdc.UpgraderConduct
