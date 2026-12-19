import Blanc.Composition.Uniswap.V4.Usdc.UpgraderConductOrder
import Blanc.Lift.Usdc.UpgraderV2_2.Check

/-! # The V2.2 upgrader's checked CALL packets

Entries 45 and 46 are the copy loops for the address array and initialization string. They
carry their header and the lower bound of the next write cursor. The historical array length
of 206 gives the array end at `100 + 32 * 206` bytes past the header. The checker retains the
array end and the length-word address at entry 45, and requires both incoming joins to preserve
the header.
-/

namespace Blanc.V4.Usdc.UpgraderConduct

open Jaune Blanc.Lift Blanc.Lift.CallDataTrack Blanc.Lift.FreePtr
open Blanc.Lift.Usdc.UpgraderV2_2 (cert code cert_check)

private def v22InitHeader : Bytes := [0x43, 0x02, 0x39, 0xb4]

private def v22Packet (stack : List Value) : Packet := ⟨stack, some v22InitHeader, .unknown, false⟩

private def v22PacketConfig : Config where
  entry
    | 6 => v22Packet [.unknown, .constant 5, .relative 100, .relative 36]
    | 7 => v22Packet []
    | 45 => v22Packet [.above 100 (2 ^ 256 - 2 ^ 31), .unknown, .relative 6692, .relative 36]
    | 46 => v22Packet [.above 132 (2 ^ 256 - 2 ^ 31)]
    | _ => Packet.init
  storage k := if k = 5 then some 206 else none

private theorem v22_packets : check accepts cert v22PacketConfig = true := by
  decide +kernel

private theorem v22Storage {F : Frame.Run.Node}
    (harray : ∀ z ∈ Frame.Run.spine F.run,
      (storageAt F.start.context.recipient z.start.state).get 5 = 206) :
    SpineAll (fun x => v22PacketConfig.storage.Holds (storageAt x.start.context.recipient x.start.state)) F := by
  intro z hz k w h
  unfold v22PacketConfig at h
  dsimp only at h
  split at h
  · rename_i hk
    subst k
    cases h
    rw [spine_context_of_mem hz]
    exact harray z hz
  · cases h

/-- The report at every V2.2 CALL, including the one after both copies. -/
theorem upgraderV2_2_callConduct {F : Frame.Run.Node} (hcode : F.start.context.code = Blanc.Lift.Usdc.UpgraderV2_2.code)
    (hpc : F.start.pc = 0) (hfp : SpineAll FpNodeObs F) (hok : SpineAll NodeOk F)
    (harray : ∀ z ∈ Frame.Run.spine F.run,
      (storageAt F.start.context.recipient z.start.state).get 5 = 206)
    {event : Frame.Run.Call} (he : event ∈ Frame.Run.calls F.run)
    (hsite : event.site.node ∈ Frame.Run.spine F.run)
    (hop : event.site.node.start.getOp = some (.next (.message .call))) :
    CallConductAt event.site.node.start event.child.message.context :=
  callConduct_of_check cert_check v22_packets hcode hpc hfp hok (v22Storage harray) he hsite hop

private def v22AfterHandback (entry : Nat) : Bool :=
  ([6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
    27, 28, 29, 30, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57] : List Nat).contains entry

private theorem v22_order : orderCheck v22PacketConfig wantedHandback v22AfterHandback cert = true := by
  decide +kernel

/-- Every SELFDESTRUCT in this upgrader follows a successful handback. -/
theorem upgraderV2_2_handback {F : Frame.Run.Node} (hcode : F.start.context.code = Blanc.Lift.Usdc.UpgraderV2_2.code)
    (hpc : F.start.pc = 0) (hfp : SpineAll FpNodeObs F) (hok : SpineAll NodeOk F)
    (harray : ∀ z ∈ Frame.Run.spine F.run,
      (storageAt F.start.context.recipient z.start.state).get 5 = 206)
    {x : Frame.Run.Node} (hx : x ∈ Frame.Run.spine F.run)
    (hop : x.start.getOp = some (.halt .selfdestruct)) : HandbackBefore F x :=
  handback_of_check cert_check v22_packets v22_order hcode hpc hfp hok (v22Storage harray) hx hop

end Blanc.V4.Usdc.UpgraderConduct
