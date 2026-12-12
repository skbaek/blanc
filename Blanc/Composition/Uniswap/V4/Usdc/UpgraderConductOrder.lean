import Blanc.Composition.Uniswap.V4.Usdc.UpgraderConductCall
import Blanc.Lift.CallDataTrackOrder

/-! # The handback occurred before the upgrader reached SELFDESTRUCT -/

namespace Blanc.V4.Usdc.UpgraderConduct

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.FreePtr Blanc.Lift.CallDataTrack
  Blanc.V4.Usdc.ProxyWalk

/-- The recorded successful handback at an earlier index in this frame's original spine. -/
def HandbackBefore (F x : Frame.Run.Node) : Prop :=
  ∃ c ∈ Frame.Run.calls F.run, c.site.node ∈ Frame.Run.spine F.run ∧
    (∃ i j : Nat, (Frame.Run.spine F.run)[i]? = some c.site.node ∧
      (Frame.Run.spine F.run)[j]? = some x ∧ i < j) ∧
    c.child.message.context.recipient.toU256 =
      (storageAt F.start.context.recipient c.site.node.start.state).get 1 &&& mask160 ∧
    selW c.child.message.context = selChangeAdmin ∧
    argW c.child.message.context =
      (storageAt F.start.context.recipient c.site.node.start.state).get 3 &&& mask160 ∧
    CallView.succeeded c.result = true

theorem handback_of_check {C : ByteArray} {c : Cert} {cfg : Config} {entrySeen : Nat → Bool}
    (hc : Cert.check C c = true) (hp : check accepts c cfg = true)
    (ht : orderCheck cfg wantedHandback entrySeen c = true)
    {F : Frame.Run.Node} (hcode : F.start.context.code = C) (hpc : F.start.pc = 0)
    (hfp : SpineAll FpNodeObs F) (hok : SpineAll NodeOk F)
    (hs : SpineAll (fun x => cfg.storage.Holds (storageAt x.start.context.recipient x.start.state)) F)
    {x : Frame.Run.Node} (hx : x ∈ Frame.Run.spine F.run)
    (hop : x.start.getOp = some (.halt .selfdestruct)) : HandbackBefore F x := by
  obtain ⟨k, hk, hbefore⟩ :=
    order_sound ht hp hfp hok hs wantedHandback_sound (lift_prefix_node hc hcode hpc) x hx hop
  obtain ⟨event, he, ⟨i, hi, hsite⟩, hres, ⟨hrec, hsel, harg⟩⟩ := hbefore.recorded
  rw [spine_context_of_mem hsite.mem] at hrec harg
  exact ⟨event, he, hsite.mem, ⟨i, k, hsite, hk, hi⟩, hrec, hsel, harg, hres⟩

end Blanc.V4.Usdc.UpgraderConduct
