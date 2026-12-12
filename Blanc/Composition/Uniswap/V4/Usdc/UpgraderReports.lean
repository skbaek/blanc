import Blanc.Lift.FreePtr.Entered
import Blanc.Composition.Uniswap.V4.Usdc.UpgraderConductV2Call
import Blanc.Composition.Uniswap.V4.Usdc.UpgraderConductV2_1Call
import Blanc.Composition.Uniswap.V4.Usdc.UpgraderConductV2_2Call
import Blanc.Composition.Uniswap.V4.Usdc.UpgraderCarry
import Blanc.Composition.Uniswap.V4.Usdc.WindowAssembly

/-! # Calls and admin handbacks of the three historical USDC upgraders

The same recorded frame supplies the free-pointer observations, the packets at
each CALL, and the successful earlier handback at every SELFDESTRUCT. In the
third window both packet certificates use the exact array length carried from
the end of block 18,963,709.
-/

namespace Blanc.V4.Usdc.UpgraderConduct

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.FreePtr Blanc.V4.Headline
  Blanc.V4.Usdc.ProxyWindows Blanc.V4.Usdc.WindowAssembly Blanc.V4.Usdc.UpgraderCarry

/-- The two reports needed from the CALL checker on a single upgrader frame. -/
structure Reports (F : Frame.Run.Node) : Prop where
  call : ∀ {event : Frame.Run.Call}, event ∈ Frame.Run.calls F.run →
    event.site.node ∈ Frame.Run.spine F.run →
    event.site.node.start.getOp = some (.next (.message .call)) →
    CallConductAt event.site.node.start event.child.message.context
  handback : ∀ {x : Frame.Run.Node}, x ∈ Frame.Run.spine F.run →
    x.start.getOp = some (.halt .selfdestruct) → HandbackBefore F x

theorem reports {w : UsdcWindow} (hw : w ∈ usdcWindows) {F : Frame.Run.Node}
    (entered : F.start.Entered) (gas : F.start.context.block.rules.stateGas = none)
    (code : F.start.context.code = liftedUpgraderCode w) (size : UpgraderArrayBound w F)
    (fp : SpineAll FpNodeObs F) : Reports F := by
  have ok : SpineAll NodeOk F := nodeOk_of_entered (F := F) entered gas
  rw [usdcWindows_eq] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · change F.start.context.code = Blanc.Lift.Usdc.UpgraderV2.code at code
    exact ⟨upgraderV2_callConduct code entered.pc fp ok, upgraderV2_handback code entered.pc fp ok⟩
  · change F.start.context.code = Blanc.Lift.Usdc.UpgraderV2_1.code at code
    exact ⟨upgraderV2_1_callConduct code entered.pc fp ok,
      upgraderV2_1_handback code entered.pc fp ok⟩
  · change F.start.context.code = Blanc.Lift.Usdc.UpgraderV2_2.code at code
    exact ⟨upgraderV2_2_callConduct code entered.pc fp ok (size rfl),
      upgraderV2_2_handback code entered.pc fp ok (size rfl)⟩

/-- The array hypothesis is the same one available from the storage carry. -/
def Observed (w : UsdcWindow) : Prop :=
  ∀ F : Frame.Run.Node, F.start.Entered → F.start.context.block.rules.stateGas = none →
    F.start.context.code = liftedUpgraderCode w → UpgraderArrayBound w F → SpineAll FpNodeObs F

theorem lifted_of_observed {w : UsdcWindow} (hw : w ∈ usdcWindows) (obs : Observed w) :
    ProxyWindows.UpgraderConduct w (liftedUpgraderCode w) ∧
      UpgraderDiesAfterHandback w (liftedUpgraderCode w) := by
  constructor
  · intro F entered gas who code size event he hs _ hop
    have h := (reports hw entered gas code size (obs F entered gas code size)).call he hs hop
    unfold CallConductAt at h
    rw [spine_context F.run _ hs, who] at h
    rcases h with upgrade | ⟨sel, arg, _⟩ | other
    · exact Or.inl upgrade
    · exact Or.inr (Or.inl ⟨sel, arg⟩)
    · exact Or.inr (Or.inr other)
  · intro F entered gas code size x hx hop
    exact (reports hw entered gas code size (obs F entered gas code size)).handback hx hop

end Blanc.V4.Usdc.UpgraderConduct
