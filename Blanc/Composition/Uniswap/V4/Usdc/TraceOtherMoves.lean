import Blanc.Composition.Uniswap.V4.Usdc.TraceMovement
import Blanc.Composition.Uniswap.V4.Usdc.TraceAllowanceKeys
import Blanc.Composition.Uniswap.V4.Usdc.TraceFrames
import Blanc.Composition.Uniswap.V4.Usdc.V22PermitFrame

/-! # Movement on administration, approvals and signed authorizations -/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.BinaryDispatch
  Blanc.V4.Headline Authorization

variable {hist : History} {run : List Item} {r : Address} {F : Frame.Run.Node} {fork : Fork}

private theorem recipient (frame : UsdcFrame mainnetCodes .v22 fork F)
    {x : Frame.Run.Node} (mem : x ∈ Frame.Run.spine F.run) :
    x.start.context.recipient = usdc := by
  rw [spine_context F.run x mem]
  exact beq_iff_eq.mp frame.runsAs

private theorem sparedMovement (frame : UsdcFrame mainnetCodes .v22 fork F)
    (balance : SpineSStoreP F (Spared hist run r))
    (allowance : SpineSStoreP F AllowanceSpared) :
    SpineSStoreP F (fun x => ∀ y : Frame.Run.Node, x.parentNext = some y →
      Movement F x.start.state.world y.start.state.world) := by
  intro x mem st y next
  exact Movement.spared st next (recipient frame mem)
    (balance x mem st _ (.balance (.inr (.inl rfl)))) (allowance x mem st)

theorem adminMoves (apart : UsdcSlotsApart hist run r) (t : Tracks hist run F)
    (frame : UsdcFrame mainnetCodes .v22 fork F) (writes : AdminFrame F) :
    SpineSStoreP F (fun x => ∀ y : Frame.Run.Node, x.parentNext = some y →
      Movement F x.start.state.world y.start.state.world) :=
  sparedMovement frame (adminSpared apart t writes) (adminAllowanceSpared apart t writes)

theorem approvalMoves (apart : UsdcSlotsApart hist run r) (t : Tracks hist run F)
    (frame : UsdcFrame mainnetCodes .v22 fork F)
    (which : word F.start.context.calldata ∈ directApprovalSelectors) :
    SpineSStoreP F (fun x => ∀ y : Frame.Run.Node, x.parentNext = some y →
      Movement F x.start.state.world y.start.state.world) := by
  have writes := v22DirectApproval frame.toUsdcRuns rfl which
  have balance := approvalSpared apart t writes frame
  intro x mem st y next
  by_cases caller : F.start.context.caller = manager
  · refine ⟨?_, fun _ _ => ⟨which, caller⟩⟩
    intro fall
    have key := (balance x mem st).1 _ (.balance (.inr (.inl rfl)))
    have same := Classical.byContradiction fun ne =>
      key (key_of_change st next (recipient frame mem) (Nat.mod_lt _ (by decide)) ne)
    exact (Nat.not_lt_of_ge (congrArg (· % 2 ^ 255) same).symm.le fall).elim
  · exact Movement.spared st next (recipient frame mem)
      ((balance x mem st).1 _ (.balance (.inr (.inl rfl))))
      (approvalAllowanceSpared apart t (writes.owner frame.toUsdcRuns) caller x mem st)

theorem cancelMoves (apart : UsdcSlotsApart hist run r) (t : Tracks hist run F)
    (frame : UsdcFrame mainnetCodes .v22 fork F)
    (which : word F.start.context.calldata ∈ selectors .v22 .cancel) :
    SpineSStoreP F (fun x => ∀ y : Frame.Run.Node, x.parentNext = some y →
      Movement F x.start.state.world y.start.state.world) := by
  have checked := v22Cancel frame.toUsdcRuns rfl which
  have paths := checked.paths frame.toUsdcRuns
  exact sparedMovement frame (fun x mem st => (signed apart t (by decide) (paths x mem st)).1)
    (fun x mem st => signedAllowanceSpared apart t (by decide) (paths x mem st))

theorem grantMoves (apart : UsdcSlotsApart hist run r) (t : Tracks hist run F)
    (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (which : word F.start.context.calldata ∈ selectors .v22 .grant)
    (noSignature : ¬ Signature.Accepted F manager) :
    SpineSStoreP F (fun x => ∀ y : Frame.Run.Node, x.parentNext = some y →
      Movement F x.start.state.world y.start.state.world) := by
  have different : Grant.owner F ≠ manager := by
    intro eq
    apply noSignature
    rw [← eq]
    exact Permit22.authorized scope frame which
  have checked := v22Grant frame.toUsdcRuns rfl which
  have paths := checked.paths frame.toUsdcRuns
  exact sparedMovement frame (fun x mem st => (signed apart t (by decide) (paths x mem st)).1)
    (grantAllowanceSpared apart t frame.runsAs (Grant.v22 frame.toUsdcRuns rfl which) different)

end Blanc.V4.Usdc.Trace
