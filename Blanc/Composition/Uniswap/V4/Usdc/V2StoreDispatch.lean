import Blanc.Composition.Uniswap.V4.Usdc.V2AdminDispatch
import Blanc.Composition.Uniswap.V4.Usdc.V2ApprovalFrame
import Blanc.Composition.Uniswap.V4.Usdc.V2BookFrame

/-! # Storage dispatch for the three V2 runtimes

The two initializers that write strings have a separate proof obligation.
Every other selector, including the V2.1 initializer, has classified stores. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline

def stringSelectors (v : UsdcVersion) : List U256 :=
  if v = .v22 then [0xd608ea64, 0x430239b4] else [0xd608ea64]

/-- Keep the selector facts for subsequent proofs of the return effects. -/
inductive V2Handler (v : UsdcVersion) (F : Frame.Run.Node) : Prop where
  | outside (frame : OutsideBook F)
  | approval (frame : DirectApproval F)
  | single (which : word F.start.context.calldata ∈ singleSelectors v) (frame : SingleFrame F)
  | nested (which : word F.start.context.calldata ∈ nestedSelectors v) (writes : NestedWrites F)
  | strings (which : word F.start.context.calldata ∈ stringSelectors v)

variable {F : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork} {v : UsdcVersion}

private theorem splitBook
    (covers : (v2BookSelectors v).all (fun sel =>
      (directApprovalSelectors ++ singleSelectors v ++ nestedSelectors v ++
        stringSelectors v).contains sel) = true)
    (outside : word F.start.context.calldata ∉ v2BookSelectors v → OutsideBook F)
    (approval : word F.start.context.calldata ∈ directApprovalSelectors → DirectApproval F)
    (single : word F.start.context.calldata ∈ singleSelectors v → SingleFrame F)
    (nested : word F.start.context.calldata ∈ nestedSelectors v → NestedWrites F) :
    V2Handler v F := by
  by_cases sel : word F.start.context.calldata ∈ v2BookSelectors v
  · have which := List.contains_iff_mem.mp (List.all_eq_true.mp covers _ sel)
    simp only [List.mem_append] at which
    rcases which with ((a | s) | n) | init
    · exact .approval (approval a)
    · exact .single s (single s)
    · exact .nested n (nested n)
    · exact .strings init
  · exact .outside (outside sel)

theorem V2Handler.kinds (route : V2Handler v F) (frame : UsdcRuns codes v fork F)
    (other : word F.start.context.calldata ∉ stringSelectors v) :
    SpineSStoreP F (UsdcStoreKind F) := by
  cases route with
  | outside out => exact out.kinds
  | approval app => exact (app.owner frame).kinds
  | single _ single => exact single.kinds frame
  | nested _ writes => exact writes.kinds frame
  | strings which => exact (other which).elim

theorem v2Handler (frame : UsdcRuns codes .v2 fork F)
    (runtime : codes.v2 = Blanc.Lift.Usdc.ImplV2.code)
    (formed : UsdcFrameWellFormed F.start.state.world) : V2Handler .v2 F :=
  splitBook (by decide +kernel) (v2OutsideBook frame runtime formed)
    (v2DirectApproval frame runtime) (v2Single frame runtime) (v2Nested frame runtime)

theorem v21Handler (frame : UsdcRuns codes .v21 fork F)
    (runtime : codes.v21 = Blanc.Lift.Usdc.ImplV2_1.code)
    (formed : UsdcFrameWellFormed F.start.state.world) : V2Handler .v21 F :=
  splitBook (by decide +kernel) (v21OutsideBook frame runtime formed)
    (v21DirectApproval frame runtime) (v21Single frame runtime) (v21Nested frame runtime)

theorem v22Handler_of_flag (frame : UsdcRuns codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (flag : sload usdc F.start.state.world 8 / 2 ^ 160 % 2 ^ 8 ≠ 0) : V2Handler .v22 F :=
  splitBook (by decide +kernel) (v22OutsideBook_of_flag frame runtime flag)
    (v22DirectApproval frame runtime) (v22Single frame runtime) (v22Nested frame runtime)

theorem v22Handler (frame : UsdcRuns codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (formed : UsdcFrameWellFormed F.start.state.world) : V2Handler .v22 F :=
  v22Handler_of_flag frame runtime formed.1

end Blanc.V4.Usdc
