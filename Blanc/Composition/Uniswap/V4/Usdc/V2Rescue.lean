import Blanc.Lift.DispatchKeys
import Blanc.Composition.Uniswap.V4.Usdc.V2Dispatch

/-! # Rescue calls in the V2 family

These entry points can call other contracts. Only stores by the current frame
are excluded here. The history proof must also account for child frames. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline

variable {codes : UsdcCodes} {fork : Fork} {F : Frame.Run.Node}

open Blanc.Lift.Usdc.ImplV2 in
/-- The V2 rescue frame has no in-frame storage write. -/
theorem v2Rescue_noStores (frame : UsdcRuns codes .v2 fork F)
    (runtime : codes.v2 = Blanc.Lift.Usdc.ImplV2.code)
    (selector : word F.start.context.calldata = 0xb2118a8d) :
    SpineSStoreP F (fun _ => False) :=
  v2Routes.search.noStores (target := t_0b07_c114)
    (mask := (List.range cert.prog.length).map fun j =>
      [4, 7, 26, 73, 87, 92, 94, 95, 96, 97, 98, 114].contains j)
    cert_check (frame.code.trans runtime) frame.entered selector rfl
    (by decide +kernel) (by decide +kernel)

open Blanc.Lift.Usdc.ImplV2_1 in
/-- The V2.1 rescue frame has no in-frame storage write. -/
theorem v21Rescue_noStores (frame : UsdcRuns codes .v21 fork F)
    (runtime : codes.v21 = Blanc.Lift.Usdc.ImplV2_1.code)
    (selector : word F.start.context.calldata = 0xb2118a8d) :
    SpineSStoreP F (fun _ => False) :=
  v21Routes.search.noStores (target := t_0ab8_c107)
    (mask := (List.range cert.prog.length).map fun j =>
      [4, 8, 22, 70, 85, 90, 92, 93, 94, 95, 96, 107].contains j)
    cert_check (frame.code.trans runtime) frame.entered selector rfl
    (by decide +kernel) (by decide +kernel)

open Blanc.Lift.Usdc.Impl in
/-- The V2.2 rescue frame has no in-frame storage write. -/
theorem v22Rescue_noStores (frame : UsdcRuns codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : word F.start.context.calldata = 0xb2118a8d) :
    SpineSStoreP F (fun _ => False) :=
  v22Routes.search.noStores (target := t_0d6d_c142)
    (mask := (List.range cert.prog.length).map fun j =>
      [4, 7, 12, 13, 34, 91, 114, 118, 119, 120, 121, 122, 123, 124, 142].contains j)
    cert_check (frame.code.trans runtime) frame.entered selector rfl
    (by decide +kernel) (by decide +kernel)

end Blanc.V4.Usdc
