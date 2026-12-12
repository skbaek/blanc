import Blanc.Composition.Uniswap.V4.Usdc.V2RoleFrame

/-! # Direct USDC approval operations bind the owner to the caller

The common checker follows the CALLER word through the arithmetic helpers
and the write to the nested mapping. There is no signature path here. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.Lift.Keys Blanc.V4.Headline

/-- approve, increaseAllowance and decreaseAllowance. -/
def directApprovalSelectors : List U256 := [0x095ea7b3, 0x39509351, 0xa457c2d7]

/-- The owner of the inner hash is the caller. Both hashes have offset zero. -/
def directApprovalKey : SVal → Bool
  | .hash (.andc _ m) (.hash (.andc (.base b) n) (.const k) i) j =>
      m == Nat.toU256 (2 ^ 160 - 1) && n == m && b == 0 && k == 10 && i == 0 && j == 0
  | _ => false

/-- The three internal helpers for adjusting or storing an allowance share
the stack layout amount, spender, owner, return address. -/
private def withOwner (c : Cert) (ids helpers : List Nat) : List (Option KState) :=
  (unknownEntries c ids).zipIdx.map fun (a, j) =>
    if helpers.contains j then some ⟨[.top, .top, .base 0, .top], .top, .top⟩ else a

structure DirectApproval (F : Frame.Run.Node) : Prop where
  internal : LocalOps F none
  writes : SpineSStoreP F (AcceptedAt F.start.context.caller.toU256 F directApprovalKey)

variable {codes : UsdcCodes} {fork : Fork} {F : Frame.Run.Node}

private theorem directApproval {v : UsdcVersion} {c : Cert} {code : ByteArray}
    (routes : Routes v c) (frame : UsdcRuns codes v fork F)
    (runtime : codes.code v = code) (certified : Cert.check code c = true)
    (which : word F.start.context.calldata ∈ directApprovalSelectors)
    (ids helpers : List Nat) (mask : List Bool)
    (closed : entriesOpsOk localStorageOp c.prog mask = true)
    (calls : directApprovalSelectors.all (fun s => mask.getD (routes.search.index s) false) = true)
    (checked : entriesKWith callerStep c.prog c.entries (withOwner c ids helpers)
      directApprovalKey (fun _ => true) = true)
    (targets : directApprovalSelectors.all
      (fun s => targetOk (withOwner c ids helpers) (routes.search.index s) handlerState) = true) :
    DirectApproval F :=
  ⟨routes.search.localOps certified (frame.code.trans runtime) frame.entered closed calls which,
    routes.search.keysWith certified (frame.code.trans runtime) frame.entered
      (callerStep_sound _) checked targets which⟩

open Blanc.Lift.Usdc.ImplV2 in
theorem v2DirectApproval (frame : UsdcRuns codes .v2 fork F)
    (runtime : codes.v2 = Blanc.Lift.Usdc.ImplV2.code)
    (which : word F.start.context.calldata ∈ directApprovalSelectors) : DirectApproval F :=
  let ids : List Nat := [5, 33, 48, 61, 75, 77, 79, 81, 88, 93, 121, 136, 149]
  directApproval v2Routes frame runtime cert_check which ids [81, 79, 75]
    ((List.range cert.prog.length).map fun i => ids.contains i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

open Blanc.Lift.Usdc.ImplV2_1 in
theorem v21DirectApproval (frame : UsdcRuns codes .v21 fork F)
    (runtime : codes.v21 = Blanc.Lift.Usdc.ImplV2_1.code)
    (which : word F.start.context.calldata ∈ directApprovalSelectors) : DirectApproval F :=
  let ids : List Nat := [6, 29, 50, 61, 72, 75, 77, 79, 86, 91, 114, 134, 145]
  directApproval v21Routes frame runtime cert_check which ids [79, 77, 72]
    ((List.range cert.prog.length).map fun i => ids.contains i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

open Blanc.Lift.Usdc.Impl in
theorem v22DirectApproval (frame : UsdcRuns codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (which : word F.start.context.calldata ∈ directApprovalSelectors) : DirectApproval F :=
  let ids : List Nat := [7, 12, 13, 36, 58, 71, 81, 92, 98, 102, 115, 119, 144, 165, 178]
  directApproval v22Routes frame runtime cert_check which ids [81, 102, 92]
    ((List.range cert.prog.length).map fun i => ids.contains i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Blanc.V4.Usdc
