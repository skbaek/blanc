import Blanc.Lift.DispatchKeys
import Blanc.Composition.Uniswap.V4.Usdc.V2Dispatch

/-! # USDC signed operations by selector

Cancellation only writes a replay marker. Signed transfers may additionally
write balances. Permit and the older signed approvals can instead update an
allowance and, for permit, the owner's nonce. The opcode check restricts
external messages on these paths to static calls and the V2.2 library call. -/

namespace Blanc.V4.Usdc.Authorization

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.Lift.Keys Blanc.V4.Headline

inductive Action
  | cancel
  | pay
  | grant
  deriving DecidableEq

def selectors : UsdcVersion → Action → List U256
  | .v1, _ => []
  | .v2, .cancel => [0x5a049a70]
  | .v2, .pay => [0xe3ee160e]
  | .v2, .grant => [0xb0086095, 0xc237108f, 0xd505accf, 0xe1560fd3]
  | .v21, .cancel => [0x5a049a70]
  | .v21, .pay => [0xe3ee160e, 0xef55bec6]
  | .v21, .grant => [0xd505accf]
  | .v22, .cancel => [0x5a049a70, 0xb7b72899]
  | .v22, .pay => [0x88b7ab63, 0xcf092995, 0xe3ee160e, 0xef55bec6]
  | .v22, .grant => [0x9fd5a6cf, 0xd505accf]

def accepts (act : Action) : SVal → Bool
  | .hash _ (.hash _ (.const k) i) j =>
      i == 0 && j == 0 && (k == 16 || (decide (act = .grant) && k == 10))
  | .hash _ (.const k) i =>
      i == 0 && ((decide (act = .pay) && k == 9) || (decide (act = .grant) && k == 17))
  | _ => false

def permitted (v : UsdcVersion) (op : Option Op) : Bool :=
  localStorageOp op || match op with
    | some (.next (.message .staticcall)) => true
    | some (.next (.message .delegatecall)) => decide (v = .v22)
    | _ => false

structure Guard (F : Frame.Run.Node) (v : UsdcVersion) (act : Action) : Prop where
  ops : HandlerOps (permitted v) F none
  writes : SpineSStoreP F (Accepted F (accepts act))

variable {F : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork}

private theorem guard {v : UsdcVersion} {act : Action} {c : Cert} {code : ByteArray}
    (routes : Routes v c) (frame : UsdcRuns codes v fork F)
    (runtime : codes.code v = code) (certified : Cert.check code c = true)
    (which : word F.start.context.calldata ∈ selectors v act)
    (ids : List Nat) (mask : List Bool)
    (closed : entriesOpsOk (permitted v) c.prog mask = true)
    (calls : (selectors v act).all (fun s => mask.getD (routes.search.index s) false) = true)
    (checked : entriesK c.prog c.entries (unknownEntries c ids) (accepts act) (fun _ => true) = true)
    (targets : (selectors v act).all
      (fun s => targetOk (unknownEntries c ids) (routes.search.index s) handlerState) = true) :
    Guard F v act :=
  ⟨routes.search.handlerOps (fun op h => by simp only [permitted, h, Bool.true_or])
      certified (frame.code.trans runtime) frame.entered closed calls which,
    routes.search.keys certified (frame.code.trans runtime) frame.entered checked targets which⟩

open Blanc.Lift.Usdc.ImplV2 in
theorem v2Cancel (frame : UsdcRuns codes .v2 fork F)
    (runtime : codes.v2 = Blanc.Lift.Usdc.ImplV2.code)
    (which : word F.start.context.calldata ∈ selectors .v2 .cancel) :
    Guard F .v2 .cancel :=
  let ids : List Nat := [6, 43, 76, 84, 89, 91, 131]
  guard v2Routes frame runtime cert_check which ids
    ((List.range cert.prog.length).map fun i => ids.contains i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

open Blanc.Lift.Usdc.ImplV2 in
theorem v2Pay (frame : UsdcRuns codes .v2 fork F)
    (runtime : codes.v2 = Blanc.Lift.Usdc.ImplV2.code)
    (which : word F.start.context.calldata ∈ selectors .v2 .pay) :
    Guard F .v2 .pay :=
  let ids : List Nat := [5, 6, 15, 67, 74, 77, 78, 83, 84, 85, 88, 89, 91, 93, 104]
  guard v2Routes frame runtime cert_check which ids
    ((List.range cert.prog.length).map fun i => ids.contains i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

open Blanc.Lift.Usdc.ImplV2 in
theorem v2Grant (frame : UsdcRuns codes .v2 fork F)
    (runtime : codes.v2 = Blanc.Lift.Usdc.ImplV2.code)
    (which : word F.start.context.calldata ∈ selectors .v2 .grant) :
    Guard F .v2 .grant :=
  let ids : List Nat := [5, 6, 14, 21, 23, 25, 66, 70, 71, 72, 75, 77, 79, 81, 83, 84,
    85, 88, 89, 91, 93, 103, 109, 111, 113]
  guard v2Routes frame runtime cert_check which ids
    ((List.range cert.prog.length).map fun i => ids.contains i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

open Blanc.Lift.Usdc.ImplV2_1 in
theorem v21Cancel (frame : UsdcRuns codes .v21 fork F)
    (runtime : codes.v21 = Blanc.Lift.Usdc.ImplV2_1.code)
    (which : word F.start.context.calldata ∈ selectors .v21 .cancel) :
    Guard F .v21 .cancel :=
  let ids : List Nat := [7, 37, 74, 83, 87, 89, 122]
  guard v21Routes frame runtime cert_check which ids
    ((List.range cert.prog.length).map fun i => ids.contains i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

open Blanc.Lift.Usdc.ImplV2_1 in
theorem v21Pay (frame : UsdcRuns codes .v21 fork F)
    (runtime : codes.v21 = Blanc.Lift.Usdc.ImplV2_1.code)
    (which : word F.start.context.calldata ∈ selectors .v21 .pay) :
    Guard F .v21 .pay :=
  let ids : List Nat := [6, 7, 10, 15, 67, 69, 73, 75, 76, 82, 83, 84, 86, 87, 89, 91,
    97, 101]
  guard v21Routes frame runtime cert_check which ids
    ((List.range cert.prog.length).map fun i => ids.contains i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

open Blanc.Lift.Usdc.ImplV2_1 in
theorem v21Grant (frame : UsdcRuns codes .v21 fork F)
    (runtime : codes.v21 = Blanc.Lift.Usdc.ImplV2_1.code)
    (which : word F.start.context.calldata ∈ selectors .v21 .grant) :
    Guard F .v21 .grant :=
  let ids : List Nat := [7, 24, 71, 79, 83, 89, 109]
  guard v21Routes frame runtime cert_check which ids
    ((List.range cert.prog.length).map fun i => ids.contains i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

open Blanc.Lift.Usdc.Impl in
theorem v22Cancel (frame : UsdcRuns codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (which : word F.start.context.calldata ∈ selectors .v22 .cancel) :
    Guard F .v22 .cancel :=
  let ids : List Nat := [4, 6, 11, 28, 52, 76, 77, 78, 79, 89, 97, 106, 107, 110, 111, 117,
    136, 159]
  guard v22Routes frame runtime cert_check which ids
    ((List.range cert.prog.length).map fun i => ids.contains i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

open Blanc.Lift.Usdc.Impl in
theorem v22Pay (frame : UsdcRuns codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (which : word F.start.context.calldata ∈ selectors .v22 .pay) :
    Guard F .v22 .pay :=
  let ids : List Nat := [4, 6, 7, 11, 15, 20, 30, 43, 76, 77, 78, 79, 83, 84, 87, 90,
    93, 95, 96, 98, 99, 100, 106, 107, 110, 111, 112, 113, 117, 125, 129, 138,
    151]
  guard v22Routes frame runtime cert_check which ids
    ((List.range cert.prog.length).map fun i => ids.contains i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

open Blanc.Lift.Usdc.Impl in
theorem v22Grant (frame : UsdcRuns codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (which : word F.start.context.calldata ∈ selectors .v22 .grant) :
    Guard F .v22 .grant :=
  let ids : List Nat := [6, 8, 9, 24, 41, 76, 77, 78, 79, 80, 81, 88, 94, 106, 107, 132,
    149]
  guard v22Routes frame runtime cert_check which ids
    ((List.range cert.prog.length).map fun i => ids.contains i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Blanc.V4.Usdc.Authorization
