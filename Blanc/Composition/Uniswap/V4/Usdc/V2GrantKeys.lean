import Blanc.Lift.CalldataKeys
import Blanc.Composition.Uniswap.V4.Usdc.V2AuthorizationKeys

/-! # Signed grants use the owner at calldata offset four

Track the first ABI address through the wrappers, nonce operations,
signature parsing and the shared allowance writer. -/

namespace Blanc.V4.Usdc.Authorization.Grant

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.Lift.Keys Blanc.V4.Headline

def ownerWord : SVal := .andc (.base 0) (Nat.toU256 (2 ^ 160 - 1))

def key : SVal → Bool
  | .hash _ (.hash owner (.const k) i) j =>
      i == 0 && j == 0 && (k == 16 || (k == 10 && owner == .andc ownerWord (Nat.toU256 (2 ^ 160 - 1))))
  | .hash _ (.const k) i => i == 0 && k == 17
  | _ => false

def annotation (c : Cert) (ids owners : List Nat) : List (Option KState) :=
  (unknownEntries c ids).zipIdx.map fun (state, i) =>
    if owners.contains i then state.map fun s =>
      { s with stk := s.stk.set (s.stk.length - 2) ownerWord }
    else state

def Writes (F : Frame.Run.Node) : Prop :=
  SpineSStoreP F (AcceptedAt (calldataWord F.start.context 4) F key)

variable {F : Frame.Run.Node} {fork : Fork} {codes : UsdcCodes}

open Blanc.Lift.Usdc.ImplV2 in
theorem v2 (frame : UsdcRuns codes .v2 fork F)
    (runtime : codes.v2 = Blanc.Lift.Usdc.ImplV2.code)
    (which : word F.start.context.calldata ∈ selectors .v2 .grant) : Writes F :=
  let ann := annotation cert
    [5, 6, 14, 21, 23, 25, 66, 70, 71, 72, 75, 77, 79, 81, 83, 84, 85, 88, 89, 91, 93, 103, 109, 111, 113]
    [14, 21, 23, 25, 66, 70, 71, 72, 75, 79, 81]
  v2Routes.search.keysWith (ann := ann) cert_check (frame.code.trans runtime) frame.entered
    (calldataStep_sound _ 4) (by decide +kernel) (by decide +kernel) which

open Blanc.Lift.Usdc.ImplV2_1 in
theorem v21 (frame : UsdcRuns codes .v21 fork F)
    (runtime : codes.v21 = Blanc.Lift.Usdc.ImplV2_1.code)
    (which : word F.start.context.calldata ∈ selectors .v21 .grant) : Writes F :=
  let ann := annotation cert
    [7, 24, 71, 79, 83, 89, 109]
    [24, 71, 79]
  v21Routes.search.keysWith (ann := ann) cert_check (frame.code.trans runtime) frame.entered
    (calldataStep_sound _ 4) (by decide +kernel) (by decide +kernel) which

open Blanc.Lift.Usdc.Impl in
theorem v22 (frame : UsdcRuns codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (which : word F.start.context.calldata ∈ selectors .v22 .grant) : Writes F :=
  let ann := annotation cert
    [6, 8, 9, 24, 41, 76, 77, 78, 79, 80, 81, 88, 94, 106, 107, 132, 149]
    [8, 9, 24, 41, 80, 81, 88, 94]
  v22Routes.search.keysWith (ann := ann) cert_check (frame.code.trans runtime) frame.entered
    (calldataStep_sound _ 4) (by decide +kernel) (by decide +kernel) which

end Blanc.V4.Usdc.Authorization.Grant
