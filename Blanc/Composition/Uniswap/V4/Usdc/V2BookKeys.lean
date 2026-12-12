import Blanc.Composition.Uniswap.V4.Usdc.V2RoleFrame

/-! # USDC storage keys for ledger and signed operations

The first group writes only plain fields and single mappings. The second
also uses nested mappings. These checks cover prefixes and classify only
the frame's own writes, even for operations that invoke a library. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.Lift.Keys Blanc.V4.Headline

/-- Supply, transfer, V2.1 initialization and the packed blacklist. -/
def singleSelectors : UsdcVersion → List U256
  | .v1 => []
  | .v2 => [0x40c10f19, 0x42966c68, 0xa9059cbb]
  | .v21 => [0x2fc81e09, 0x40c10f19, 0x42966c68, 0xa9059cbb]
  | .v22 => [0x1a895266, 0x2fc81e09, 0x40c10f19, 0x42966c68, 0xa9059cbb, 0xf9f92be4]

/-- transferFrom and the signed operations. -/
def nestedSelectors : UsdcVersion → List U256
  | .v1 => []
  | .v2 => [0x23b872dd, 0x5a049a70, 0xb0086095, 0xc237108f, 0xd505accf, 0xe1560fd3,
      0xe3ee160e]
  | .v21 => [0x23b872dd, 0x5a049a70, 0xd505accf, 0xe3ee160e, 0xef55bec6]
  | .v22 => [0x23b872dd, 0x5a049a70, 0x88b7ab63, 0x9fd5a6cf, 0xb7b72899, 0xcf092995,
      0xd505accf, 0xe3ee160e, 0xef55bec6]

def singleKey : SVal → Bool
  | .const k => k.toNat == 11 || k.toNat == 18
  | .hash _ (.const b) d => d == 0 && decide (b.toNat < usdcPlainSlots)
  | _ => false

def nestedKey : SVal → Bool
  | .hash _ _ d => d == 0
  | _ => false

structure SingleFrame (F : Frame.Run.Node) : Prop where
  internal : LocalOps F none
  writes : SpineSStoreP F (Accepted F singleKey)

def NestedWrites (F : Frame.Run.Node) : Prop := SpineSStoreP F (Accepted F nestedKey)

variable {F : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork} {v : UsdcVersion}

private theorem singleFrame {c : Cert} {code : ByteArray}
    (routes : Routes v c) (frame : UsdcRuns codes v fork F)
    (runtime : codes.code v = code) (certified : Cert.check code c = true)
    (which : word F.start.context.calldata ∈ singleSelectors v)
    (ids : List Nat) (mask : List Bool)
    (closed : entriesOpsOk localStorageOp c.prog mask = true)
    (calls : (singleSelectors v).all (fun s => mask.getD (routes.search.index s) false) = true)
    (checked : entriesK c.prog c.entries (unknownEntries c ids) singleKey (fun _ => true) = true)
    (targets : (singleSelectors v).all
      (fun s => targetOk (unknownEntries c ids) (routes.search.index s) handlerState) = true) :
    SingleFrame F :=
  ⟨routes.search.localOps certified (frame.code.trans runtime) frame.entered closed calls which,
    routes.search.keys certified (frame.code.trans runtime) frame.entered checked targets which⟩

private theorem nestedWrites {c : Cert} {code : ByteArray}
    (routes : Routes v c) (frame : UsdcRuns codes v fork F)
    (runtime : codes.code v = code) (certified : Cert.check code c = true)
    (which : word F.start.context.calldata ∈ nestedSelectors v) (ids : List Nat)
    (checked : entriesK c.prog c.entries (unknownEntries c ids) nestedKey (fun _ => true) = true)
    (targets : (nestedSelectors v).all
      (fun s => targetOk (unknownEntries c ids) (routes.search.index s) handlerState) = true) :
    NestedWrites F :=
  routes.search.keys certified (frame.code.trans runtime) frame.entered checked targets which

open Blanc.Lift.Usdc.ImplV2 in
theorem v2Single (frame : UsdcRuns codes .v2 fork F)
    (runtime : codes.v2 = Blanc.Lift.Usdc.ImplV2.code)
    (which : word F.start.context.calldata ∈ singleSelectors .v2) :
    SingleFrame F :=
  let ids : List Nat := [5, 28, 44, 45, 74, 77, 78, 88, 93, 116, 132, 133]
  singleFrame v2Routes frame runtime cert_check which ids
    ((List.range cert.prog.length).map fun i => ids.contains i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

open Blanc.Lift.Usdc.ImplV2 in
theorem v2Nested (frame : UsdcRuns codes .v2 fork F)
    (runtime : codes.v2 = Blanc.Lift.Usdc.ImplV2.code)
    (which : word F.start.context.calldata ∈ nestedSelectors .v2) :
    NestedWrites F :=
  let ids : List Nat := [5, 6, 14, 15, 21, 23, 25, 43, 59, 66, 67, 70, 71, 72, 74, 75, 76, 77,
    78, 79, 81, 83, 84, 85, 88, 89, 91, 93, 103, 104, 109, 111, 113, 131,
    147]
  nestedWrites v2Routes frame runtime cert_check which ids
    (by decide +kernel) (by decide +kernel)

open Blanc.Lift.Usdc.ImplV2_1 in
theorem v21Single (frame : UsdcRuns codes .v21 fork F)
    (runtime : codes.v21 = Blanc.Lift.Usdc.ImplV2_1.code)
    (which : word F.start.context.calldata ∈ singleSelectors .v21) :
    SingleFrame F :=
  let ids : List Nat := [6, 30, 46, 47, 54, 73, 75, 76, 86, 91, 115, 130, 131, 138]
  singleFrame v21Routes frame runtime cert_check which ids
    ((List.range cert.prog.length).map fun i => ids.contains i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

open Blanc.Lift.Usdc.ImplV2_1 in
theorem v21Nested (frame : UsdcRuns codes .v21 fork F)
    (runtime : codes.v21 = Blanc.Lift.Usdc.ImplV2_1.code)
    (which : word F.start.context.calldata ∈ nestedSelectors .v21) :
    NestedWrites F :=
  let ids : List Nat := [6, 7, 10, 15, 24, 37, 58, 67, 69, 71, 73, 74, 75, 76, 79, 82, 83, 84,
    86, 87, 89, 91, 97, 101, 109, 122, 142]
  nestedWrites v21Routes frame runtime cert_check which ids
    (by decide +kernel) (by decide +kernel)

open Blanc.Lift.Usdc.Impl in
theorem v22Single (frame : UsdcRuns codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (which : word F.start.context.calldata ∈ singleSelectors .v22) :
    SingleFrame F :=
  let ids : List Nat := [7, 10, 17, 37, 53, 54, 64, 67, 83, 86, 93, 96, 98, 99, 100, 104, 109,
    127, 145, 160, 161, 171, 174]
  singleFrame v22Routes frame runtime cert_check which ids
    ((List.range cert.prog.length).map fun i => ids.contains i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

open Blanc.Lift.Usdc.Impl in
theorem v22Nested (frame : UsdcRuns codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (which : word F.start.context.calldata ∈ nestedSelectors .v22) :
    NestedWrites F :=
  let ids : List Nat := [4, 6, 7, 8, 9, 11, 15, 20, 24, 28, 30, 41, 43, 52, 68, 76, 77, 78, 79,
    80, 81, 83, 84, 87, 88, 89, 90, 93, 94, 95, 96, 97, 98, 99, 100, 106,
    107, 110, 111, 112, 113, 117, 125, 129, 132, 136, 138, 149, 151, 159,
    175]
  nestedWrites v22Routes frame runtime cert_check which ids
    (by decide +kernel) (by decide +kernel)

end Blanc.V4.Usdc
