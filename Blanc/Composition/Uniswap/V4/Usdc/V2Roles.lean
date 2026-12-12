import Blanc.Lift.DispatchKeys
import Blanc.Composition.Uniswap.V4.Usdc.V2Dispatch

/-! # Administrative writes in the FiatToken V2 family

The blacklist moved into balance words in V2.2. Those two selectors
are therefore included only for V2 and V2.1. The master-minter field
shares a word with the initialized byte and is treated separately. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.Lift.Keys Blanc.V4.Headline

/-- The pause flag, owner, pauser, blacklister and rescuer live in scalar
slots. Blacklist, minter flags and quotas use single-level mappings. -/
def roleKey : SVal → Bool
  | .const k => k.toNat < 3 || k.toNat == 14
  | .hash _ (.const b) d => d == 0 && [3, 12, 13].contains b.toNat
  | _ => false

def roleSelectors (v : UsdcVersion) : List U256 :=
  [0x2ab60045, 0x3092afd5, 0x3f4ba83a, 0x4e44d956, 0x554bab3c, 0x8456cb59,
    0xad38bf22, 0xf2fde38b] ++ if v = .v22 then [] else [0x1a895266, 0xf9f92be4]

/-- A role change stays within the frame and writes only to administrative keys. -/
structure RoleFrame (F : Frame.Run.Node) : Prop where
  internal : LocalOps F none
  writes : SpineSStoreP F (Accepted F roleKey)

variable {codes : UsdcCodes} {fork : Fork} {F : Frame.Run.Node}

private theorem roleFrame {v : UsdcVersion} {c : Cert} {code : ByteArray}
    (routes : Routes v c) (frame : UsdcRuns codes v fork F)
    (runtime : codes.code v = code) (certified : Cert.check code c = true)
    (which : word F.start.context.calldata ∈ roleSelectors v)
    (ids : List Nat) (mask : List Bool)
    (closed : entriesOpsOk localStorageOp c.prog mask = true)
    (calls : (roleSelectors v).all (fun s => mask.getD (routes.search.index s) false) = true)
    (checked : entriesK c.prog c.entries (unknownEntries c ids) roleKey (fun _ => true) = true)
    (targets : (roleSelectors v).all
      (fun s => targetOk (unknownEntries c ids) (routes.search.index s) handlerState) = true) :
    RoleFrame F :=
  ⟨routes.search.localOps certified (frame.code.trans runtime) frame.entered closed calls which,
    routes.search.keys certified (frame.code.trans runtime) frame.entered checked targets which⟩

open Blanc.Lift.Usdc.ImplV2 in
/-- FiatTokenV2 role and minter operations. -/
theorem v2Roles (frame : UsdcRuns codes .v2 fork F)
    (runtime : codes.v2 = Blanc.Lift.Usdc.ImplV2.code)
    (which : word F.start.context.calldata ∈ roleSelectors .v2) : RoleFrame F :=
  let ids : List Nat := [10, 11, 24, 40, 41, 42, 49, 54, 55, 58, 65, 100, 101, 112, 128,
    129, 130, 137, 142, 143, 146]
  roleFrame v2Routes frame runtime cert_check which ids
    ((List.range cert.prog.length).map fun i => ids.contains i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

open Blanc.Lift.Usdc.ImplV2_1 in
/-- FiatTokenV2.1 role and minter operations. -/
theorem v21Roles (frame : UsdcRuns codes .v21 fork F)
    (runtime : codes.v21 = Blanc.Lift.Usdc.ImplV2_1.code)
    (which : word F.start.context.calldata ∈ roleSelectors .v21) : RoleFrame F :=
  let ids : List Nat := [11, 12, 27, 35, 41, 44, 45, 55, 57, 59, 68, 98, 99, 112, 120,
    126, 128, 129, 139, 141, 143]
  roleFrame v21Routes frame runtime cert_check which ids
    ((List.range cert.prog.length).map fun i => ids.contains i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

open Blanc.Lift.Usdc.Impl in
/-- FiatTokenV2.2 role and minter operations. -/
theorem v22Roles (frame : UsdcRuns codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (which : word F.start.context.calldata ∈ roleSelectors .v22) : RoleFrame F :=
  let ids : List Nat := [16, 33, 42, 51, 56, 59, 65, 69, 85, 126, 141, 150, 158, 163, 166,
    172, 176]
  roleFrame v22Routes frame runtime cert_check which ids
    ((List.range cert.prog.length).map fun i => ids.contains i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Blanc.V4.Usdc
