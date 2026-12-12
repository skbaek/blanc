import Blanc.Composition.Uniswap.V4.Usdc.V2Initialized
import Blanc.Composition.Uniswap.V4.Usdc.V2MasterMinter
import Blanc.Composition.Uniswap.V4.Usdc.V2Rescue
import Blanc.Composition.Uniswap.V4.Usdc.V2RoleFrame

/-! # USDC V2-family dispatch outside the ledger and version upgrade handlers -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline

/-- Transfers, supply, approvals, signatures, later initializers, and the
packed blacklist are checked separately. -/
def v2BookSelectors : UsdcVersion → List U256
  | .v1 => []
  | .v2 => [0x095ea7b3, 0x23b872dd, 0x39509351, 0x40c10f19, 0x42966c68, 0x5a049a70, 0xa457c2d7,
      0xa9059cbb, 0xb0086095, 0xc237108f, 0xd505accf, 0xd608ea64, 0xe1560fd3, 0xe3ee160e]
  | .v21 => [0x095ea7b3, 0x23b872dd, 0x2fc81e09, 0x39509351, 0x40c10f19, 0x42966c68, 0x5a049a70,
      0xa457c2d7, 0xa9059cbb, 0xd505accf, 0xd608ea64, 0xe3ee160e, 0xef55bec6]
  | .v22 => [0x095ea7b3, 0x1a895266, 0x23b872dd, 0x2fc81e09, 0x39509351, 0x40c10f19, 0x42966c68,
      0x430239b4, 0x5a049a70, 0x88b7ab63, 0x9fd5a6cf, 0xa457c2d7, 0xa9059cbb, 0xb7b72899,
      0xcf092995, 0xd505accf, 0xd608ea64, 0xe3ee160e, 0xef55bec6, 0xf9f92be4]

variable {F : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork} {v : UsdcVersion}

/-- A frame either preserves the ledger directly, or calls out from the
store-free rescue path. In the latter case the caller must account for children. -/
def OutsideBook (F : Frame.Run.Node) : Prop :=
  AdminResult F ∨ (word F.start.context.calldata = 0xb2118a8d ∧ SpineSStoreP F (fun _ => False))

theorem OutsideBook.kinds (h : OutsideBook F) : SpineSStoreP F (UsdcStoreKind F) := by
  rcases h with admin | ⟨_, quiet⟩
  · exact admin.kinds
  · exact fun x mem st => (quiet x mem st).elim

private theorem direct (ops : LocalOps F none) (free : SpineSStoreP F (fun _ => False)) :
    OutsideBook F :=
  .inl ⟨fun x mem st => (free x mem st).elim, ops, fun x mem st => (free x mem st).elim⟩

private theorem outside {c : Cert} {code : ByteArray} (routes : Routes v c)
    (frame : UsdcRuns codes v fork F) (runtime : codes.code v = code)
    (certified : Cert.check code c = true)
    (other : word F.start.context.calldata ∉ v2BookSelectors v)
    (covers : routes.active.all (fun s =>
      (roleSelectors v ++ [0xaa20e1e4, 0x3357162b, 0xb2118a8d] ++ v2BookSelectors v).contains s) = true)
    (roles : word F.start.context.calldata ∈ roleSelectors v → RoleFrame F)
    (minter : word F.start.context.calldata = 0xaa20e1e4 → AdminResult F)
    (first : word F.start.context.calldata = 0x3357162b →
      LocalOps F none ∧ SpineSStoreP F (fun _ => False))
    (rescue : word F.start.context.calldata = 0xb2118a8d → SpineSStoreP F (fun _ => False)) :
    OutsideBook F := by
  by_cases active : word F.start.context.calldata ∈ routes.active
  · have sel := List.contains_iff_mem.mp (List.all_eq_true.mp covers _ active)
    have branch := (List.mem_append.mp sel).resolve_right other
    rcases List.mem_append.mp branch with role | special
    · exact .inl ⟨(roles role).kinds frame, (roles role).admin frame⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at special
    rcases special with m | i | r
    · exact .inl (minter m)
    · exact direct (first i).1 (first i).2
    · exact .inr ⟨r, rescue r⟩
  · have free := routes.passive frame runtime certified active
    exact direct (LocalOps.of_quiet free) free.noStore

theorem v2OutsideBook (frame : UsdcRuns codes .v2 fork F)
    (runtime : codes.v2 = Blanc.Lift.Usdc.ImplV2.code)
    (formed : UsdcFrameWellFormed F.start.state.world)
    (other : word F.start.context.calldata ∉ v2BookSelectors .v2) : OutsideBook F :=
  outside v2Routes frame runtime Blanc.Lift.Usdc.ImplV2.cert_check other (by decide +kernel)
    (v2Roles frame runtime) (v2Minter frame runtime) (v2Initialized frame runtime formed)
    (v2Rescue_noStores frame runtime)

theorem v21OutsideBook (frame : UsdcRuns codes .v21 fork F)
    (runtime : codes.v21 = Blanc.Lift.Usdc.ImplV2_1.code)
    (formed : UsdcFrameWellFormed F.start.state.world)
    (other : word F.start.context.calldata ∉ v2BookSelectors .v21) : OutsideBook F :=
  outside v21Routes frame runtime Blanc.Lift.Usdc.ImplV2_1.cert_check other (by decide +kernel)
    (v21Roles frame runtime) (v21Minter frame runtime) (v21Initialized frame runtime formed)
    (v21Rescue_noStores frame runtime)

theorem v22OutsideBook_of_flag (frame : UsdcRuns codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (flag : sload usdc F.start.state.world 8 / 2 ^ 160 % 2 ^ 8 ≠ 0)
    (other : word F.start.context.calldata ∉ v2BookSelectors .v22) : OutsideBook F :=
  outside v22Routes frame runtime Blanc.Lift.Usdc.Impl.cert_check other (by decide +kernel)
    (v22Roles frame runtime) (v22Minter frame runtime) (v22Initialized_of_flag frame runtime flag)
    (v22Rescue_noStores frame runtime)

theorem v22OutsideBook (frame : UsdcRuns codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (formed : UsdcFrameWellFormed F.start.state.world)
    (other : word F.start.context.calldata ∉ v2BookSelectors .v22) : OutsideBook F :=
  v22OutsideBook_of_flag frame runtime formed.1 other

end Blanc.V4.Usdc
