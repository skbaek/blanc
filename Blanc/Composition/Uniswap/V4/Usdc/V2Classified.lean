import Blanc.Composition.Uniswap.V4.Usdc.V2StoreDispatch
import Blanc.Composition.Uniswap.V4.Usdc.V2StringGuards

/-! # All selectors of the three V2 implementations preserve the proxy fields

The dispatcher and the ABI decoder cover prefix runs, including paths
that fail or stop during storage assignment. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline
open Blanc.Lift.SolcStringDecode Upgrade

variable {F : Frame.Run.Node} {c : Cert} {codes : UsdcCodes} {fork : Fork} {v : UsdcVersion}

structure StringFrame (F : Frame.Run.Node) : Prop where
  ops : LocalOps F none
  writes : SpineSStoreP F (Classified F)

theorem StringFrame.kinds (h : StringFrame F) : SpineSStoreP F (UsdcStoreKind F) :=
  fun x mem store => (h.writes x mem store).1

private theorem nameStores {code : ByteArray} {mask : List Bool} {g : SFunc}
    (routes : Routes v c) (frame : UsdcRuns codes v fork F)
    (runtime : codes.code v = code) (certified : Cert.check code c = true)
    (selector : word F.start.context.calldata = 0xd608ea64)
    (w : Wrapper) (lookup : c.prog[routes.search.index 0xd608ea64]? = some (one w))
    (quiet : entriesNoSStore c.prog mask = true)
    (found : c.prog[w.index]? = some g) (body : Guarded F c g 1) :
    SpineSStoreP F (Classified F) := by
  suffices h : Region F F none from
    (h fun _ eq => by cases Option.some.inj eq; exact List.suffix_rfl).done
  refine routes.enter frame runtime certified selector lookup (fun _ h _ => StoresToReturn.halt h) ?_
  intro _ run _ _ _ _
  exact oneStores quiet found body run

open Blanc.Lift.Usdc.Impl in
private theorem symbolStores (frame : UsdcRuns codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : word F.start.context.calldata = 0x430239b4) :
    SpineSStoreP F (Classified F) := by
  let w : Wrapper := ⟨(0x04, 0x89), (0x08, 0x67), ⟨(0x08, 0x82), (0x08, 0x94), (0x08, 0xb6)⟩,
    (0x25, 0x38), 55⟩
  let t : SolcStringDecode.Dynamic := ⟨(0x08, 0xd4), (0x08, 0xe6), (0x09, 0x08)⟩
  suffices h : Region F F none from
    (h fun _ eq => by cases Option.some.inj eq; exact List.suffix_rfl).done
  refine v22Routes.enter (target := two w t) frame runtime cert_check selector rfl
    (fun _ h _ => StoresToReturn.halt h) ?_
  intro _ run _ _ _ _
  exact twoStores (w := w) (t := t) symbolV22.quiet (by rfl) (v22SymbolBody frame.runsAs selector) run

theorem v22SymbolStores (frame : UsdcRuns codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : word F.start.context.calldata = 0x430239b4) :
    SpineSStoreP F (UsdcStoreKind F) := by
  exact fun x mem st => (symbolStores frame runtime selector x mem st).1

open Blanc.Lift.Usdc.ImplV2 in
theorem v2Strings (frame : UsdcRuns codes .v2 fork F)
    (runtime : codes.v2 = Blanc.Lift.Usdc.ImplV2.code)
    (init : word F.start.context.calldata ∈ stringSelectors .v2) : StringFrame F := by
  let ids : List Nat := [8, 18, 64, 68, 69, 82, 86, 106]
  refine ⟨v2Routes.search.localOps (mask := (List.range cert.prog.length).map fun i => ids.contains i)
    cert_check (frame.code.trans runtime) frame.entered (by decide +kernel) (by decide +kernel) init, ?_⟩
  have name : word F.start.context.calldata = 0xd608ea64 :=
    List.mem_singleton.mp init
  exact nameStores v2Routes frame runtime cert_check name
    ⟨(0x04, 0x70), (0x0c, 0x3a), ⟨(0x0c, 0x55), (0x0c, 0x67), (0x0c, 0x89)⟩,
      (0x35, 0xf6), 18⟩ rfl nameV2.quiet (by rfl) (v2NameBody frame.runsAs)

open Blanc.Lift.Usdc.ImplV2 in
theorem v2_classified (runtime : codes.v2 = Blanc.Lift.Usdc.ImplV2.code) :
    UsdcStoresClassified codes .v2 := by
  intro fork F _ frame formed _
  by_cases init : word F.start.context.calldata ∈ stringSelectors .v2
  · exact (v2Strings frame runtime init).kinds
  · exact (v2Handler frame runtime formed).kinds frame init

open Blanc.Lift.Usdc.ImplV2_1 in
theorem v21Strings (frame : UsdcRuns codes .v21 fork F)
    (runtime : codes.v21 = Blanc.Lift.Usdc.ImplV2_1.code)
    (init : word F.start.context.calldata ∈ stringSelectors .v21) : StringFrame F := by
  let ids : List Nat := [5, 9, 19, 64, 65, 66, 80, 81, 104]
  refine ⟨v21Routes.search.localOps (mask := (List.range cert.prog.length).map fun i => ids.contains i)
    cert_check (frame.code.trans runtime) frame.entered (by decide +kernel) (by decide +kernel) init, ?_⟩
  have name : word F.start.context.calldata = 0xd608ea64 :=
    List.mem_singleton.mp init
  exact nameStores v21Routes frame runtime cert_check name
    ⟨(0x04, 0x52), (0x0b, 0x77), ⟨(0x0b, 0x92), (0x0b, 0xa4), (0x0b, 0xc6)⟩,
      (0x32, 0x38), 19⟩ rfl nameV21.quiet (by rfl) (v21NameBody frame.runsAs)

open Blanc.Lift.Usdc.ImplV2_1 in
theorem v21_classified (runtime : codes.v21 = Blanc.Lift.Usdc.ImplV2_1.code) :
    UsdcStoresClassified codes .v21 := by
  intro fork F _ frame formed _
  by_cases init : word F.start.context.calldata ∈ stringSelectors .v21
  · exact (v21Strings frame runtime init).kinds
  · exact (v21Handler frame runtime formed).kinds frame init

open Blanc.Lift.Usdc.Impl in
theorem v22Strings (frame : UsdcRuns codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (init : word F.start.context.calldata ∈ stringSelectors .v22) : StringFrame F := by
  let ids : List Nat := [5, 10, 14, 25, 55, 74, 75, 77, 82, 86, 96, 101, 105, 108, 109, 133, 162]
  refine ⟨v22Routes.search.localOps (mask := (List.range cert.prog.length).map fun i => ids.contains i)
    cert_check (frame.code.trans runtime) frame.entered (by decide +kernel) (by decide +kernel) init, ?_⟩
  change word F.start.context.calldata ∈ [0xd608ea64, 0x430239b4] at init
  rcases List.mem_cons.mp init with name | symbol
  case inr => exact symbolStores frame runtime (List.mem_singleton.mp symbol)
  exact nameStores v22Routes frame runtime cert_check name
    ⟨(0x04, 0x89), (0x0f, 0xd8), ⟨(0x0f, 0xf3), (0x10, 0x05), (0x10, 0x27)⟩,
      (0x37, 0x44), 25⟩ rfl nameV22.quiet (by rfl) (v22NameBody frame.runsAs)

open Blanc.Lift.Usdc.Impl in
theorem v22_classified (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code) :
    UsdcStoresClassified codes .v22 := by
  intro fork F _ frame formed _
  by_cases init : word F.start.context.calldata ∈ stringSelectors .v22
  · exact (v22Strings frame runtime init).kinds
  · exact (v22Handler frame runtime formed).kinds frame init

/-- Every implementation in the V2 family leaves the two proxy words
untouched and preserves well-formedness one storage step at a time. -/
theorem v2ProxyFields
    (two : codes.v2 = Blanc.Lift.Usdc.ImplV2.code)
    (twoOne : codes.v21 = Blanc.Lift.Usdc.ImplV2_1.code)
    (twoTwo : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (later : v ≠ .v1) : UsdcSlotsUntouched codes v ∧ UsdcStoresKeepWellFormed codes v := by
  cases v with
  | v1 => exact (later rfl).elim
  | v2 => exact (v2_classified two).proxy
  | v21 => exact (v21_classified twoOne).proxy
  | v22 => exact (v22_classified twoTwo).proxy

end Blanc.V4.Usdc
