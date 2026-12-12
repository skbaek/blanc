import Blanc.Lift.PackedAddress
import Blanc.Lift.PrefixShuffle
import Blanc.Composition.Uniswap.V4.Usdc.SlotEight
import Blanc.Composition.Uniswap.V4.Usdc.V2Roles

/-! # Updating the master minter preserves the initialization byte

All three implementations use the same store block. The wrappers, revert
blocks and call destinations are checked separately against each certificate. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline
open Blanc.Lift.Usdc.ImplV2 (t_2e2c_c29)

variable {c : Cert} {F x : Frame.Run.Node} {fork : Fork} {codes : UsdcCodes}

private theorem minterBlock {mask : List Bool} {e : Option Frame.Run.Node}
    (checked : entriesNoSStore c.prog mask = true)
    (hs : SFunc.RunPrefix c x t_2e2c_c29 e) : StoresToReturn minterStore x e := by
  have hc : x.start.context = x.start.context := rfl
  have hst : x.start.state.stack = x.start.state.stack := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_2e2c_c29 at hs
  cases e
  all_goals
    iterate 7 step_spine
    refine cpsPre_dupInput hs hc hst hm hw ?_
    intro nx value hs hc hst hm hw
    step_spine_all
    refine StoresToReturn.storeQuietTail checked hs rfl ?_
    unfold minterStore SStoreKey SStoreVal sload
    simp only [hst, List.set, List.headD_cons, List.tail_cons, hc, hw]
    constructor
    · rfl
    exact WordBits.U256.maskedAddress_high
      ((x.start.state.world.state.get x.start.context.recipient).storage.get (Nat.toU256 8)) value

/-- Classification, local ledger preservation and unchanged allowances use
the same storage walk. -/
structure AdminResult (F : Frame.Run.Node) : Prop where
  kinds : SpineSStoreP F (UsdcStoreKind F)
  admin : AdminFrame F

private theorem minterFrame {v : UsdcVersion} {code : ByteArray} {wrapper body : SFunc}
    {j : Nat} (routes : Routes v c) (frame : UsdcRuns codes v fork F)
    (runtime : codes.code v = code) (certified : Cert.check code c = true)
    (selector : word F.start.context.calldata = 0xaa20e1e4)
    (lookup : c.prog[routes.search.index 0xaa20e1e4]? = some wrapper)
    (found : c.prog[j]? = some body) (mask : List Bool)
    (localCheck : entriesOpsOk localStorageOp c.prog mask = true)
    (localTarget : mask.getD (routes.search.index 0xaa20e1e4) false = true)
    (clear : entriesNoSStore c.prog (List.replicate c.prog.length false) = true)
    (outer : wrapper.storeSuffix (List.replicate c.prog.length false) 18 =
      some (.callNext j (.dest (.last .stop))))
    (inner : body.storeSuffix (List.replicate c.prog.length false) 15 = some t_2e2c_c29) :
    AdminResult F ∧ SpineSStoreP F minterStore := by
  have ops := routes.search.localOps (sels := [0xaa20e1e4]) certified
    (frame.code.trans runtime) frame.entered localCheck
    (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact localTarget)
    (List.mem_singleton.mpr selector)
  have stores : SpineSStoreP F minterStore := by
    apply StoresToReturn.done
    refine routes.enter frame runtime certified selector lookup (fun _ h => StoresToReturn.halt h) ?_
    intro x run _ _ _ _
    refine StoresToReturn.suffix clear 18 run outer ?_
    intro y call
    refine StoresToReturn.callNext found call ?_ (fun _ h => StoresToReturn.quiet clear h rfl)
    intro z e sub
    refine StoresToReturn.suffix clear 15 sub inner ?_
    exact fun _ h => minterBlock clear h
  obtain ⟨kinds, writes⟩ := minterStore_classified frame stores
  exact ⟨⟨kinds, ops, fun x mem st => .inl (writes x mem st)⟩, stores⟩

open Blanc.Lift.Usdc.ImplV2 in
theorem v2Minter (frame : UsdcRuns codes .v2 fork F)
    (runtime : codes.v2 = Blanc.Lift.Usdc.ImplV2.code)
    (selector : word F.start.context.calldata = 0xaa20e1e4) : AdminResult F :=
  (minterFrame (wrapper := t_0a02_c117) (j := 29) (body := t_2d3a_c29)
    v2Routes frame runtime cert_check selector rfl rfl
    ((List.range cert.prog.length).map fun i => [29, 117].contains i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl).1

open Blanc.Lift.Usdc.ImplV2_1 in
theorem v21Minter (frame : UsdcRuns codes .v21 fork F)
    (runtime : codes.v21 = Blanc.Lift.Usdc.ImplV2_1.code)
    (selector : word F.start.context.calldata = 0xaa20e1e4) : AdminResult F :=
  (minterFrame (wrapper := t_0a1f_c110) (j := 25) (body := t_2ce7_c25)
    v21Routes frame runtime cert_check selector rfl rfl
    ((List.range cert.prog.length).map fun i => [25, 110].contains i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl).1

open Blanc.Lift.Usdc.Impl in
theorem v22MinterStores (frame : UsdcRuns codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : word F.start.context.calldata = 0xaa20e1e4) :
    AdminResult F ∧ SpineSStoreP F minterStore :=
  minterFrame (wrapper := t_0cd4_c139) (j := 31) (body := t_3109_c31)
    v22Routes frame runtime cert_check selector rfl rfl
    ((List.range cert.prog.length).map fun i => [31, 139].contains i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl

open Blanc.Lift.Usdc.Impl in
theorem v22Minter (frame : UsdcRuns codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : word F.start.context.calldata = 0xaa20e1e4) : AdminResult F :=
  (v22MinterStores frame runtime selector).1

end Blanc.V4.Usdc
