import Blanc.Uniswap.V4.Usdc.PackedCountCheck
import Blanc.Composition.Uniswap.V4.Usdc.RuntimeFacts
import Blanc.Composition.Uniswap.V4.Usdc.V2ApprovalKeys
import Blanc.Composition.Uniswap.V4.Usdc.V2AuthorizationKeys

/-! Bounds on successful persistent stores in the full spines of committed USDC V2.2 frames. -/

namespace Blanc.V4.Usdc.Packed

open Jaune Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.Lift.Usdc.Impl

private theorem isSStore_false_of_op {n : Frame.Run.Node} {op : Op}
    (atOp : n.start.getOp = some op) (noStore : op ≠ .next (.plain .sstore)) :
    isSStore n = false :=
  Bool.eq_false_iff.mpr fun seen => noStore (Option.some.inj (atOp.symm.trans (isSStore_iff.mp seen).1))

private theorem markStore {n : Frame.Run.Node} {op : NextOp} {tail : SFunc}
    {ending : Option Frame.Run.Node} (seen : isSStore n = true)
    (run : SFunc.RunSpine cert n (.next op tail) ending) : nextOpIsSStore op = true := by
  cases run with
  | next atOp _ _ _ _ =>
    cases Op.next.inj (Option.some.inj (atOp.symm.trans (isSStore_iff.mp seen).1))
    rfl

private theorem selectedStoreCount {F : Frame.Run.Node} {fork : Fork} {sel : U256} {k : Nat}
    (frame : UsdcFrame mainnetCodes .v22 fork F) (selector : word F.start.context.calldata = sel)
    (budget : storeCountBudget (v22Routes.search.index sel) = some k) :
    (Frame.Run.spine F.run).countP isSStore ≤ k := by
  let R : Frame.Run.Node → Option Frame.Run.Node → Prop := fun n _ =>
    Frame.rawFinished n.exit = true → (Frame.Run.spine n.run).countP isSStore ≤ k
  let _ : SpineStep R := ⟨by
    intro n u op ending atOp _ noStore next after finished
    rw [spine_of_parentNext_some next, List.countP_cons, isSStore_false_of_op atOp noStore]
    simpa only [Bool.false_eq_true, ite_false, Nat.add_zero] using
      after (by rw [(parentNext_context next).2]; exact finished)⟩
  let _ : SpineCut R := ⟨by
    intro n op atOp _ noStore terminal _
    rw [spine_of_parentNext_none terminal]
    simp only [List.countP_singleton, isSStore_false_of_op atOp noStore, Bool.false_eq_true,
      ite_false, Nat.zero_le]⟩
  have route : R F none := by
    refine v22Routes.search.run cert_check frame.code frame.entered selector ?_ ?_
    · intro n run finished
      exact Nat.le_trans ((run.toSpine_of_rawFinished finished).count_stores_le_of_stop
        storeCountChecked (fun _ h => (isSStore_iff.mp h).1) (fun h _ step => markStore h step)
        (k := 0) rfl) (Nat.zero_le k)
    · intro f n loaded run _ _ _ _ finished
      obtain ⟨j, bound, le⟩ := storeCountChecked _ _ budget f loaded
      exact Nat.le_trans ((run.toSpine_of_rawFinished finished).count_stores_le_of_stop
        storeCountChecked (fun _ h => (isSStore_iff.mp h).1) (fun h _ step => markStore h step) bound) le
  exact route frame.committed

variable {F : Frame.Run.Node} {fork : Fork}

/-- The direct transfer handler stores at most two times. -/
theorem transferStoreCount (frame : UsdcFrame mainnetCodes .v22 fork F)
    (selector : word F.start.context.calldata = 0xa9059cbb) :
    (Frame.Run.spine F.run).countP isSStore ≤ 2 :=
  selectedStoreCount frame selector (by decide +kernel)

/-- The delegated transfer handler stores at most three times. -/
theorem transferFromStoreCount (frame : UsdcFrame mainnetCodes .v22 fork F)
    (selector : word F.start.context.calldata = 0x23b872dd) :
    (Frame.Run.spine F.run).countP isSStore ≤ 3 :=
  selectedStoreCount frame selector (by decide +kernel)

/-- Each signed payment handler stores at most three times. -/
theorem payStoreCount (frame : UsdcFrame mainnetCodes .v22 fork F)
    (which : word F.start.context.calldata ∈ Authorization.selectors .v22 .pay) :
    (Frame.Run.spine F.run).countP isSStore ≤ 3 := by
  simp only [Authorization.selectors, List.mem_cons, List.not_mem_nil, or_false] at which
  rcases which with h | h | h | h <;> exact selectedStoreCount frame h (by decide +kernel)

/-- The burn handler stores at most two times. -/
theorem burnStoreCount (frame : UsdcFrame mainnetCodes .v22 fork F)
    (selector : word F.start.context.calldata = 0x42966c68) :
    (Frame.Run.spine F.run).countP isSStore ≤ 2 :=
  selectedStoreCount frame selector (by decide +kernel)

/-- The mint handler stores at most three times. -/
theorem mintStoreCount (frame : UsdcFrame mainnetCodes .v22 fork F)
    (selector : word F.start.context.calldata = 0x40c10f19) :
    (Frame.Run.spine F.run).countP isSStore ≤ 3 :=
  selectedStoreCount frame selector (by decide +kernel)

/-- Either blacklist flag handler stores at most once. -/
theorem flagStoreCount (frame : UsdcFrame mainnetCodes .v22 fork F)
    (which : word F.start.context.calldata = 0xf9f92be4 ∨ word F.start.context.calldata = 0x1a895266) :
    (Frame.Run.spine F.run).countP isSStore ≤ 1 := by
  rcases which with h | h <;> exact selectedStoreCount frame h (by decide +kernel)

/-- Either V2.2 permit handler stores at most two times. -/
theorem permitStoreCount (frame : UsdcFrame mainnetCodes .v22 fork F)
    (which : word F.start.context.calldata ∈ Authorization.selectors .v22 .grant) :
    (Frame.Run.spine F.run).countP isSStore ≤ 2 := by
  simp only [Authorization.selectors, List.mem_cons, List.not_mem_nil, or_false] at which
  rcases which with h | h <;> exact selectedStoreCount frame h (by decide +kernel)

/-- Each direct approval handler stores at most once. -/
theorem approvalStoreCount (frame : UsdcFrame mainnetCodes .v22 fork F)
    (which : word F.start.context.calldata ∈ directApprovalSelectors) :
    (Frame.Run.spine F.run).countP isSStore ≤ 1 := by
  simp only [directApprovalSelectors, List.mem_cons, List.not_mem_nil, or_false] at which
  rcases which with h | h | h <;> exact selectedStoreCount frame h (by decide +kernel)

end Blanc.V4.Usdc.Packed
