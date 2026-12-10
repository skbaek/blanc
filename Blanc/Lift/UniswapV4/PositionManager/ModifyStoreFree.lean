import Blanc.Lift.UniswapV4.PositionManager.CallSites

/-!
# The `modifyLiquidities` frame stores nothing

Goal `blanc-uniswap-line-v1`, row B2f. A frame of the deployed position manager entered at pc `0`
with an empty stack whose selector word is `modifyLiquidities`' (`0xdd46508f`) executes no `SSTORE`,
at any node of its spine, in any run: the actions run in the manager's callback, not in this frame.
The proof is `CallSites.selector_spine` with the scans of `CallSites` (the prologue, the
short-calldata side `shortK`, the arm's closure `armK`), for the property "not an `SSTORE`".
-/

namespace Blanc.Lift.UniswapV4.PositionManager.ModifyStoreFree

open Jaune Blanc.Lift Blanc.Chain CallSites

/-- At `p`: not an `SSTORE`. -/
def noSStoreAt (dec : Nat → Option Op) (p : Nat) : Bool :=
  match dec p with
  | some (.next (.plain .sstore)) => false
  | _ => true

theorem scan28 :
    scanInB (fun p _ => noSStoreAt decT p) armK (treeScan cert.entries 0x28 frame28 tail28) = true := by
  decide +kernel

theorem armK_closed : scanClosedB cert (fun p _ => noSStoreAt decT p) armK = true := by
  decide +kernel

theorem scan0e :
    scanInB (fun p _ => noSStoreAt decT p) shortK (treeScan cert.entries 0x0e [] t_000e_c1) = true := by
  decide +kernel

theorem shortK_closed : scanClosedB cert (fun p _ => noSStoreAt decT p) shortK = true := by
  decide +kernel

/-- **A `modifyLiquidities` frame executes no `SSTORE`**, at any node of its spine, in any run. -/
theorem modify_noSStore {F : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hst : F.start.state.stack = [])
    (hsel : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      modifyLiquiditiesSel) :
    ∀ x ∈ Frame.Run.spine F.run, ¬ IsSStoreNode x := by
  have all : ∀ x ∈ Frame.Run.spine F.run, noSStoreAt decT x.start.pc = true := by
    refine selector_spine (Q := fun p => noSStoreAt decT p = true) (selector := modifyLiquiditiesSel)
      ?_ (fun _ hc hp => short_scan scan0e shortK_closed hc hp)
      (fun _ hc hp _ hs => dispatch_scan check28 scan28 armK_closed hc hp hs) hcode hpc hst hsel
    exact List.all_eq_true.mp (show selectorPrologue.all (noSStoreAt decT) = true by decide +kernel)
  intro x hx store
  have h := all x hx
  have hxc : x.start.context.code = code := (frame_spine_startAt code_startClosed hcode hpc x hx).1
  have op := store.1
  rw [hxc, ← decT_apply] at op
  simp only [noSStoreAt, op] at h
  cases h

end Blanc.Lift.UniswapV4.PositionManager.ModifyStoreFree
