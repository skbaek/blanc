import Blanc.Lift.Store
import Blanc.Lift.UniswapV4.PositionManager.CallSites

/-!
# The `modifyLiquidities` frame stores nothing

Goal `blanc-uniswap-line-v1`, route Y's request-shell carry (brief `v4-mac-mintcarry13-20261212`).
A frame of the position manager's code entered at pc `0` with an empty stack, whose selector word
is `modifyLiquidities`' (`0xdd46508f`), runs no `SSTORE`, in every run: its lock is transient
(`TSTORE`), and the rest is the manager's `unlock` call. The proof is `modifyLiquidities_unlockOnly`'s
dispatch-arm argument (`selector_spine`, `dispatch_scan`, `short_scan`) with the instruction
property "no `SSTORE`" over the same closed entry lists (`armK`, `shortK`), checked by kernel
evaluation.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.CallSites

open Jaune Blanc.Lift Blanc.Chain

/-- No `SSTORE` at `p`. -/
def noStoreAt (dec : Nat → Option Op) (p : Nat) : Bool :=
  match dec p with
  | some (.next (.plain .sstore)) => false
  | _ => true

theorem scan28_noStore :
    scanInB (fun p _ => noStoreAt decT p) armK (treeScan cert.entries 0x28 frame28 tail28) = true := by
  decide +kernel

theorem armK_closed_noStore : scanClosedB cert (fun p _ => noStoreAt decT p) armK = true := by
  decide +kernel

theorem scan0e_noStore :
    scanInB (fun p _ => noStoreAt decT p) shortK (treeScan cert.entries 0x0e [] t_000e_c1) = true := by
  decide +kernel

theorem shortK_closed_noStore : scanClosedB cert (fun p _ => noStoreAt decT p) shortK = true := by
  decide +kernel

/-- **The `modifyLiquidities` frame runs no `SSTORE`**: every node of the spine of a frame of the
position manager's code entered at pc `0` with an empty stack, whose selector word is
`modifyLiquidities`', is at an instruction that is no `SSTORE`, in every run. -/
theorem modifyLiquidities_noStore {F : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hst : F.start.state.stack = [])
    (hsel : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      modifyLiquiditiesSel) :
    ∀ x ∈ Frame.Run.spine F.run, ¬ IsSStoreNode x := by
  have scan : ∀ x ∈ Frame.Run.spine F.run, noStoreAt decT x.start.pc = true := by
    apply selector_spine (Q := fun p => noStoreAt decT p = true) (selector := modifyLiquiditiesSel) _
      (fun _ hc hp => short_scan scan0e_noStore shortK_closed_noStore hc hp)
      (fun _ hc hp _ hs => dispatch_scan check28 scan28_noStore armK_closed_noStore hc hp hs)
      hcode hpc hst hsel
    exact List.all_eq_true.mp (show selectorPrologue.all (noStoreAt decT) = true by decide +kernel)
  rintro x hx ⟨hop, -⟩
  have hxc : x.start.context.code = code := (frame_spine_startAt code_startClosed hcode hpc x hx).1
  have h := scan x hx
  rw [hxc] at hop
  unfold noStoreAt at h
  rw [decT_apply, hop] at h
  exact Bool.noConfusion h

end Blanc.Lift.UniswapV4.PositionManager.CallSites
