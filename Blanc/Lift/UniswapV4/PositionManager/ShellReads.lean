import Blanc.Lift.UniswapV4.PositionManager.ShellSites

/-!
# Where a `modifyLiquidities` frame can be: never at an action handler's lock read

Goal `blanc-uniswap-line-v1`, row B2e (for B2f's `LockerIsAtHandlerReads`). The nine `TLOAD`
instructions inside the action handlers (`handlerReadPcs`) lie outside the closure of the
`modifyLiquidities` arm (`armK`): that arm calls the manager's `unlock`, and the actions run in the
`unlockCallback` frame the manager calls back, not in this one. So in a frame of the position
manager's code entered at pc `0` with an empty stack and `modifyLiquidities`' selector word, no node
of the spine, in any run, is at one of those program counters. The proof is `arm_tstoreSites`'s:
`CallSites.selector_spine` with one kernel scan of the arm's closure.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.ShellReads

open Jaune Blanc.Lift Blanc.Chain CallSites ShellSites

/-- The program counters of the nine lock reads inside the action handlers. -/
def handlerReadPcs : List Nat :=
  [0x3cf8, 0x3dfb, 0x3e80, 0x3f9a, 0x4171, 0x41e7, 0x4a38, 0x4aa2, 0x4b8d]

/-- At `p`: not one of the handlers' lock reads. -/
def awayFromReads (p : Nat) : Bool := !handlerReadPcs.contains p

private theorem scan28 :
    scanInB (fun p _ => awayFromReads p) armK (treeScan cert.entries 0x28 [.const Arm.modify.selector] tail28) = true := by
  decide +kernel

private theorem closed : scanClosedB cert (fun p _ => awayFromReads p) armK = true := by
  decide +kernel

private theorem shortScan :
    scanInB (fun p _ => awayFromReads p) shortK (treeScan cert.entries 0x0e [] t_000e_c1) = true ∧
      scanClosedB cert (fun p _ => awayFromReads p) shortK = true := by
  constructor <;> decide +kernel

/-- **A `modifyLiquidities` frame never reaches a handler's lock read.** A frame of the position
manager's code entered at pc `0` with an empty stack, whose selector word is `modifyLiquidities`',
is at none of `handlerReadPcs` at any node of its spine, in any run. -/
theorem modify_awayFromReads {F : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hst : F.start.state.stack = [])
    (hsel : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      Arm.modify.selector) :
    ∀ x ∈ Frame.Run.spine F.run, x.start.pc ∉ handlerReadPcs := by
  have all : ∀ x ∈ Frame.Run.spine F.run, awayFromReads x.start.pc = true := by
    refine selector_spine (Q := fun p => awayFromReads p = true)
      (selector := Arm.modify.selector) ?_ ?_ ?_ hcode hpc hst hsel
    · exact List.all_eq_true.mp (show selectorPrologue.all awayFromReads = true by decide +kernel)
    · intro nd hc hp x hx
      exact short_scan shortScan.1 shortScan.2 hc hp x hx
    · intro nd hc hp _ hs
      exact dispatch_scan (show checkNode code cert.entries 0 0x28 [.const Arm.modify.selector] tail28 = true from CallSites.check28) scan28 closed hc hp hs
  intro x hx hmem
  have h := all x hx
  have hc : handlerReadPcs.contains x.start.pc = true := List.contains_iff_mem.mpr hmem
  simp only [awayFromReads, hc, Bool.not_true, Bool.false_eq_true] at h

end Blanc.Lift.UniswapV4.PositionManager.ShellReads
