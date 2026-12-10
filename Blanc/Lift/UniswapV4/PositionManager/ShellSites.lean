import Blanc.Lift.UniswapV4.PositionManager.CallSites

/-!
# The request entries' lock writes: where each arm can execute `TSTORE`

Goal `blanc-uniswap-line-v1`, row B2e. The deployed position manager has four `TSTORE`
instructions, all of the lock word: `0x157a` (`isNotLocked` takes the lock for the sender in
`modifyLiquiditiesWithoutUnlock`), `0x15a2` (it clears the lock there), `0x2146` (takes it in
`modifyLiquidities`) and `0x3769` (the clearing helper `modifyLiquidities` calls after `unlock`).

For a frame entered at pc `0` with an empty stack whose selector word is one of the three request
entries', every node of its spine, in every run (finished, reverted, halted or faulted), executes
`TSTORE` only at that arm's sites: none for `unlockCallback`, `0x157a`/`0x15a2` for
`modifyLiquiditiesWithoutUnlock`, `0x2146`/`0x3769` for `modifyLiquidities`. The proof is
`CallSites.selector_spine`: the prologue and the short-calldata arm by hand and by scan, the
selected arm by one kernel scan of its closure (`armClosure`), as `CallSites` does for the
message sites of `modifyLiquidities`.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.ShellSites

open Jaune Blanc.Lift Blanc.Chain CallSites

/-- The three request arms. -/
inductive Arm
  | withoutUnlock
  | callback
  | modify
deriving DecidableEq

/-- The arm's selector, as the dispatcher compares it. -/
def Arm.selector : Arm → U256
  | .withoutUnlock => Bytes.toU256 [0x4a, 0xfe, 0x39, 0x3c]
  | .callback => Bytes.toU256 [0x91, 0xdd, 0x73, 0x46]
  | .modify => Bytes.toU256 [0xdd, 0x46, 0x50, 0x8f]

/-- The program counters at which the arm may execute `TSTORE`. -/
def Arm.tstoreSites : Arm → List Nat
  | .withoutUnlock => [0x157a, 0x15a2]
  | .callback => []
  | .modify => [0x2146, 0x3769]

/-- The certificate entries the arm's decided dispatch reaches, closed under the scan. -/
def Arm.closure : Arm → List Nat
  | .withoutUnlock =>
    [2, 6, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54,
     55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 90, 116, 118, 137, 138,
     139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 155, 157, 160, 161, 166,
     167, 168, 170, 176, 177, 184, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 226,
     227, 228, 229, 230, 231, 233, 239, 240, 243, 248, 249, 252, 253, 254, 255, 258, 259, 260, 261,
     262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280,
     281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 293, 294, 295, 296, 297, 298, 299, 300, 301,
     302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320,
     321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 349]
  | .callback =>
    [2, 6, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54,
     55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 99, 114, 116, 118, 137,
     138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 155, 157, 160, 161,
     166, 167, 168, 170, 177, 180, 181, 184, 200, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218,
     219, 220, 226, 227, 228, 229, 230, 231, 233, 239, 240, 243, 248, 249, 252, 253, 254, 255, 258,
     259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277,
     278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 293, 294, 295, 296, 297, 298,
     299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317,
     318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 358]
  | .modify => armK

/-- At `p`: a `TSTORE` only at one of `sites`. -/
def tstoreOnlyAt (dec : Nat → Option Op) (sites : List Nat) (p : Nat) : Bool :=
  match dec p with
  | some (.next (.plain .tstore)) => sites.contains p
  | _ => true

private theorem check28 (arm : Arm) :
    checkNode code cert.entries 0 0x28 [.const arm.selector] tail28 = true := by
  cases arm
  · exact checkNode_of_fast codeTrie (by decide +kernel)
  · exact checkNode_of_fast codeTrie (by decide +kernel)
  · exact CallSites.check28

private theorem scan28 (arm : Arm) :
    scanInB (fun p _ => tstoreOnlyAt decT arm.tstoreSites p) arm.closure
      (treeScan cert.entries 0x28 [.const arm.selector] tail28) = true := by
  cases arm <;> decide +kernel

private theorem closedWithoutUnlock :
    scanClosedB cert (fun p _ => tstoreOnlyAt decT Arm.withoutUnlock.tstoreSites p)
      Arm.withoutUnlock.closure = true := by
  decide +kernel

private theorem closedCallback :
    scanClosedB cert (fun p _ => tstoreOnlyAt decT Arm.callback.tstoreSites p)
      Arm.callback.closure = true := by
  decide +kernel

private theorem closedModify :
    scanClosedB cert (fun p _ => tstoreOnlyAt decT Arm.modify.tstoreSites p)
      Arm.modify.closure = true := by
  decide +kernel

private theorem closed (arm : Arm) :
    scanClosedB cert (fun p _ => tstoreOnlyAt decT arm.tstoreSites p) arm.closure = true := by
  cases arm
  · exact closedWithoutUnlock
  · exact closedCallback
  · exact closedModify

private theorem shortScan :
    scanInB (fun p _ => tstoreOnlyAt decT [] p) shortK (treeScan cert.entries 0x0e [] t_000e_c1) = true ∧
      scanClosedB cert (fun p _ => tstoreOnlyAt decT [] p) shortK = true := by
  constructor <;> decide +kernel

private theorem tstoreOnlyAt_nil_mono {sites : List Nat} {p : Nat}
    (h : tstoreOnlyAt decT [] p = true) : tstoreOnlyAt decT sites p = true := by
  unfold tstoreOnlyAt at h ⊢
  revert h
  split <;> intro h
  · simp only [List.contains_nil, Bool.false_eq_true] at h
  · rfl

/-- **The arm's lock writes.** A frame of the position manager's code entered at pc `0` with an
empty stack, whose selector word is the arm's, executes `TSTORE` only at the arm's sites, at every
node of its spine, in every run. -/
theorem arm_tstoreSites (arm : Arm) {F : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hst : F.start.state.stack = [])
    (hsel : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      arm.selector) :
    ∀ x ∈ Frame.Run.spine F.run, x.start.context.code.getOp x.start.pc = some (.next (.plain .tstore)) →
      x.start.pc ∈ arm.tstoreSites := by
  have all : ∀ x ∈ Frame.Run.spine F.run, tstoreOnlyAt decT arm.tstoreSites x.start.pc = true := by
    refine selector_spine (Q := fun p => tstoreOnlyAt decT arm.tstoreSites p = true)
      (selector := arm.selector) ?_ ?_ ?_ hcode hpc hst hsel
    · exact List.all_eq_true.mp
        (show selectorPrologue.all (tstoreOnlyAt decT arm.tstoreSites) = true by cases arm <;> decide +kernel)
    · intro nd hc hp x hx
      exact tstoreOnlyAt_nil_mono (short_scan shortScan.1 shortScan.2 hc hp x hx)
    · intro nd hc hp _ hs
      exact dispatch_scan (check28 arm) (scan28 arm) (closed arm) hc hp hs
  intro x hx op
  have h := all x hx
  have hxc : x.start.context.code = code := (frame_spine_startAt code_startClosed hcode hpc x hx).1
  rw [hxc, ← decT_apply] at op
  simp only [tstoreOnlyAt, op, List.contains_iff_mem] at h
  exact h

end Blanc.Lift.UniswapV4.PositionManager.ShellSites
