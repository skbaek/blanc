import Blanc.Lift.UniswapV4.PositionManager.CallSites
import Blanc.Composition.Lift.UniswapV4.PositionManager.TransferKit

/-! # No transient store in the three position-manager transfer entries

The transfers call out (the lock read, the subscriber's notification, `onERC721Received`), but
none of the code they can reach writes transient storage. A pc scan over the entries each transfer
reaches, closed under their calls and jumps, gives it for every step of the frame. -/

namespace Blanc.Lift.UniswapV4.PositionManager.TransferSites

open Jaune Blanc.Lift Blanc.Chain
open Blanc.Lift.UniswapV4.PositionManager.TransferWalk (TransferEntry)

/-- The certified entries each transfer can reach from its wrapper. -/
private def reachable : TransferEntry → List Nat
  | .transferFrom => [6, 12, 30, 31, 32, 82, 116, 118, 120, 121, 122, 123, 124, 139, 142, 143, 155,
      162, 163, 164, 168, 189, 203, 204, 205, 231, 232, 233, 234, 235, 245, 246, 341]
  | .safeTransferFrom => [6, 13, 14, 15, 16, 17, 30, 31, 32, 87, 116, 118, 120, 122, 125, 126, 127,
      128, 129, 130, 139, 142, 143, 153, 155, 162, 163, 168, 175, 189, 204, 205, 206, 231, 232, 233,
      234, 238, 245, 246, 346]
  | .safeTransferFromData => [6, 19, 20, 21, 22, 23, 30, 31, 32, 104, 116, 118, 120, 122, 127, 128,
      129, 130, 132, 133, 134, 139, 142, 143, 153, 155, 157, 163, 166, 168, 189, 190, 204, 205, 207,
      231, 232, 233, 234, 245, 246, 247, 363]

/-- An instruction that is not `TSTORE`. -/
def transientFree (op : Option Op) : Bool :=
  match op with
  | some (.next (.plain .tstore)) => false
  | _ => true

private def freeAt (pc : Nat) : Bool := transientFree (CallSites.decT pc)

private theorem dispatchChecked (entry : TransferEntry) :
    checkNodeD CallSites.decT cert.entries 0 0x28 [.const entry.selector] CallSites.tail28 = true := by
  cases entry <;> decide +kernel

private theorem scanChecked (entry : TransferEntry) :
    scanInB (fun p _ => freeAt p) (reachable entry)
      (treeScan cert.entries 0x28 [.const entry.selector] CallSites.tail28) = true := by
  cases entry <;> decide +kernel

private theorem closed (entry : TransferEntry) :
    scanClosedB cert (fun p _ => freeAt p) (reachable entry) = true := by
  cases entry <;> decide +kernel

/-- **No step of a transfer frame writes transient storage**, whatever its calls do. -/
theorem entry_spine (entry : TransferEntry) {F x : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0) (hst : F.start.state.stack = [])
    (selected : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = entry.selector) (hx : x ∈ Frame.Run.spine F.run) :
    transientFree (x.start.context.code.getOp x.start.pc) = true := by
  rw [spine_context_of_mem hx, hcode, ← CallSites.decT_apply]
  apply CallSites.selector_spine (Q := fun pc => freeAt pc = true) _ _ _ hcode hpc hst selected x hx
  · exact List.all_eq_true.mp (show CallSites.selectorPrologue.all freeAt = true by decide +kernel)
  · intro nd hc hp
    exact CallSites.short_scan (q := freeAt) (by decide +kernel) (by decide +kernel) hc hp
  · intro nd hc hp base stack
    exact CallSites.dispatch_scan (checkNode_of_fast codeTrie (dispatchChecked entry))
      (scanChecked entry) (closed entry) hc hp stack

end Blanc.Lift.UniswapV4.PositionManager.TransferSites
