import Blanc.Lift.UniswapV4.PositionManager.CallSites

/-! # Instruction effects in the three position-manager approval entries -/

namespace Blanc.Lift.UniswapV4.PositionManager.ApprovalSites

open Jaune Blanc.Lift Blanc.Chain

/-- The entry choices for the ERC-721 approval operations and for nonce revocation. -/
inductive ApprovalEntry where
  | approve | setApprovalForAll | revokeNonce

def ApprovalEntry.selector : ApprovalEntry → U256
  | .approve => Bytes.toU256 [0x09, 0x5e, 0xa7, 0xb3]
  | .setApprovalForAll => Bytes.toU256 [0xa2, 0x2c, 0xb4, 0x65]
  | .revokeNonce => Bytes.toU256 [0x05, 0xc1, 0xee, 0x20]

private def ApprovalEntry.reachable : ApprovalEntry → List Nat
  | .approve => [11, 77, 119, 155, 156, 202, 336]
  | .setApprovalForAll => [101, 155, 174, 237, 360]
  | .revokeNonce => [74, 154, 333]

/-- The three entry trees do not execute a message operation or write transient storage. -/
def callAndTransientFree (op : Option Op) : Bool :=
  match op with
  | some (.next (.message _)) | some (.next (.plain .tstore)) => false
  | _ => true

private def freeAt (pc : Nat) : Bool := callAndTransientFree (CallSites.decT pc)

private theorem dispatchChecked (entry : ApprovalEntry) :
    checkNodeD CallSites.decT cert.entries 0 0x28 [.const entry.selector] CallSites.tail28 = true := by
  cases entry <;> decide +kernel

private theorem scanChecked (entry : ApprovalEntry) :
    scanInB (fun p _ => freeAt p) entry.reachable
      (treeScan cert.entries 0x28 [.const entry.selector] CallSites.tail28) = true := by
  cases entry <;> decide +kernel

private theorem closed (entry : ApprovalEntry) :
    scanClosedB cert (fun p _ => freeAt p) entry.reachable = true := by
  cases entry <;> decide +kernel

/-- The restrictions also hold along the short-calldata side of the dispatcher. -/
theorem entry_spine (entry : ApprovalEntry) {F x : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0) (hst : F.start.state.stack = [])
    (selected : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = entry.selector) (hx : x ∈ Frame.Run.spine F.run) :
    callAndTransientFree (x.start.context.code.getOp x.start.pc) = true := by
  rw [spine_context_of_mem hx, hcode, ← CallSites.decT_apply]
  apply CallSites.selector_spine (Q := fun pc => freeAt pc = true) _ _ _ hcode hpc hst selected x hx
  · exact List.all_eq_true.mp (show CallSites.selectorPrologue.all freeAt = true by decide +kernel)
  · intro nd hc hp
    exact CallSites.short_scan (q := freeAt) (by decide +kernel) (by decide +kernel) hc hp
  · intro nd hc hp base stack
    exact CallSites.dispatch_scan (checkNode_of_fast codeTrie (dispatchChecked entry))
      (scanChecked entry) (closed entry) hc hp stack

end Blanc.Lift.UniswapV4.PositionManager.ApprovalSites
