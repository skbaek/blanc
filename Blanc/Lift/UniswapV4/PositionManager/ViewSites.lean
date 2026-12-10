import Blanc.Lift.UniswapV4.PositionManager.CallSites
import Blanc.Chain.Slots

/-! # The position manager’s twenty view entries with no external calls -/

namespace Blanc.Lift.UniswapV4.PositionManager.ViewSites

open Jaune Blanc.Chain Blanc.Lift

def signatures := ["name()", "symbol()", "supportsInterface(bytes4)", "getApproved(uint256)",
  "balanceOf(address)", "ownerOf(uint256)", "isApprovedForAll(address,address)",
  "nonces(address,uint256)", "DOMAIN_SEPARATOR()", "permit2()", "poolManager()", "WETH9()",
  "tokenDescriptor()", "unsubscribeGasLimit()", "nextTokenId()", "getPoolAndPositionInfo(uint256)",
  "positionInfo(uint256)", "poolKeys(bytes25)", "subscriber(uint256)",
  "msgSender()"]

def quiet (op : Option Op) : Bool :=
  match op with
  | some (.next (.message _)) | some (.next (.plain .sstore)) | some (.next (.plain .tstore)) => false
  | _ => true

/-- The selectors are computed from the ABI signatures. -/
def selectors : List Nat := signatures.map selector

private def entries : List Nat :=
  [4, 5, 6, 7, 8, 9, 10, 18, 73, 75, 76, 79, 80, 85, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 100,
   106, 107, 109, 114, 116, 117, 118, 131, 137, 153, 155, 160, 172, 178, 179, 193, 200, 209, 226,
   227, 258, 259, 332, 334, 335, 338, 339, 344, 347, 348, 350, 351, 352, 353, 354, 355, 356, 357,
   359, 365, 366, 368]

private def quietAt (pc : Nat) := quiet (CallSites.decT pc)

private def dispatchChecked (n : Nat) : Bool :=
  let frame := [AVal.const n.toU256]
  checkNodeD CallSites.decT cert.entries 0 0x28 frame CallSites.tail28 &&
    scanInB (fun p _ => quietAt p) entries (treeScan cert.entries 0x28 frame CallSites.tail28)

private theorem dispatches_checked : selectors.all dispatchChecked = true := by decide +kernel

private theorem closed :
    scanClosedB cert (fun p _ => quietAt p) entries = true := by decide +kernel

/-- Every instruction in the entered view's frame is free of calls and storage writes. -/
theorem view_spine {F x : Frame.Run.Node} {n : Nat} (member : n ∈ selectors)
    (hc : F.start.context.code = code) (hp : F.start.pc = 0) (hs : F.start.state.stack = [])
    (selected : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = n.toU256)
    (hx : x ∈ Frame.Run.spine F.run) : quiet (x.start.context.code.getOp x.start.pc) = true := by
  rw [spine_context_of_mem hx, hc, ← CallSites.decT_apply]
  apply CallSites.selector_spine (Q := fun p => quietAt p = true) _ _ _ hc hp hs selected x hx
  · exact List.all_eq_true.mp (show CallSites.selectorPrologue.all quietAt = true by decide +kernel)
  · intro nd hcode hpc
    exact CallSites.short_scan (q := quietAt) (by decide +kernel) (by decide +kernel) hcode hpc
  · intro nd hcode hpc base hst
    have checks := List.all_eq_true.mp dispatches_checked n member
    simp only [dispatchChecked, Bool.and_eq_true] at checks
    obtain ⟨checked, scanned⟩ := checks
    exact CallSites.dispatch_scan (q := quietAt) (K := entries) (checkNode_of_fast codeTrie checked)
      scanned closed hcode hpc hst

end Blanc.Lift.UniswapV4.PositionManager.ViewSites
