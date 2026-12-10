import Blanc.Lift.UniswapV4.PositionManager.CallSites
import Blanc.Chain.Slots

/-! # Message sites of the Permit2 forwarders and the pool initializer -/

namespace Blanc.Lift.UniswapV4.PositionManager.ResidualEntrySites

open Jaune Blanc.Chain Blanc.Lift

inductive Entry
  | permit
  | permitBatch
  | initializePool

def Entry.selector : Entry → Nat
  | .permit => Blanc.Chain.selector "permit(address,((address,uint160,uint48,uint48),address,uint256),bytes)"
  | .permitBatch =>
    Blanc.Chain.selector "permitBatch(address,((address,uint160,uint48,uint48)[],address,uint256),bytes)"
  | .initializePool =>
    Blanc.Chain.selector "initializePool((address,address,uint24,int24,address),uint160)"

def Entry.site : Entry → Nat
  | .permit | .permitBatch => 0x4cf
  | .initializePool => 0x297a

private def Entry.entries : Entry → List Nat
  | .permit | .permitBatch =>
    [3, 6, 83, 111, 113, 114, 115, 116, 118, 139, 155, 157, 165, 166, 195, 196, 197, 198,
      199, 200, 201, 241, 251, 342]
  | .initializePool => [2, 6, 26, 110, 116, 118, 155, 194, 248, 249, 250, 291, 292]

/-- The only eligible message operation is the selected entry's CALL, and own-frame storage
writes are excluded. -/
def allowed (site pc : Nat) (op : Option Op) : Bool :=
  match op with
  | some (.next (.message .call)) => pc == site
  | some (.next (.message _)) | some (.next (.plain .sstore)) | some (.next (.plain .tstore)) =>
    false
  | _ => true

private def allowedAt (entry : Entry) (pc : Nat) := allowed entry.site pc (CallSites.decT pc)

private theorem prologue_checked (entry : Entry) :
    CallSites.selectorPrologue.all (allowedAt entry) = true := by
  cases entry <;> decide +kernel

private theorem short_checked (entry : Entry) :
    scanInB (fun p _ => allowedAt entry p) CallSites.shortK
      (treeScan cert.entries 0x0e [] t_000e_c1) = true := by
  cases entry <;> decide +kernel

private theorem short_closed (entry : Entry) :
    scanClosedB cert (fun p _ => allowedAt entry p) CallSites.shortK = true := by
  cases entry <;> decide +kernel

private theorem dispatch_checked (entry : Entry) :
    checkNodeD CallSites.decT cert.entries 0 0x28 [.const entry.selector.toU256] CallSites.tail28 =
      true := by
  cases entry <;> decide +kernel

private theorem dispatch_scanned (entry : Entry) :
    scanInB (fun p _ => allowedAt entry p) entry.entries
      (treeScan cert.entries 0x28 [.const entry.selector.toU256] CallSites.tail28) = true := by
  cases entry <;> decide +kernel

private theorem dispatch_closed (entry : Entry) :
    scanClosedB cert (fun p _ => allowedAt entry p) entry.entries = true := by
  cases entry <;> decide +kernel

/-- Every executed instruction of a residual named entry lies in its checked closure. -/
theorem residual_entry_spine (entry : Entry) {F x : Frame.Run.Node}
    (hc : F.start.context.code = code) (hp : F.start.pc = 0) (hs : F.start.state.stack = [])
    (selected : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = entry.selector.toU256)
    (hx : x ∈ Frame.Run.spine F.run) :
    allowed entry.site x.start.pc (x.start.context.code.getOp x.start.pc) = true := by
  rw [spine_context_of_mem hx, hc, ← CallSites.decT_apply]
  apply CallSites.selector_spine (Q := fun p => allowedAt entry p = true)
    (List.all_eq_true.mp (prologue_checked entry)) _ _ hc hp hs selected x hx
  · exact fun _ => CallSites.short_scan (short_checked entry) (short_closed entry)
  · intro _ hcode hpc _ hst
    exact CallSites.dispatch_scan (checkNode_of_fast codeTrie (dispatch_checked entry))
      (dispatch_scanned entry) (dispatch_closed entry) hcode hpc hst

end Blanc.Lift.UniswapV4.PositionManager.ResidualEntrySites
