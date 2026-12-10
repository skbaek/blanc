import Blanc.Lift.UniswapV4.PositionManager.CallSites

/-! # The message sites and transient stores of the deployed `permit` and `permitForAll`

Along every run of either entry (finished, reverted, halted or faulted), the only message
operations are the two `STATICCALL`s of the signature check (`SignatureVerification.verify`): the
`ecrecover` precompile at `0x2c77` and the ERC-1271 `isValidSignature` at `0x2dc6`; no instruction
writes transient storage. Kernel scans over the dispatcher arm and the entries it reaches, as for
the subscription entries (`SubscribeSites`). -/

namespace Blanc.Lift.UniswapV4.PositionManager.PermitSites

open Jaune Blanc.Chain Blanc.Lift

/-- The two permit entries. -/
inductive PermitEntry
  | permit
  | permitForAll

/-- The selector word each entry's dispatcher arm compares. -/
def PermitEntry.selector : PermitEntry → U256
  | .permit => Bytes.toU256 [0x0f, 0x57, 0x30, 0xf1]
  | .permitForAll => Bytes.toU256 [0x3a, 0xea, 0x60, 0xf0]

/-- The program entries each arm reaches (the closure of its wrapper). -/
private def PermitEntry.reachable : PermitEntry → List Nat
  | .permit => [6, 28, 29, 78, 116, 118, 119, 127, 128, 136, 140, 153, 154, 155, 157, 158, 159, 166, 169,
      172, 202, 208, 221, 222, 223, 224, 225, 256, 257, 337]
  | .permitForAll => [6, 28, 29, 86, 116, 118, 127, 128, 136, 140, 153, 154, 155, 157, 158, 159, 166, 169, 172,
      173, 174, 208, 221, 222, 223, 224, 225, 237, 256, 257, 345]

/-- The `ecrecover` precompile's `STATICCALL`. -/
def recoverSite : Nat := 0x2c77

/-- The ERC-1271 `isValidSignature` `STATICCALL`. -/
def contractSite : Nat := 0x2dc6

/-- The instructions either entry may execute: a static call only at the two signature checks,
no other message operation and no transient store. -/
def allowed (pc : Nat) (op : Option Op) : Bool :=
  match op with
  | some (.next (.message .staticcall)) => pc == recoverSite || pc == contractSite
  | some (.next (.message _)) | some (.next (.plain .tstore)) => false
  | _ => true

private def allowedAt (pc : Nat) : Bool := allowed pc (CallSites.decT pc)

private theorem prologue_checked : CallSites.selectorPrologue.all allowedAt = true := by
  decide +kernel

private theorem short_checked :
    scanInB (fun p _ => allowedAt p) CallSites.shortK (treeScan cert.entries 0x0e [] t_000e_c1) = true := by
  decide +kernel

private theorem short_closed : scanClosedB cert (fun p _ => allowedAt p) CallSites.shortK = true := by
  decide +kernel

private theorem dispatch_checked (entry : PermitEntry) :
    checkNodeD CallSites.decT cert.entries 0 0x28 [.const entry.selector] CallSites.tail28 = true := by
  cases entry <;> decide +kernel

private theorem dispatch_scanned (entry : PermitEntry) :
    scanInB (fun p _ => allowedAt p) entry.reachable
      (treeScan cert.entries 0x28 [.const entry.selector] CallSites.tail28) = true := by
  cases entry <;> decide +kernel

private theorem dispatch_closed (entry : PermitEntry) :
    scanClosedB cert (fun p _ => allowedAt p) entry.reachable = true := by
  cases entry <;> decide +kernel

/-- Every instruction on either entry's spine is allowed, whatever the frame's exit. -/
theorem permit_spine (entry : PermitEntry) {F x : Frame.Run.Node}
    (hc : F.start.context.code = code) (hp : F.start.pc = 0) (hs : F.start.state.stack = [])
    (selected : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = entry.selector)
    (hx : x ∈ Frame.Run.spine F.run) :
    allowed x.start.pc (x.start.context.code.getOp x.start.pc) = true := by
  rw [spine_context_of_mem hx, hc, ← CallSites.decT_apply]
  apply CallSites.selector_spine (Q := fun p => allowedAt p = true)
    (List.all_eq_true.mp prologue_checked) _ _ hc hp hs selected x hx
  · exact fun _ => CallSites.short_scan short_checked short_closed
  · intro _ hcode hpc _ hst
    exact CallSites.dispatch_scan (checkNode_of_fast codeTrie (dispatch_checked entry))
      (dispatch_scanned entry) (dispatch_closed entry) hcode hpc hst

/-- No instruction on either entry's spine writes transient storage. -/
theorem permit_no_tstore (entry : PermitEntry) {F x : Frame.Run.Node}
    (hc : F.start.context.code = code) (hp : F.start.pc = 0) (hs : F.start.state.stack = [])
    (selected : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = entry.selector)
    (hx : x ∈ Frame.Run.spine F.run) :
    x.start.context.code.getOp x.start.pc ≠ some (.next (.plain .tstore)) := by
  intro op
  have h := permit_spine entry hc hp hs selected hx
  rw [op] at h
  cases h

end Blanc.Lift.UniswapV4.PositionManager.PermitSites
