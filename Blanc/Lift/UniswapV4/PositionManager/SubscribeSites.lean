import Blanc.Lift.UniswapV4.PositionManager.CallSites

/-! # The message sites and transient stores of the deployed `subscribe` and `unsubscribe`

Along every run of either entry, the only message operations are the pool manager's lock query
(`STATICCALL` at `0x2ffc`), the subscriber's notification (`CALL` at `0x3361` for `subscribe`,
at `0x326a` for `unsubscribe`), and no instruction writes transient storage. Kernel scans over the
dispatcher arm and the entries it reaches, as for the views (`ExternalViewSites`). -/

namespace Blanc.Lift.UniswapV4.PositionManager.SubscribeSites

open Jaune Blanc.Chain Blanc.Lift

/-- The two subscription entries. -/
inductive SubscribeEntry
  | subscribe
  | unsubscribe

/-- The selector word each entry's dispatcher arm compares. -/
def SubscribeEntry.selector : SubscribeEntry → U256
  | .subscribe => Bytes.toU256 [0x2b, 0x92, 0x61, 0xde]
  | .unsubscribe => Bytes.toU256 [0xad, 0x0b, 0x27, 0xfb]

/-- The program entries each arm reaches (the closure of its wrapper). -/
private def SubscribeEntry.reachable : SubscribeEntry → List Nat
  | .subscribe =>
    [6, 30, 33, 84, 116, 118, 122, 137, 138, 142, 143, 155, 157, 163, 166, 167, 168, 169, 170, 171,
      209, 231, 236, 343]
  | .unsubscribe =>
    [6, 30, 31, 32, 33, 103, 116, 118, 122, 137, 138, 139, 142, 143, 163, 167, 189, 204, 209, 231,
      245, 246, 362]

/-- The lock query's `STATICCALL`. -/
def querySite : Nat := 0x2ffc

/-- `subscribe`'s notifying `CALL`. -/
def subscribeSite : Nat := 0x3361

/-- `unsubscribe`'s notifying `CALL`. -/
def unsubscribeSite : Nat := 0x326a

/-- The instructions either entry may execute: a static call only at the lock query, a call only
at the two notifications, no other message operation and no transient store. -/
def allowed (pc : Nat) (op : Option Op) : Bool :=
  match op with
  | some (.next (.message .staticcall)) => pc == querySite
  | some (.next (.message .call)) => pc == subscribeSite || pc == unsubscribeSite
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

private theorem dispatch_checked (entry : SubscribeEntry) :
    checkNodeD CallSites.decT cert.entries 0 0x28 [.const entry.selector] CallSites.tail28 = true := by
  cases entry <;> decide +kernel

private theorem dispatch_scanned (entry : SubscribeEntry) :
    scanInB (fun p _ => allowedAt p) entry.reachable
      (treeScan cert.entries 0x28 [.const entry.selector] CallSites.tail28) = true := by
  cases entry <;> decide +kernel

private theorem dispatch_closed (entry : SubscribeEntry) :
    scanClosedB cert (fun p _ => allowedAt p) entry.reachable = true := by
  cases entry <;> decide +kernel

/-- Every instruction on either entry's spine is allowed. -/
theorem subscribe_spine (entry : SubscribeEntry) {F x : Frame.Run.Node}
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
theorem subscribe_no_tstore (entry : SubscribeEntry) {F x : Frame.Run.Node}
    (hc : F.start.context.code = code) (hp : F.start.pc = 0) (hs : F.start.state.stack = [])
    (selected : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = entry.selector)
    (hx : x ∈ Frame.Run.spine F.run) :
    x.start.context.code.getOp x.start.pc ≠ some (.next (.plain .tstore)) := by
  intro op
  have h := subscribe_spine entry hc hp hs selected hx
  rw [op] at h
  cases h

/-- A spawning node of either entry is the lock query's static call or a notifying call. -/
theorem subscribe_spawn_site (entry : SubscribeEntry) {F x : Frame.Run.Node} {s : Spawn}
    (hc : F.start.context.code = code) (hp : F.start.pc = 0) (hs : F.start.state.stack = [])
    (selected : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = entry.selector)
    (hx : x ∈ Frame.Run.spine F.run) (spawn : nodeSpawn x = some s) :
    (x.start.pc = querySite ∧
        x.start.context.code.getOp x.start.pc = some (.next (.message .staticcall))) ∨
      ((x.start.pc = subscribeSite ∨ x.start.pc = unsubscribeSite) ∧
        x.start.context.code.getOp x.start.pc = some (.next (.message .call))) := by
  obtain ⟨op, hOp⟩ := nodeSpawn_getOp spawn
  have permitted := subscribe_spine entry hc hp hs selected hx
  rw [hOp] at permitted
  cases op with
  | staticcall => exact .inl ⟨beq_iff_eq.mp permitted, hOp⟩
  | call =>
    refine .inr ⟨?_, hOp⟩
    simp only [allowed, Bool.or_eq_true, beq_iff_eq] at permitted
    exact permitted
  | _ => cases permitted

end Blanc.Lift.UniswapV4.PositionManager.SubscribeSites
