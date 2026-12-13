import Blanc.Chain.CodeHistoryRoute

/-!
Concrete controls for the common direct spawned-code theorem (`Blanc.Chain.spawn_code_at_recipient`).
Every row is tied to an actual `step r = .ok (.spawn frame pending nextPc)` transition.
CALL and STATICCALL inhabit the theorem; CREATE/CREATE2 expose the empty-code / create-kind
boundary; and CALLCODE/DELEGATECALL expose the retained storage-recipient boundary.
-/

namespace Blanc.ExecutionOccurrenceControls

open Jaune Blanc.Chain

set_option maxHeartbeats 1000000

private def addressA : Address :=
  0x0000000000000000000000000000000000000a01
private def addressB : Address :=
  0x0000000000000000000000000000000000000b02

private def targetCode : ByteArray := ⟨#[0x00]⟩
private def parentCode (op : UInt8) : ByteArray := ⟨#[op]⟩

private def mkCtx (op : UInt8) : CallContext :=
  { caller := addressA, recipient := addressA, value := 0, calldata := [],
    code := parentCode op, depthLeft := 4, isStatic := false,
    tx := { origin := addressA, gasPrice := 0, blobVersionedHashes := [], originalState := .empty },
    block := { (default : BlockContext) with fork := .prague } }

private def mkState (stack : List U256) : Frame.State :=
  let st : State := State.setCode (State.setCode .empty addressA ⟨#[0x5b, 0x00]⟩) addressB targetCode
  { machine := { stack := stack, memory := .empty, gasLeft := 100000, returnData := [] }
    world := ⟨st, .empty, .emptyWithCapacity⟩
    substate := {
      logs := [], refund := 0, selfDestructs := .emptyWithCapacity,
      accessedAddresses := .emptyWithCapacity, accessedStorageKeys := .emptyWithCapacity }
    trail := { createdAccounts := .emptyWithCapacity } }

private def dummyFrame : Frame :=
  { message := {
      context := mkCtx 0x00, kind := .call, codeAddress := some addressA, target := none,
      gas := 0, stateGasGrant := 0, transfersValue := false, disablePrecompiles := false }
    checkpoint := mkState [] }

private def dummyPending : Pending :=
  { target := .call 0 0, newAccountCharged := false }

private def directCallRun : Frame.Running :=
  ⟨0, mkCtx 0xf1, mkState [50000, addressB.toU256, 0, 0, 0, 0, 0]⟩

private def directStatcallRun : Frame.Running :=
  ⟨0, mkCtx 0xfa, mkState [50000, addressB.toU256, 0, 0, 0, 0]⟩

private def callcodeRun : Frame.Running :=
  ⟨0, mkCtx 0xf2, mkState [50000, addressB.toU256, 0, 0, 0, 0, 0]⟩

private def delegatecallRun : Frame.Running :=
  ⟨0, mkCtx 0xf4, mkState [50000, addressB.toU256, 0, 0, 0, 0]⟩

private def spawned : Except Fault Step → Bool
  | .ok (.spawn _ _ _) => true
  | _ => false

private def spawnedFrame : Except Fault Step → Frame
  | .ok (.spawn frame _ _) => frame
  | _ => dummyFrame

private def spawnedPending : Except Fault Step → Pending
  | .ok (.spawn _ pending _) => pending
  | _ => dummyPending

private def spawnedPc : Except Fault Step → Nat
  | .ok (.spawn _ _ pc) => pc
  | _ => 0

private def callStep : Except Fault Step := step directCallRun
private def callFrame : Frame := spawnedFrame callStep
private def callPending : Pending := spawnedPending callStep
private def callPc : Nat := spawnedPc callStep

private def staticcallStep : Except Fault Step := step directStatcallRun
private def staticcallFrame : Frame := spawnedFrame staticcallStep
private def staticcallPending : Pending := spawnedPending staticcallStep
private def staticcallPc : Nat := spawnedPc staticcallStep

private def callcodeStep : Except Fault Step := step callcodeRun
private def callcodeFrame : Frame := spawnedFrame callcodeStep
private def callcodePending : Pending := spawnedPending callcodeStep
private def callcodePc : Nat := spawnedPc callcodeStep

private def delegatecallStep : Except Fault Step := step delegatecallRun
private def delegatecallFrame : Frame := spawnedFrame delegatecallStep
private def delegatecallPending : Pending := spawnedPending delegatecallStep
private def delegatecallPc : Nat := spawnedPc delegatecallStep

private theorem eq_spawn_of_spawned (x : Except Fault Step)
    (h : spawned x = true) :
    x = .ok (.spawn (spawnedFrame x) (spawnedPending x) (spawnedPc x)) := by
  cases x with
  | error e => simp only [spawned, Bool.false_eq_true] at h
  | ok s =>
    cases s <;> simp only [spawned, spawnedFrame, spawnedPending, spawnedPc, Bool.false_eq_true] at h ⊢

private theorem call_spawn :
    step directCallRun = .ok (.spawn callFrame callPending callPc) :=
  eq_spawn_of_spawned callStep (by native_decide)

private theorem call_recipient : callFrame.message.context.recipient = addressB := by
  native_decide

private theorem call_stored :
    directCallRun.state.world.state.getCode addressB = targetCode := by
  native_decide

/-- A concrete foreign CALL with nonempty non-delegating installed target code
inhabits the common theorem and obtains its exact child code from that theorem. -/
theorem call_direct_code_control :
    step directCallRun = .ok (.spawn callFrame callPending callPc) ∧
      directCallRun.context.recipient ≠ callFrame.message.context.recipient ∧
      (directCallRun.state.world.state.getCode callFrame.message.context.recipient).size ≠ 0 ∧
      callFrame.message.context.code =
        directCallRun.state.world.state.getCode callFrame.message.context.recipient := by
  refine ⟨call_spawn, by native_decide, by native_decide, ?_⟩
  rw [call_recipient, call_stored]
  exact Blanc.Chain.spawn_code_at_recipient call_spawn rfl call_recipient
    (by decide) call_stored (by decide)
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))

private theorem staticcall_spawn :
    step directStatcallRun = .ok (.spawn staticcallFrame staticcallPending staticcallPc) :=
  eq_spawn_of_spawned staticcallStep (by native_decide)

private theorem staticcall_recipient : staticcallFrame.message.context.recipient = addressB := by
  native_decide

private theorem staticcall_stored :
    directStatcallRun.state.world.state.getCode addressB = targetCode := by
  native_decide

/-- A concrete foreign STATICCALL is the second positive direct-code control. -/
theorem staticcall_direct_code_control :
    step directStatcallRun = .ok (.spawn staticcallFrame staticcallPending staticcallPc) ∧
      directStatcallRun.context.recipient ≠ staticcallFrame.message.context.recipient ∧
      (directStatcallRun.state.world.state.getCode staticcallFrame.message.context.recipient).size ≠ 0 ∧
      staticcallFrame.message.context.code =
        directStatcallRun.state.world.state.getCode staticcallFrame.message.context.recipient := by
  refine ⟨staticcall_spawn, by native_decide, by native_decide, ?_⟩
  rw [staticcall_recipient, staticcall_stored]
  exact Blanc.Chain.spawn_code_at_recipient staticcall_spawn rfl staticcall_recipient
    (by decide) staticcall_stored (by decide)
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))

/-- Every actual CREATE spawn has kind `.create` and no direct code address. -/
theorem create_empty_target_control
    {r : Frame.Running} {frame : Frame} {pending : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn frame pending pc))
    (hop : r.getOp = some (.next (.message .create))) :
    frame.message.kind = .create ∧ frame.message.codeAddress = none := by
  have hk := Jaune.step_spawn_kindCoherent hs
  obtain ⟨op, hop', ho⟩ := Blanc.Chain.spawn_opcode hs
  rw [hop] at hop'
  cases hop'
  have hmk : frame.message.kind = .create := by
    have h := Blanc.Chain.message_create_kind r.context r.state
    rw [ho] at h
    exact h
  exact ⟨hmk, hk.1 hmk⟩

/-- Every actual CREATE2 spawn shares the same create-kind / no-codeAddress boundary. -/
theorem create2_empty_target_control
    {r : Frame.Running} {frame : Frame} {pending : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn frame pending pc))
    (hop : r.getOp = some (.next (.message .create2))) :
    frame.message.kind = .create ∧ frame.message.codeAddress = none := by
  have hk := Jaune.step_spawn_kindCoherent hs
  obtain ⟨op, hop', ho⟩ := Blanc.Chain.spawn_opcode hs
  rw [hop] at hop'
  cases hop'
  have hmk : frame.message.kind = .create := by
    have h := Blanc.Chain.message_create2_kind r.context r.state
    rw [ho] at h
    exact h
  exact ⟨hmk, hk.1 hmk⟩

private theorem callcode_spawn :
    step callcodeRun = .ok (.spawn callcodeFrame callcodePending callcodePc) :=
  eq_spawn_of_spawned callcodeStep (by native_decide)

/-- CALLCODE preserves the caller's storage recipient while executing target code at `addressB`,
so dropping the non-callcode guard in `spawn_code_at_recipient` is false. -/
theorem callcode_same_target_control :
    step callcodeRun = .ok (.spawn callcodeFrame callcodePending callcodePc) ∧
      callcodeFrame.message.context.recipient = callcodeRun.context.recipient ∧
      (callcodeRun.state.world.state.getCode callcodeFrame.message.context.recipient).size ≠ 0 ∧
      callcodeFrame.message.codeAddress = some addressB ∧
      callcodeFrame.message.codeAddress ≠ some callcodeFrame.message.context.recipient := by
  refine ⟨callcode_spawn, by native_decide, by native_decide, by native_decide, by native_decide⟩

private theorem delegatecall_spawn :
    step delegatecallRun = .ok (.spawn delegatecallFrame delegatecallPending delegatecallPc) :=
  eq_spawn_of_spawned delegatecallStep (by native_decide)

/-- DELEGATECALL also preserves the caller's storage recipient while executing target code at `addressB`. -/
theorem delegatecall_same_target_control :
    step delegatecallRun = .ok (.spawn delegatecallFrame delegatecallPending delegatecallPc) ∧
      delegatecallFrame.message.context.recipient = delegatecallRun.context.recipient ∧
      (delegatecallRun.state.world.state.getCode delegatecallFrame.message.context.recipient).size ≠ 0 ∧
      delegatecallFrame.message.codeAddress = some addressB ∧
      delegatecallFrame.message.codeAddress ≠ some delegatecallFrame.message.context.recipient := by
  refine ⟨delegatecall_spawn, by native_decide, by native_decide, by native_decide, by native_decide⟩

theorem required_positive_controls :
    (step directCallRun = .ok (.spawn callFrame callPending callPc) ∧
      directCallRun.context.recipient ≠ callFrame.message.context.recipient ∧
      (directCallRun.state.world.state.getCode callFrame.message.context.recipient).size ≠ 0 ∧
      callFrame.message.context.code =
        directCallRun.state.world.state.getCode callFrame.message.context.recipient) ∧
    (step directStatcallRun = .ok (.spawn staticcallFrame staticcallPending staticcallPc) ∧
      directStatcallRun.context.recipient ≠ staticcallFrame.message.context.recipient ∧
      (directStatcallRun.state.world.state.getCode staticcallFrame.message.context.recipient).size ≠ 0 ∧
      staticcallFrame.message.context.code =
        directStatcallRun.state.world.state.getCode staticcallFrame.message.context.recipient) ∧
    (∀ {r : Frame.Running} {frame : Frame} {pending : Pending} {pc : Nat},
      step r = .ok (.spawn frame pending pc) →
      r.getOp = some (.next (.message .create)) →
      frame.message.kind = .create ∧ frame.message.codeAddress = none) ∧
    (∀ {r : Frame.Running} {frame : Frame} {pending : Pending} {pc : Nat},
      step r = .ok (.spawn frame pending pc) →
      r.getOp = some (.next (.message .create2)) →
      frame.message.kind = .create ∧ frame.message.codeAddress = none) ∧
    (step callcodeRun = .ok (.spawn callcodeFrame callcodePending callcodePc) ∧
      callcodeFrame.message.context.recipient = callcodeRun.context.recipient ∧
      (callcodeRun.state.world.state.getCode callcodeFrame.message.context.recipient).size ≠ 0 ∧
      callcodeFrame.message.codeAddress = some addressB ∧
      callcodeFrame.message.codeAddress ≠ some callcodeFrame.message.context.recipient) ∧
    (step delegatecallRun = .ok (.spawn delegatecallFrame delegatecallPending delegatecallPc) ∧
      delegatecallFrame.message.context.recipient = delegatecallRun.context.recipient ∧
      (delegatecallRun.state.world.state.getCode delegatecallFrame.message.context.recipient).size ≠ 0 ∧
      delegatecallFrame.message.codeAddress = some addressB ∧
      delegatecallFrame.message.codeAddress ≠ some delegatecallFrame.message.context.recipient) := by
  exact ⟨call_direct_code_control, staticcall_direct_code_control,
   create_empty_target_control, create2_empty_target_control,
   callcode_same_target_control, delegatecall_same_target_control⟩

-- DIRECT-CODE-HCODE-MUTANT-CONTROL
-- DIRECT-CODE-HFOREIGN-MUTANT-CONTROL

end Blanc.ExecutionOccurrenceControls
