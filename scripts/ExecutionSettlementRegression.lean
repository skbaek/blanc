import Blanc.Chain.Rollback
import Blanc.Chain.TriedCallFrames
import Jaune.FrameRun.SettlementViews

/-!
Concrete execution-level regression for CREATE code-deposit rollback.

The init code writes storage and returns one byte beginning with `0xef`.
Its raw constructor execution finishes (`Frame.rawFinished raw = true`), but
complete CREATE settlement rejects the deployed code (`res.failed = true`) and
rolls that write back (`Frame.settlementCommits frame raw ≠ true`).
-/

namespace Blanc.ExecutionSettlementRegression

open Jaune Blanc.Chain Blanc.Chain.CallView

/-- The deliberately wrong retention rule used only by this regression: it checks
raw finish instead of complete settlement commitment. -/
private def rawCommittedDescendantFrames {r : Frame.Running}
    {out : Except Fault Frame.Exit} (run : Frame.Run r (.exit out)) :
    List Frame.Run.Node :=
  match run with
  | .halt _ | .callDoneEnd .. | .callRanEnd .. => []
  | .next _ next | .callDone _ _ _ next => rawCommittedDescendantFrames next
  | .callRan (cr := cr) (raw := raw) _ _ child _ next =>
      let childFrames :=
        if Frame.rawFinished raw then
          ⟨cr, raw, child⟩ :: rawCommittedDescendantFrames child
        else []
      childFrames ++ rawCommittedDescendantFrames next
termination_by sizeOf run

private def rawWroteAtZero (addr : Address) (raw : Except Fault Frame.Exit) : Prop :=
  match raw with
  | .ok (.finished _ s) => (s.world.state.get addr).storage.get 0 = 1
  | _ => False

/-- Evidence carried by a CREATE frame whose raw execution finished after writing
storage, while code-deposit settlement failed and rolled it back. -/
private structure Fixture where
  r : Frame.Running
  pc : Nat
  resumed : Frame.State
  frame : Frame
  pending : Pending
  childRunning : Frame.Running
  raw : Except Fault Frame.Exit
  settled : Frame.Result
  out : Except Fault Frame.Exit
  hstep : step r = .ok (.spawn frame pending pc)
  henter : enter frame = .run childRunning
  child : Frame.Run childRunning (.exit raw)
  hresume : resumeCaller r.context.block.rules frame pending (raw >>= settle frame) = .ok resumed
  next : Frame.Run ⟨pc, r.context, resumed⟩ (.exit out)
  rawCommits : Frame.rawFinished raw = true
  rawChildWrite : rawWroteAtZero childRunning.context.recipient raw
  isCreate : frame.message.kind = .create
  settleResult : (raw >>= settle frame) = .ok settled
  settleError : settled.failed = true

private theorem Fixture.child_wrote (w : Fixture) :
    rawWroteAtZero w.childRunning.context.recipient w.raw := w.rawChildWrite

private def Fixture.run (w : Fixture) : Frame.Run w.r (.exit w.out) :=
  Frame.Run.callRan w.hstep w.henter w.child w.hresume w.next

private def Fixture.root (w : Fixture) : Frame.Run.Node :=
  ⟨w.r, w.out, w.run⟩

private def Fixture.childRoot (w : Fixture) : Frame.Run.Node :=
  ⟨w.childRunning, w.raw, w.child⟩

private theorem Fixture.settlementDoesNotCommit (w : Fixture) :
    Frame.settlementCommits w.frame w.raw ≠ true := by
  intro h
  obtain ⟨_, _, _, _, _, _, ok⟩ := Frame.settlementCommits_iff.mp h
  rw [w.settleResult] at ok
  have eq := Except.ok.inj ok
  have hf := w.settleError
  rw [eq] at hf
  cases hf

private theorem Fixture.settlementTraversal_prunes (w : Fixture) :
    Frame.Run.descendantFrames w.run = Frame.Run.descendantFrames w.next :=
  Frame.Run.descendantFrames_callRan_create_codeDepositRollback
    w.hstep w.henter w.child w.hresume w.next w.rawCommits w.isCreate w.settleResult w.settleError

private theorem Fixture.rawTraversal_retains (w : Fixture) :
    rawCommittedDescendantFrames w.run =
      w.childRoot ::
        (rawCommittedDescendantFrames w.child ++ rawCommittedDescendantFrames w.next) := by
  simp only [Fixture.run, Fixture.childRoot, rawCommittedDescendantFrames, w.rawCommits,
    ↓reduceIte, List.cons_append]

/-- The canonical all-outcome traversal retains the actual constructor child
root even though complete CREATE settlement rejects it. -/
private theorem Fixture.rawFrameRoots_retains (w : Fixture) :
    Frame.Run.frames w.run =
      w.root :: (w.childRoot :: (ranNodes w.child ++ ranNodes w.next)) := by
  rw [frames_eq_ranNodes, Fixture.run, ranNodes]
  rfl

private theorem concrete_create_raw_vs_settlement (w : Fixture) :
    w.childRoot ∈ Frame.Run.frames w.run ∧
      Frame.Run.descendantFrames w.run = Frame.Run.descendantFrames w.next ∧
      Frame.settlementCommits w.frame w.raw ≠ true := by
  refine ⟨?_, w.settlementTraversal_prunes, w.settlementDoesNotCommit⟩
  rw [w.rawFrameRoots_retains]
  simp only [List.mem_cons, true_or, or_true]

-- RAW-COMMIT-MUTANT-CONTROL
-- SETTLEMENT-FILTERED-RAW-ROOT-MUTANT-CONTROL

private def addressA : Address := 0x0000000000000000000000000000000000000a01
private def addressB : Address := 0x0000000000000000000000000000000000000b02

/-- Concrete CREATE frame returning `0xef` (EIP-3541 invalid prefix): raw execution
finishes with storage key 0 set to 1, while `settle` rejects the deposit. -/
private def createEfMessage : Message :=
  { context := {
      caller := addressA, recipient := addressB, value := 0, calldata := [],
      code := ⟨#[0x60, 0x01, 0x60, 0x00, 0x55, 0x60, 0xef, 0x60, 0x00, 0x53, 0x60, 0x01, 0x60, 0x00, 0xf3]⟩,
      depthLeft := 1023, isStatic := false
      tx := { origin := addressA, gasPrice := 0, blobVersionedHashes := [], originalState := .empty }
      block := { (default : BlockContext) with fork := .prague } }
    kind := .create, codeAddress := none, target := none, gas := 100000, stateGasGrant := 0
    transfersValue := true, disablePrecompiles := false }

private def createEfFrame : Frame :=
  { message := createEfMessage
    checkpoint := createEfMessage.initialCheckpoint ⟨.empty, .empty, .emptyWithCapacity⟩
      .emptyWithCapacity .emptyWithCapacity .emptyWithCapacity .emptyWithCapacity }

private def createEfControl : Bool :=
  match enter createEfFrame with
  | .run cr =>
    let raw := Frame.run cr
    let rawOk := Frame.rawFinished raw
    let wrote :=
      match raw with
      | .ok (.finished _ s) => (s.world.state.get addressB).storage.get 0 == 1
      | _ => false
    let settleFailed :=
      match raw >>= settle createEfFrame with
      | .ok res => res.failed
      | .error _ => false
    rawOk && wrote && settleFailed && !Frame.settlementCommits createEfFrame raw
  | .done _ => false

private theorem required_positive_controls (w : Fixture) :
    (Frame.Run.frames w.run =
      w.root :: (w.childRoot :: (ranNodes w.child ++ ranNodes w.next))) ∧
      (w.childRoot ∈ Frame.Run.frames w.run ∧
        Frame.Run.descendantFrames w.run = Frame.Run.descendantFrames w.next ∧
        Frame.settlementCommits w.frame w.raw ≠ true) ∧
      (rawCommittedDescendantFrames w.run =
        w.childRoot ::
          (rawCommittedDescendantFrames w.child ++ rawCommittedDescendantFrames w.next)) :=
  ⟨w.rawFrameRoots_retains, concrete_create_raw_vs_settlement w, w.rawTraversal_retains⟩

#eval createEfControl

end Blanc.ExecutionSettlementRegression
