import Blanc.Lift.SpineAll
import Blanc.Lift.QuietFrameStorage

/-! Storage preservation by a certified prefix containing no persistent store,
message, or self-destruction. An unfinished prefix still rules out individual stores. -/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- The opcode test used by the storage-preserving prefix walk. -/
def storageQuietOp : Option Op → Bool
  | some (.next (.message _)) | some (.next (.plain .sstore)) | some (.halt .selfdestruct) => false
  | _ => true

/-- Every remaining instruction passes the storage test, including the frame's last node. -/
def StorageQuiet (nd : Frame.Run.Node) (_ : Option Frame.Run.Node) : Prop :=
  SpineAll (fun n => storageQuietOp n.start.getOp = true) nd

namespace StorageQuiet

private theorem step_ok {op : Op} (quiet : OpQuiet (some op) = true)
    (spares : op ≠ .next (.plain .sstore)) : storageQuietOp (some op) = true := by
  unfold storageQuietOp
  split
  · rename_i eq
    rw [eq] at quiet
    cases quiet
  · rename_i eq
    exact (spares (Option.some.inj eq)).elim
  · rename_i eq
    rw [eq] at quiet
    cases quiet
  · rfl

instance : SpineStep StorageQuiet where
  step hop quiet free next k :=
    SpineAll.cons next (by rw [hop]; exact step_ok quiet free) k

instance : SpineCut StorageQuiet where
  cut hop quiet free last :=
    SpineAll.last last (by rw [hop]; exact step_ok quiet free)

variable {c : Cert} {nd : Frame.Run.Node}

/-- A tree whose checked internal callees all pass the test. -/
theorem of_tree {mask : List Bool} {f : SFunc}
    (checked : entriesOpsOk storageQuietOp c.prog mask = true)
    (run : SFunc.RunPrefix c nd f none) (free : f.opsOk storageQuietOp mask = true) :
    StorageQuiet nd none :=
  run.spineAll_of_tree (inv := fun _ => True) checked (fun _ _ ok => ok)
    (fun _ _ _ _ _ => trivial) free trivial fun _ eq => by cases eq

/-- The fallback revert has no store. -/
theorem revert (run : SFunc.RunPrefix c nd (.last .revert) none) : StorageQuiet nd none :=
  SpineAll.halt run (by
    change storageQuietOp (nd.start.context.code.getOp nd.start.pc) = true
    rw [run.headOp_eq]
    rfl)

/-- No persistent store occurs, even on an aborted prefix. -/
theorem noStore (h : StorageQuiet nd none) : SpineSStoreP nd (fun _ => False) := by
  intro n member store
  have ok := h n member
  change storageQuietOp (n.start.context.code.getOp n.start.pc) = true at ok
  rw [store.1] at ok
  cases ok

/-- A successful exit preserves every account's storage. -/
theorem words (h : StorageQuiet nd none) {out : Bytes} {s : Frame.State}
    (finished : nd.exit = .ok (.finished out s)) : WordsKept nd.start.state.world s.world := by
  have quiet : ∀ n ∈ Frame.Run.spine nd.run, QuietNode n := by
    intro n member
    have ok := h n member
    change storageQuietOp (n.start.context.code.getOp n.start.pc) = true at ok
    constructor
    · intro op eq
      rw [eq] at ok
      cases ok
    · intro eq
      rw [eq] at ok
      cases ok
  apply (quiet_points_words nd.run nd.exit rfl quiet).2 out s finished
  intro n member eq
  have ok := h n member
  change storageQuietOp (n.start.context.code.getOp n.start.pc) = true at ok
  rw [eq] at ok
  cases ok

end StorageQuiet
end Blanc.Lift
