import Blanc.Chain.HistoryFrames

/-!
# Where a history ends, and a block in progress on it

A block in progress is in no history: it has no `Block.Run` until it ends and validates. What it
has done so far is a recorded run of some of its operations from the state the history ends in.
This file holds the two chain facts a statement about such a block starts from:

* `isHistory_last_post`: a history with a block ends where its last block ends.
* `runRecorded_joined`, `executions_joined`: two recorded runs, the second from where the first
  ended, are one recorded run, and its top-level calls are those of the two in order.
-/

namespace Blanc.Chain

open Jaune

/-- A history with at least one block ends where its last block ends. -/
theorem isHistory_last_post {cfg : ChainConfig} {start now : BlockChain}
    {runs : List (Block.Run cfg)} (linked : IsHistory cfg start runs now)
    (nonempty : 0 < runs.length) : (runs[runs.length - 1]'(by omega)).post = now := by
  cases linked with
  | refl => exact absurd nonempty (Nat.lt_irrefl 0)
  | @step earlier last _ =>
    rw [List.getElem_concat_length (by rw [List.length_append, List.length_singleton]; omega)]

/-- Two recorded runs, the second from where the first ended, are one recorded run of the
operations of both. -/
theorem runRecorded_joined {block : BlockContext} {start : Jaune.Body.InterimResult}
    {first second : List BodyOperation} {left right : Body.RecordedResult}
    (ranFirst : Body.runRecorded block start first = .ok left)
    (ranSecond : Body.runRecorded block left.final second = .ok right) :
    Body.runRecorded block start (first ++ second) =
      .ok ⟨left.records ++ right.records, right.final⟩ := by
  simp only [Body.runRecorded_append, ranFirst, ranSecond, bind, Except.bind, pure, Except.pure]

/-- The top-level calls of two recorded runs joined are those of the first, then those of the
second. -/
theorem executions_joined (left right : Body.RecordedResult) :
    (⟨left.records ++ right.records, right.final⟩ : Body.RecordedResult).executions =
      left.executions ++ right.executions := by
  simp only [Body.RecordedResult.executions, List.filterMap_append]

end Blanc.Chain
