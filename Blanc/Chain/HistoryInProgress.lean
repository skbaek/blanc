import Blanc.Chain.HistoryFrames
import Blanc.Chain.Ether

/-!
# Where a history ends, and a block in progress on it

A block in progress is in no history: it has no `Block.Run` until it ends and validates. What it
has done so far is a recorded run of some of its operations from the state the history ends in.
This file holds the two chain facts a statement about such a block starts from:

* `isHistory_last_post`: a history with a block ends where its last block ends.
* `runRecorded_joined`, `executions_joined`: two recorded runs, the second from where the first
  ended, are one recorded run, and its top-level calls are those of the two in order.
* `mem_everywhere_append`, `mem_everywhere_executionDid`: everything that happened in two
  stretches of execution, and in a top-level call that succeeded.
* `operationsSoFar_facts`: the operations a block runs up to its transactions include no reward
  and pay no ether in.
* `transaction_prepare_total`, `transaction_prepare_dynamic`: preparing a transaction adds no
  ether, and its top-level message is not static.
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

/-- Everything that happened in two stretches of execution, one after the other, happened in one
of them. -/
theorem CallView.mem_everywhere_append {item : Item} {xs ys : List Item} :
    item ∈ everywhere (xs ++ ys) ↔ item ∈ everywhere xs ∨ item ∈ everywhere ys := by
  induction xs with
  | nil => simp only [List.nil_append, everywhere, List.not_mem_nil, false_or]
  | cons head rest ih =>
    cases head with
    | step before =>
      simp only [List.cons_append, everywhere, List.mem_cons, ih, or_assoc]
    | call made inside after =>
      simp only [List.cons_append, everywhere, List.mem_cons, List.mem_append, ih, or_assoc]

/-- What a top-level call that succeeded did is everywhere in the call's own item. -/
theorem CallView.mem_everywhere_executionDid {root : TopLevel.Execution}
    (kept : succeeded root.settled = true) {item : Item}
    (seen : item ∈ everywhere (did root.run)) : item ∈ everywhere [executionDid root] := by
  simp only [executionDid, ite_eq_left kept, everywhere, List.append_nil]
  exact List.mem_cons_of_mem _ seen

/-- **The operations a block runs up to its transactions**: the system calls at its start, then
its transactions. None is a reward, and none pays ether in. -/
theorem operationsSoFar_facts (block : BlockContext) (earlier : List Jaune.Transaction) :
    (∀ op ∈ Body.preExecutionOperations block ++ Body.transactionOperations earlier,
        NotReward op) ∧
      ((Body.preExecutionOperations block ++ Body.transactionOperations earlier).map opW).sum =
        0 := by
  have each : ∀ op ∈ Body.preExecutionOperations block ++ Body.transactionOperations earlier,
      NotReward op ∧ opW op = 0 := by
    intro op member
    rcases List.mem_append.mp member with inStart | inTransactions
    · unfold Body.preExecutionOperations at inStart
      dsimp only at inStart
      rcases List.mem_append.mp inStart with one | one <;>
        (split at one
         · rcases List.mem_singleton.mp one with rfl; exact ⟨trivial, rfl⟩
         · cases one)
    · unfold Body.transactionOperations at inTransactions
      obtain ⟨⟨i, tx⟩, _, rfl⟩ := List.mem_map.mp inTransactions
      exact ⟨trivial, rfl⟩
  refine ⟨fun op member => (each op member).1, ?_⟩
  suffices zero : ∀ ops : List BodyOperation, (∀ op ∈ ops, opW op = 0) → (ops.map opW).sum = 0 from
    zero _ (fun op member => (each op member).2)
  intro ops
  induction ops with
  | nil => intro _; rfl
  | cons op rest ih =>
    intro allZero
    rw [List.map_cons, List.sum_cons, allZero op List.mem_cons_self,
      ih (fun other member => allZero other (List.mem_cons_of_mem _ member))]

/-- **Preparing a transaction adds no ether**: the nonce moves and the fee is taken from the
sender. -/
theorem transaction_prepare_total {block : BlockContext} {state : State}
    {admitted : Transaction.Admitted} {tx : Jaune.Transaction} {prepared : Transaction.Prepared}
    (prepares : Transaction.prepare block state admitted tx = .ok prepared) :
    totalEther prepared.input.checkpoint.world.state ≤ totalEther state := by
  unfold Transaction.prepare at prepares
  obtain ⟨paid, charged, prepares⟩ := Except.bind_eq_ok prepares
  have subtracted : ∃ fee,
      (state.incrementNonce admitted.sender).subtractBalance admitted.sender fee = some paid := by
    unfold Option.toExcept at charged
    split at charged
    · cases charged
    · cases charged
      exact ⟨_, by assumption⟩
  obtain ⟨fee, feeTaken⟩ := subtracted
  have total := (totalEther_subtractBalance feeTaken).1
  rw [totalEther_incrementNonce] at total
  cases prepares
  change totalEther paid ≤ totalEther state
  omega

/-- A prepared transaction's top-level message is not static. -/
theorem transaction_prepare_dynamic {block : BlockContext} {state : State}
    {admitted : Transaction.Admitted} {tx : Jaune.Transaction} {prepared : Transaction.Prepared}
    (prepares : Transaction.prepare block state admitted tx = .ok prepared) :
    prepared.input.message.context.isStatic = false := by
  unfold Transaction.prepare at prepares
  obtain ⟨_, _, prepares⟩ := Except.bind_eq_ok prepares
  cases target : tx.type.to? <;> simp only [target, pure, Except.pure] at prepares <;>
    cases prepares <;> rfl

end Blanc.Chain
