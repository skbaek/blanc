import Blanc.Chain.CodePersists
import Blanc.Chain.HistoryInProgress
import Blanc.Chain.RootDeletion
import Blanc.Chain.SettleKept

/-!
# Storage properties carried by recorded body operations

Under EIP-6780 and without state gas, a pre-existing account with ordinary code survives
each operation. Outside the interpreter root the operation preserves the account's storage.
A property carried from checkpoint to settlement at each root therefore holds at every root
checkpoint and at the end of the schedule.
-/

namespace Blanc.Chain

open Jaune PlaceCarry

/-- On a code-persistence fork, an operation keeps the code and the storage of its settled
root. If it entered no root, it keeps the starting storage. -/
theorem op_account_settled_cancun {block : BlockContext} {q next : Body.InterimResult}
    {op : BodyOperation} {rec : Body.OperationResult} {a : Address} {code : ByteArray}
    (nonempty : code.size ≠ 0) (ordinary : ¬ isValidDelegation code)
    (fork : CodePersistsFork block.fork) (initial : q.state.getCode a = code)
    (stepped : Body.stepRecorded block q op = .ok (rec, next)) :
    next.state.getCode a = code ∧
      (∀ root, rec.execution? = some root →
        (next.state.get a).storage = ((settledWorld root).state.get a).storage) ∧
      (rec.execution? = none → StorageUnchanged a q.state next.state) := by
  have persisted := stepRun_code_cancun nonempty ordinary fork.1 fork.2 initial stepped
  exact op_account_settled_eq nonempty ordinary fork.1 initial stepped (fun root entered => by
    rw [← stepRecorded_root_deletions fork.1 stepped entered, Std.HashSet.mem_toList]
    exact persisted.2)

/-- A recorded body carries a property of an account's words if each root carries it from
checkpoint to settlement, given the account's code at the root and the property at its
checkpoint. The original code and the property hold at the end, and both inputs to the root
obligation hold for every recorded root. -/
theorem body_storage_carry {block : BlockContext} {q : Body.InterimResult}
    {ops : List BodyOperation} {body : Body.RecordedResult} {a : Address} {code : ByteArray}
    {P : (U256 → U256) → Prop}
    (nonempty : code.size ≠ 0) (ordinary : ¬ isValidDelegation code)
    (fork : CodePersistsFork block.fork) (initial : q.state.getCode a = code)
    (ran : Body.runRecorded block q ops = .ok body)
    (roots : ∀ root ∈ body.executions, RootCodeAt root a code →
      P (wordsOf a root.frame.checkpoint.world) → P (wordsOf a (settledWorld root)))
    (seed : P (wordsOf a (stateWorld q.state))) :
    body.final.state.getCode a = code ∧ P (wordsOf a (stateWorld body.final.state)) ∧
      ∀ root ∈ body.executions, RootCodeAt root a code ∧
        P (wordsOf a root.frame.checkpoint.world) := by
  induction ops generalizing q body with
  | nil =>
    cases ran
    exact ⟨initial, seed, fun _ member => nomatch member⟩
  | cons op rest ih =>
    unfold Body.runRecorded at ran
    obtain ⟨⟨record, next⟩, stepped, ran⟩ := Except.bind_eq_ok ran
    obtain ⟨⟨tail, final⟩, following, ran⟩ := Except.bind_eq_ok ran
    cases ran
    obtain ⟨nextCode, afterRoot, noRoot⟩ :=
      op_account_settled_cancun nonempty ordinary fork initial stepped
    cases entered : record.execution? with
    | none =>
      simp only [Body.RecordedResult.executions, List.filterMap_cons, entered] at roots ⊢
      have nextSeed : P (wordsOf a (stateWorld next.state)) := by
        rw [words_eq_of_storage (w := stateWorld q.state) (w' := stateWorld next.state)
          (noRoot entered)]
        exact seed
      exact ih (body := ⟨tail, final⟩) nextCode following roots nextSeed
    | some root =>
      simp only [Body.RecordedResult.executions, List.filterMap_cons, entered] at roots ⊢
      have rootCode := stepRun_root_code nonempty ordinary fork.1 initial stepped entered
      have checkpoint : P (wordsOf a root.frame.checkpoint.world) := by
        rw [words_eq_of_storage (w := stateWorld q.state)
          (stepRun_root_checkpoint_storage nonempty ordinary fork.1 initial stepped entered)]
        exact seed
      have nextSeed : P (wordsOf a (stateWorld next.state)) := by
        rw [words_eq_of_storage (w := settledWorld root) (afterRoot root entered)]
        exact roots root List.mem_cons_self rootCode checkpoint
      obtain ⟨finalCode, finalSeed, seen⟩ := ih (body := ⟨tail, final⟩) nextCode following
        (fun other member => roots other (List.mem_cons_of_mem _ member)) nextSeed
      refine ⟨finalCode, finalSeed, fun other member => ?_⟩
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨rootCode, checkpoint⟩
      · exact seen other member

/-- Carry a storage property from the parent to the post-state of an accepted block, observing
the code and the property at each recorded root's checkpoint. -/
theorem block_storage_carry {cfg : ChainConfig} (r : Block.Run cfg)
    {a : Address} {code : ByteArray} {P : (U256 → U256) → Prop}
    (nonempty : code.size ≠ 0) (ordinary : ¬ isValidDelegation code)
    (fork : CodePersistsFork r.fork) (initial : r.parent.state.getCode a = code)
    (roots : ∀ root ∈ r.body.executions, RootCodeAt root a code →
      P (wordsOf a root.frame.checkpoint.world) → P (wordsOf a (settledWorld root)))
    (seed : P (wordsOf a (stateWorld r.parent.state))) :
    r.post.state.getCode a = code ∧ P (wordsOf a (stateWorld r.post.state)) ∧
      ∀ root ∈ r.body.executions, RootCodeAt root a code ∧
        P (wordsOf a root.frame.checkpoint.world) := by
  have ran := r.run_eq
  unfold Block.runBodyRecorded at ran
  obtain ⟨_, _, ran⟩ := Except.bind_eq_ok ran
  obtain ⟨⟨records, final⟩, bodyRan, ran⟩ := Except.bind_eq_ok ran
  have bodyEq := (Except.ok.inj ran).symm
  have post := r.post_state
  rw [bodyEq] at post roots ⊢
  rw [← post]
  exact body_storage_carry (body := ⟨records, final⟩) nonempty ordinary fork initial bodyRan roots seed

/-- Carry a storage property over two consecutive recorded schedules, such as the system
calls and the earlier transactions of a block in progress. -/
theorem body_storage_carry_joined {block : BlockContext} {q : Body.InterimResult}
    {first second : List BodyOperation} {left right : Body.RecordedResult}
    {a : Address} {code : ByteArray} {P : (U256 → U256) → Prop}
    (nonempty : code.size ≠ 0) (ordinary : ¬ isValidDelegation code)
    (fork : CodePersistsFork block.fork) (initial : q.state.getCode a = code)
    (ranFirst : Body.runRecorded block q first = .ok left)
    (ranSecond : Body.runRecorded block left.final second = .ok right)
    (roots : ∀ root ∈ left.executions ++ right.executions, RootCodeAt root a code →
      P (wordsOf a root.frame.checkpoint.world) → P (wordsOf a (settledWorld root)))
    (seed : P (wordsOf a (stateWorld q.state))) :
    right.final.state.getCode a = code ∧ P (wordsOf a (stateWorld right.final.state)) ∧
      ∀ root ∈ left.executions ++ right.executions, RootCodeAt root a code ∧
        P (wordsOf a root.frame.checkpoint.world) := by
  have carried := body_storage_carry nonempty ordinary fork initial
    (runRecorded_joined ranFirst ranSecond) (by rw [executions_joined]; exact roots) seed
  rw [executions_joined] at carried
  exact carried

end Blanc.Chain
