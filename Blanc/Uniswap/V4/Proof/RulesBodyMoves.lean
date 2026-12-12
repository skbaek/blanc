import Blanc.Uniswap.V4.Proof.RulesSpineMoves
import Blanc.Chain.CodePersists
import Blanc.Chain.HistoryInProgress
import Blanc.Chain.RootDeletion
import Blanc.Chain.SettleKept

/-!
# The token's rules over a block from the rules at its roots

For a rule book that reads only the token account, every operation outside the
interpreter roots preserves the words on which the rules depend. Preparing and
entering a root preserve those words from the operation's start. Fees, sweeps
and deletions preserve them from the root's settled world through the end of
the operation. Cancun settlement keeps the pre-existing token code and rules
out its deletion. An operation without an interpreter root leaves the words
unchanged.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.V4

private theorem rulesOver_no_roots {B : RuleBook} {start finish : World}
    (reads : ∀ a ∈ B.readAccounts, a = B.token.addr)
    (same : StorageUnchanged B.token.addr start.state finish.state) :
    RulesOver B start [] finish := by
  refine RulesOver.of_moves (fun m member => ?_) (fun _ _ _ member => ?_)
  · rw [movesOver_eq, movesFrom_nil, List.nil_append, List.mem_singleton] at member
    subst m
    exact MoveOK.of_words reads (words_eq_of_storage same)
  · rw [everywhere] at member
    cases member

private theorem rulesOver_cons_root {B : RuleBook} {start finish after : World} {made : Call}
    {inside rest : List Item}
    (entry : MoveOK B ⟨start, made.start, none⟩)
    (root : RulesOver B made.start [.call made inside after] after)
    (tail : RulesOver B after rest finish) :
    RulesOver B start (.call made inside after :: rest) finish := by
  have insideOK := root.callMoves
  have tailOK := tail.moveOK
  rw [movesOver_eq] at tailOK
  refine RulesOver.of_moves (fun m member => ?_) (fun c items returned member => ?_)
  · rw [movesOver_eq, movesFrom_call] at member
    rcases List.mem_append.mp member with member | last
    · rcases List.mem_cons.mp member with rfl | member
      · exact entry
      rcases List.mem_append.mp member with inner | member
      · exact insideOK.1 m inner
      rcases List.mem_cons.mp member with rfl | later
      · exact insideOK.2
      · exact tailOK m (List.mem_append_left _ later)
    · exact tailOK m (List.mem_append_right _ last)
  · rw [← List.singleton_append] at member
    rcases mem_everywhere_append.mp member with here | later
    · exact ⟨root.transferMost c items returned here, root.balanceTrue c items returned here⟩
    · exact ⟨tail.transferMost c items returned later, tail.balanceTrue c items returned later⟩

private theorem rulesOver_body_from {B : RuleBook} {block : BlockContext}
    {ops : List BodyOperation} {q : Body.InterimResult} {body : Body.RecordedResult}
    {start : World} {code : ByteArray}
    (reads : ∀ a ∈ B.readAccounts, a = B.token.addr)
    (nonempty : code.size ≠ 0) (ordinary : ¬ isValidDelegation code)
    (fork : CodePersistsFork block.fork)
    (initial : q.state.getCode B.token.addr = code)
    (atStart : StorageUnchanged B.token.addr start.state q.state)
    (ran : Body.runRecorded block q ops = .ok body)
    (roots : ∀ root ∈ body.executions, RootCodeAt root B.token.addr code →
      RulesOver B root.running.state.world [executionDid root] (settledWorld root)) :
    body.final.state.getCode B.token.addr = code ∧
      RulesOver B start (body.executions.map executionDid) (stateWorld body.final.state) := by
  induction ops generalizing q body start with
  | nil =>
    cases ran
    exact ⟨initial, rulesOver_no_roots reads atStart⟩
  | cons op ops ih =>
    unfold Body.runRecorded at ran
    obtain ⟨⟨record, next⟩, stepped, ran⟩ := Except.bind_eq_ok ran
    obtain ⟨⟨tail, final⟩, following, ran⟩ := Except.bind_eq_ok ran
    cases ran
    have persisted := stepRun_code_cancun nonempty ordinary fork.1 fork.2 initial stepped
    obtain ⟨nextCode, afterRoot, noRoot⟩ := op_account_settled_eq nonempty ordinary
      fork.1 initial stepped (fun root entered => by
        rw [← stepRecorded_root_deletions fork.1 stepped entered, Std.HashSet.mem_toList]
        exact persisted.2)
    cases entered : record.execution? with
    | none =>
      simp only [Body.RecordedResult.executions, List.filterMap_cons, entered] at roots ⊢
      exact ih nextCode (atStart.trans (noRoot entered)) following roots
    | some root =>
      simp only [Body.RecordedResult.executions, List.filterMap_cons, entered,
        List.map_cons] at roots ⊢
      have rootCode := stepRun_root_code nonempty ordinary fork.1 initial stepped entered
      have checkpointProtected : root.frame.checkpoint.world.state.Protected B.token.addr := by
        apply protected_of_code
        change (root.frame.checkpoint.world.state.getCode B.token.addr).size ≠ 0
        rwa [rootCode.checkpoint]
      have entry := (enterWith_keeps_account B.token.addr root.frame root.frame.checkpoint
        checkpointProtected rootCode.depositOther).1 root.running root.entered
      have checkpoint := stepRun_root_checkpoint_storage nonempty ordinary fork.1 initial stepped entered
      have entryMove : MoveOK B ⟨start, root.running.state.world, none⟩ :=
        MoveOK.of_words reads (words_eq_of_storage (entry.storage.trans (checkpoint.trans atStart)))
      obtain ⟨finalCode, tailRules⟩ := ih nextCode (afterRoot root entered) following
        (fun other member => roots other (List.mem_cons_of_mem _ member))
      refine ⟨finalCode, ?_⟩
      have rootRules := roots root List.mem_cons_self rootCode
      unfold executionDid at rootRules ⊢
      exact rulesOver_cons_root entryMove rootRules tailRules

/-- Per-root rules give the rules over an accepted schedule of recorded body operations. The
token's original code is present at every root's checkpoint and entry, and at the final state. -/
theorem rulesOver_body {B : RuleBook} {block : BlockContext} {ops : List BodyOperation}
    {q : Body.InterimResult} {body : Body.RecordedResult} {code : ByteArray}
    (reads : ∀ a ∈ B.readAccounts, a = B.token.addr)
    (nonempty : code.size ≠ 0) (ordinary : ¬ isValidDelegation code)
    (fork : CodePersistsFork block.fork)
    (initial : q.state.getCode B.token.addr = code)
    (ran : Body.runRecorded block q ops = .ok body)
    (roots : ∀ root ∈ body.executions, RootCodeAt root B.token.addr code →
      RulesOver B root.running.state.world [executionDid root] (settledWorld root)) :
    body.final.state.getCode B.token.addr = code ∧
      RulesOver B (stateWorld q.state) (body.executions.map executionDid) (stateWorld body.final.state) :=
  rulesOver_body_from reads nonempty ordinary fork initial (StorageUnchanged.refl _ _) ran roots

/-- On a manager fork, the whole accepted block obeys the rules if each interpreter root does. -/
theorem rulesInBlock_of_roots {B : RuleBook} {cfg : ChainConfig} (r : Block.Run cfg)
    {code : ByteArray} (reads : ∀ a ∈ B.readAccounts, a = B.token.addr)
    (nonempty : code.size ≠ 0) (ordinary : ¬ isValidDelegation code)
    (fork : r.fork ∈ managerForks) (initial : r.parent.state.getCode B.token.addr = code)
    (roots : ∀ root ∈ r.body.executions, RootCodeAt root B.token.addr code →
      RulesOver B root.running.state.world [executionDid root] (settledWorld root)) :
    r.post.state.getCode B.token.addr = code ∧ RulesInBlock B r := by
  have ran := r.run_eq
  unfold Block.runBodyRecorded at ran
  obtain ⟨_, _, ran⟩ := Except.bind_eq_ok ran
  obtain ⟨⟨records, final⟩, bodyRan, ran⟩ := Except.bind_eq_ok ran
  have bodyEq := (Except.ok.inj ran).symm
  have post := r.post_state
  rw [bodyEq] at post roots
  unfold RulesInBlock blockDid
  rw [bodyEq, ← post]
  exact rulesOver_body reads nonempty ordinary (codePersistsFork_of_mem fork) initial bodyRan roots

/-- The pre-execution calls and earlier transactions give the rules over what an unfinished
block has done so far, and preserve the token's code where the next transaction starts. -/
theorem rulesOver_didSoFar {hist : History} {B : RuleBook} (landing : BlockInProgress hist)
    {code : ByteArray} (reads : ∀ a ∈ B.readAccounts, a = B.token.addr)
    (nonempty : code.size ≠ 0) (ordinary : ¬ isValidDelegation code)
    (initial : hist.now.state.getCode B.token.addr = code)
    (roots : ∀ root ∈ landing.pre.executions ++ landing.txs.executions,
      RootCodeAt root B.token.addr code →
      RulesOver B root.running.state.world [executionDid root] (settledWorld root)) :
    landing.state.getCode B.token.addr = code ∧
      RulesOver B (stateWorld hist.now.state) (didSoFar landing) landing.world := by
  have ran := runRecorded_joined landing.preRan landing.txsRan
  have result := rulesOver_body reads nonempty ordinary (codePersistsFork_of_mem landing.fork_mem)
    initial ran (by rw [executions_joined]; exact roots)
  rw [executions_joined] at result
  exact result

end Blanc.V4.Headline
