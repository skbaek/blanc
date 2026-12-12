import Blanc.Composition.Uniswap.V4.Proof.RulesSpineMoves

/-!
# Token rules for a single call and a recorded root

The moves inside the call, its return, and the rules for its nested calls are enough to
assemble `RulesOver` for a singleton call. A recorded root's return uses either its
successful settlement or its checkpoint.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry

/-- Assemble the rules over one call from its committed moves, storage agreement on return,
and the rules for the call itself and its children. -/
theorem RulesOver.of_call {B : RuleBook} {made : Call} {inside : List Item} {after : World}
    (reads : ∀ a ∈ B.readAccounts, a = B.token.addr)
    (moves :
      let inner := movesFrom B.token.addr
        (if entersToken B.token.addr made then some made else none) made.start inside
      (∀ m ∈ inner.1, MoveOK B m) ∧ wordsOf B.token.addr inner.2 = wordsOf B.token.addr after)
    (outer : TransferTakesAtMost B made inside after ∧ BalanceAnsweredTruly B made)
    (children : ∀ c body post, Item.call c body post ∈ everywhere inside →
      TransferTakesAtMost B c body post ∧ BalanceAnsweredTruly B c) :
    RulesOver B made.start [.call made inside after] after := by
  apply RulesOver.of_moves
  · intro m member
    rw [movesOver_eq, movesFrom_call, movesFrom_nil] at member
    rcases List.mem_append.mp member with member | member
    · rcases List.mem_cons.mp member with rfl | member
      · exact MoveOK.of_words reads rfl
      rcases List.mem_append.mp member with member | member
      · exact moves.1 m member
      · have eq := List.mem_singleton.mp member
        subst m
        exact MoveOK.of_words reads moves.2.symm
    · have eq := List.mem_singleton.mp member
      subst m
      exact MoveOK.of_words reads rfl
  · intro c body post member
    simp only [everywhere, List.append_nil, List.mem_cons] at member
    rcases member with eq | member
    · cases eq
      exact outer
    · exact children c body post member

private theorem root_call_rules {B : RuleBook} {made : Call} {inside : List Item} {after : World}
    (caller : made.caller = none) :
    TransferTakesAtMost B made inside after ∧ BalanceAnsweredTruly B made := by
  constructor
  · intro amount transfer
    simp only [transferBy?, caller] at transfer
    cases transfer
  · rintro ⟨_, isCaller, _⟩
    rw [caller] at isCaller
    cases isCaller

/-- Assemble the rules over the view of a recorded root. The token's code protects its
checkpoint storage on entry. A failed root restores that checkpoint. A committing root
retains the exit storage, so only its committed moves and nested calls need checking. -/
theorem RulesOver.of_executionDid {B : RuleBook} (root : TopLevel.Execution)
    (reads : ∀ a ∈ B.readAccounts, a = B.token.addr)
    (coded : (root.frame.checkpoint.world.state.get B.token.addr).code.size ≠ 0)
    (depositOther :
      root.frame.message.kind = .call ∨ root.frame.message.context.recipient ≠ B.token.addr)
    (moves : succeeded root.settled = true →
      let made : Call := ⟨none, root.frame.message, true, root.running.state.world, root.settled⟩
      let inner := movesFrom B.token.addr
        (if entersToken B.token.addr made then some made else none) made.start (did root.run)
      (∀ m ∈ inner.1, MoveOK B m) ∧
        ∀ e, root.outcome = .ok e → wordsOf B.token.addr inner.2 = wordsOf B.token.addr e.state.world)
    (calls : succeeded root.settled = true →
      ∀ c body post, Item.call c body post ∈ everywhere (did root.run) →
        TransferTakesAtMost B c body post ∧ BalanceAnsweredTruly B c) :
    RulesOver B root.running.state.world [executionDid root] (settledWorld root) := by
  let made : Call := ⟨none, root.frame.message, true, root.running.state.world, root.settled⟩
  change RulesOver B made.start
    [.call made (if succeeded root.settled then did root.run else []) (settledWorld root)]
    (settledWorld root)
  by_cases kept : succeeded root.settled = true
  · rw [ite_eq_left kept]
    refine RulesOver.of_call (made := made) reads ⟨(moves kept).1, ?_⟩
      (root_call_rules rfl) (calls kept)
    have commits : Frame.settlementCommits root.frame root.outcome = true := by
      rw [← succeeded_bind_settle]
      exact kept
    obtain ⟨o, gas, meters, w, sub, trail, hs⟩ := Frame.settlementCommits_iff.mp commits
    obtain ⟨e, outcome, settlement⟩ := Except.bind_eq_ok hs
    have settled : root.settled = .ok (.success o gas meters w sub trail) := hs
    have after : settledWorld root = w := by rw [settledWorld, settled]
    rw [after]
    exact ((moves kept).2 e outcome).trans
      (words_eq_of_storage ((settle_world settlement).2 B.token.addr depositOther).storage).symm
  · rw [ite_eq_right kept]
    apply RulesOver.of_call (made := made) reads
    · rw [movesFrom_nil]
      refine ⟨(fun _ member => nomatch member), ?_⟩
      have failed : Frame.settlementCommits root.frame root.outcome = false := by
        rw [← succeeded_bind_settle]
        exact Bool.eq_false_iff.mpr kept
      rw [settledWorld_of_not_commits failed]
      exact words_eq_of_storage
        ((enterWith_keeps_account B.token.addr root.frame root.frame.checkpoint
          (protected_of_code coded) depositOther).1 root.running root.entered).storage
    · exact root_call_rules rfl
    · intro _ _ _ member
      rw [everywhere] at member
      exact nomatch member

end Blanc.V4.Headline
