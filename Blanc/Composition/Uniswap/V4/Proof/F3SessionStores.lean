import Blanc.Composition.Uniswap.V4.Headline.Withdrawal
import Blanc.Lift.StepFacts

/-! # Balance readers at the manager's own stores

A generic token may read the manager's persistent storage. The withdrawal
book's existing separation premise rules this out. No separation is needed
for a transient store or for the native currency.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.V4 Blanc.V4.Headline

variable {ctx : CallContext} {s s' : Frame.State} {key value : U256} {rest : List U256}

/-- One manager store preserves its ether and the entire balance function
of any token that does not read the manager's own account. -/
theorem manager_store_readers (recipient : ctx.recipient = manager)
    (stack : s.stack = key :: value :: rest) (step : NextOp.Run ctx s (.plain .sstore) s') :
    etherBalance s'.world = etherBalance s.world ∧
    ∀ t : Token, manager ∉ t.reads → t.balance s'.world = t.balance s.world := by
  obtain ⟨_, _, _, _, _, other, native⟩ := step_sstore_world stack step
  constructor
  · unfold etherBalance State.balance
    rw [native]
  · intro t disjoint
    apply t.balance_local
    intro a read k
    have ne : a ≠ ctx.recipient := fun same => disjoint (same.trans recipient ▸ read)
    rw [other a ne]

theorem book_store_readers {B : RuleBook} {hist : History} (reads : BookReadsApart B hist)
    (recipient : ctx.recipient = manager) (stack : s.stack = key :: value :: rest)
    (step : NextOp.Run ctx s (.plain .sstore) s') :
    B.token.balance s'.world = B.token.balance s.world :=
  (manager_store_readers recipient stack step).2 B.token fun mem =>
    (reads manager (List.mem_cons_of_mem _ (List.mem_append_left _ mem))).1 rfl

/-- The transient writes that post deltas and update their count do
not modify any part of persistent state. -/
theorem posting_store_readers (stack : s.stack = key :: value :: rest)
    (step : NextOp.Run ctx s (.plain .tstore) s') :
    etherBalance s'.world = etherBalance s.world ∧
    ∀ t : Token, t.balance s'.world = t.balance s.world := by
  have state := (step_tstore_world stack step).2.2.1
  constructor
  · unfold etherBalance
    rw [state]
  · exact fun t => t.balance_local _ _ fun _ _ _ => by rw [state]

end Blanc.V4.Proof
