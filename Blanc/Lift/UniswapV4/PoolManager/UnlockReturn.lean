import Blanc.Lift.UniswapV4.PoolManager.SyncSettleSlice
import Blanc.Lift.UniswapV4.PoolManager.LockFlag

/-! Storage effects of the deployed unlock callback's successful return block. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

private def worldOnlyTail : SFunc → Bool
  | .next n f => nextOpPreservesWorld n && worldOnlyTail f
  | .last .return_ => true
  | _ => false

private theorem tail_world {nd : Frame.Run.Node} {f : SFunc}
    (run : SFunc.RunSpine cert nd f none) (linear : worldOnlyTail f = true)
    (m : Frame.Run.Node) (mem : m ∈ Frame.Run.spine nd.run) :
    m.start.state.world = nd.start.state.world := by
  induction f generalizing nd with
  | next n f ih =>
    cases run with
    | next _ op next _ tail =>
      obtain ⟨preserves, rest⟩ := Bool.and_eq_true_iff.mp linear
      rw [spine_of_parentNext_some next, List.mem_cons] at mem
      rcases mem with rfl | mem
      · rfl
      · exact (ih tail rest mem).trans (NextOp.Run.world_eq_of_preservesWorld preserves op)
  | last l =>
    cases run with
    | last _ _ next _ =>
      rw [spine_of_parentNext_none next, List.mem_singleton] at mem
      rw [mem]
  | pcAt | dest | jump | branch | branchTo | callNext | ret | undefined => cases linear

private theorem finish_after {n nx m : Frame.Run.Node} (next : n.parentNext = some nx)
    (mem : m ∈ Frame.Run.spine n.run) (fin : IsFinishNode m = true) :
    m ∈ Frame.Run.spine nx.run := by
  rw [spine_of_parentNext_some next, List.mem_cons] at mem
  rcases mem with rfl | member
  · have terminal := (isFinishNode_end fin).1
    rw [next] at terminal
    cases terminal
  · exact member

private theorem unlock_relock_tail {nd m : Frame.Run.Node}
    (run : SFunc.RunSpine cert nd t_2381_c36 none)
    (mem : m ∈ Frame.Run.spine nd.run) (fin : IsFinishNode m = true) :
    let a := nd.start.context.recipient
    let w := nd.start.state.world
    let final := m.start.state.world
    final.state = w.state ∧
    (final.transientStorage.getD a .empty).get unlockedSlotU256 = 0 ∧
    (∀ k, k ≠ unlockedSlotU256 →
      (final.transientStorage.getD a .empty).get k = (w.transientStorage.getD a .empty).get k) ∧
    ∀ b, b ≠ a → final.transientStorage.getD b .empty = w.transientStorage.getD b .empty := by
  dsimp only
  dsimp only [t_2381_c36] at run
  cases run with | next _ op1 nx1 _ run =>
  cases run with | next _ op2 nx2 _ run =>
  cases run with | next _ op3 nx3 _ run =>
  cases run with | next _ op4 nx4 _ run =>
  cases run with | next _ op5 nx5 _ run =>
  cases run with | next _ op6 nx6 _ tail =>
  obtain ⟨stack4, _, w4⟩ := step_push op4
  obtain ⟨stack5, _, w5⟩ := step_push op5
  rw [stack4] at stack5
  obtain ⟨_, _, persistent, written, otherKey, otherAccount⟩ := step_tstore_world stack5 op6
  have w3 := NextOp.Run.world_eq_of_preservesWorld (by rfl) op3
  have before := w5.trans (w4.trans (w3.trans ((step_push op2).2.2.trans (step_push op1).2.2)))
  have ctx := (parentNext_context nx5).1.trans ((parentNext_context nx4).1.trans
    ((parentNext_context nx3).1.trans ((parentNext_context nx2).1.trans (parentNext_context nx1).1)))
  have last := tail_world tail (by decide +kernel) m
    (finish_after nx6 (finish_after nx5 (finish_after nx4 (finish_after nx3
      (finish_after nx2 (finish_after nx1 mem fin) fin) fin) fin) fin) fin)
  rw [ctx] at written otherKey otherAccount
  rw [before] at persistent otherKey otherAccount
  rw [last]
  exact ⟨persistent, written, otherKey, otherAccount⟩

/-- The deployed return block accepts a zero outstanding-delta count and clears the lock.
It preserves persistent storage and every other transient word at its finishing node. -/
theorem unlock_return_words {nd m : Frame.Run.Node} {out : Bytes} {sf : Frame.State}
    (run : SFunc.RunSpine cert nd t_2359_c36 none) (ok : nd.exit = .ok (.finished out sf))
    (mem : m ∈ Frame.Run.spine nd.run) (fin : IsFinishNode m = true) :
    let a := nd.start.context.recipient
    let w := nd.start.state.world
    let final := m.start.state.world
    (w.transientStorage.getD a .empty).get countSlotU256 = 0 ∧
    final.state = w.state ∧
    (final.transientStorage.getD a .empty).get unlockedSlotU256 = 0 ∧
    (∀ k, k ≠ unlockedSlotU256 →
      (final.transientStorage.getD a .empty).get k = (w.transientStorage.getD a .empty).get k) ∧
    ∀ b, b ≠ a → final.transientStorage.getD b .empty = w.transientStorage.getD b .empty := by
  dsimp only
  dsimp only [t_2359_c36] at run
  cases run with | dest _ nx0 burn run =>
  cases run with | next _ op1 nx1 _ run =>
  cases run with | next _ op2 nx2 _ run =>
  cases run with | next _ op3 nx3 _ run =>
  cases run with | next _ op4 nx4 _ run =>
  obtain ⟨slot, _, w2⟩ := step_push op2
  obtain ⟨count, _, w3⟩ := step_tload slot op3
  obtain ⟨dest, _, w4⟩ := step_push op4
  have before := w2.trans ((NextOp.Run.world_eq_of_preservesWorld (by rfl) op1).trans burn.world_eq)
  have ctx := (parentNext_context nx2).1.trans ((parentNext_context nx1).1.trans (parentNext_context nx0).1)
  have exitEq := (parentNext_context nx4).2.trans ((parentNext_context nx3).2.trans
    ((parentNext_context nx2).2.trans ((parentNext_context nx1).2.trans ((parentNext_context nx0).2.trans ok))))
  cases run with
  | succ _ _ _ _ nx5 _ reverted =>
    have exitRev := (parentNext_context nx5).2.trans exitEq
    exact False.elim (runp_revertOnly_fin (P := fun _ _ => False) (by decide +kernel)
      (reverted.toRunP (ex := .finished out sf) (VisitOf.self _) (fun _ => exitRev)))
  | zero _ _ nx5 popped tail =>
    have stack := popped.stack_eq
    rw [dest, count, before, ctx] at stack
    have zero := (List.cons.inj (List.cons.inj stack).2).1
    have rest := unlock_relock_tail tail (finish_after nx5 (finish_after nx4
      (finish_after nx3 (finish_after nx2 (finish_after nx1 (finish_after nx0 mem fin) fin) fin) fin) fin) fin) fin
    have world := popped.world_eq.trans (w4.trans (w3.trans before))
    have context := (parentNext_context nx5).1.trans ((parentNext_context nx4).1.trans
      ((parentNext_context nx3).1.trans ctx))
    dsimp only at rest
    rw [world, context] at rest
    exact ⟨zero, rest⟩

end Blanc.Lift.UniswapV4.PoolManager
