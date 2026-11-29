import Blanc.Lift.SpineHashes
import Blanc.Lift.UniswapV4.PoolManager.SyncSettleSlice
import Blanc.Lift.UniswapV4.PoolManager.SwapWorldKit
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
  have ctx := (Blanc.Lift.parentNext_context nx5).1.trans ((Blanc.Lift.parentNext_context nx4).1.trans
    ((Blanc.Lift.parentNext_context nx3).1.trans ((Blanc.Lift.parentNext_context nx2).1.trans (Blanc.Lift.parentNext_context nx1).1)))
  have last := tail_world tail (by decide +kernel) m
    (finish_after nx6 (finish_after nx5 (finish_after nx4 (finish_after nx3
      (finish_after nx2 (finish_after nx1 mem fin) fin) fin) fin) fin) fin)
  rw [ctx] at written otherKey otherAccount
  rw [before] at persistent otherKey otherAccount
  rw [last]
  exact ⟨persistent, written, otherKey, otherAccount⟩

/-- The return segment clears the manager's lock after all posted deltas net to zero. -/
def UnlockReturnWords (nd m : Frame.Run.Node) : Prop :=
    let a := nd.start.context.recipient
    let w := nd.start.state.world
    let final := m.start.state.world
    (w.transientStorage.getD a .empty).get countSlotU256 = 0 ∧
    final.state = w.state ∧
    (final.transientStorage.getD a .empty).get unlockedSlotU256 = 0 ∧
    (∀ k, k ≠ unlockedSlotU256 →
      (final.transientStorage.getD a .empty).get k = (w.transientStorage.getD a .empty).get k) ∧
    ∀ b, b ≠ a → final.transientStorage.getD b .empty = w.transientStorage.getD b .empty

/-- The deployed return block accepts a zero outstanding-delta count and clears the lock.
It preserves persistent storage and every other transient word at its finishing node. -/
theorem unlock_return_words {nd m : Frame.Run.Node} {out : Bytes} {sf : Frame.State}
    (run : SFunc.RunSpine cert nd t_2359_c36 none) (ok : nd.exit = .ok (.finished out sf))
    (mem : m ∈ Frame.Run.spine nd.run) (fin : IsFinishNode m = true) :
    UnlockReturnWords nd m := by
  dsimp only [UnlockReturnWords]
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
  have ctx := (Blanc.Lift.parentNext_context nx2).1.trans ((Blanc.Lift.parentNext_context nx1).1.trans (Blanc.Lift.parentNext_context nx0).1)
  have exitEq := (Blanc.Lift.parentNext_context nx4).2.trans ((Blanc.Lift.parentNext_context nx3).2.trans
    ((Blanc.Lift.parentNext_context nx2).2.trans ((Blanc.Lift.parentNext_context nx1).2.trans ((Blanc.Lift.parentNext_context nx0).2.trans ok))))
  cases run with
  | succ _ _ _ _ nx5 _ reverted =>
    have exitRev := (Blanc.Lift.parentNext_context nx5).2.trans exitEq
    exact False.elim (runp_revertOnly_fin (P := fun _ _ => False) (by decide +kernel)
      (reverted.toRunP (ex := .finished out sf) (VisitOf.self _) (fun _ => exitRev)))
  | zero _ _ nx5 popped tail =>
    have stack := popped.stack_eq
    rw [dest, count, before, ctx] at stack
    have zero := (List.cons.inj (List.cons.inj stack).2).1
    have rest := unlock_relock_tail tail (finish_after nx5 (finish_after nx4
      (finish_after nx3 (finish_after nx2 (finish_after nx1 (finish_after nx0 mem fin) fin) fin) fin) fin) fin) fin
    have world := popped.world_eq.trans (w4.trans (w3.trans before))
    have context := (Blanc.Lift.parentNext_context nx5).1.trans ((Blanc.Lift.parentNext_context nx4).1.trans
      ((Blanc.Lift.parentNext_context nx3).1.trans ctx))
    dsimp only at rest
    rw [world, context] at rest
    exact ⟨zero, rest⟩

private def decodesReturn : SFunc → Bool
  | .next n f => nextOpPreservesWorld n && decodesReturn f
  | .dest f => decodesReturn f
  | .branch f g => decodesReturn f && decodesReturn g
  | .jump k => k == 36
  | .callNext k f => k == 138 && decodesReturn f
  | .last .revert => true
  | _ => false

/-- A successful callback decoder reaches the count check with the same world. -/
private def ReachesCountCheck (nd m : Frame.Run.Node) : Prop :=
  ∃ gate, SFunc.RunSpine cert gate t_2359_c36 none ∧ m ∈ Frame.Run.spine gate.run ∧
    gate.start.context = nd.start.context ∧ gate.start.state.world = nd.start.state.world ∧
    gate.exit = nd.exit

private theorem transfer_count_check {a b m : Frame.Run.Node}
    (ctx : b.start.context = a.start.context) (world : b.start.state.world = a.start.state.world)
    (exit : b.exit = a.exit) (found : ReachesCountCheck b m) : ReachesCountCheck a m := by
  obtain ⟨gate, run, mem, c, w, e⟩ := found
  exact ⟨gate, run, mem, c.trans ctx, w.trans world, e.trans exit⟩

private theorem decoder_count_check {nd m : Frame.Run.Node} {f : SFunc}
    {out : Bytes} {sf : Frame.State} (run : SFunc.RunSpine cert nd f none)
    (decoder : decodesReturn f = true) (ok : nd.exit = .ok (.finished out sf))
    (mem : m ∈ Frame.Run.spine nd.run) (fin : IsFinishNode m = true) : ReachesCountCheck nd m := by
  induction f generalizing nd with
  | next n f ih =>
    obtain ⟨preserves, rest⟩ := Bool.and_eq_true_iff.mp decoder
    cases run with | next _ op nx _ tail =>
    obtain ⟨c, e⟩ := Blanc.Lift.parentNext_context nx
    exact transfer_count_check c (NextOp.Run.world_eq_of_preservesWorld preserves op) e
      (ih tail rest (e.trans ok) (finish_after nx mem fin))
  | dest f ih =>
    cases run with | dest _ nx burn tail =>
    obtain ⟨c, e⟩ := Blanc.Lift.parentNext_context nx
    exact transfer_count_check c burn.world_eq e (ih tail decoder (e.trans ok) (finish_after nx mem fin))
  | branch f g left right =>
    obtain ⟨hf, hg⟩ := Bool.and_eq_true_iff.mp decoder
    cases run with
    | zero _ _ nx pb tail =>
      obtain ⟨c, e⟩ := Blanc.Lift.parentNext_context nx
      exact transfer_count_check c pb.world_eq e (left tail hf (e.trans ok) (finish_after nx mem fin))
    | succ _ _ _ _ nx pb tail =>
      obtain ⟨c, e⟩ := Blanc.Lift.parentNext_context nx
      exact transfer_count_check c pb.world_eq e (right tail hg (e.trans ok) (finish_after nx mem fin))
  | jump k =>
    have key : k = 36 := beq_iff_eq.mp decoder
    subst k
    cases run with | jump _ hg _ nx pb tail =>
    have entry : cert.prog[36]? = some t_2359_c36 := rfl
    cases Option.some.inj (hg.symm.trans entry)
    exact ⟨_, tail, finish_after nx mem fin, (Blanc.Lift.parentNext_context nx).1, pb.world_eq, (Blanc.Lift.parentNext_context nx).2⟩
  | callNext k f ih =>
    obtain ⟨hk, rest⟩ := Bool.and_eq_true_iff.mp decoder
    have key : k = 138 := beq_iff_eq.mp hk
    subst k
    have entry : cert.prog[138]? = some t_2e2e_c138 := rfl
    obtain ⟨nx, mid, d, hn, pop, callee, _, hm, cont⟩ := run.internalCall_before_boundary
      (entry := fun _ => false) (fun _ _ bad => by cases bad) entry (by decide +kernel)
      mem (by rw [fin, Bool.or_true])
    obtain ⟨c, e⟩ := Blanc.Lift.parentNext_context hn
    have ce := callee.end_context
    have w := callee.world_eq_of_tree entriesNoWorldWrite_ok (by decide +kernel)
    exact transfer_count_check (ce.1.trans c) (w.trans pop.world_eq) (ce.2.trans e)
      (ih cont rest (ce.2.trans (e.trans ok)) hm)
  | last l =>
    cases l with
    | revert =>
      exact False.elim (runp_revertOnly_fin (P := fun _ _ => False) (f := .last .revert) rfl
        (run.toRunP (ex := .finished out sf) (VisitOf.self _) (fun _ => ok)))
    | _ => cases decoder
  | pcAt | branchTo | ret | undefined => cases decoder

private theorem reaches_after_step {n nx m : Frame.Run.Node}
    (next : n.parentNext = some nx) (world : nx.start.state.world = n.start.state.world)
    {out : Bytes} {sf : Frame.State} (ok : n.exit = .ok (.finished out sf))
    (mem : m ∈ Frame.Run.spine n.run) (fin : IsFinishNode m = true)
    (tail : nx.exit = .ok (.finished out sf) → m ∈ Frame.Run.spine nx.run → ReachesCountCheck nx m) :
    ReachesCountCheck n m :=
  let ce := Blanc.Lift.parentNext_context next
  transfer_count_check ce.1 world ce.2 (tail (ce.2.trans ok) (finish_after next mem fin))

private theorem resumed_check {nd m : Frame.Run.Node} {out : Bytes} {sf : Frame.State}
    (run : SFunc.RunSpine cert nd t_2353_c218 none) (ok : nd.exit = .ok (.finished out sf))
    (mem : m ∈ Frame.Run.spine nd.run) (fin : IsFinishNode m = true) : ReachesCountCheck nd m := by
  dsimp only [t_2353_c218] at run
  cases run with | next _ op1 h1 _ run =>
  apply reaches_after_step h1 (step_push op1).2.2 ok mem fin
  intro ok mem
  cases run with | next _ op2 h2 _ run =>
  apply reaches_after_step h2 (NextOp.Run.world_eq_of_preservesWorld (by rfl) op2) ok mem fin
  intro ok mem
  cases run with | next _ op3 h3 _ run =>
  apply reaches_after_step h3 (step_push op3).2.2 ok mem fin
  intro ok mem
  cases run with
  | zero _ _ nx pb tail =>
    apply reaches_after_step nx pb.world_eq ok mem fin
    exact fun _ member => ⟨_, tail, member, rfl, rfl, rfl⟩
  | succ _ _ _ _ nx pb tail =>
    apply reaches_after_step nx pb.world_eq ok mem fin
    exact fun good member => decoder_count_check tail (by decide +kernel) good member fin

/-- Every successful resumption after the unlock callback reaches the same zero-count check
and relocks with the callback's other storage effects preserved. -/
theorem unlock_after_callback_words {nd m : Frame.Run.Node} {out : Bytes} {sf : Frame.State}
    (run : SFunc.RunSpine cert nd
      (.next (.plain (.swap 0)) (.next (.plain (.dup 1)) (.next (.plain .iszero)
        (.next (.push [0x24, 0xc2] (by decide)) (.branch t_2353_c218 t_24c2_c218))))) none)
    (ok : nd.exit = .ok (.finished out sf)) (mem : m ∈ Frame.Run.spine nd.run)
    (fin : IsFinishNode m = true) : UnlockReturnWords nd m := by
  suffices reaches : ReachesCountCheck nd m by
    obtain ⟨gate, tail, member, c, w, e⟩ := reaches
    have words := unlock_return_words tail (e.trans ok) member fin
    unfold UnlockReturnWords at words ⊢
    rwa [c, w] at words
  cases run with | next _ op h _ run =>
  apply reaches_after_step h (NextOp.Run.world_eq_of_preservesWorld (by rfl) op) ok mem fin
  intro ok mem
  cases run with | next _ op h _ run =>
  apply reaches_after_step h (NextOp.Run.world_eq_of_preservesWorld (by rfl) op) ok mem fin
  intro ok mem
  cases run with | next _ op h _ run =>
  apply reaches_after_step h (NextOp.Run.world_eq_of_preservesWorld (by rfl) op) ok mem fin
  intro ok mem
  cases run with | next _ op h _ run =>
  apply reaches_after_step h (step_push op).2.2 ok mem fin
  intro ok mem
  cases run with
  | zero _ _ nx pb tail =>
    apply reaches_after_step nx pb.world_eq ok mem fin
    exact fun good member => resumed_check tail good member fin
  | succ _ _ _ _ nx _ reverted =>
    have bad := runp_revertOnly_fin (P := fun _ _ => False) (f := t_24c2_c218) (by decide +kernel)
      (reverted.toRunP (ex := .finished out sf) (VisitOf.self _)
        (fun _ => (Blanc.Lift.parentNext_context nx).2.trans ok))
    exact bad.elim

end Blanc.Lift.UniswapV4.PoolManager
