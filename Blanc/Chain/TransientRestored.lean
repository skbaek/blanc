import Blanc.Chain.SpineCarry
import Blanc.Chain.SpineInvariant
import Blanc.Chain.WordsHistoryMessage

/-!
# A transient word every frame of one account restores is restored by every frame

Goal `blanc-uniswap-line-v1`, C2 unit U1. Contract-neutral.

A lock kept in transient storage (Uniswap v4's unlock flag, the position manager's locker) is set
and cleared by its own account's frames. If every finished frame running as `a` returns word `k`
of `a`'s transient storage to its entry value, given that the calls it makes do, then every
finished frame does, and every call returns its caller to the word as at the call site
(`transient_restored`). The proof is by strong induction on frames:

* a call that does not commit resumes at the call site's transient storage
  (`parentNext_rollback_words`); a call that finished at entry leaves transient storage alone;
* a frame not running as `a` keeps `a` at every step (`step_keeps`), so the word is constant on
  its spine; its kept calls restore by the induction hypothesis;
* a frame running as `a` restores by the hypothesis, its calls by the induction hypothesis.

`a` must be protected (nonzero nonce or code) where the frame starts; protection grows along every
run (`spine_protected`). A creation the frame of `a` spawns at `a` itself is excluded from
`CallsRestore` (it cannot happen when `a` holds code, `create_recipient_ne`).

Intended instantiation (C2, the lock): `a := Posm.addr`, `k` the locker slot; `own` is the
position manager's `lockRestored` walk, which reads `CallsRestore` for the calls it makes.
-/

namespace Blanc.Chain

open Jaune CallView

/-- A finished exit of frame `F` has word `k` of `a`'s transient storage as `F` was entered. -/
def Restores (a : Address) (k : Nat) (F : Frame.Run.Node) : Prop :=
  ∀ e, F.exit = .ok e → Frame.rawFinished F.exit = true →
    tload a e.state.world k = tload a F.start.state.world k

/-- Every call on the spine of `F` (other than a creation at `a`) returns its caller to word `k`
of `a`'s transient storage as at the call site. -/
def CallsRestore (a : Address) (k : Nat) (F : Frame.Run.Node) : Prop :=
  ∀ n ∈ Frame.Run.spine F.run, ∀ f, n.head.spawned? = some f →
    (f.message.kind = .call ∨ f.message.context.recipient ≠ a) →
    ∀ m, n.parentNext = some m → tload a m.start.state.world k = tload a n.start.state.world k

private theorem tload_of_transient {a : Address} {w w' : World} (k : Nat)
    (h : w'.transientStorage = w.transientStorage) : tload a w' k = tload a w k := by
  unfold tload
  rw [h]

/-- **Protection grows along a spine.** -/
theorem spine_protected {a : Address} {F : Frame.Run.Node}
    (prot : F.start.state.world.state.Protected a) :
    ∀ n ∈ Frame.Run.spine F.run, n.start.state.world.state.Protected a := by
  refine spine_all_of_edges (P := fun w => w.state.Protected a) prot ?_
  intro w _ m next before
  rcases w with ⟨r, out, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd =>
    simp only [Frame.Run.Node.parentNext, reduceCtorEq] at next
  | next stepped rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
    subst next
    exact ((step_protects r _ stepped) a).2 before
  | callDone stepped entered returned rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
    subst next
    exact ((resumed_protects stepped (.inl entered) returned) a).2 before
  | callRan stepped entered child returned rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
    subst next
    exact ((resumed_protects stepped (.inr ⟨_, _, ⟨child⟩, entered, rfl⟩) returned) a).2 before

/-- A finished exit of frame `F` has the projection `v` of word `k` of `a`'s transient storage as
`F` was entered. -/
def RestoresBy {α : Type} (v : Nat → α) (a : Address) (k : Nat) (F : Frame.Run.Node) : Prop :=
  ∀ e, F.exit = .ok e → Frame.rawFinished F.exit = true →
    v (tload a e.state.world k) = v (tload a F.start.state.world k)

/-- Every call on the spine of `F` (other than a creation at `a`) returns its caller to the
projection `v` of word `k` of `a`'s transient storage as at the call site. -/
def CallsRestoreBy {α : Type} (v : Nat → α) (a : Address) (k : Nat) (F : Frame.Run.Node) : Prop :=
  ∀ n ∈ Frame.Run.spine F.run, ∀ f, n.head.spawned? = some f →
    (f.message.kind = .call ∨ f.message.context.recipient ≠ a) →
    ∀ m, n.parentNext = some m →
      v (tload a m.start.state.world k) = v (tload a n.start.state.world k)

/-- **Scoped, projected restoration.** For frames a predicate `P` admits, `P` closed under the
children of kept calls (`kept`): if every frame `P` admits running as `a` returns the projection
`v` of word `k` of `a`'s transient storage to its entry value given that its calls do, then every
frame `P` admits does, and its calls do. A frame `P` admits not running as `a` also keeps the
projection at every node of its spine. With `v := wordAddr` this is a statement about the address
a lock word holds, and `own` is asked only of the frames `P` admits (for the position manager's
lock: its code and its entry facts), not of every frame at `a`. -/
theorem transient_restored_scoped {α : Type} {v : Nat → α} {a : Address} {k : Nat}
    {P : Frame.Run.Node → Prop}
    (kept : ∀ {F : Frame.Run.Node} {i : Nat} (c : RanAt F i), P F →
      succeeded c.made.result = true → P c.childNode)
    (own : ∀ F : Frame.Run.Node, P F → F.start.context.recipient = a →
      F.start.state.world.state.Protected a → CallsRestoreBy v a k F → RestoresBy v a k F) :
    ∀ F : Frame.Run.Node, P F → F.start.state.world.state.Protected a →
      RestoresBy v a k F ∧ CallsRestoreBy v a k F ∧
        (F.start.context.recipient ≠ a → ∀ n ∈ Frame.Run.spine F.run,
          v (tload a n.start.state.world k) = v (tload a F.start.state.world k)) := by
  intro F
  induction F using Frame.Run.Node.strongRec with
  | step F ih =>
  intro admitted prot
  have protAt := spine_protected prot
  have calls : CallsRestoreBy v a k F := by
    intro n member f spawned kind m next
    have protN := protAt n member
    obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp member
    rcases n with ⟨r, out, run⟩
    cases run with
    | halt | callDoneEnd | callRanEnd =>
      simp only [Frame.Run.Node.parentNext, reduceCtorEq] at next
    | next =>
      simp only [Frame.Run.Node.head, Frame.Run.Head.spawned?, reduceCtorEq] at spawned
    | callDone stepped entered returned rest =>
      exact congrArg v (tload_of_transient k (parentNext_callDone_transient rfl next))
    | callRan stepped entered child returned rest =>
      rename_i fc pending pc cr raw state
      simp only [Frame.Run.Node.head, Frame.Run.Head.spawned?, Option.some.injEq] at spawned
      subst spawned
      by_cases commits : Frame.settlementCommits fc raw = true
      · simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
        subst next
        let c : RanAt F i :=
          ⟨r, _, _, _, _, _, _, out, stepped, entered, child, returned, rest, at_⟩
        have admittedChild : P c.childNode :=
          kept c admitted ((succeeded_bind_settle fc raw).trans commits)
        obtain ⟨protCp, hmax⟩ := step_protects r _ stepped
        have protCheckpoint : fc.checkpoint.world.state.Protected a := (protCp a).2 protN
        have toCheckpoint : tload a fc.checkpoint.world k = tload a r.state.world k :=
          tload_of_transient k (spawn_checkpoint_accounts stepped).1
        have entry : AccountKept a fc.checkpoint.world cr.state.world :=
          (enter_keeps a fc protCheckpoint kind).1 cr entered
        have protCr : cr.state.world.state.Protected a :=
          (((enter_protects fc hmax).1 cr entered).1 a).2 protCheckpoint
        have restores := (ih c.childNode c.lt admittedChild protCr).1
        obtain ⟨out', gas, sg, w, subst', trail, success⟩ := Frame.settlementCommits_iff.mp commits
        obtain ⟨e, rawEq, settled⟩ := Except.bind_eq_ok success
        have exitWord : v (tload a e.state.world k) = v (tload a cr.state.world k) :=
          restores e rawEq (Frame.finished_of_settlementCommits commits)
        have settleKept : AccountKept a e.state.world w := (settle_world settled).2 a kind
        obtain ⟨res, resEq, world⟩ := resumeCaller_ok_world returned
        rw [success] at resEq
        cases resEq
        change v (tload a state.world k) = v (tload a r.state.world k)
        rw [world]
        change v (tload a w k) = _
        rw [settleKept.tload_eq, exitWord, entry.tload_eq, toCheckpoint]
      · exact congrArg v (tload_of_transient k
          (parentNext_rollback_words rfl next (Bool.eq_false_iff.mpr commits)).1)
  have constant : F.start.context.recipient ≠ a → ∀ n ∈ Frame.Run.spine F.run,
      v (tload a n.start.state.world k) = v (tload a F.start.state.world k) := by
    intro other
    refine spine_all_of_edges
      (P := fun w => v (tload a w k) = v (tload a F.start.state.world k)) rfl ?_
    intro w member m next before
    have protW := protAt w member
    have recipient : w.start.context.recipient ≠ a := by
      rw [spine_context F.run w member]
      exact other
    rcases w with ⟨r, out, run⟩
    cases run with
    | halt | callDoneEnd | callRanEnd =>
      simp only [Frame.Run.Node.parentNext, reduceCtorEq] at next
    | next stepped rest =>
      simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
      subst next
      exact (congrArg v ((step_keeps a r _ recipient protW stepped).tload_eq k)).trans before
    | callDone stepped entered returned rest | callRan stepped entered _ returned rest =>
      have protCp := (((step_protects r _ stepped).1) a).2 protW
      exact (calls _ member _ rfl (spawn_kind_or stepped recipient protCp) m next).trans before
  refine ⟨fun e exited finished => ?_, calls, constant⟩
  by_cases mine : F.start.context.recipient = a
  · exact own F admitted mine prot calls e exited finished
  · obtain ⟨i, r', stepped, at_⟩ := halt_of_finished F.run finished
    have member := List.mem_of_getElem? at_
    have recipient : r'.context.recipient ≠ a := by
      have ctx := spine_context F.run _ member
      exact ctx ▸ mine
    have halted : step r' = .ok (.exit e) := by rw [stepped, exited]; rfl
    have keptAt : AccountKept a r'.state.world e.state.world :=
      step_keeps a r' (.exit e) recipient (protAt _ member) halted
    have onSpine := constant mine _ member
    rw [keptAt.tload_eq k]
    exact onSpine

/-- **Every frame restores the word, and every call does**, if every frame running as `a` does
given that its calls do. A frame not running as `a` also keeps the word at every node of its
spine. (`transient_restored_scoped` with every frame admitted and the whole word.) -/
theorem transient_restored {a : Address} {k : Nat}
    (own : ∀ F : Frame.Run.Node, F.start.context.recipient = a →
      F.start.state.world.state.Protected a → CallsRestore a k F → Restores a k F) :
    ∀ F : Frame.Run.Node, F.start.state.world.state.Protected a →
      Restores a k F ∧ CallsRestore a k F ∧
        (F.start.context.recipient ≠ a →
          ∀ n ∈ Frame.Run.spine F.run, tload a n.start.state.world k = tload a F.start.state.world k) :=
  fun F prot => transient_restored_scoped (v := id) (P := fun _ => True) (fun _ _ _ => trivial)
    (fun F _ mine prot calls => own F mine prot calls) F trivial prot

/-- **A recorded root restores the word**: its settled world has word `k` of `a`'s transient
storage as its checkpoint (`a` protected there, and the root not a creation at `a`). With
`transient_restored`'s `CallsRestore` for every frame of the root, every call of a history
restores the word. -/
theorem root_restores {a : Address} {k : Nat}
    (own : ∀ F : Frame.Run.Node, F.start.context.recipient = a →
      F.start.state.world.state.Protected a → CallsRestore a k F → Restores a k F)
    (root : TopLevel.Execution) (prot : root.frame.checkpoint.world.state.Protected a)
    (kind : root.frame.message.kind = .call ∨ root.frame.message.context.recipient ≠ a) :
    tload a (settledWorld root) k = tload a root.frame.checkpoint.world k := by
  by_cases commits : Frame.settlementCommits root.frame root.outcome = true
  · obtain ⟨out, gas, sg, w, sub, trail, success⟩ := Frame.settlementCommits_iff.mp commits
    obtain ⟨e, rawEq, settled⟩ := Except.bind_eq_ok success
    have entry : AccountKept a root.frame.checkpoint.world root.running.state.world :=
      (enterWith_keeps_account a root.frame root.frame.checkpoint prot kind).1 root.running root.entered
    have restores := (transient_restored own (rootNode root) (entry.prot prot)).1 e rawEq
      (Frame.finished_of_settlementCommits commits)
    have settleKept : AccountKept a e.state.world w := (settle_world settled).2 a kind
    have world : settledWorld root = w := by
      unfold settledWorld TopLevel.Execution.settled
      rw [success]
    rw [world, settleKept.tload_eq]
    exact restores.trans (entry.tload_eq k)
  · rw [settledWorld_of_not_commits (Bool.eq_false_iff.mpr commits)]

end Blanc.Chain
