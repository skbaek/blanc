import Blanc.Composition.Uniswap.V4.Proof.CallTriedReached
import Blanc.Composition.Uniswap.V4.Usdc.TraceOpenSite

/-! # Storage on failure of an arbitrary outside call

The USDC storage seen after a failed call is exactly its entry storage.
No assumptions about who called, which roles acted, or which words they
wrote are needed for this restoration.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline Blanc.V4.Proof

variable {hist : History} {run : List Item} {root : TopLevel.Execution}
    {F T site : Frame.Run.Node} {before : List Item}

theorem OpenSite.reached (start : OpenSite T F) (reached : ReachedOutside usdc F before site) :
    OpenSite T site := by
  induction reached with
  | here => exact start
  | next other resumes _ ih => exact ih (start.next other resumes)
  | enter other enters _ ih => exact ih (start.enter other enters)

private theorem done_restores {f : Frame} {res : Except Fault Frame.Result} {pc : Nat}
    {state : Frame.State} (head : site.head = .callDone f res pc state)
    (coded : (site.start.state.world.state.get usdc).code.size ≠ 0)
    (other : site.start.context.recipient ≠ usdc) :
    wordsOf usdc state.world = wordsOf usdc f.enteredWorld := by
  rcases site with ⟨r, out, run⟩
  cases run with
  | callDone stepped entered returned rest =>
    simp only [Frame.Run.Node.head, Frame.Run.Head.callDone.injEq] at head
    obtain ⟨rfl, rfl, rfl, rfl⟩ := head
    have safe := protected_of_code coded
    have after := parentNext_done_keeps (n := ⟨r, out, .callDone stepped entered returned rest⟩)
      (next := ⟨_, _, rest⟩) rfl rfl safe
    have entry := spawn_enteredWorld_kept stepped other safe
    exact (words_eq_of_storage after.storage).trans (words_eq_of_storage entry.storage).symm
  | halt | next | callRan | callDoneEnd | callRanEnd => cases head

theorem Current.failure_restores (h : Current hist run root)
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {c : CallTried} (tried : TriedOutside usdc landing tx admitted root c)
    (failed : succeeded c.made.call.result = false) :
    wordsOf usdc c.made.after = wordsOf usdc c.made.call.start := by
  have start := OpenSite.root h
  rcases triedInNext_reached (P := fun _ => True) (fun _ _ _ _ _ => trivial)
      trivial tried.1 tried.2 with rfl | ⟨G, child⟩ | ⟨site, done⟩
  · change wordsOf usdc (settledWorld root) = wordsOf usdc root.running.state.world
    have undo : Frame.settlementCommits root.frame root.outcome = false := by
      rw [← succeeded_bind_settle]
      exact failed
    rw [settledWorld_of_not_commits undo, h.entry]
  · rcases child.outcome with ⟨prior, node, call, _, walk, _, eq, made, _, after⟩ | same
    · obtain ⟨W, _, route, mem⟩ := start.reached walk
      rw [← eq] at mem
      obtain ⟨i, spine⟩ := List.mem_iff_getElem?.mp mem
      let d : RanAt W i := { call with onSpine := spine }
      rw [made] at failed
      rw [made, after]
      have rollback := (d.rollback_words failed).2 usdc
      have first := (child_start_words ProxyCarry.code_size_ne d.stepped d.entered
        (route.codes.spine d.node_mem).proxy).1
      exact (words_eq_of_storage rollback.1).trans first.symm
    · rw [same.1]
  · obtain ⟨prior, _, walk⟩ := done.reached
    obtain ⟨W, _, route, mem⟩ := start.reached walk
    obtain ⟨f, _, _, _, _, _, entry, resumed | ended⟩ := done.spawn
    · obtain ⟨_, head, _, after⟩ := resumed
      rw [entry, after]
      exact done_restores head (route.coded mem) done.other
    · rw [entry, ended.2.2]

end Blanc.V4.Usdc.Trace
