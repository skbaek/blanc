import Blanc.Uniswap.V4.Proof.SolvencyInterface
import Blanc.Chain.NodeKindFacts

/-!
# Where a segment can start

`SegStartDone F prev n` has three cases: the frame's entry, the resumption after a call that ran
code, and a call that finished at entry. A selector whose frame makes no call, or one call, meets
the same reduction of those cases; it is stated once here.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain

/-- A fee-history start and an accounting start agree on the node. For an immediate call the
accounting witness also remembers the call at that node. -/
theorem SegStartAt.exists_done {F n : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (start : SegStartAt F prev n) : ∃ p, SegStartDone F p n := by
  rcases start with entry | resumed | ⟨_, member, immediate⟩
  · exact ⟨prev, Or.inl entry⟩
  · exact ⟨prev, Or.inr (Or.inl resumed)⟩
  · exact ⟨some n, Or.inr (Or.inr ⟨rfl, member, immediate⟩)⟩

/-- A frame without outgoing calls has only its entry as a segment start. -/
theorem segStartDone_of_no_call {F n : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (noCall : ∀ w ∈ Frame.Run.spine F.run, IsCallNode w = false) (start : SegStartDone F prev n) :
    prev = none ∧ n = F := by
  rcases start with start | ⟨c, _, hm, h, _⟩ | ⟨_, hm, h⟩
  · exact start
  · have hn := noCall c hm
    rw [(isRanCall_isCallNode h).1] at hn
    cases hn
  · have hn := noCall n hm
    rw [isDoneCall_isCall h] at hn
    cases hn

/-- A frame none of whose nodes spawns has only its entry as a segment start. -/
theorem segStartDone_of_no_spawn {F n : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (noSpawn : ∀ w ∈ Frame.Run.spine F.run, nodeSpawn w = none) (start : SegStartDone F prev n) :
    prev = none ∧ n = F :=
  segStartDone_of_no_call (fun w hw => isCallNode_false_of_nodeSpawn_none (noSpawn w hw)) start

/-- The call a segment resumes from lies on the frame's spine. -/
theorem SegStartDone.prev_mem {F n c : Frame.Run.Node} (start : SegStartDone F (some c) n) :
    c ∈ Frame.Run.spine F.run := by
  rcases start with ⟨no, _⟩ | ⟨c', eq, mem, _, _⟩ | ⟨eq, mem, _⟩
  · cases no
  · cases Option.some.inj eq
    exact mem
  · cases Option.some.inj eq
    exact mem

/-- In a frame whose only call node is `site`, a segment starts at the entry, at the resumption
after `site` ran code, or at `site` itself when it finished at entry. -/
theorem segStartDone_of_one_call {F n site : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (only : ∀ c ∈ Frame.Run.spine F.run, IsCallNode c = true → c = site)
    (start : SegStartDone F prev n) :
    (prev = none ∧ n = F) ∨
      (prev = some site ∧ IsRanCall site = true ∧ site.parentNext = some n) ∨
      (prev = some site ∧ n = site ∧ IsDoneCall site = true) := by
  rcases start with entry | ⟨c, eq, mem, ran, next⟩ | ⟨eq, mem, done⟩
  · exact Or.inl entry
  · obtain rfl := only c mem (isRanCall_isCallNode ran).1
    exact Or.inr (Or.inl ⟨eq, ran, next⟩)
  · obtain rfl := only n mem (isDoneCall_isCall done)
    exact Or.inr (Or.inr ⟨eq, rfl, done⟩)

end Blanc.V4.Proof
