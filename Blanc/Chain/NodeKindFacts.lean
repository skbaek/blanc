import Blanc.Chain.SpineBridgeFacts

/-!
# Small facts about node kinds and finished exits

Contract-neutral: a successfully finished raw exit is `.finished`, and how the node flags
(`IsDoneCall`, `IsCallNode`, `nodeSpawn`) relate. `isRanCall_isCallNode` is in `SpineBridgeFacts`.
-/

namespace Blanc.Chain

open Jaune

/-- A raw exit that finished is `.finished`, with its output and state. -/
theorem rawFinished_form {out : Except Fault Frame.Exit} (h : Frame.rawFinished out = true) :
    ∃ bytes s, out = .ok (.finished bytes s) := by
  cases out with
  | error => cases h
  | ok e =>
    cases e with
    | finished bytes s => exact ⟨bytes, s, rfl⟩
    | halted | reverted => cases h

/-- A call that finished at entry is a call node. -/
theorem isDoneCall_isCall {c : Frame.Run.Node} (h : IsDoneCall c = true) :
    IsCallNode c = true := by
  unfold IsDoneCall IsCallNode at *
  cases hc : c.head <;> simp only [hc, Frame.Run.Head.spawned?, Option.isSome_some] at h ⊢ <;>
    exact h

/-- A node whose step spawns nothing is not a call node. -/
theorem isCallNode_false_of_nodeSpawn_none {w : Frame.Run.Node} (h : nodeSpawn w = none) :
    IsCallNode w = false := by
  unfold nodeSpawn spawnOf bare at h
  unfold IsCallNode
  cases hh : w.head <;> first | rfl | (simp only [hh, reduceCtorEq] at h)

end Blanc.Chain
