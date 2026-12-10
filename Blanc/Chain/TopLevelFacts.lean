import Blanc.Chain.History

/-!
# Facts about one top-level frame

General facts about how Jaune prepares, runs and settles one top-level message, read by the
history-level proofs. Nothing here names a contract, and no statement imports this module: it is
imported only by the proofs that use it.

* `runTop_done_of_no_execution`: a top-level frame that enters no code finishes at entry.
* `topRun_frame_sources`: an accepted top-level run was prepared, and its frame ran.
* `topSettlement_state`: the state a top-level run settles to is that of its frame's result world.
-/

namespace Blanc.Chain

open Jaune

/-- A top-level frame with no code execution finishes at entry, with the result `runTop` gives
(the counterpart, for `none`, of Jaune's `Frame.topLevelExecution?_eq_some` and
`Frame.runTop_settled`).

A Jaune candidate: it is a fact about Jaune's `Frame.runTop` and `Frame.topLevelExecution?` alone,
and it belongs beside those two lemmas in Jaune's `FrameRun/Facts.lean`. It stays here until a
Jaune pin delivers it. -/
theorem runTop_done_of_no_execution {f : Frame} {result : Frame.Result}
    (accepted : f.runTop = .ok result) (noCode : f.topLevelExecution? = none) :
    enterWith f f.checkpoint = .done (.ok result) := by
  unfold Frame.topLevelExecution? at noCode
  split at noCode
  · cases noCode
  · next settled done =>
    have same : settled = .ok result := by
      rw [Frame.runTop_eq, done] at accepted
      exact accepted
    rw [done, same]

/-- An accepted top-level run that reached a frame was prepared with that frame's message and
checkpoint, and the frame's own run gave the result. -/
theorem topRun_frame_sources {input : TopLevel.Input} {f : Frame} {refund : Nat}
    {top : Frame.Result} (h : TopLevel.run input = .ok (.frame f refund top)) :
    TopLevel.prepare input = .ok (.frame f.message f.checkpoint refund) ∧ f.runTop = .ok top := by
  unfold TopLevel.run at h
  obtain ⟨prep, hp, h⟩ := Except.bind_eq_ok h
  cases prep with
  | refused => cases h
  | frame m cp auth =>
    change Except.map (TopLevel.Result.frame ⟨m, cp⟩ auth) (Frame.mk m cp).runTop = _ at h
    cases ran : (Frame.mk m cp).runTop with
    | error e => rw [ran] at h; cases h
    | ok value => rw [ran] at h; cases h; exact ⟨hp, ran⟩

/-- The state a top-level run that reached a frame settles to is the state of the world its
frame's result leaves. -/
theorem topSettlement_state (input : TopLevel.Input) (f : Frame) (refund : Nat)
    (top : Frame.Result) :
    ((TopLevel.Result.frame f refund top).settlement input).state = (resultWorld f top).state := by
  unfold TopLevel.Result.settlement
  dsimp only
  cases input.message.context.block.rules.stateGas <;> cases top <;> rfl

end Blanc.Chain
