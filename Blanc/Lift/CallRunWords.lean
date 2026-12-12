import Blanc.Lift.SpinePred

/-! Recover the operands for a CALL that continued, including direct refusals. -/

namespace Blanc.Lift

open Jaune

/-- A caller which takes another step after CALL supplied all seven stack words. -/
theorem call_run_words {ctx : CallContext} {s s' : Frame.State}
    (hn : ctx.block.rules.stateGas = none) (run : NextOp.Run ctx s (.message .call) s') :
    ∃ gas target value ii size oi os rest,
      s.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest := by
  obtain ⟨pc, pc', ran⟩ := run
  dsimp only [NextOp.step] at ran
  cases h : MessageOp.step ctx s .call with
  | spawn child pending => exact call_spawn_stack hn h
  | done result =>
    cases result with
    | error e =>
      rw [h] at ran
      rcases ran with impossible | ⟨_, _, _, impossible, _⟩ <;> cases impossible
    | ok state =>
      clear ran
      rcases s with ⟨⟨ops, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
      rcases ops with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, rest⟩⟩⟩⟩⟩⟩⟩
      any_goals
        simp only [MessageOp.step, hn, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
          Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
          Machine.popToAddress, Machine.pop, Frame.State.withMachine, MessageOp.Outcome.ofExcept,
          MessageOp.Outcome.done.injEq, reduceCtorEq] at h
      exact ⟨a, b, c, d, e, f, g, rest, rfl⟩

end Blanc.Lift
