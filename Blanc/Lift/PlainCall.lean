import Blanc.Chain.CallOutcome
import Blanc.Lift.EvalForth
import Blanc.Lift.GasWalkFinish

/-!
# From a plain call to a run of its code, and back

`IsPlain.enters`: a plain call runs the code of the account from an empty machine, with the gas of
the message and in the world of the call. `finished_of_reply` reads the run off what the call
returned. `returnsWithin_of_exit` gives what the call returns from the end of the run. Between them
stand `Cert.eval_back` and `Cert.eval_forth`, or their like for a compiled program.
Contract-neutral.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain

variable {call : Frame}

/-- The first state of a plain call. -/
structure StartsPlain (call : Frame) (start : Frame.Running) : Prop where
  enters : enter call = .run start
  pc : start.pc = 0
  context : start.context = call.message.context
  /-- Nothing is on the stack, in memory or in the return data. -/
  empty : Core.At call.checkpoint.world ⟨[], .empty, []⟩ start.state
  gas : start.state.machine.gasLeft = call.message.gas

theorem IsPlain.enters (plain : IsPlain call) : ∃ start, StartsPlain call start := by
  have world : call.message.transfer call.enteredWorld = .ok call.checkpoint.world := by
    unfold Message.transfer Frame.enteredWorld
    rw [plain.kind]
    exact ite_eq_right fun both => both.2 plain.value
  have entered := MessageExecution.enterWith_eq_run_of_notPrecompile call call.startState _ _ world plain.target
    plain.ordinary
  obtain ⟨pc, context, machine⟩ := Frame.enterWith_run entered
  exact ⟨_, entered, pc, context, ⟨by rw [machine]; rfl, by rw [machine]; rfl, by rw [machine]; rfl,
    WorldKept.refl _⟩, by rw [machine]; rfl⟩

/-- A call that returned something finished with it. -/
theorem finished_of_reply {start : Frame.Running} {output : Bytes} (kind : call.message.kind = .call)
    (entered : enter call = .run start) (reply : replyBytes? (outcome call) = some output) :
    ∃ last, Frame.run start = .ok (.finished output last) := by
  unfold outcome at reply
  rw [entered] at reply
  dsimp only at reply
  cases ended : Frame.run start with
  | error fault => rw [ended] at reply; cases reply
  | ok last =>
    rw [ended] at reply
    change replyBytes? (settle call last) = _ at reply
    cases settled : settle call last with
    | error fault => rw [settled] at reply; cases reply
    | ok final =>
      rw [settled] at reply
      cases final with
      | success out gasLeft meter after substate trail =>
        cases reply
        obtain ⟨o, rfl, _⟩ := settled_success kind settled
        exact ⟨_, rfl⟩
      | revert => cases reply
      | halt => cases reply

/-- A run that finishes with enough gas left makes the call return within the limit. -/
theorem returnsWithin_of_exit {start : Frame.Running} {world : World} {output : Bytes}
    {size limit : Nat} {last : Frame.Exit} (kind : call.message.kind = .call)
    (entered : enter call = .run start) (ran : Frame.run start = .ok last)
    (exits : (End.finished output size).Exits world last)
    (spent : call.message.gas ≤ last.state.machine.gasLeft + limit) :
    ReturnsWithin limit call.message (outcome call) output := by
  unfold outcome
  rw [entered]
  dsimp only
  rw [ran]
  cases last with
  | finished out state =>
    obtain ⟨rfl, -⟩ := exits
    exact ⟨_, _, _, _, _, MessageExecution.settle_ok_call call _ state kind, spent⟩
  | reverted => exact exits.elim
  | halted => exact exits.elim

end Blanc.Lift
