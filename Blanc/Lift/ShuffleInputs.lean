import Blanc.Lift.StepFacts

/-! # Inputs of successful stack shuffles -/

namespace Blanc.Lift

open Jaune

private theorem step_shuffle_applies {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    {row : ShuffleRow} {shuffle : Shuffle} (family : PlainOp.family op = .shuffle row)
    (decoded : row.shuffle = some shuffle) (step : NextOp.Run ctx s (.plain op) s') :
    ∃ stack, shuffle.apply s.stack = some stack := by
  obtain ⟨_, ran⟩ := nodeRun_plain (NodeRun.of_nextOpRun step)
  simp only [PlainOp.step, PlainOp.stepCore, family, Family.step] at ran
  obtain ⟨machine, machineRan, rfl⟩ := liftMachine_ok ran
  obtain ⟨_, _, actual, stack, named, applied, _, _⟩ := ShuffleRow.step_ok machineRan
  rw [decoded] at named
  cases named
  exact ⟨stack, applied⟩

/-- A successful DUP has a word at its input index. -/
theorem step_dup_input {ctx : CallContext} {s s' : Frame.State} {i : Fin 16}
    (step : NextOp.Run ctx s (.plain (.dup i)) s') :
    ∃ word, s.stack[i.val]? = some word := by
  obtain ⟨_, applied⟩ := step_shuffle_applies (by rfl) (by rfl) step
  cases read : s.stack[i.val]? with
  | none => simp only [Shuffle.apply, read, Option.map_none, reduceCtorEq] at applied
  | some word => exact ⟨word, rfl⟩

/-- A successful SWAP has a top word and the word at its tail index. -/
theorem step_swap_inputs {ctx : CallContext} {s s' : Frame.State} {i : Fin 16}
    (step : NextOp.Run ctx s (.plain (.swap i)) s') :
    ∃ top tail word, s.stack = top :: tail ∧ tail[i.val]? = some word := by
  obtain ⟨_, applied⟩ := step_shuffle_applies (by rfl) (by rfl) step
  cases stack : s.stack with
  | nil => simp only [Shuffle.apply, stack, Jaune.List.swap, reduceCtorEq] at applied
  | cons top tail =>
    cases slot : tail[i.val]? with
    | none =>
      simp only [Shuffle.apply, stack, Jaune.List.swap, slot, Option.bind_eq_bind,
        Option.bind_none, reduceCtorEq] at applied
    | some word => exact ⟨top, tail, word, rfl, slot⟩

/-- A successful SWAP1 has the two words it exchanges. -/
theorem step_swap0_inputs {ctx : CallContext} {s s' : Frame.State}
    (step : NextOp.Run ctx s (.plain (.swap 0)) s') :
    ∃ x y rest, s.stack = x :: y :: rest := by
  obtain ⟨_, applied⟩ := step_shuffle_applies (by rfl) (by rfl) step
  cases stack : s.stack with
  | nil => simp only [Shuffle.apply, stack, Jaune.List.swap, reduceCtorEq] at applied
  | cons x tail =>
    cases tail with
    | nil =>
      simp only [Shuffle.apply, stack, Jaune.List.swap, List.getElem?_nil,
        Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at applied
    | cons y rest => exact ⟨x, y, rest, rfl⟩

end Blanc.Lift
