import Blanc.Lift.ShuffleInputs
import Blanc.Lift.SpineReturn

/-! # Recovering arguments of returning helpers

A successful DUP4 just after pushing a constant witnesses three input
words. The return consumes one word from the remaining stack. -/

namespace Blanc.Lift

open Jaune Blanc.Chain

variable {c : Cert} {x y : Frame.Run.Node} {f : SFunc}

theorem SFunc.RunSpine.pushed_dup {bs : Bytes} {hb : bs.length ≤ 32} {i : Fin 16}
    (run : SFunc.RunSpine c x (.dest (.next (.push bs hb) (.next (.plain (.dup i)) f))) (some y)) :
    ∃ v, (bs.toU256 :: x.start.state.stack)[i.val]? = some v := by
  cases run with
  | dest _ _ burn tail =>
    cases tail with
    | next _ pushed _ _ tail =>
      cases tail with
      | next _ dup _ _ _ =>
        obtain ⟨v, found⟩ := step_dup_input dup
        rw [(step_push pushed).1, burn.stack_eq] at found
        exact ⟨v, found⟩

theorem SFunc.RunSpine.two_inputs {bs : Bytes} {hb : bs.length ≤ 32}
    (run : SFunc.RunSpine c x (.dest (.next (.push bs hb) (.next (.plain (.dup 2)) f))) (some y)) :
    ∃ a b rest, x.start.state.stack = a :: b :: rest := by
  obtain ⟨_, found⟩ := run.pushed_dup
  generalize x.start.state.stack = input at found ⊢
  rcases input with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · cases found
  · cases found
  · exact ⟨a, b, rest, rfl⟩

theorem SFunc.RunSpine.three_inputs {bs : Bytes} {hb : bs.length ≤ 32}
    (run : SFunc.RunSpine c x (.dest (.next (.push bs hb) (.next (.plain (.dup 3)) f))) (some y)) :
    ∃ a b d rest, x.start.state.stack = a :: b :: d :: rest := by
  obtain ⟨_, found⟩ := run.pushed_dup
  generalize x.start.state.stack = input at found ⊢
  rcases input with _ | ⟨a, _ | ⟨b, _ | ⟨d, rest⟩⟩⟩
  · cases found
  · cases found
  · cases found
  · exact ⟨a, b, d, rest, rfl⟩

theorem SFunc.RunSpine.ret_tail (run : SFunc.RunSpine c x .ret (some y)) :
    y.start.state.stack = x.start.state.stack.tail ∧ y.start.state.world = x.start.state.world := by
  cases run with
  | ret _ _ _ pb => exact ⟨by rw [pb.stack_eq]; rfl, pb.world_eq⟩

end Blanc.Lift
