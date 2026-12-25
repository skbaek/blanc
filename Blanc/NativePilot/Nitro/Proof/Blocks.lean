import Blanc.NativePilot.Nitro.Proof.Relation

/-!
# How a block is entered, and how it goes back

Internal. The blocks of the simplest operations, which are also the examples for the others. A block
is entered at `execute` with its opcode on the stack, and it goes back to `commit`, `dirty` or `trap`,
of which only `Commits`, `Dirties` and `Traps` are known here.

`native_go cost -[place]` is a step to a place where the program goes on, with the machine as it is.
-/

namespace Blanc.NativePilot.Nitro

open Jaune Blanc.Lift Blanc.NativePilot.Compiler
open Blanc.Nitro.Check (RawValue Shown Run Operation)

/-- A walk that keeps the machine. What is left is the `Runs` at the place where the walk stops, with
`cost` less in the allowance. `fit : Fits E L` is taken from the context. -/
syntax "native_go " num " -[" routine,* "]" : tactic

set_option hygiene false in
macro_rules
  | `(tactic| native_go $cost -[$stops,*]) => `(tactic| (
      apply Runs.walk $cost (by omega)
      case walk =>
        intro k Q m rd positive holds go
        have set := fit.toSetting
        have bridge := fit.bridge
        have size := holds.machine.size
        native_run -[$stops,*]
        all_goals first
          | exact absurd bridge ‹_›
          | exact .more (go _ _ [] (holds.above rfl (n := 112)
              ⟨size, grown, fun j _ => frame j (by omega)⟩)) (by omega)
          | exact .more (go _ _ [] (holds.above rfl (n := 112) ⟨size, grown, fun j _ => frame j⟩))
              (by omega)))

/-- Closes a goal about the height of the stack. -/
macro "height" : tactic => `(tactic| first | omega | (simp only [List.length_cons]; omega))

variable {E : Env} {L : Nat}

theorem nop_does (fit : Fits E L) (commits : Commits E L) : Does E L 0x01 .nop := by
  intro argument S shown room
  native_go 300 -[commit]
  exact .more (commits (by height)) (by omega)

theorem unreachable_does (fit : Fits E L) (traps : Traps E L) : Does E L 0x00 .unreachable := by
  intro argument S shown room
  native_go 300 -[trap]
  exact .more (traps (by height)) (by omega)

theorem finish_does (fit : Fits E L) (finishes : Finishes E L) :
    Does E L 0x8022 .halt_and_set_finished := by
  intro argument S shown room
  native_go 400 -[stop]
  exact .more (finishes (by height)) (by omega)

theorem drop_does (fit : Fits E L) (commits : Commits E L) : Does E L 0x1a .drop := by
  intro argument S shown room
  native_go 300 -[pop.from]
  refine pop_runs fit.toSetting (by height) fun value rest is => ?_
  native_go 60 -[commit]
  exact .more (commits (by height)) (by omega)

end Blanc.NativePilot.Nitro
