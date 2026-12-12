import Blanc.ProofRecipeTactic
import Blanc.Lift.Check
import Blanc.Lift.CallDataTrack

/-! Actual leaf discovery controls. Elaborate this script with current imports;
the pure Python registry gate does not execute these checks. -/

namespace Blanc

open Jaune Lean.Elab.Tactic Lift Lift.CallDataTrack

-- These checks intentionally observe the goal without changing it.
set_option linter.unusedTactic false

private def checkRecipe (id : String) (expected : Bool) : TacticM Unit := do
  let target ← Lean.instantiateMVars (← getMainTarget)
  let some recipe := ProofRecipes.recipes.find? (fun r => r.id == id)
    | throwError "missing recipe {id}"
  let actual ← proofRecipeMatches target recipe
  unless actual == expected do
    throwError "recipe {id}: expected {expected}, got {actual}"

private def checkTrigger (trigger : String) (leaf legacy : Bool) : TacticM Unit := do
  let target ← Lean.instantiateMVars (← getMainTarget)
  unless (← proofRecipeLeafTriggerMatches target trigger) == leaf do
    throwError "wrong leaf result for {trigger}"
  unless (← proofRecipeTriggerMatches target trigger) == legacy do
    throwError "wrong legacy result for {trigger}"

private def checkOneRuleset : TacticM Unit := do
  unless (← proofRecipeLocalTypeCount `Jaune.ForkRules) == 1 do
    throwError "expected exactly one fork ruleset"

-- Both goals are proved for an arbitrary fork, without assuming a stack law.
example (rules : ForkRules) : MessageStackLaw rules .call := by
  run_tac checkOneRuleset
  run_tac checkTrigger "goal-head:Lift.MessageStackLaw" false true
  run_tac checkTrigger "goal-head:Lift.ProgMessageLaw" false false
  run_tac checkTrigger "goal-head:Unregistered.StackSafety" false false
  run_tac checkRecipe "message-stack-law" true
  blanc_suggest
  exact messageStackLaw_all rules .call

example (rules : ForkRules) (fs : List SFunc) : ProgMessageLaw rules fs := by
  run_tac checkOneRuleset
  run_tac checkTrigger "goal-head:Lift.ProgMessageLaw" true false
  run_tac checkTrigger "goal-head:Lift.MessageStackLaw" false false
  run_tac checkRecipe "message-stack-law" true
  blanc_suggest
  exact ProgMessageLaw.of_all

-- The two core routes discriminate the goal from the premise of an implication.
example (fp : U256) (s : Storage) (ws : List U256) : StackMatches fp s [] ws := by
  run_tac checkTrigger "goal-head:Lift.CallDataTrack.StackMatches" false true
  run_tac checkTrigger "implication-premise:Lift.CallDataTrack.StackMatches" false false
  run_tac checkRecipe "calldata-stack-match" true
  run_tac checkRecipe "message-stack-law" false
  blanc_suggest
  exact StackMatches.empty fp s ws

example (fp : U256) (s : Storage) (xs : List Value) (ws : List U256) (n : Nat) :
    StackMatches fp s xs ws → StackMatches fp s (xs.drop n) (ws.drop n) := by
  run_tac checkTrigger "implication-premise:Lift.CallDataTrack.StackMatches" false true
  run_tac checkTrigger "goal-head:Lift.CallDataTrack.StackMatches" false false
  run_tac checkRecipe "calldata-stack-match" true
  run_tac checkRecipe "message-stack-law" false
  blanc_suggest
  exact fun h => h.drop n

example : True := by
  run_tac checkTrigger "goal-head:Lift.MessageStackLaw" false false
  run_tac checkTrigger "goal-head:Lift.ProgMessageLaw" false false
  run_tac checkTrigger "goal-head:Unregistered.StackSafety" false false
  run_tac checkRecipe "message-stack-law" false
  blanc_suggest
  trivial

/-- error: wrong leaf result for goal-head:Unregistered.StackSafety -/
#guard_msgs in
example : True := by
  run_tac checkTrigger "goal-head:Unregistered.StackSafety" true false
  trivial

/-- error: recipe message-stack-law: expected true, got false -/
#guard_msgs in
example : True := by
  run_tac checkRecipe "message-stack-law" true
  trivial

end Blanc
