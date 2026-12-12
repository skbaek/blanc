import Blanc.Tactics
import Blanc.ProofRecipesGenerated

/-! # Goal-sensitive advice for the shared lifting library -/

namespace Blanc

open Lean.Elab.Tactic

/-- Program-level stack laws and memory projections extend the core matcher. -/
def proofRecipeLeafTriggerMatches (target : Lean.Expr) (trigger : String) : TacticM Bool := do
  let head := proofRecipeHeadName? target
  match trigger with
  | "goal-head:Lift.ProgMessageLaw" => return head == some `Blanc.Lift.ProgMessageLaw
  | "goal-shape:memory-word" =>
      return proofRecipeContainsName `Jaune.Memory.wordAt target
  | "context-shape:memory-agreement" =>
      return proofRecipeContainsName `Jaune.Memory.byteAt target &&
        (← proofRecipeLocalTypeCount `Jaune.Memory.AgreeOn) > 0
  | _ => return false

/-- Use the same dispatch for advice and its reachability checks. -/
def proofRecipeMatches (target : Lean.Expr)
    (recipe : ProofRecipes.Recipe) : TacticM Bool := do
  for trigger in recipe.triggers do
    if ← proofRecipeLeafTriggerMatches target trigger then
      return true
    if ← proofRecipeTriggerMatches target trigger then
      return true
  return false

elab "blanc_suggest" : tactic =>
  withMainContext do
    let target ← Lean.instantiateMVars (← getMainTarget)
    let mut found := false
    for recipe in ProofRecipes.recipes do
      if ← proofRecipeMatches target recipe then
        found := true
        let symbols := String.intercalate ", " recipe.symbols
        Lean.logInfo m!"[proof-recipe:{recipe.id}] {recipe.preferredPath}\n\
          Registered symbols: {symbols}\n\
          Boundary: {recipe.boundary}"
    unless found do
      Lean.logInfo "blanc_suggest: no matching proof recipe\n\
        Declaration discovery: consult docs/COMMON_API.md before adding a \
        contract-local helper."

end Blanc
