import Blanc.ProofRecipeTactic
import Blanc.Lift.Check
import Blanc.Lift.CallDataTrack
import Blanc.Lift.MemFacts

namespace Blanc

open Jaune

set_option linter.unusedTactic false

-- The controls below decide every assertion through the PRODUCTION dispatch
-- `Blanc.proofRecipeMatches`, the single function `blanc_suggest` consults.
--
-- They used to call a harness-local copy of that function's disjunction, and
-- that copy was the defect this file exists to prevent: deleting the leaf
-- delegation inside `proofRecipeMatches` left every assertion here green while
-- `blanc_suggest` had stopped offering the leaf-owned recipes entirely. A
-- control that re-implements the thing it is controlling witnesses nothing.
--
-- `expect_recipe_trigger` and `expect_no_recipe_trigger` keep their names and
-- their trigger-string argument -- the generator's harness enumeration reads
-- exactly those two spellings out of this file -- but each now RESOLVES the
-- registered recipes that declare the trigger in `Blanc.ProofRecipesGenerated`
-- and decides the goal through `proofRecipeMatches`. An unregistered trigger
-- is an error rather than a silent false, so a misspelling cannot turn a
-- negative control into a control over nothing.

/-- The registered recipes that declare `trigger`. Fails if none does. -/
def proofRecipeRegisteredFor (trigger : String) :
    Lean.Elab.Tactic.TacticM (List ProofRecipes.Recipe) := do
  let registered := ProofRecipes.recipes.filter (fun recipe => recipe.triggers.contains trigger)
  if registered.isEmpty then
    throwError "proof-recipe trigger {trigger} is declared by no recipe in \
      Blanc.ProofRecipesGenerated"
  return registered

/-- Decide `trigger` on `target` through the production dispatcher, one
registered recipe at a time, each projected onto the single trigger under test
so a sibling trigger of the same recipe cannot answer for it. -/
def proofRecipeProductionTriggerMatches (target : Lean.Expr) (trigger : String) :
    Lean.Elab.Tactic.TacticM Bool := do
  for recipe in ← proofRecipeRegisteredFor trigger do
    if ← proofRecipeMatches target { recipe with triggers := [trigger] } then
      return true
  return false

/-- The registered recipe with this id. -/
def proofRecipeById (id : String) : Lean.Elab.Tactic.TacticM ProofRecipes.Recipe := do
  match ProofRecipes.recipes.find? (fun recipe => recipe.id == id) with
  | some recipe => return recipe
  | none => throwError "proof-recipe id {id} is not registered in Blanc.ProofRecipesGenerated"

elab "expect_recipe_trigger" trigger:str : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let target ← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
    unless ← proofRecipeProductionTriggerMatches target trigger.getString do
      throwError "expected proof-recipe trigger {trigger.getString} to match through \
        the production dispatcher Blanc.proofRecipeMatches"

elab "expect_no_recipe_trigger" trigger:str : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let target ← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
    if ← proofRecipeProductionTriggerMatches target trigger.getString then
      throwError "expected proof-recipe trigger {trigger.getString} not to match through \
        the production dispatcher Blanc.proofRecipeMatches"

/-- Whole-recipe form: the registered record, exactly as `blanc_suggest`
iterates it, must be offered on this goal. -/
elab "expect_recipe_offered" id:str : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let target ← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
    unless ← proofRecipeMatches target (← proofRecipeById id.getString) do
      throwError "expected blanc_suggest to offer proof recipe {id.getString} on this goal"

elab "expect_no_recipe_offered" id:str : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let target ← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
    if ← proofRecipeMatches target (← proofRecipeById id.getString) then
      throwError "expected blanc_suggest not to offer proof recipe {id.getString} on this goal"

open Lift Lift.CallDataTrack

-- EXPECT: message-stack-law
example (rules : ForkRules) (op : MessageOp) : MessageStackLaw rules op := by
  expect_recipe_trigger "goal-head:Lift.MessageStackLaw"
  expect_no_recipe_trigger "goal-head:Lift.ProgMessageLaw"
  expect_recipe_offered "message-stack-law"
  expect_no_recipe_offered "calldata-stack-match"
  blanc_suggest
  exact messageStackLaw_all rules op

example (rules : ForkRules) (fs : List SFunc) : ProgMessageLaw rules fs := by
  expect_recipe_trigger "goal-head:Lift.ProgMessageLaw"
  expect_no_recipe_trigger "goal-head:Lift.MessageStackLaw"
  expect_recipe_offered "message-stack-law"
  blanc_suggest
  exact ProgMessageLaw.of_all

-- EXPECT: calldata-stack-match
example (fp : U256) (s : Storage) (ws : List U256) : StackMatches fp s [] ws := by
  expect_recipe_trigger "goal-head:Lift.CallDataTrack.StackMatches"
  expect_no_recipe_trigger "implication-premise:Lift.CallDataTrack.StackMatches"
  expect_recipe_offered "calldata-stack-match"
  expect_no_recipe_offered "memory-window-transport"
  blanc_suggest
  exact StackMatches.empty fp s ws

example (fp : U256) (s : Storage) (xs : List Value) (ws : List U256) (n : Nat) :
    StackMatches fp s xs ws → StackMatches fp s (xs.drop n) (ws.drop n) := by
  expect_recipe_trigger "implication-premise:Lift.CallDataTrack.StackMatches"
  expect_no_recipe_trigger "goal-head:Lift.CallDataTrack.StackMatches"
  expect_recipe_offered "calldata-stack-match"
  blanc_suggest
  exact fun h => h.drop n

-- EXPECT: memory-window-transport
example (m : Memory) (i a b : Nat) :
    (m.read i (a + b)).1 = (m.read i a).1 ++ (m.read (i + a) b).1 := by
  expect_recipe_trigger "goal-shape:memory-read"
  expect_no_recipe_trigger "goal-shape:memory-word"
  expect_recipe_offered "memory-window-transport"
  expect_no_recipe_offered "message-stack-law"
  blanc_suggest
  exact Memory.read_append m i a b

example (m : Memory) (i : Nat) (x : U256) : (m.write i x.toBytes).wordAt i = x := by
  expect_recipe_trigger "goal-shape:memory-word"
  expect_no_recipe_trigger "goal-shape:memory-read"
  expect_recipe_offered "memory-window-transport"
  blanc_suggest
  exact Memory.wordAt_write_self m i x

example (m other : Memory) (lo hi j : Nat) (h : Memory.AgreeOn lo hi m other)
    (left : lo ≤ j) (right : j < hi) : m.byteAt j = other.byteAt j := by
  expect_recipe_trigger "context-shape:memory-agreement"
  expect_recipe_offered "memory-window-transport"
  blanc_suggest
  exact h j left right

-- The byte projection alone does not give an interval to transport across.
example (m : Memory) (j : Nat) : m.byteAt j = m.byteAt j := by
  expect_no_recipe_trigger "context-shape:memory-agreement"
  expect_no_recipe_offered "memory-window-transport"
  rfl

end Blanc
