import Lean

/-! # Syntactic checks for proof recipe discovery

Use raw names so looking up advice never imports the target's implementation or
unfolds a concrete machine state. The registry checks each name against its owner.
-/

namespace Blanc

open Lean.Elab.Tactic

def proofRecipeHeadName? : Lean.Expr → Option Lean.Name
  | .const name _ => some name
  | .app fn _ => proofRecipeHeadName? fn
  | .mdata _ expr => proofRecipeHeadName? expr
  | _ => none

def proofRecipeContainsName (needle : Lean.Name) : Lean.Expr → Bool
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => false
  | .const name _ => name == needle
  | .app fn arg =>
      proofRecipeContainsName needle fn || proofRecipeContainsName needle arg
  | .lam _ type body _ | .forallE _ type body _ =>
      proofRecipeContainsName needle type || proofRecipeContainsName needle body
  | .letE _ type value body _ =>
      proofRecipeContainsName needle type ||
        proofRecipeContainsName needle value ||
        proofRecipeContainsName needle body
  | .mdata _ expr | .proj _ _ expr => proofRecipeContainsName needle expr

def proofRecipeHasPremiseHead (needle : Lean.Name) : Lean.Expr → Bool
  | .forallE _ domain body _ =>
      proofRecipeHeadName? domain == some needle ||
        proofRecipeHasPremiseHead needle body
  | .letE _ _ _ body _ | .mdata _ body =>
      proofRecipeHasPremiseHead needle body
  | _ => false

def proofRecipeLocalTypeCount (needle : Lean.Name) : TacticM Nat := do
  let context ← Lean.MonadLCtx.getLCtx
  let mut count := 0
  for declaration in context do
    unless declaration.isImplementationDetail do
      let type ← Lean.instantiateMVars declaration.type
      if proofRecipeHeadName? type == some needle then
        count := count + 1
  return count

def proofRecipeStackPremise (target : Lean.Expr) : Bool :=
  proofRecipeHasPremiseHead `Blanc.Lift.CallDataTrack.StackMatches target

def proofRecipeTriggerMatches (target : Lean.Expr) (trigger : String) : TacticM Bool := do
  let head := proofRecipeHeadName? target
  match trigger with
  | "goal-head:Lift.MessageStackLaw" => return head == some `Blanc.Lift.MessageStackLaw
  | "goal-head:Lift.CallDataTrack.StackMatches" => return head == some `Blanc.Lift.CallDataTrack.StackMatches
  | "implication-premise:Lift.CallDataTrack.StackMatches" =>
      return proofRecipeStackPremise target
  | "goal-shape:memory-read" =>
      return proofRecipeContainsName `Jaune.Memory.read target
  | _ => return false

end Blanc
