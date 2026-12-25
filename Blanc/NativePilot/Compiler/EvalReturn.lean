import Blanc.Lift.Quiet
import Blanc.NativePilot.Compiler.Eval

/-!
# Returns by tag

A routine returns by comparing the tag on top of the stack with constants. `runTag` runs such code
on the tag alone, and `Eval.tagged` puts the rest of the stack below it. So the way back from a
routine is one evaluation in the kernel for each tag, whatever the number of its callers.
-/

namespace Blanc.NativePilot.Compiler

open Jaune Blanc.Lift

/-- Run the code `f` of routine `i` until the known words `K` on top of the stack are used up. The
result is the routine and the code that go on, and the gas. `fuel` bounds the steps. -/
def runTag (rs : List RoutineOpt) : (fuel i : Nat) → (f : FuncOpt) → (K : List U256) →
    Option (Nat × FuncOpt × Nat)
  | _, i, f, [] => some (i, f, 0)
  | 0, _, _, _ => none
  | fuel + 1, i, .next op f, x :: K =>
    if 8 ≤ K.length then none else
    match op, K with
    | .push (b :: bs) _, K => add 3 (runTag rs fuel i f (Bytes.toU256 (b :: bs) :: x :: K))
    | .plain .pop, K => add 2 (runTag rs fuel i f K)
    | .plain (.dup 0), K => add 3 (runTag rs fuel i f (x :: x :: K))
    | .plain .iszero, K => add 3 (runTag rs fuel i f (U256.eqCheck x 0 :: K))
    | .plain .eq, y :: K => add 3 (runTag rs fuel i f (U256.eqCheck x y :: K))
    | .plain .xor, y :: K => add 3 (runTag rs fuel i f (U256.xor x y :: K))
    | _, _ => none
  | fuel + 1, i, .jumpIf j f, x :: K =>
    if 8 ≤ K.length then none else
    if x = 0 then add 13 (runTag rs fuel i f K) else
    match rs[j]? with
    | some ⟨g, true⟩ => add 14 (runTag rs fuel j g K)
    | _ => none
  | fuel + 1, _, .call j, K =>
    if 8 ≤ K.length then none else
    match rs[j]? with
    | some ⟨g, true⟩ => add 12 (runTag rs fuel j g K)
    | _ => none
  | fuel + 1, i, .fallthrough, K =>
    match rs[i + 1]? with
    | some r => add 1 (runTag rs fuel (i + 1) r.body K)
    | none => none
  | _, _, _, _ => none
where
  /-- Pay `c` before the rest. -/
  add (c : Nat) (rest : Option (Nat × FuncOpt × Nat)) : Option (Nat × FuncOpt × Nat) :=
    rest.map fun (j, g, k) => (j, g, c + k)

private theorem add_eq {c k j : Nat} {g : FuncOpt} {rest : Option (Nat × FuncOpt × Nat)}
    (h : runTag.add c rest = some (j, g, k)) : ∃ k', rest = some (j, g, k') ∧ k = c + k' := by
  cases rest with
  | none => cases h
  | some r =>
    obtain ⟨j', g', k'⟩ := r
    cases h
    exact ⟨k', rfl, rfl⟩

/-- **A return by tag.** If the tag leads to the code `g` of routine `j`, it is enough to evaluate
that code on the rest of the stack. -/
theorem FuncOpt.Eval.tagged {R : CallRule} {rs : List RoutineOpt} {W : World} {ctx : CallContext}
    {fuel i j c k : Nat} {f g : FuncOpt} {K S : List U256} {m : Memory} {data : Bytes} {e : End}
    {H : List Bytes} (way : runTag rs fuel i f K = some (j, g, c)) (room : S.length + 16 ≤ 1024)
    (rest : FuncOpt.Eval R rs W ctx j ⟨S, m, data⟩ g e k H) :
    FuncOpt.Eval R rs W ctx i ⟨K ++ S, m, data⟩ f e (c + k) H := by
  induction fuel generalizing i f K c with
  | zero =>
    cases K with
    | nil =>
      cases way
      rw [Nat.zero_add]
      exact rest
    | cons => cases way
  | succ fuel ih =>
    cases K with
    | nil =>
      cases way
      rw [Nat.zero_add]
      exact rest
    | cons x K =>
      cases f with
      | last | branch => cases way
      | next op f =>
        simp only [runTag] at way
        split at way
        · cases way
        split at way
        all_goals first
          | cases way
          | obtain ⟨c', on, rfl⟩ := add_eq way
            rw [Nat.add_assoc]
            have rest' := ih on
        · exact .next (Quiet.push (List.cons_ne_nil _ _) (by
            simp only [List.length_append, List.length_cons] at *; omega)) rest'
        · exact .next (Quiet.pop rfl (by
            simp only [List.append_eq, List.length_append] at *; omega)) rest'
        · exact .next (Quiet.dup (x := x) rfl (by
            simp only [List.length_append, List.length_cons] at *; omega)) rest'
        · exact .next (Quiet.unary rfl rfl rfl (by
            simp only [List.append_eq, List.length_append] at *; omega)) rest'
        · exact .next (Quiet.binary rfl rfl rfl (by
            simp only [List.append_eq, List.length_append, List.length_cons] at *; omega)) rest'
        · exact .next (Quiet.binary rfl rfl rfl (by
            simp only [List.append_eq, List.length_append, List.length_cons] at *; omega)) rest'
      | jumpIf l f =>
        simp only [runTag] at way
        split at way
        · cases way
        split at way
        · rename_i zero
          subst zero
          obtain ⟨c', on, rfl⟩ := add_eq way
          rw [Nat.add_assoc]
          exact .jumpIfZero rfl (by
            simp only [List.append_eq, List.length_append] at *; omega) (ih on)
        · rename_i nonzero
          split at way
          · rename_i lookup
            obtain ⟨c', on, rfl⟩ := add_eq way
            rw [Nat.add_assoc]
            exact .jumpIfSucc nonzero rfl (by
              simp only [List.append_eq, List.length_append] at *; omega) lookup rfl (ih on)
          · cases way
      | call l =>
        simp only [runTag] at way
        split at way
        · cases way
        split at way
        · rename_i lookup
          obtain ⟨c', on, rfl⟩ := add_eq way
          rw [Nat.add_assoc]
          exact .call_ lookup rfl (by
            simp only [List.length_append, List.length_cons] at *; omega) (ih on)
        · cases way
      | fallthrough =>
        simp only [runTag] at way
        split at way
        · rename_i lookup
          obtain ⟨c', on, rfl⟩ := add_eq way
          rw [Nat.add_assoc]
          exact .fallthrough lookup (ih on)
        · cases way

end Blanc.NativePilot.Compiler
