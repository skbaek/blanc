import Blanc.Lift.SpineFinish
import Blanc.Lift.SpineAll

/-! # Passing an invariant through internal calls with storage effects

The no-store mask follows every ordinary edge. A listed entry can instead
use a separate proof of its effect, both when it returns to the caller and
when it ends the frame. -/

namespace Blanc.Lift

open Jaune Blanc.Chain

def entriesWithEffects (fs : List SFunc) (mask : List Bool) (effects : List Nat) : Bool :=
  (List.range fs.length).all fun i =>
    !mask.getD i false || effects.contains i || fs[i]?.elim false (SFunc.noSStore mask)

def Through (P : Frame.Run.Node → Prop) (Q : Prop) (e : Option Frame.Run.Node) : Prop :=
  e.elim Q P

namespace Through

variable {P : Frame.Run.Node → Prop} {Q : Prop} {c : Cert}
  {mask : List Bool} {effects : List Nat} {x : Frame.Run.Node} {f : SFunc}
  {e : Option Frame.Run.Node}

private theorem entry {i : Nat}
    (checked : entriesWithEffects c.prog mask effects = true)
    (marked : mask.getD i false = true) (got : c.prog[i]? = some f) :
    i ∈ effects ∨ f.noSStore mask = true := by
  unfold entriesWithEffects at checked
  have ok := List.all_eq_true.mp checked i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp got).1)
  simpa only [marked, Bool.not_true, Bool.false_or, got, Option.elim_some,
    Bool.or_eq_true, List.contains_iff_mem] using ok

/-- Propagate a predicate of the live node to an internal return, or
discharge the terminal obligation if execution never returns. -/
theorem run
    (checked : entriesWithEffects c.prog mask effects = true)
    (step : ∀ a b : Frame.Run.Node, a.parentNext = some b → ¬IsSStoreNode a → P a → P b)
    (last : ∀ a : Frame.Run.Node, a.parentNext = none → P a → Q)
    (special : ∀ i ∈ effects, ∀ g a z, c.prog[i]? = some g →
      SFunc.RunPrefix c a g z → P a → Through P Q z)
    (hs : SFunc.RunPrefix c x f e)
    (free : f.noSStore mask = true) (start : P x) : Through P Q e := by
  have jump {a b : Frame.Run.Node} {j : JumpOp}
      (op : a.start.getOp = some (.jump j)) (next : a.parentNext = some b) (prior : P a) : P b :=
    step a b next (fun store => by have bad := op.symm.trans store.1; cases bad) prior
  induction hs with
  | zero _ hop next _ _ ih | toZero _ hop next _ _ ih =>
    exact ih (Bool.and_eq_true_iff.mp free).1 (jump hop next start)
  | succ _ _ _ hop next _ _ ih =>
    exact ih (Bool.and_eq_true_iff.mp free).2 (jump hop next start)
  | toSucc _ _ _ got hop next _ sub ih =>
    have prior := jump hop next start
    rcases entry checked (Bool.and_eq_true_iff.mp free).2 got with chosen | quiet
    · exact special _ chosen _ _ _ got sub prior
    · exact ih quiet prior
  | last _ _ endNode _ | cut _ endNode => exact last _ endNode start
  | next hop _ next _ _ ih =>
    obtain ⟨quiet, tail⟩ := Bool.and_eq_true_iff.mp free
    refine ih tail (step _ _ next ?_ start)
    intro hit
    have same := Op.next.inj (Option.some.inj (Eq.trans (Eq.symm hop) hit.1))
    cases same
    cases quiet
  | dest hop next _ _ ih => exact ih free (jump hop next start)
  | jump _ got hop next _ sub ih =>
    have prior := jump hop next start
    rcases entry checked free got with chosen | quiet
    · exact special _ chosen _ _ _ got sub prior
    · exact ih quiet prior
  | callHalt _ got hop next _ sub ih =>
    have prior := jump hop next start
    have marked := (Bool.and_eq_true_iff.mp free).1
    rcases entry checked marked got with chosen | quiet
    · exact special _ chosen _ _ _ got sub prior
    · exact ih quiet prior
  | ret _ hop next _ => exact jump hop next start
  | callRet _ _ got hop next _ sub _ _ ih₁ ih₂ =>
    obtain ⟨marked, tail⟩ := Bool.and_eq_true_iff.mp free
    have prior := jump hop next start
    apply ih₂ tail
    rcases entry checked marked got with chosen | quiet
    · exact special _ chosen _ _ _ got sub prior
    · exact ih₁ quiet prior
  | pcAt hop _ next _ _ _ ih =>
    exact ih free (step _ _ next (fun hit => by have bad := Eq.trans (Eq.symm hop) hit.1; cases bad) start)

theorem of_entry {i : Nat}
    (checked : entriesWithEffects c.prog mask effects = true)
    (step : ∀ a b : Frame.Run.Node, a.parentNext = some b → ¬IsSStoreNode a → P a → P b)
    (last : ∀ a : Frame.Run.Node, a.parentNext = none → P a → Q)
    (special : ∀ j ∈ effects, ∀ g a z, c.prog[j]? = some g →
      SFunc.RunPrefix c a g z → P a → Through P Q z)
    (marked : mask.getD i false = true) (got : c.prog[i]? = some f)
    (hs : SFunc.RunPrefix c x f e) (start : P x) : Through P Q e := by
  rcases entry checked marked got with chosen | quiet
  · exact special _ chosen _ _ _ got hs start
  · exact run checked step last special hs quiet start

end Through

end Blanc.Lift
