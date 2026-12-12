import Blanc.Chain.SpineCarry

/-! # Pointwise observations of committed execution -/

namespace Blanc.Chain.CallView

open Jaune

/-- Prove an observation at every step and call by carrying only a frame predicate.
A reverted child contributes the call itself, with no observations from its interior. -/
theorem SpineCarry.each {H : Frame.Run.Node → Prop} {P : Item → Prop}
    (stepSeen : ∀ r, P (.step r))
    (done : ∀ {F i} (c : DoneAt F i), H F → P c.item)
    (ran : ∀ {F i} (c : RanAt F i), H F → P c.item)
    (child : ∀ {F i} (c : RanAt F i), H F → succeeded c.made.result = true → H c.childNode)
    {F : Frame.Run.Node} (h : H F) : ∀ x ∈ everywhere (did F.run), P x := by
  have rules : SpineCarry H (fun _ => False) (fun _ => True) P :=
    { instruction := fun _ _ _ => stepSeen _
      next := fun _ _ _ => trivial
      halt := fun _ _ _ _ _ _ => trivial
      callDone := fun c node _ => ⟨trivial, done c node⟩
      enter := fun _ _ _ => trivial
      rollback := fun _ _ _ _ => trivial
      jumped := fun _ _ impossible => impossible.elim
      descend := fun c node _ _ ok _ => child c node ok
      returned := fun _ _ _ _ _ _ => trivial
      callSeen := fun c node _ _ _ => ran c node }
  exact (rules.frame F h trivial).2.2

end Blanc.Chain.CallView
