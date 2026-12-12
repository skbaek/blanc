import Blanc.Composition.Uniswap.V4.Proof.IntegrityInterface

/-!
# A position's hash premise gives the manager's collision premise over the position's reads

Prep for the additions and removals headlines (the price sheet of 2026-12-11, gap
"`PositionSlotsApart` versus `readPre`"): the manager lists the position's own reads directly.
Each of them is therefore covered by the manager half of the position's hash premise.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline

/-- **A position's hash premise gives the manager's collision premise over its reads**:
`PositionSlotsApart hist w t a` gives `NoSlotCollision` over the preimages of the words that hold
position `t` of world `w` in the manager (`Pos.readPre`). Serves the additions and removals
headlines, whose fee-owed parts are read through `NoSlotCollision`. -/
theorem noSlotCollision_of_positionSlotsApart {hist : History} {w : World} {t : U256} {a : Address}
    (apart : PositionSlotsApart hist w t a) :
    NoSlotCollision hist (Lp.position w t).readPre.toFinset := by
  obtain ⟨managerApart, -⟩ := apart
  unfold ManagerSlotsApartState managerPositionWords AccountSlotsApart at managerApart
  unfold NoSlotCollision
  refine Headline.SlotsApart.mono managerApart fun x hx => ?_
  rw [List.mem_append, List.mem_append] at hx
  rcases hx with (hist' | read) | const
  · exact List.mem_append_left _ (List.mem_append_left _ (by rw [← managerHashed_eq]; exact hist'))
  · refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    exact List.mem_append_left _ (List.mem_toFinset.mp (Finset.mem_toList.mp read))
  · exact List.mem_append_right _ (List.mem_append_right _ const)

end Blanc.V4.Proof
