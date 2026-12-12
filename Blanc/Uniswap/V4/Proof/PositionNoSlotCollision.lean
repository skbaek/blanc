import Blanc.Uniswap.V4.Proof.IntegrityInterface

/-!
# A position's hash premise gives the manager's collision premise over the position's reads

Prep for the additions and removals headlines (the price sheet of 2026-12-11, gap
"`PositionSlotsApart` versus `readPre`"): the fee-owed and history-level lemmas take
`NoSlotCollision hist listed` over the preimages a statement reads, while the headlines state the
position's hash premise `PositionSlotsApart`. The manager half of that premise lists, for each of
the position's currencies, `listedPre c ∅ {position}`, which contains the position's `readPre`;
what the manager hashed in the history is `managerHashed hist` (`managerHashed_eq`); and
`SlotsApart` holds of every list whose members it covers (`slotsApart_mono`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline

/-- **Storage slots kept apart hold for fewer preimages**: `SlotsApart` over a list gives it over
every list whose members are members of the first. -/
theorem slotsApart_mono {plain : Nat} {P Q : List Bytes} (apart : Headline.SlotsApart plain P)
    (sub : ∀ x ∈ Q, x ∈ P) : Headline.SlotsApart plain Q :=
  ⟨fun x hx y hy ne => apart.1 x (sub x hx) y (sub y hy) ne, fun x hx => apart.2 x (sub x hx)⟩

/-- The position's reads are among the words its currency's obligations read. -/
theorem readPre_mem_listedPre {c : Address} {position : Pos} {x : Bytes} (hx : x ∈ position.readPre) :
    x ∈ listedPre c ∅ {position} :=
  Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨position, Finset.mem_singleton_self _, List.mem_toFinset.mpr hx⟩))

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
  refine slotsApart_mono managerApart fun x hx => ?_
  rw [List.mem_append, List.mem_append] at hx
  rcases hx with (hist' | read) | const
  · exact List.mem_append_left _ (List.mem_append_left _ (by rw [← managerHashed_eq]; exact hist'))
  · refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    rw [Finset.mem_toList]
    exact Finset.mem_union_left _
      (readPre_mem_listedPre (List.mem_toFinset.mp (Finset.mem_toList.mp read)))
  · exact List.mem_append_right _ (List.mem_append_right _ const)

end Blanc.V4.Proof
