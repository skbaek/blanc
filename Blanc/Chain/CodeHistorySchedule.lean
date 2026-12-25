import Blanc.Chain.CodeHistoryDeletion
import Blanc.Chain.StepRecords

/-! An instruction schedules deletion only when the storage recipient executes
`SELFDESTRUCT`. A child spawn itself never schedules anything. -/

namespace Blanc.Chain

open Jaune

/-- Absence from the pending set at the result of a native step. -/
def StepNoDeletion (a : Address) : Step → Prop
  | .next _ s => a ∉ s.selfDestructs
  | .exit e => a ∉ e.state.selfDestructs
  | .spawn f _ _ => a ∉ f.checkpoint.selfDestructs

/-- Every state-bearing outcome keeps an address off the deletion list unless that very
storage recipient executes `SELFDESTRUCT`. -/
theorem step_noDeletion {a : Address} {r : Frame.Running} {out : Step}
    (hn : r.context.block.rules.stateGas = none) (hs : a ∉ r.state.selfDestructs)
    (hop : r.context.recipient = a → r.getOp ≠ some (.halt .selfdestruct))
    (h : step r = .ok out) : StepNoDeletion a out := by
  rcases step_records hn h with same | ⟨-, ⟨-, _, _, rfl, same, -⟩ | ⟨sd, w, same, -, rfl⟩⟩
  · cases out <;> exact fun ha => hs (same.selfDestructs ▸ ha)
  · exact fun ha => hs (same ▸ ha)
  · intro ha
    rcases mem_scheduled ha with ha | ha
    · exact hop ha.symm sd
    · exact hs (same.selfDestructs ▸ ha)

end Blanc.Chain
