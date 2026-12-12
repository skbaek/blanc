import Blanc.Composition.Uniswap.V4.Usdc.V1Initialized
import Blanc.Composition.Uniswap.V4.Usdc.V1Roles
import Blanc.Composition.Uniswap.V4.Usdc.V1Tables

/-! # USDC V1 outside the five handlers that change balances or allowances -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline

/-- Approve, transferFrom, mint, burn and transfer have separate ledger proofs. -/
def v1BookSelectors : List U256 := [0x095ea7b3, 0x23b872dd, 0x40c10f19, 0x42966c68, 0xa9059cbb]

/-- Every other invocation preserves the ledger and writes only classified words.
The conclusion covers prefixes, including a run that never returns. -/
theorem v1OutsideBook {F : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork}
    (frame : UsdcRuns codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (formed : UsdcFrameWellFormed F.start.state.world)
    (outside : v1SelectorWord F.start.context.calldata ∉ v1BookSelectors) :
    SpineSStoreP F (UsdcStoreKind F) ∧ V1AdminWrites F := by
  have skip (quiet : SpineSStoreP F (fun _ => False)) :
      SpineSStoreP F (UsdcStoreKind F) ∧ V1AdminWrites F :=
    ⟨fun x atX st => (quiet x atX st).elim, fun x atX st => (quiet x atX st).elim⟩
  by_cases writes : v1SelectorWord F.start.context.calldata ∈ v1WritingSelectors
  · by_cases role : v1SelectorWord F.start.context.calldata ∈
        [0x3f4ba83a, 0x8456cb59, 0x554bab3c, 0xad38bf22, 0xf2fde38b]
    · have w := v1Role_stores frame runtime role
      exact ⟨w.kinds, w.admin⟩
    by_cases minter : v1SelectorWord F.start.context.calldata = 0xaa20e1e4
    · exact v1MasterMinter_stores frame runtime minter
    by_cases setup : v1SelectorWord F.start.context.calldata = 0x3357162b
    · exact skip (v1Initialized_quiet frame runtime formed setup)
    apply V1Tables.stores frame runtime
    simp only [v1WritingSelectors, v1BookSelectors, List.mem_cons, List.not_mem_nil, or_false]
      at writes role outside ⊢
    simp only [not_or] at role outside
    obtain ⟨approve, spend, mint, burn, transfer⟩ := outside
    obtain ⟨resume, pause, change, blacklist, owner⟩ := role
    simpa only [approve, spend, mint, burn, transfer, resume, pause, change, blacklist,
      owner, minter, setup, false_or, or_false] using writes
  · exact skip (v1Passive_quiet frame runtime writes).noStore

end Blanc.V4.Usdc
