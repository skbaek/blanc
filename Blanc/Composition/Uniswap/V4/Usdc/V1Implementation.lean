import Blanc.Composition.Uniswap.V4.Usdc.V1AdminDispatch
import Blanc.Composition.Uniswap.V4.Usdc.V1ApproveFrame
import Blanc.Composition.Uniswap.V4.Usdc.V1TransferFrame
import Blanc.Composition.Uniswap.V4.Usdc.V1SpendFrame
import Blanc.Composition.Uniswap.V4.Usdc.V1SupplyFrame

/-! # All selectors of the deployed USDC V1 implementation -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline V1Walk

variable {codes : UsdcCodes}

/-- Include stores even when the run reverts after an earlier successful write. -/
theorem v1_classified (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code) :
    UsdcStoresClassified codes .v1 := by
  intro fork F _ frame formed _
  by_cases book : v1SelectorWord F.start.context.calldata ∈ v1BookSelectors
  · simp only [v1BookSelectors, List.mem_cons, List.not_mem_nil, or_false] at book
    rcases book with approve | spend | mint | burn | transfer
    · exact v1Approve_stores frame runtime approve
    · exact v1Spend_stores frame runtime spend
    · exact ((v1Mint_route frame runtime mint) (initialAt F)).2.done
    · exact ((v1Burn_route frame runtime burn) (initialAt F)).2.done
    · exact v1Transfer_stores frame runtime transfer
  · exact (v1OutsideBook frame runtime formed book).1

/-- V1 balances at the exit of a committed proxy delegate frame remain covered
by the total supply, using just the per-holder separation of the frame rule. -/
theorem v1_ledger (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code) :
    UsdcLedgerFrame codes .v1 := by
  intro fork F _ frame formed apart covered w exit
  by_cases book : v1SelectorWord F.start.context.calldata ∈ v1BookSelectors
  · simp only [v1BookSelectors, List.mem_cons, List.not_mem_nil, or_false] at book
    rcases book with approve | spend | mint | burn | transfer
    · exact v1Approve_frame frame runtime approve apart covered exit
    · exact v1Spend_frame frame runtime spend apart covered exit
    · obtain ⟨_, _, balance, quota⟩ :=
        (v1Mint_route frame.toUsdcRuns runtime mint).effect frame exit
      exact quota.ledger apart (balance.ledger apart covered)
    · exact ((v1Burn_route frame.toUsdcRuns runtime burn).effect frame exit).ledger apart covered
    · exact v1Transfer_frame frame runtime transfer apart covered exit
  · exact (v1OutsideBook frame.toUsdcRuns runtime formed book).2.ledger frame runtime exit apart covered

/-- If a zero V1 allowance becomes positive, the owner was the caller.
The V1 implementation needs neither signature alternative. -/
theorem v1_allowance (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code) (owner : Address) :
    UsdcAllowanceFrame codes .v1 owner := by
  intro fork F _ frame formed spender apart zero w exit positive
  have changed : usdcBook.allowance w owner spender ≠
      usdcBook.allowance F.start.state.world owner spender := by rwa [zero]
  left
  by_cases book : v1SelectorWord F.start.context.calldata ∈ v1BookSelectors
  · simp only [v1BookSelectors, List.mem_cons, List.not_mem_nil, or_false] at book
    rcases book with approve | spend | mint | burn | transfer
    · exact v1Approve_allowance frame runtime approve apart exit changed
    · exact (positive (v1Spend_allowance frame runtime spend apart zero exit)).elim
    · obtain ⟨_, _, balance, quota⟩ :=
        (v1Mint_route frame.toUsdcRuns runtime mint).effect frame exit
      exact (changed ((quota.allowance apart).trans (balance.allowance apart))).elim
    · exact (changed (((v1Burn_route frame.toUsdcRuns runtime burn).effect frame exit).allowance apart)).elim
    · exact (changed (v1Transfer_allowance frame runtime transfer apart exit)).elim
  · have admin := (v1OutsideBook frame.toUsdcRuns runtime formed book).2
    exact (changed (admin.allowance frame runtime exit apart)).elim

/-- Across the complete V1 frame the initialized byte and string formats stay
valid, and the implementation and admin words do not change. -/
theorem v1_keeps (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code) :
    UsdcFrameKeeps codes .v1 := by
  intro fork F scope frame formed apart w exit
  obtain ⟨proxy, fields⟩ := (v1_classified runtime).proxy
  have untouched := proxy fork F scope frame.toUsdcRuns formed apart
  refine ⟨?_, v1Keeps frame runtime exit _ (fun x hx st => (untouched x hx st).1),
    v1Keeps frame runtime exit _ (fun x hx st => (untouched x hx st).2)⟩
  obtain ⟨out, s, finished⟩ := rawFinished_form frame.committed
  rw [finished] at exit
  change some s.world = some w at exit
  cases Option.some.inj exit
  have ops := v1Local (F := F) (frame.code.trans runtime) frame.entered
  refine invariant_of_local_frame (P := UsdcFrameWellFormed) ops ?_ formed ?_ finished
  · intro u v same initial
    unfold UsdcFrameWellFormed sload at initial ⊢
    rwa [same]
  intro x member y next initial
  by_cases st : IsSStoreNode x
  · exact fields fork F scope frame.toUsdcRuns formed apart x member st initial y next
  have same (k : Nat) : sload usdc y.start.state.world k = sload usdc x.start.state.world k :=
    congrArg U256.toNat (storage_of_local_next (ops x member) next (fun h => (st h).elim))
  unfold UsdcFrameWellFormed at initial ⊢
  rwa [same 8, same 4, same 5, same 7]

end Blanc.V4.Usdc
