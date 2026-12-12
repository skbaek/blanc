import Blanc.Composition.Uniswap.V4.Usdc.TraceConduct
import Blanc.Composition.Uniswap.V4.Usdc.TraceOtherMoves
import Blanc.Composition.Uniswap.V4.Usdc.TraceSignedMoves
import Blanc.Composition.Uniswap.V4.Usdc.TraceSupplyMoves

/-! # Account movements across the entire initialized USDC V2.2 dispatcher -/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.BinaryDispatch
open Blanc.V4.Headline Authorization

variable {hist : History} {run : List Item} {r : Address} {F : Frame.Run.Node}
    {fork : Fork} {w : World}

/-- Every committed write respects the restrictions on manager debits and approvals.
The restrictions apply even when the caller is authorized to pause or blacklist. -/
theorem moving (apart : UsdcSlotsApart hist run r) (t : Tracks hist run F)
    (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (init : UsdcInitialized F.start.state.world) (exit : exitWorld? F.exit = some w)
    (cannot : ¬ Signature.Accepted F manager) : SpineSStoreP F (Moving F) := by
  by_cases book : word F.start.context.calldata ∈ v2BookSelectors .v22
  · rcases Usable.book_cases book with
      ((approve | ordinary) | texts) | (spend | ((cancel | pay) | grant))
    · exact approvalMoves apart t frame approve
    · simp only [singleSelectors, List.mem_cons, List.not_mem_nil, or_false] at ordinary
      rcases ordinary with enable | migrate | issue | burn | send | disable
      · exact unblacklist_moves apart t frame enable exit
      · exact (noMigration frame rfl init exit migrate).elim
      · exact mint_moves apart t frame issue exit
      · exact burn_moves apart t frame burn exit
      · exact direct_moves apart t frame send exit
      · exact blacklist_moves apart t frame disable exit
    · have none := (noStrings frame.toUsdcRuns rfl init texts).2
      exact fun x mem st => (none x mem st).elim
    · exact spend_moves apart t frame spend exit
    · exact cancelMoves apart t frame cancel
    · exact signed_moves apart t scope frame pay cannot
    · exact grantMoves apart t scope frame grant cannot
  rcases v22OutsideBook_of_flag frame.toUsdcRuns rfl init.1 book with other | rescue
  · exact adminMoves apart t frame other.admin
  exact fun x mem st => (rescue.2 x mem st).elim

end Blanc.V4.Usdc.Trace
