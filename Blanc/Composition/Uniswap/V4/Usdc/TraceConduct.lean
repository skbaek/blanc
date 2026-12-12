import Blanc.Composition.Uniswap.V4.Usdc.TraceLocal

/-! # Role restrictions suffice for all non-rescue V2.2 handlers

These restrictions use the dispatcher word, the argument actually decoded
by the ABI wrapper and the caller seen by the implementation. The bridge
from the proxy's call is separate from the storage argument.
-/

namespace Blanc.V4.Usdc.Trace.Usable

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.BinaryDispatch
open Blanc.V4.Headline Authorization

variable {hist : History} {run : List Item} {r : Address} {F : Frame.Run.Node}
    {fork : Fork} {w : World}

structure Allowed (F : Frame.Run.Node) (r : Address) : Prop where
  pause : word F.start.context.calldata = 0x8456cb59 →
    F.start.context.caller ≠ wordAddr (sload usdc F.start.state.world 1)
  blacklist : word F.start.context.calldata = 0xf9f92be4 →
    Packed.Blacklist.Authorized F F.start.state.world →
    BoolFrame.account F ≠ manager ∧ BoolFrame.account F ≠ r
  mint : word F.start.context.calldata = 0x40c10f19 → Packed.IsMinter F →
    sload usdc F.start.state.world 11 + (BoolFrame.quantity F).toNat < 2 ^ 127

theorem book_cases {k : U256} (book : k ∈ v2BookSelectors .v22) :
    ((k ∈ directApprovalSelectors ∨ k ∈ singleSelectors .v22) ∨ k ∈ stringSelectors .v22) ∨
    (k = 0x23b872dd ∨ ((k ∈ selectors .v22 .cancel ∨ k ∈ selectors .v22 .pay) ∨
      k ∈ selectors .v22 .grant)) := by
  have cover : (v2BookSelectors .v22).all (fun k =>
      (directApprovalSelectors ++ singleSelectors .v22 ++ stringSelectors .v22 ++
        (0x23b872dd :: (selectors .v22 .cancel ++ selectors .v22 .pay ++
          selectors .v22 .grant))).contains k) = true := by decide +kernel
  have cases := List.contains_iff_mem.mp (List.all_eq_true.mp cover _ book)
  simp only [List.mem_cons, List.mem_append] at cases
  exact cases

variable (apart : UsdcSlotsApart hist run r) (t : Tracks hist run F)
    (frame : UsdcFrame mainnetCodes .v22 fork F) (init : UsdcInitialized F.start.state.world)
    (exit : exitWorld? F.exit = some w) (allowed : Allowed F r)
include apart t frame init exit allowed

theorem single (which : word F.start.context.calldata ∈ singleSelectors .v22)
    (h : UsdcUsable F.start.state.world r) : UsdcUsable w r := by
  simp only [singleSelectors, List.mem_cons, List.not_mem_nil, or_false] at which
  rcases which with enable | migrate | issue | burnSel | pay | disable
  · have result := Packed.Blacklist.unBlacklistResult frame rfl enable exit
    exact flag apart t result.2 (fun _ => rfl) h
  · exact (noMigration frame rfl init exit migrate).elim
  · exact mint apart t (Packed.mintResult frame rfl issue exit) (allowed.mint issue) h
  · exact burn apart t (Packed.burnResult frame rfl burnSel exit) h
  · obtain ⟨_, _, move⟩ := Packed.direct frame rfl pay exit
    exact transfer apart t move h
  · have result := Packed.Blacklist.blacklistResult frame rfl disable exit
    obtain ⟨other, other'⟩ := allowed.blacklist disable result.1
    exact flag apart t result.2 (fun eq => (eq.elim other other').elim) h

theorem classify (scope : fork.ruleSet.stateGas = none) (h : UsdcUsable F.start.state.world r) :
    (word F.start.context.calldata = 0xb2118a8d ∧ SpineSStoreP F (fun _ => False)) ∨
      UsdcUsable w r := by
  by_cases book : word F.start.context.calldata ∈ v2BookSelectors .v22
  · right
    rcases book_cases book with ((approve | ordinary) | texts) | (spend | ((cancel | pay) | grant))
    · have writes := v22DirectApproval frame.toUsdcRuns rfl approve
      have ok := approvalSpared apart t writes frame
      exact localFrame frame writes.internal exit (fun x mem st => (ok x mem st).1)
        (fun x mem st eq => ((ok x mem st).2 eq).elim) h
    · exact single apart t frame init exit allowed ordinary h
    · obtain ⟨ops, none⟩ := noStrings frame.toUsdcRuns rfl init texts
      exact localFrame (hist := hist) (run := run) frame ops exit (fun x mem st => (none x mem st).elim)
        (fun x mem st => (none x mem st).elim) h
    · exact delegated apart t (Packed.delegated frame rfl spend exit) h
    · exact signedCall apart t scope frame exit (v22Cancel frame.toUsdcRuns rfl cancel) (by decide) h
    · exact v22PaymentWith scope frame pay (payment apart t) h exit
    · exact signedCall apart t scope frame exit (v22Grant frame.toUsdcRuns rfl grant) (by decide) h
  rcases v22OutsideBook_of_flag frame.toUsdcRuns rfl init.1 book with other | rescue
  · exact .inr (localFrame frame other.admin.internal exit (adminSpared apart t other.admin)
      (adminNoPause frame.toUsdcRuns rfl book init apart t allowed.pause) h)
  · exact .inl rescue

end Blanc.V4.Usdc.Trace.Usable
