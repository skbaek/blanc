import Blanc.Composition.Uniswap.V4.Usdc.PackedBurn
import Blanc.Composition.Uniswap.V4.Usdc.PackedMigration
import Blanc.Composition.Uniswap.V4.Usdc.PackedMint
import Blanc.Composition.Uniswap.V4.Usdc.PackedTransferFrame
import Blanc.Composition.Uniswap.V4.Usdc.V1Implementation
import Blanc.Composition.Uniswap.V4.Usdc.V2BurnFrame
import Blanc.Composition.Uniswap.V4.Usdc.V2MintFrame
import Blanc.Composition.Uniswap.V4.Usdc.V2PaymentFrame
import Blanc.Composition.Uniswap.V4.Usdc.V2SpendFrame
import Blanc.Composition.Uniswap.V4.Usdc.V2StringEffects
import Blanc.Composition.Uniswap.V4.Usdc.V2TransferFrame

/-! # Accounting across the deployed USDC V2 family

The ordinary handlers preserve coverage. Only direct approvals or the
signed grant handlers can introduce an allowance. Rescue instead gives
the history induction a frame with no stores on its own spine. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline Authorization

variable {F : Frame.Run.Node} {v : UsdcVersion} {fork : Fork} {w : World}

/-- The two observations use independent separation premises. -/
structure Accounting (v : UsdcVersion) (F : Frame.Run.Node) (w : World) : Prop where
  ledger : Migration.Coverage v F w
  allowance : ∀ {a b : Address},
    UsdcFrameApart F [(mapPre (addrWord a) 10, 0), (usdcAllowancePre a b, 0)] →
    usdcBook.allowance F.start.state.world a b = 0 → usdcBook.allowance w a b ≠ 0 →
    a = F.start.context.caller ∨ word F.start.context.calldata ∈ selectors v .grant

namespace Accounting

private theorem preserved (covered : Migration.Coverage v F w)
    (keep : ∀ {a b : Address},
      UsdcFrameApart F [(mapPre (addrWord a) 10, 0), (usdcAllowancePre a b, 0)] →
      usdcBook.allowance F.start.state.world a b = 0 → usdcBook.allowance w a b = 0) :
    Accounting v F w :=
  ⟨covered, fun apart zero pos => (pos (keep apart zero)).elim⟩

private theorem single (frame : UsdcFrame mainnetCodes v fork F)
    (exit : exitWorld? F.exit = some w) (which : word F.start.context.calldata ∈ singleSelectors v)
    (writes : SingleFrame F) : Accounting v F w := by
  refine preserved ?_ (fun apart zero => (writes.allowance frame exit apart).trans zero)
  cases v <;> simp only [singleSelectors, List.mem_cons, List.not_mem_nil, or_false] at which
  · rcases which with mint | burn | pay
    · exact (RawMintFrame.v2Mint frame rfl mint exit).ledger
    · exact (RawBurnFrame.v2Burn frame rfl burn exit).ledger
    · exact (RawTransferFrame.v2Transfer frame rfl pay exit).ledger
  · rcases which with migrate | mint | burn | pay
    · exact Migration.v21 frame rfl migrate exit
    · exact (RawMintFrame.v21Mint frame rfl mint exit).ledger
    · exact (RawBurnFrame.v21Burn frame rfl burn exit).ledger
    · exact (RawTransferFrame.v21Transfer frame rfl pay exit).ledger
  · rcases which with enable | migrate | mint | burn | pay | disable
    · obtain ⟨_, flag⟩ := Packed.Blacklist.unBlacklist frame rfl enable exit
      exact flag.ledger
    · exact Migration.v22 frame rfl migrate exit
    · exact (Packed.mint frame rfl mint exit).ledger
    · exact (Packed.burn frame rfl burn exit).ledger
    · obtain ⟨_, _, move⟩ := Packed.direct frame rfl pay exit
      exact move.ledger
    · obtain ⟨_, flag⟩ := Packed.Blacklist.blacklist frame rfl disable exit
      exact flag.ledger

private theorem spend (frame : UsdcFrame mainnetCodes v fork F)
    (exit : exitWorld? F.exit = some w) (later : v ≠ .v1)
    (which : word F.start.context.calldata = 0x23b872dd) : Accounting v F w := by
  cases v with
  | v1 => exact (later rfl).elim
  | v2 =>
    have effect := RawSpendFrame.v2Spend frame rfl which exit
    exact preserved effect.ledger effect.allowance
  | v21 =>
    have effect := RawSpendFrame.v21Spend frame rfl which exit
    exact preserved effect.ledger effect.allowance
  | v22 =>
    have effect := Packed.delegated frame rfl which exit
    exact preserved effect.ledger effect.allowance

private theorem nested (scope : UsdcForkScope fork) (frame : UsdcFrame mainnetCodes v fork F)
    (exit : exitWorld? F.exit = some w) (later : v ≠ .v1)
    (which : word F.start.context.calldata ∈ nestedSelectors v) : Accounting v F w := by
  have cover : (nestedSelectors v).all (fun k =>
      (0x23b872dd :: (selectors v .cancel ++ selectors v .pay ++ selectors v .grant)).contains k)
        = true := by cases v <;> decide +kernel
  have cases := List.contains_iff_mem.mp (List.all_eq_true.mp cover _ which)
  simp only [List.mem_cons, List.mem_append] at cases
  rcases cases with delegated | ((cancel | pay) | grant)
  · exact spend frame exit later delegated
  · have checked : Guard F v .cancel := by
      cases v with
      | v1 => exact (later rfl).elim
      | v2 => exact v2Cancel frame.toUsdcRuns rfl cancel
      | v21 => exact v21Cancel frame.toUsdcRuns rfl cancel
      | v22 => exact v22Cancel frame.toUsdcRuns rfl cancel
    exact preserved (checked.ledger (by decide) scope frame exit)
      (fun apart zero => (checked.allowance (by decide) scope frame exit apart).trans zero)
  · have checked : Guard F v .pay := by
      cases v with
      | v1 => exact (later rfl).elim
      | v2 => exact v2Pay frame.toUsdcRuns rfl pay
      | v21 => exact v21Pay frame.toUsdcRuns rfl pay
      | v22 => exact v22Pay frame.toUsdcRuns rfl pay
    refine preserved ?_ (fun apart zero => (checked.allowance (by decide) scope frame exit apart).trans zero)
    intro apart prior
    cases v with
    | v1 => exact (later rfl).elim
    | v2 => exact v2Payment scope frame pay apart prior exit
    | v21 => exact v21Payment scope frame pay apart prior exit
    | v22 => exact v22Payment scope frame pay apart prior exit
  · have checked : Guard F v .grant := by
      cases v with
      | v1 => exact (later rfl).elim
      | v2 => exact v2Grant frame.toUsdcRuns rfl grant
      | v21 => exact v21Grant frame.toUsdcRuns rfl grant
      | v22 => exact v22Grant frame.toUsdcRuns rfl grant
    exact ⟨checked.ledger (by decide) scope frame exit, fun _ _ _ => .inr grant⟩

private theorem metadata (frame : UsdcFrame mainnetCodes v fork F)
    (exit : exitWorld? F.exit = some w) (later : v ≠ .v1)
    (which : word F.start.context.calldata ∈ stringSelectors v) : Accounting v F w := by
  have writes : StringFrame F := by
    cases v with
    | v1 => exact (later rfl).elim
    | v2 => exact v2Strings frame.toUsdcRuns rfl which
    | v21 => exact v21Strings frame.toUsdcRuns rfl which
    | v22 => exact v22Strings frame.toUsdcRuns rfl which
  refine preserved ?_ (fun apart zero => writes.allowance frame exit apart zero)
  by_cases packed : v = .v22
  · subst v
    exact writes.packedLedger frame exit
  · refine writes.nameLedger ?_ frame exit
    rw [stringSelectors, ite_eq_right packed, List.mem_singleton] at which
    rw [which]
    decide

/-- Every committed V2-family frame either runs the store-free rescue
handler or satisfies both accounting obligations for its own exit. -/
theorem classify (later : v ≠ .v1) (scope : UsdcForkScope fork)
    (frame : UsdcFrame mainnetCodes v fork F) (formed : UsdcFrameWellFormed F.start.state.world)
    (exit : exitWorld? F.exit = some w) :
    (word F.start.context.calldata = 0xb2118a8d ∧ SpineSStoreP F (fun _ => False)) ∨
      Accounting v F w := by
  have route : V2Handler v F := by
    cases v with
    | v1 => exact (later rfl).elim
    | v2 => exact v2Handler frame.toUsdcRuns rfl formed
    | v21 => exact v21Handler frame.toUsdcRuns rfl formed
    | v22 => exact v22Handler frame.toUsdcRuns rfl formed
  cases route with
  | outside h =>
    rcases h with ordinary | rescue
    · exact .inr (preserved (ordinary.admin.ledger frame exit)
        (fun apart zero => (ordinary.admin.allowance frame exit apart).trans zero))
    · exact .inl rescue
  | approval h =>
    have writes := h.owner frame.toUsdcRuns
    refine .inr ⟨writes.ledger h.internal frame exit, ?_⟩
    intro a b apart zero pos
    exact .inl (writes.changed h.internal frame exit apart (by rwa [zero]))
  | single which h => exact .inr (single frame exit which h)
  | nested which _ => exact .inr (nested scope frame exit later which)
  | strings which => exact .inr (metadata frame exit later which)

end Accounting

/-- A history walk may descend into rescue's children. Every other
implementation call carries the balance bound directly to its exit. -/
theorem mainnetLedger (scope : UsdcForkScope fork) (frame : UsdcFrame mainnetCodes v fork F)
    (formed : UsdcFrameWellFormed F.start.state.world)
    (exit : exitWorld? F.exit = some w) :
    (word F.start.context.calldata = 0xb2118a8d ∧ SpineSStoreP F (fun _ => False)) ∨
      Migration.Coverage v F w := by
  by_cases first : v = .v1
  · subst v
    exact .inr fun apart prior => v1_ledger rfl fork F scope frame formed apart prior w exit
  · exact (Accounting.classify first scope frame formed exit).imp_right Accounting.ledger

end Blanc.V4.Usdc
