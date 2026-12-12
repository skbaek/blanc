import Blanc.Composition.Uniswap.V4.Proof.AsAskedManagerMoves
import Blanc.Composition.Uniswap.V4.Proof.IsolationUntouched
import Blanc.Composition.Uniswap.V4.Proof.MintCarryWalks

/-! Full removal at a burn call inside a request shell. The shell isolates the position,
so the manager applies the exact debit to the liquidity present at the send node. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline Blanc.Lift

/-- A kept burn call carrying the whole debit leaves zero liquidity at the caller's resume.
The named position is read from the call even when the token record has already been cleared. -/
theorem burnRemovesAll (hist : History) (freshAt posmFreshAt readAt : Nat)
    (forks : UnderManagerForks hist) (placed : ContractsInPlaceBy hist freshAt posmFreshAt readAt) :
    BurnRemovesAll hist (max freshAt posmFreshAt) := by
  intro blk inBlk runs back R scopeR recipient entry nonzero F i c scope listed kept target sender
    sel installed apart debit
  have atStart : ContractsInPlaceBy hist freshAt posmFreshAt (max freshAt posmFreshAt) :=
    ⟨placed.1, Nat.le_max_left _ _, Nat.le_max_right _ _⟩
  have toManager : c.childNode.start.context.recipient = manager := by
    change c.cr.context.recipient = _
    rw [Frame.enter_run_context c.entered]
    exact target
  have coded : ((nodeWorldN c.node).state.get manager).code.size ≠ 0 := by
    change ((nodeWorldN c.node).state.getCode manager).size ≠ 0
    rw [installed]
    exact managerCode_size_ne
  have untouched := shell_untouched_liquidityCall runs back scopeR recipient entry nonzero
    c scope kept listed target sel sender (positionNamed c.made).key
  obtain ⟨apartP, idListed, view, facts, ctx, -, seeded, hselF, ⟨G₀, initial⟩, -⟩ :=
    managerSide_core forks atStart inBlk c scope.facts (scope.item_mem c) toManager sel kept apart rfl
  have hpoolId : (frameKey c.childNode).id = (positionNamed c.made).key.id := by
    rw [positionNamed_eq_liquidityPos ctx]; rfl
  have before := liquidity_before_call apartP idListed c coded view facts seeded hpoolId hselF initial untouched
  have moved := liquidity_at_call apartP idListed c coded view facts seeded hpoolId hselF initial untouched
  unfold requestedDelta at moved
  rw [before, debit, add_neg_cancel] at moved
  exact Int.ofNat_inj.mp moved

end Blanc.V4.Proof
