import Blanc.Uniswap.V4.Proof.GrowthFrameWords
import Blanc.Uniswap.V4.Proof.ClaimTransferBook

/-! Writes to ERC-6909 claim balances and permissions miss every pool base and tick record. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain

/-- Writes confined to two claim balances of one id and to permission words keep the range words. -/
theorem RangeWordsKept.of_claims {T : List Bytes} {w w' : World} (apart : PreApart (T ++ constantPres))
    {a b : Address} {id : U256} (ai : claimInnerPre a ∈ T) (bi : claimInnerPre b ∈ T)
    (ao : claimWordPre a id ∈ T) (bo : claimWordPre b id ∈ T)
    (other : ∀ k < 2 ^ 256, k ≠ hashSlot (claimWordPre a id) 0 → k ≠ hashSlot (claimWordPre b id) 0 →
      ¬ ClaimPermissionSlot T k → sload manager w' k = sload manager w k) : RangeWordsKept T w w' := by
  intro x seen kind j offset
  have shape : (∃ key, x = poolPre key) ∨ (∃ c, x = feesPre c) ∨
      (∃ key lane, 4 ≤ lane ∧ lane ≤ 6 ∧ poolPre key ∈ T ∧ ∃ idx : Bytes,
        idx.length = 32 ∧ x = mapPre idx ((poolBase key + lane) % 2 ^ 256)) := by
    cases kind with
    | pool key => exact Or.inl ⟨key, rfl⟩
    | tick key t base =>
      exact Or.inr (Or.inr ⟨key, 4, le_refl _, by decide, base, _, U256.length_toBytes _, rfl⟩)
  exact other _ (hashSlot_lt _ _) (nonClaim_ne_claimWord apart seen offset ai ao shape)
    (nonClaim_ne_claimWord apart seen offset bi bo shape) (kind.accounting.not_permission apart seen offset)

end Blanc.V4.Proof
