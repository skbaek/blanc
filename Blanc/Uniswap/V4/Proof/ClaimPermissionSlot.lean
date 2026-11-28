import Blanc.Uniswap.V4.Proof.StoreOrigin

/-! Persistent words that store permissions to spend the manager's ERC-6909 claims. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain

/-- Operator flags and claim allowances, witnessed by all of the mapping inputs actually hashed. -/
inductive ClaimPermissionSlot (S : List Bytes) : Nat → Prop where
  | operator (owner : Address) (index : U256) (ho : operatorInnerPre owner ∈ S)
      (hx : mapPre index.toBytes (hashSlot (operatorInnerPre owner) 0) ∈ S) :
      ClaimPermissionSlot S (hashSlot (mapPre index.toBytes (hashSlot (operatorInnerPre owner) 0)) 0)
  | allowance (owner spender : Address) (index : U256) (ho : allowanceOwnerPre owner ∈ S)
      (hs : allowanceSpenderPre owner spender ∈ S)
      (hx : mapPre index.toBytes (hashSlot (allowanceSpenderPre owner spender) 0) ∈ S) :
      ClaimPermissionSlot S (hashSlot (mapPre index.toBytes (hashSlot (allowanceSpenderPre owner spender) 0)) 0)

theorem ClaimPermissionSlot.mono {S T : List Bytes} {k : Nat} (h : ClaimPermissionSlot S k)
    (sub : ∀ x ∈ S, x ∈ T) : ClaimPermissionSlot T k := by
  cases h with
  | operator owner index ho hx => exact .operator owner index (sub _ ho) (sub _ hx)
  | allowance owner spender index ho hs hx => exact .allowance owner spender index (sub _ ho) (sub _ hs) (sub _ hx)

theorem ClaimPermissionSlot.storeOrigin {S : List Bytes} {k : Nat} (h : ClaimPermissionSlot S k) : StoreOrigin S k := by
  cases h with
  | operator owner index ho hx =>
    exact Or.inr ⟨_, hx, 0, by decide, rfl, .mapping index _ (.operator owner ho)⟩
  | allowance owner spender index ho hs hx =>
    exact Or.inr ⟨_, hx, 0, by decide, rfl, .mapping index _ (.allowance owner spender ho hs)⟩

theorem ClaimPermissionSlot.attributed {S : List Bytes} {k : Nat} (h : ClaimPermissionSlot S k) :
    Attributed (S ++ constantPres) k := by
  cases h with
  | operator _ _ _ hx | allowance _ _ _ _ _ hx =>
    exact Or.inr ⟨_, List.mem_append_left _ hx, 0, List.mem_append_left _ (List.mem_range.mpr (by decide)), rfl⟩

end Blanc.V4.Proof
