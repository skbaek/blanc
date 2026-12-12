import Blanc.Lift.WordStore
import Blanc.Uniswap.V4.Proof.StoreOrigin
import Blanc.Composition.Uniswap.V4.Proof.TokenBalanceCoverage
import Blanc.Composition.Uniswap.V4.Usdc.FrameInterface

/-! A write to USDC's nested allowance mapping. Both hashes were evaluated in the frame.
Storage separation is used independently for each watched allowance or balance. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline

/-- Both preimages needed to identify an allowance, independently of the
value and of whether the instruction has a successor. -/
structure AllowancePath (F : Frame.Run.Node) (owner spender : Address) : Prop where
  ownerSeen : (mapPre (addrWord owner) 10, 0) ∈ usdcFrameRefs F
  slotSeen : (usdcAllowancePre owner spender, 0) ∈ usdcFrameRefs F

namespace AllowancePath

variable {F : Frame.Run.Node} {owner spender a b : Address}

/-- The outer preimage identifies the spender and the inner hash. The inner preimage
then identifies the owner. -/
theorem identifies (store : AllowancePath F owner spender)
    (apart : UsdcFrameApart F [(mapPre (addrWord a) 10, 0), (usdcAllowancePre a b, 0)])
    (same : hashSlot (usdcAllowancePre a b) 0 = hashSlot (usdcAllowancePre owner spender) 0) :
    a = owner ∧ b = spender := by
  have outer : usdcAllowancePre a b = usdcAllowancePre owner spender :=
    congrArg Prod.fst (apart.1 _ (List.mem_append_right _ (List.Mem.tail _ (List.mem_singleton_self _)))
      _ (List.mem_append_left _ store.slotSeen) same)
  have base : hashSlot (mapPre (addrWord a) 10) 0 = hashSlot (mapPre (addrWord owner) 10) 0 :=
    Blanc.V4.Proof.mapPre_base_eq (addrWord_length b) (addrWord_length spender)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) outer
  have inner : mapPre (addrWord a) 10 = mapPre (addrWord owner) 10 :=
    congrArg Prod.fst (apart.1 _ (List.mem_append_right _ List.mem_cons_self)
      _ (List.mem_append_left _ store.ownerSeen) base)
  exact ⟨mapPre_addr_eq inner, mapPre_addr_eq outer⟩

/-- The nested base is a listed hash, so it cannot equal the balance mapping's plain base. -/
theorem balance_ne (store : AllowancePath F owner spender)
    (apart : UsdcFrameApart F [(mapPre (addrWord a) 9, 0)]) :
    hashSlot (mapPre (addrWord a) 9) 0 ≠ hashSlot (usdcAllowancePre owner spender) 0 := by
  intro same
  have outer : mapPre (addrWord a) 9 = usdcAllowancePre owner spender :=
    congrArg Prod.fst (apart.1 _ (List.mem_append_right _ (List.mem_singleton_self _))
      _ (List.mem_append_left _ store.slotSeen) same)
  have base : 9 = hashSlot (mapPre (addrWord owner) 10) 0 :=
    Blanc.V4.Proof.mapPre_base_eq (addrWord_length a) (addrWord_length spender)
      (by decide) (Nat.mod_lt _ (by decide)) outer
  exact apart.2 _ (List.mem_append_left _ store.ownerSeen) 9 (by decide) base.symm

end AllowancePath

/-- The owner and spender paths of an allowance write, with its actual store. -/
structure AllowanceStore (F : Frame.Run.Node) (owner spender : Address) (value : Nat)
    (before after : World) : Prop where
  ownerSeen : (mapPre (addrWord owner) 10, 0) ∈ usdcFrameRefs F
  slotSeen : (usdcAllowancePre owner spender, 0) ∈ usdcFrameRefs F
  written : WordStore usdc (hashSlot (usdcAllowancePre owner spender) 0) value before after

namespace AllowanceStore

variable {F : Frame.Run.Node} {owner spender a b : Address} {value : Nat} {before after : World}

theorem path (store : AllowanceStore F owner spender value before after) :
    AllowancePath F owner spender := ⟨store.ownerSeen, store.slotSeen⟩

/-- The outer preimage identifies the spender and the inner hash. The inner preimage
then identifies the owner. -/
theorem identifies (store : AllowanceStore F owner spender value before after)
    (apart : UsdcFrameApart F [(mapPre (addrWord a) 10, 0), (usdcAllowancePre a b, 0)])
    (same : hashSlot (usdcAllowancePre a b) 0 = hashSlot (usdcAllowancePre owner spender) 0) :
    a = owner ∧ b = spender :=
  store.path.identifies apart same

/-- A change at a watched pair is necessarily this store's value, at the very same pair. -/
theorem changed (store : AllowanceStore F owner spender value before after)
    (apart : UsdcFrameApart F [(mapPre (addrWord a) 10, 0), (usdcAllowancePre a b, 0)])
    (diff : usdcBook.allowance after a b ≠ usdcBook.allowance before a b) :
    a = owner ∧ b = spender ∧ usdcBook.allowance after a b = value := by
  have same : hashSlot (usdcAllowancePre a b) 0 = hashSlot (usdcAllowancePre owner spender) 0 :=
    Classical.byContradiction fun ne => diff (store.written.other _ (Nat.mod_lt _ (by decide)) ne)
  obtain ⟨rfl, rfl⟩ := store.identifies apart same
  exact ⟨rfl, rfl, store.written.writes⟩

/-- A debit cannot turn an initially zero allowance into a nonzero one. -/
theorem keeps_zero (store : AllowanceStore F owner spender value before after)
    (apart : UsdcFrameApart F [(mapPre (addrWord a) 10, 0), (usdcAllowancePre a b, 0)])
    (debit : value ≤ usdcBook.allowance before owner spender)
    (zero : usdcBook.allowance before a b = 0) : usdcBook.allowance after a b = 0 := by
  by_contra ne
  obtain ⟨rfl, rfl, eq⟩ := store.changed apart (by rwa [zero])
  exact ne (eq.trans (Nat.eq_zero_of_le_zero (zero ▸ debit)))

/-- The nested base is a listed hash, so it cannot equal the balance mapping's plain base. -/
theorem balance (store : AllowanceStore F owner spender value before after)
    (apart : UsdcFrameApart F [(mapPre (addrWord a) 9, 0)]) : usdcWord after a = usdcWord before a :=
  store.written.other _ (Nat.mod_lt _ (by decide)) (store.path.balance_ne apart)

/-- An allowance update preserves coverage under each implementation's balance reader. -/
theorem ledger {I : UsdcVersion} (store : AllowanceStore F owner spender value before after)
    (apart : ∀ a : Address, UsdcFrameApart F [(mapPre (addrWord a) 9, 0)])
    (covered : BalancesWithin (usdcTokenOf I) before (sload usdc before 11)) :
    BalancesWithin (usdcTokenOf I) after (sload usdc after 11) := by
  have supply := store.written.other 11 (by decide)
    (Ne.symm ((apart owner).2 _ (List.mem_append_left _ store.slotSeen) 11 (by decide)))
  rw [supply]
  refine covered.of_changed ∅ ?_ ?_
  · intro a _
    have same := store.balance (apart a)
    cases I <;> first | exact same | exact congrArg (fun n : Nat => n % 2 ^ 255) same
  · rw [Finset.sum_empty, Finset.sum_empty]

end AllowanceStore
end Blanc.V4.Usdc
