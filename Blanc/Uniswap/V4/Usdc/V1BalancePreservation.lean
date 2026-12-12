import Blanc.Uniswap.V4.Proof.StoreOrigin
import Blanc.Uniswap.V4.Usdc.StringTail
import Blanc.Uniswap.V4.Usdc.V1TransferLedger

/-! A V1 balance write cannot change an allowance, the proxy configuration or the
initialized token fields. Each claim uses only the slots watched by its own frame rule. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.V4.Headline

variable {F : Frame.Run.Node} {a : Address} {value : Nat} {before after : World}

private theorem V1BalanceStore.keeps_hash
    (store : V1BalanceStore a value before after)
    (seen : (mapPre (addrWord a) 9, 0) ∈ usdcFrameRefs F)
    {refs : List (Bytes × Nat)} (apart : UsdcFrameApart F refs)
    {name : Bytes} (watch : (name, 0) ∈ refs) (ne : name ≠ mapPre (addrWord a) 9) :
    sload usdc after (hashSlot name 0) = sload usdc before (hashSlot name 0) := by
  apply store.other _ (Nat.mod_lt _ (by decide))
  intro eq
  exact ne (congrArg Prod.fst
    (apart.1 _ (List.mem_append_right _ watch) _ (List.mem_append_left _ seen) eq))

/-- The allowance's inner hash cannot be the plain balance base slot 9. -/
theorem V1BalanceStore.keeps_allowance
    (store : V1BalanceStore a value before after)
    (seen : (mapPre (addrWord a) 9, 0) ∈ usdcFrameRefs F)
    {owner spender : Address}
    (apart : UsdcFrameApart F [(mapPre (addrWord owner) 10, 0), (usdcAllowancePre owner spender, 0)]) :
    usdcBook.allowance after owner spender = usdcBook.allowance before owner spender := by
  refine store.keeps_hash seen apart (name := usdcAllowancePre owner spender)
    (List.Mem.tail _ (List.mem_singleton_self _)) ?_
  intro eq
  have base : hashSlot (mapPre (addrWord owner) 10) 0 = 9 :=
    Blanc.V4.Proof.mapPre_base_eq (addrWord_length spender) (addrWord_length a)
      (Nat.mod_lt _ (by decide)) (by decide) eq
  exact apart.2 _ (List.mem_append_right _ List.mem_cons_self) 9 (by decide) base

/-- A balance key has a two-word preimage, distinct from either proxy slot name. -/
theorem V1BalanceStore.keeps_wiring
    (store : V1BalanceStore a value before after)
    (seen : (mapPre (addrWord a) 9, 0) ∈ usdcFrameRefs F)
    (apart : UsdcFrameApart F [(usdcImplSlotName, 0), (usdcAdminSlotName, 0)])
    (formed : UsdcFrameWellFormed before) :
    UsdcFrameWellFormed after ∧
      sload usdc after usdcImplSlot = sload usdc before usdcImplSlot ∧
      sload usdc after usdcAdminSlot = sload usdc before usdcAdminSlot := by
  have plain (n : Nat) (h : n < usdcPlainSlots) :=
    store.other n (lt_trans h (by decide : usdcPlainSlots < 2 ^ 256))
      (Ne.symm (apart.2 _ (List.mem_append_left _ seen) n h))
  have size : (mapPre (addrWord a) 9).length = 64 := by
    rw [mapPre, List.length_append, addrWord_length, show (wordOf 9).length = 32 from U256.length_toBytes _]
  have distinct (name : Bytes) (len : name.length ≠ 64) : name ≠ mapPre (addrWord a) 9 := by
    intro eq
    exact len (eq ▸ size)
  refine ⟨?_, ?_, ?_⟩
  · unfold UsdcFrameWellFormed at formed ⊢
    rwa [plain 8 (by decide), plain 4 (by decide), plain 5 (by decide), plain 7 (by decide)]
  · rw [← usdcWiringSlots.1]
    exact store.keeps_hash seen apart List.mem_cons_self (distinct _ (by decide +kernel))
  · rw [← usdcWiringSlots.2]
    exact store.keeps_hash seen apart (List.Mem.tail _ (List.mem_singleton_self _))
      (distinct _ (by decide +kernel))

end Blanc.V4.Usdc
