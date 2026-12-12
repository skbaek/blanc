import Blanc.Chain.MappingWords
import Blanc.Uniswap.V4.Proof.StoreOrigin
import Blanc.Composition.Uniswap.V4.Usdc.StringTail
import Blanc.Composition.Uniswap.V4.Usdc.V1TransferLedger

/-! A V1 balance write cannot change an allowance, the proxy configuration or the
initialized token fields. Each claim uses only the slots watched by its own frame rule. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.V4.Headline

variable {F : Frame.Run.Node} {a : Address} {value : Nat} {before after : World}

theorem mappingKeepsHash {pre : Bytes}
    (other : ∀ n : Nat, n < 2 ^ 256 → n ≠ hashSlot pre 0 → sload usdc after n = sload usdc before n)
    (seen : (pre, 0) ∈ usdcFrameRefs F)
    {refs : List (Bytes × Nat)} (apart : UsdcFrameApart F refs)
    {name : Bytes} (watch : (name, 0) ∈ refs) (ne : name ≠ pre) :
    sload usdc after (hashSlot name 0) = sload usdc before (hashSlot name 0) := by
  apply other _ (Nat.mod_lt _ (by decide))
  intro eq
  exact ne (congrArg Prod.fst
    (apart.1 _ (List.mem_append_right _ watch) _ (List.mem_append_left _ seen) eq))

/-- A watched allowance's inner hash differs from every plain mapping base. -/
theorem mappingKeepsAllowance {slot : Nat} (small : slot < usdcPlainSlots)
    (other : ∀ n : Nat, n < 2 ^ 256 → n ≠ hashSlot (mapPre (addrWord a) slot) 0 →
      sload usdc after n = sload usdc before n)
    (seen : (mapPre (addrWord a) slot, 0) ∈ usdcFrameRefs F)
    {owner spender : Address}
    (apart : UsdcFrameApart F [(mapPre (addrWord owner) 10, 0), (usdcAllowancePre owner spender, 0)]) :
    usdcBook.allowance after owner spender = usdcBook.allowance before owner spender := by
  refine mappingKeepsHash other seen apart (name := usdcAllowancePre owner spender)
    (List.Mem.tail _ (List.mem_singleton_self _)) ?_
  intro eq
  have base : hashSlot (mapPre (addrWord owner) 10) 0 = slot :=
    Blanc.V4.Proof.mapPre_base_eq (addrWord_length spender) (addrWord_length a)
      (Nat.mod_lt _ (by decide)) (lt_trans small (by decide)) eq
  exact apart.2 _ (List.mem_append_right _ List.mem_cons_self) slot small base

/-- The allowance's inner hash cannot be the plain balance base slot 9. -/
theorem V1BalanceStore.keeps_allowance
    (store : V1BalanceStore a value before after)
    (seen : (mapPre (addrWord a) 9, 0) ∈ usdcFrameRefs F)
    {owner spender : Address}
    (apart : UsdcFrameApart F [(mapPre (addrWord owner) 10, 0), (usdcAllowancePre owner spender, 0)]) :
    usdcBook.allowance after owner spender = usdcBook.allowance before owner spender :=
  mappingKeepsAllowance (slot := 9) (by decide) store.other seen apart

/-- A mapping entry whose preimage is two words cannot coincide with either named proxy slot. -/
theorem mappingKeepsWiring {pre : Bytes}
    (other : ∀ n : Nat, n < 2 ^ 256 → n ≠ hashSlot pre 0 → sload usdc after n = sload usdc before n)
    (size : pre.length = 64) (seen : (pre, 0) ∈ usdcFrameRefs F)
    (apart : UsdcFrameApart F [(usdcImplSlotName, 0), (usdcAdminSlotName, 0)])
    (formed : UsdcFrameWellFormed before) :
    UsdcFrameWellFormed after ∧
      sload usdc after usdcImplSlot = sload usdc before usdcImplSlot ∧
      sload usdc after usdcAdminSlot = sload usdc before usdcAdminSlot := by
  have plain (n : Nat) (h : n < usdcPlainSlots) :=
    other n (lt_trans h (by decide : usdcPlainSlots < 2 ^ 256))
      (Ne.symm (apart.2 _ (List.mem_append_left _ seen) n h))
  have distinct (name : Bytes) (len : name.length ≠ 64) : name ≠ pre := by
    intro eq
    exact len (eq ▸ size)
  refine ⟨?_, ?_, ?_⟩
  · unfold UsdcFrameWellFormed at formed ⊢
    rwa [plain 8 (by decide), plain 4 (by decide), plain 5 (by decide), plain 7 (by decide)]
  · rw [← usdcWiringSlots.1]
    exact mappingKeepsHash other seen apart List.mem_cons_self (distinct _ (by decide +kernel))
  · rw [← usdcWiringSlots.2]
    exact mappingKeepsHash other seen apart (List.Mem.tail _ (List.mem_singleton_self _))
      (distinct _ (by decide +kernel))

/-- A balance key has a two-word preimage, distinct from either proxy slot name. -/
theorem V1BalanceStore.keeps_wiring
    (store : V1BalanceStore a value before after)
    (seen : (mapPre (addrWord a) 9, 0) ∈ usdcFrameRefs F)
    (apart : UsdcFrameApart F [(usdcImplSlotName, 0), (usdcAdminSlotName, 0)])
    (formed : UsdcFrameWellFormed before) :
    UsdcFrameWellFormed after ∧
      sload usdc after usdcImplSlot = sload usdc before usdcImplSlot ∧
      sload usdc after usdcAdminSlot = sload usdc before usdcAdminSlot := by
  exact mappingKeepsWiring store.other (mapPre_length a 9) seen apart formed

end Blanc.V4.Usdc
