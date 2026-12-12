import Blanc.Composition.Uniswap.V4.Usdc.V1BalancePreservation

/-! # Balance coverage and allowances through V1 mint and burn -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline

/-- Both operations change supply first and one balance second. The change
in natural numbers is exact even if the updated balance becomes zero. -/
def V1SupplyEffect (F : Frame.Run.Node) (a : Address) (before after : World) : Prop :=
  ∃ mid supply balance, WordStore usdc 11 supply before mid ∧
    V1BalanceStore a balance mid after ∧ (mapPre (addrWord a) 9, 0) ∈ usdcFrameRefs F ∧
    (11 ≠ v1BalanceSlot a → balance + sload usdc before 11 = usdcWord before a + supply)

/-- Mint changes the minter's remaining quota after the supply and balance updates. -/
def V1QuotaEffect (F : Frame.Run.Node) (a : Address) (before after : World) : Prop :=
  (mapPre (addrWord a) 13, 0) ∈ usdcFrameRefs F ∧
    ∃ value, WordStore usdc (hashSlot (mapPre (addrWord a) 13) 0) value before after

variable {F : Frame.Run.Node} {a owner spender : Address} {before after : World}

theorem V1SupplyEffect.ledger (effect : V1SupplyEffect F a before after)
    (apart : ∀ b : Address, UsdcFrameApart F [(mapPre (addrWord b) 9, 0)])
    (covered : BalancesWithin (usdcTokenOf .v1) before (sload usdc before 11)) :
    BalancesWithin (usdcTokenOf .v1) after (sload usdc after 11) := by
  obtain ⟨mid, supply, balance, first, second, seen, exactChange⟩ := effect
  obtain ⟨distinct, diff⟩ := v1BalanceSlot_apart seen apart
  have same (b : Address) : usdcWord mid b = usdcWord before b :=
    first.other _ (Nat.mod_lt _ (by decide))
      ((apart b).2 _ (List.mem_append_right _ List.mem_cons_self) 11 (by decide))
  rw [second.other 11 (by decide) diff, first.writes]
  refine covered.of_changed {a} ?_ ?_
  · intro b outside
    have different : b ≠ a := by simpa only [Finset.mem_singleton] using outside
    exact (second.other _ (Nat.mod_lt _ (by decide)) (distinct b different)).trans (same b)
  · simp only [Finset.sum_singleton]
    change usdcWord after a + _ ≤ usdcWord before a + _
    rw [second.writes]
    exact (exactChange diff).le

theorem V1SupplyEffect.allowance (effect : V1SupplyEffect F a before after)
    (apart : UsdcFrameApart F [(mapPre (addrWord owner) 10, 0), (usdcAllowancePre owner spender, 0)]) :
    usdcBook.allowance after owner spender = usdcBook.allowance before owner spender := by
  obtain ⟨mid, _, _, first, second, seen, _⟩ := effect
  refine (second.keeps_allowance seen apart).trans ?_
  exact first.other _ (Nat.mod_lt _ (by decide)) (apart.2 _
    (List.mem_append_right _ (List.Mem.tail _ (List.mem_singleton_self _))) 11 (by decide))

/-- One write outside the balance mapping and supply is invisible to
either implementation's balance reader. -/
theorem ledgerOfOther {I : UsdcVersion} {slot value : Nat}
    (store : WordStore usdc slot value before after) (supply : 11 ≠ slot)
    (balance : ∀ b : Address, v1BalanceSlot b ≠ slot)
    (covered : BalancesWithin (usdcTokenOf I) before (sload usdc before 11)) :
    BalancesWithin (usdcTokenOf I) after (sload usdc after 11) := by
  rw [store.other 11 (by decide) supply]
  refine covered.of_changed ∅ ?_ (by rw [Finset.sum_empty, Finset.sum_empty])
  intro b _
  have kept : usdcWord after b = usdcWord before b :=
    store.other _ (Nat.mod_lt _ (by decide)) (balance b)
  cases I <;> first | exact kept | exact congrArg (fun n : Nat => n % 2 ^ 255) kept

theorem plainLedger {I : UsdcVersion} {slot value : Nat}
    (store : WordStore usdc slot value before after) (small : slot < usdcPlainSlots)
    (supply : 11 ≠ slot)
    (apart : ∀ b : Address, UsdcFrameApart F [(mapPre (addrWord b) 9, 0)])
    (covered : BalancesWithin (usdcTokenOf I) before (sload usdc before 11)) :
    BalancesWithin (usdcTokenOf I) after (sload usdc after 11) :=
  ledgerOfOther store supply
    (fun b => (apart b).2 _ (List.mem_append_right _ List.mem_cons_self) slot small) covered

theorem mappingLedger {I : UsdcVersion} {base value : Nat}
    (store : WordStore usdc (hashSlot (mapPre (addrWord a) base) 0) value before after)
    (seen : (mapPre (addrWord a) base, 0) ∈ usdcFrameRefs F)
    (bound : base < 2 ^ 256) (ne : 9 ≠ base)
    (apart : ∀ b : Address, UsdcFrameApart F [(mapPre (addrWord b) 9, 0)])
    (covered : BalancesWithin (usdcTokenOf I) before (sload usdc before 11)) :
    BalancesWithin (usdcTokenOf I) after (sload usdc after 11) := by
  refine ledgerOfOther store
    (Ne.symm ((apart a).2 _ (List.mem_append_left _ seen) 11 (by decide))) ?_ covered
  intro b eq
  have pre := congrArg Prod.fst ((apart b).1 _ (List.mem_append_right _ List.mem_cons_self)
    _ (List.mem_append_left _ seen) eq)
  exact ne (Blanc.V4.Proof.mapPre_base_eq (addrWord_length b) (addrWord_length a)
    (by decide) bound pre)

theorem V1QuotaEffect.ledger {I : UsdcVersion} (effect : V1QuotaEffect F a before after)
    (apart : ∀ b : Address, UsdcFrameApart F [(mapPre (addrWord b) 9, 0)])
    (covered : BalancesWithin (usdcTokenOf I) before (sload usdc before 11)) :
    BalancesWithin (usdcTokenOf I) after (sload usdc after 11) := by
  obtain ⟨seen, _, store⟩ := effect
  exact mappingLedger store seen (by decide) (by decide) apart covered

theorem V1QuotaEffect.allowance (effect : V1QuotaEffect F a before after)
    (apart : UsdcFrameApart F [(mapPre (addrWord owner) 10, 0), (usdcAllowancePre owner spender, 0)]) :
    usdcBook.allowance after owner spender = usdcBook.allowance before owner spender := by
  obtain ⟨seen, _, store⟩ := effect
  exact mappingKeepsAllowance (slot := 13) (by decide) store.other seen apart

end Blanc.V4.Usdc
