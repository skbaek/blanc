import Blanc.Composition.Uniswap.V4.Usdc.PackedBalance

/-! # V2.2 coverage under the packed balance reader

A transfer acts on the low 255 bits. Supply changes affect one holder,
whereas a transfer can affect two or leave a single holder unchanged. -/

namespace Blanc.V4.Usdc.Packed

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline

def Transfer (F : Frame.Run.Node) (before after : World)
    (source target : Address) (amount : Nat) : Prop :=
  ∃ mid debit credit, TaggedStore F source debit before mid 0x40e8 ∧
    TaggedStore F target credit mid after 0x40f9 ∧
    debit + amount = usdcToken.balance before source ∧
    credit = usdcToken.balance mid target + amount

def Supply (F : Frame.Run.Node) (a : Address) (before after : World) : Prop :=
  ∃ mid total balance, WordStore usdc 11 total before mid ∧ Store F a balance mid after ∧
    (11 ≠ v1BalanceSlot a → balance + sload usdc before 11 = usdcToken.balance before a + total)

variable {F : Frame.Run.Node} {source target a owner spender : Address} {amount value : Nat}
    {before after : World}

theorem Store.other (store : Store F a value before after) {b : Address}
    (apart : v1BalanceSlot b ≠ v1BalanceSlot a) :
    usdcToken.balance after b = usdcToken.balance before b :=
  congrArg (· % 2 ^ 255) (store.written.other _ (Nat.mod_lt _ (by decide)) apart)

theorem Transfer.ledger (effect : Transfer F before after source target amount)
    (apart : ∀ a : Address, UsdcFrameApart F [(mapPre (addrWord a) 9, 0)])
    (covered : BalancesWithin usdcToken before (sload usdc before 11)) :
    BalancesWithin usdcToken after (sload usdc after 11) := by
  obtain ⟨mid, _, _, first, second, less, more⟩ := effect
  obtain ⟨fromApart, fromSupply⟩ := v1BalanceSlot_apart first.seen apart
  obtain ⟨toApart, toSupply⟩ := v1BalanceSlot_apart second.seen apart
  rw [second.written.other 11 (by decide) toSupply, first.written.other 11 (by decide) fromSupply]
  exact covered.transfer (mid := mid) (source := source) (target := target) (amount := amount)
    ((congrArg (· + amount) first.balance).trans less) (second.balance.trans more)
    (fun b h => first.other (fromApart b h)) (fun b h => second.other (toApart b h))

theorem Transfer.allowance (effect : Transfer F before after source target amount)
    (apart : UsdcFrameApart F [(mapPre (addrWord owner) 10, 0), (usdcAllowancePre owner spender, 0)]) :
    usdcBook.allowance after owner spender = usdcBook.allowance before owner spender := by
  obtain ⟨_, _, _, first, second, _, _⟩ := effect
  exact (second.written.keeps_allowance second.seen apart).trans
    (first.written.keeps_allowance first.seen apart)

theorem Supply.ledger (effect : Supply F a before after)
    (apart : ∀ b : Address, UsdcFrameApart F [(mapPre (addrWord b) 9, 0)])
    (covered : BalancesWithin usdcToken before (sload usdc before 11)) :
    BalancesWithin usdcToken after (sload usdc after 11) := by
  obtain ⟨mid, total, balance, first, second, same⟩ := effect
  obtain ⟨distinct, diff⟩ := v1BalanceSlot_apart second.seen apart
  rw [second.written.other 11 (by decide) diff, first.writes]
  refine covered.of_changed {a} ?_ ?_
  · intro b outside
    have ne : b ≠ a := by simpa only [Finset.mem_singleton] using outside
    have beforeEq : usdcWord mid b = usdcWord before b :=
      first.other _ (Nat.mod_lt _ (by decide))
        ((apart b).2 _ (List.mem_append_right _ List.mem_cons_self) 11 (by decide))
    exact (second.other (distinct b ne)).trans (congrArg (· % 2 ^ 255) beforeEq)
  · simp only [Finset.sum_singleton, second.balance]
    exact (same diff).le

theorem Supply.allowance (effect : Supply F a before after)
    (apart : UsdcFrameApart F [(mapPre (addrWord owner) 10, 0), (usdcAllowancePre owner spender, 0)]) :
    usdcBook.allowance after owner spender = usdcBook.allowance before owner spender := by
  obtain ⟨_, _, _, first, second, _⟩ := effect
  refine (second.written.keeps_allowance second.seen apart).trans ?_
  exact first.other _ (Nat.mod_lt _ (by decide)) (apart.2 _
    (List.mem_append_right _ (List.Mem.tail _ (List.mem_singleton_self _))) 11 (by decide))

end Blanc.V4.Usdc.Packed
