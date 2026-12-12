import Blanc.Composition.Uniswap.V4.Usdc.PackedFlag
import Blanc.Composition.Uniswap.V4.Usdc.TraceSlots

/-! # Supply covers the watched V2.2 balances

The debit and credit can concern the same account. The second write reads the
intermediate world. The account receiving a supply change also occurs in the
trace, so a burn always subtracts its full amount from the watched sum.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.V4.Headline

def Covered (hist : History) (run : List Item) (r : Address) (w : World) : Prop :=
  BalancesWithin (usdcToken.onAccounts (watch hist run r)) w (sload usdc w 11)

variable {hist : History} {run : List Item} {r a b : Address} {F : Frame.Run.Node}
    {before mid after : World} {value amount : Nat}

theorem from_creation {freshAt : Nat} (created : UsdcFromCreation hist freshAt)
    (i : freshAt < hist.runs.length) : Covered hist run r (stateWorld hist.runs[freshAt].post.state) := by
  apply BalancesWithin.onAccounts
  exact created.2 i

theorem Covered.balance_le (h : Covered hist run r before) (ha : watch hist run r a) :
    usdcToken.balance before a ≤ sload usdc before 11 := by
  rw [← usdcToken.onAccounts_of_mem before ha]
  exact BalancesWithin.balance_le h a

theorem Covered.bounds (h : Covered hist run r before) (usable : UsdcUsable before r) :
    usdcWord before manager < 2 ^ 127 ∧ usdcWord before r < 2 ^ 127 := by
  have bound {c : Address} (hc : watch hist run r c) (openWord : usdcWord before c < 2 ^ 255) :
      usdcWord before c < 2 ^ 127 := by
    have le : usdcWord before c % 2 ^ 255 ≤ sload usdc before 11 := h.balance_le hc
    rw [Nat.mod_eq_of_lt openWord] at le
    exact le.trans_lt usable.2
  exact ⟨bound (Or.inr (Or.inl rfl)) usable.1.2.1, bound (Or.inr (Or.inr rfl)) usable.1.2.2⟩

theorem unchanged (eq : watch hist run r b → usdcToken.balance after b = usdcToken.balance before b) :
    (usdcToken.onAccounts (watch hist run r)).balance after b =
      (usdcToken.onAccounts (watch hist run r)).balance before b := by
  by_cases hb : watch hist run r b
  · rw [usdcToken.onAccounts_of_mem after hb, usdcToken.onAccounts_of_mem before hb, eq hb]
  · rw [usdcToken.onAccounts_of_not_mem after hb, usdcToken.onAccounts_of_not_mem before hb]

theorem Covered.kept (h : Covered hist run r before)
    (supply : sload usdc after 11 = sload usdc before 11)
    (holds : ∀ b, watch hist run r b → usdcToken.balance after b = usdcToken.balance before b) :
    Covered hist run r after := by
  unfold Covered at *
  rw [supply]
  exact h.of_nonincrease fun b => (unchanged (holds b)).le

variable (apart : UsdcSlotsApart hist run r) (t : Tracks hist run F)
include apart t

theorem transfer (effect : Packed.Transfer F before after a b amount)
    (h : Covered hist run r before) : Covered hist run r after := by
  obtain ⟨mid, _, _, first, second, less, more⟩ := effect
  have ha : watch hist run r a := t.balance first.seen
  have hb : watch hist run r b := t.balance second.seen
  unfold Covered at *
  rw [second.written.other 11 (by decide) (balance_clear apart hb (by decide)).symm,
    first.written.other 11 (by decide) (balance_clear apart ha (by decide)).symm]
  refine h.transfer (mid := mid) (source := a) (target := b) (amount := amount) ?_ ?_ ?_ ?_
  · rw [usdcToken.onAccounts_of_mem mid ha, usdcToken.onAccounts_of_mem before ha, first.balance, less]
  · rw [usdcToken.onAccounts_of_mem after hb, usdcToken.onAccounts_of_mem mid hb, second.balance, more]
  · exact fun _ ne => unchanged fun hc => first.other (balance_ne apart hc ha ne)
  · exact fun _ ne => unchanged fun hc => second.other (balance_ne apart hc hb ne)

theorem supply (effect : Packed.Supply F a before after)
    (h : Covered hist run r before) : Covered hist run r after := by
  obtain ⟨mid, total, balance, first, second, same⟩ := effect
  have ha : watch hist run r a := t.balance second.seen
  have diff : 11 ≠ v1BalanceSlot a := (balance_clear apart ha (by decide)).symm
  unfold Covered at *
  rw [second.written.other 11 (by decide) diff, first.writes]
  refine h.of_changed {a} ?_ ?_
  · intro c absent
    have ne : c ≠ a := by simpa only [Finset.mem_singleton] using absent
    refine unchanged fun hc => (second.other (balance_ne apart hc ha ne)).trans ?_
    exact congrArg (· % 2 ^ 255) (first.other _ (Nat.mod_lt _ (by decide))
      (balance_clear apart hc (by decide)))
  · rw [Finset.sum_singleton, Finset.sum_singleton, usdcToken.onAccounts_of_mem after ha,
      usdcToken.onAccounts_of_mem before ha, second.balance]
    exact (same diff).le

theorem flag (effect : Packed.Flag F a before after)
    (h : Covered hist run r before) : Covered hist run r after := by
  obtain ⟨seen, _, written, same⟩ := effect
  have ha : watch hist run r a := t.balance seen
  refine h.kept (written.other 11 (by decide) (balance_clear apart ha (by decide)).symm) ?_
  intro c hc
  by_cases eq : c = a
  · subst c
    exact (congrArg (· % 2 ^ 255) written.writes).trans same
  exact congrArg (· % 2 ^ 255) (written.other _ (Nat.mod_lt _ (by decide))
    (balance_ne apart hc ha eq))

end Blanc.V4.Usdc.Trace
