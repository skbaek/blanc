import Blanc.Composition.Uniswap.V4.Headline.TokenTheorems

/-! # Balance coverage after an update to finitely many token holders -/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain

/-- Balance coverage survives an update whose total change on the affected holders is bounded
by the change in supply. The affected holders form a set, which may include new holders. -/
theorem BalancesWithin.of_changed {T : Token} {pre post : World} {oldSupply newSupply : Nat}
    (covered : BalancesWithin T pre oldSupply) (changed : Finset Address)
    (unchanged : ∀ a, a ∉ changed → T.balance post a = T.balance pre a)
    (localBound : changed.sum (T.balance post) + oldSupply ≤
      changed.sum (T.balance pre) + newSupply) :
    BalancesWithin T post newSupply := by
  obtain ⟨holders, outside, total⟩ := covered
  let support := holders ∪ changed
  have included : changed ⊆ support := Finset.subset_union_right
  refine ⟨support, ?_, ?_⟩
  · intro a absent
    rw [unchanged a (fun mem => absent (Finset.mem_union_right _ mem))]
    exact outside a (fun mem => absent (Finset.mem_union_left _ mem))
  · have preCovered : support.sum (T.balance pre) ≤ oldSupply := by
      have same : support.sum (T.balance pre) = holders.sum (T.balance pre) :=
        Finset.sum_union_eq_left (fun a _ absent => outside a absent)
      rw [same]
      exact total
    have rest : (support \ changed).sum (T.balance post) = (support \ changed).sum (T.balance pre) :=
      Finset.sum_congr rfl (fun a mem => unchanged a (Finset.mem_sdiff.mp mem).2)
    have preSplit : (support \ changed).sum (T.balance pre) + changed.sum (T.balance pre) =
        support.sum (T.balance pre) :=
      Finset.sum_sdiff (f := T.balance pre) included
    have postSplit : (support \ changed).sum (T.balance post) + changed.sum (T.balance post) =
        support.sum (T.balance post) :=
      Finset.sum_sdiff (f := T.balance post) included
    change support.sum (T.balance post) ≤ newSupply
    omega

/-- A debit followed by an equal credit preserves balance coverage. The
recipient may be the source, so the credit uses the intermediate state. -/
theorem BalancesWithin.transfer {T : Token} {before mid after : World} {source target : Address}
    {cap amount : Nat} (covered : BalancesWithin T before cap)
    (less : T.balance mid source + amount = T.balance before source)
    (more : T.balance after target = T.balance mid target + amount)
    (balanceFirst : ∀ a, a ≠ source → T.balance mid a = T.balance before a)
    (balanceSecond : ∀ a, a ≠ target → T.balance after a = T.balance mid a) :
    BalancesWithin T after cap := by
  by_cases same : source = target
  · subst target
    refine covered.of_changed {source} ?_ ?_
    · intro a absent
      have different : a ≠ source := by simpa only [Finset.mem_singleton] using absent
      exact (balanceSecond a different).trans (balanceFirst a different)
    · simp only [Finset.sum_singleton]
      rw [more, less]
  · refine covered.of_changed {source, target} ?_ ?_
    · intro a absent
      have notSource : a ≠ source := fun eq => absent (eq.symm ▸ Finset.mem_insert_self source {target})
      have notTarget : a ≠ target := fun eq => absent (eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self target))
      exact (balanceSecond a notTarget).trans (balanceFirst a notSource)
    · have absent : source ∉ ({target} : Finset Address) := by simpa only [Finset.mem_singleton] using same
      rw [Finset.sum_insert absent, Finset.sum_insert absent, Finset.sum_singleton,
        Finset.sum_singleton]
      change T.balance after source + T.balance after target + cap ≤
        T.balance before source + T.balance before target + cap
      rw [balanceSecond source same, more,
        balanceFirst target (Ne.symm same)]
      omega

end Blanc.V4.Headline
