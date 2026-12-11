import Blanc.Uniswap.V4.Headline.TokenTheorems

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

end Blanc.V4.Headline
