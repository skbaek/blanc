import Blanc.Chain.CodelessBody

/-! # Presence and positional uniqueness of a recorded root counted for a caller -/

namespace Blanc.Chain

open Jaune

/-- A recorded root with this caller contributes to the count. -/
theorem sentCount_pos_of_mem {a : Address} {roots : List TopLevel.Execution} {root : TopLevel.Execution}
    (hm : root ∈ roots) (hs : root.running.context.caller = a) : 0 < sentCount a roots :=
  List.countP_pos_iff.mpr ⟨root, hm, decide_eq_true hs⟩

/-- When the caller's count is at most one, two roots with that caller occupy the same
list position. The result counts positions even if the roots have equal values. -/
theorem sentCount_unique {a : Address} {roots : List TopLevel.Execution} (hc : sentCount a roots ≤ 1)
    {i j : Nat} {ri rj : TopLevel.Execution} (hi : roots[i]? = some ri) (hj : roots[j]? = some rj)
    (hci : ri.running.context.caller = a) (hcj : rj.running.context.caller = a) :
    i = j ∧ ri = rj := by
  have noEarlier {p q : Nat} {r s : TopLevel.Execution}
      (hp : roots[p]? = some r) (hq : roots[q]? = some s)
      (hcr : r.running.context.caller = a) (hcs : s.running.context.caller = a)
      (hlt : p < q) : False := by
    obtain ⟨hp', ep⟩ := List.getElem?_eq_some_iff.mp hp
    obtain ⟨hq', eq⟩ := List.getElem?_eq_some_iff.mp hq
    have hpair : ([⟨p, hp'⟩, ⟨q, hq'⟩] : List (Fin roots.length)).Pairwise (· < ·) := by
      refine .cons ?_ (.cons (fun _ hm => nomatch hm) .nil)
      intro index hm
      rw [List.mem_singleton] at hm
      subst index
      exact hlt
    have hsub : List.Sublist [r, s] roots := by
      simpa only [List.map_cons, List.map_nil, Fin.getElem_fin, ep, eq] using List.map_getElem_sublist hpair
    have htwo : sentCount a [r, s] ≤ sentCount a roots := hsub.countP_le
    simp only [sentCount, List.countP_cons, List.countP_nil, hcr, hcs, decide_true, ite_true,
      Nat.zero_add] at htwo
    change 2 ≤ sentCount a roots at htwo
    omega
  have he : i = j := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact noEarlier hi hj hci hcj h
    · exact noEarlier hj hi hcj hci h
  subst j
  exact ⟨rfl, Option.some.inj (hi.symm.trans hj)⟩

end Blanc.Chain
