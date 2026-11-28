import Blanc.Chain.SegmentPlaces

/-!
# Joining the hash preimages at a segment boundary

History preimage spans include both endpoints. They compose exactly at a place
whose visit contributes no hash.
-/

namespace Blanc.Chain

open Jaune

/-- Split an inclusive history span at a point with no hash contribution. -/
theorem spanPre_append_at {hist : History} {p a b : hist.Place} {m : Address}
    (hpa : p ≤ a) (hab : a < b) (ha : visitHash m (hist.pt a) = none) :
    spanPre m hist p b = spanPre m hist p a ++ spanPre m hist a b := by
  have hpav : p.val ≤ a.val := hpa
  have habv : a.val < b.val := hab
  rw [spanPre_range m hist p b (by omega), spanPre_range m hist p a hpav,
    spanPre_range m hist a b (by omega)]
  have hsum : b.val + 1 - p.val = (a.val + 1 - p.val) + (b.val - a.val) := by omega
  rw [hsum, List.take_add, List.filterMap_append, List.drop_drop,
    show p.val + (a.val + 1 - p.val) = a.val + 1 by omega]
  have htail : ((hist.points.drop a.val).take (b.val + 1 - a.val)).filterMap (visitHash m) =
      ((hist.points.drop (a.val + 1)).take (b.val - a.val)).filterMap (visitHash m) := by
    rw [List.drop_eq_getElem_cons a.isLt,
      show b.val + 1 - a.val = b.val - a.val + 1 by omega,
      List.take_succ_cons, List.filterMap_cons]
    have heq : hist.points[a.val] = hist.pt a := by unfold History.pt; rw [List.get_eq_getElem]
    rw [heq, ha]
  rw [htail]

end Blanc.Chain
