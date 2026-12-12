import Batteries.Data.List.Perm
import Blanc.Lift.LocatedReturn
import Blanc.Lift.SpineStoreCount

/-! # Exhaustive store lists on a frame spine

A count bound and a matching list of distinct witnesses determine every successful store
occurrence in the frame. -/

namespace Blanc.Lift

open Jaune

/-- A list of distinct successful store witnesses that fills a count bound accounts for all
store occurrences. The permutation preserves multiplicity. -/
theorem spine_sstores_perm {F : Frame.Run.Node} {sites : List Frame.Run.Node}
    (distinct : sites.Nodup)
    (seen : ∀ n ∈ sites, n ∈ Frame.Run.spine F.run ∧ IsSStoreNode n)
    (bound : (Frame.Run.spine F.run).countP isSStore ≤ sites.length) :
    ((Frame.Run.spine F.run).filter isSStore).Perm sites := by
  have included : sites ⊆ (Frame.Run.spine F.run).filter isSStore := by
    intro n hn
    obtain ⟨member, store⟩ := seen n hn
    exact List.mem_filter.mpr ⟨member, isSStore_iff.mpr store⟩
  rw [List.countP_eq_length_filter] at bound
  exact ((List.subperm_of_subset distinct included).perm_of_length_le bound).symm

/-- Different written keys identify different store nodes. -/
theorem StoreSite.ne_of_key_ne {F x y : Frame.Run.Node}
    {k l v u : Nat} {before after pre post : World}
    (first : StoreSite F k v before after x) (second : StoreSite F l u pre post y)
    (distinct : k ≠ l) : x ≠ y := by
  rintro rfl
  exact distinct (first.key.symm.trans second.key)

end Blanc.Lift
