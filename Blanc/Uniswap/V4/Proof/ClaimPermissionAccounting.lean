import Blanc.Uniswap.V4.Proof.ClaimPermissionSeparation
import Blanc.Uniswap.V4.Proof.SegmentPlainStorage

/-! Changes to permissions on internal claims preserve the masked pool model and currency books. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain

/-- No permission word is one of the accounting words actually read through the finite mask. -/
theorem AccountingRecord.not_permission {S : List Bytes} {x : Bytes} (kind : AccountingRecord S x)
    (apart : PreApart (S ++ constantPres)) (seen : x ∈ S) {j : Nat} (offset : j < 8) :
    ¬ ClaimPermissionSlot S (hashSlot x j) := by
  cases kind with
  | pool key => exact ClaimPermissionSlot.not_plain_mapping apart (U256.length_toBytes _) (by decide : 6 < plainSlots) seen offset
  | fees c => exact ClaimPermissionSlot.not_plain_mapping apart (U256.length_toBytes _) (by decide : 1 < plainSlots) seen offset
  | claim a c inner => exact ClaimPermissionSlot.not_claim apart inner seen offset
  | tick key t base =>
    exact ClaimPermissionSlot.not_pool_mapping apart base (by decide : 0 < 4) (by decide) (U256.length_toBytes _) seen offset
  | bitmap key i base =>
    exact ClaimPermissionSlot.not_pool_mapping apart base (by decide : 0 < 5) (by decide) (U256.length_toBytes _) seen offset
  | position p base =>
    exact ClaimPermissionSlot.not_pool_mapping apart base (by decide : 0 < 6) (by decide) (U256.length_toBytes _) seen offset

/-- A segment confined to internal spending permissions has unchanged pool and currency accounting. -/
theorem claimPermission_segment {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {S : List Bytes} {G : Ghost}
    (persistent : ∀ k < 2 ^ 256, ¬ ClaimPermissionSlot (S ++ segPreN n m) k →
      sload manager (nodeWorldN m) k = sload manager (nodeWorldN n) k)
    (transient : ∀ k, tload manager (nodeWorldN m) k = tload manager (nodeWorldN n) k)
    (start : startSpawnN prev = none) (finish : nodeSpawn m = none)
    (apart : PreApart (S ++ segPreN n m ++ constantPres))
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n))
    (related : RelOn S (nodeWorldN n) G) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S prev n m G G' := by
  have reads : AccountingWordsEq (S ++ segPreN n m) (nodeWorldN n) (nodeWorldN m) :=
    ⟨fun x seen kind j offset => persistent _ (hashSlot_lt _ _) (kind.not_permission apart seen offset), transient⟩
  obtain ⟨rel, book⟩ := extend_segment_book_of_words fresh parse related (WordsEq.refl _)
  apply quiet_segment_of_book transient (fun k bound hk => persistent k bound (fun h => hk h.attributed))
    (fun k bound hk => persistent k bound (fun h => hk h.storeOrigin))
    (fun key base => reads.priceKept key (List.mem_append_left _ base)) (reads.related rel)
    (fun c => (reads.book_eq _ c).trans (book c))
  · intro c; rw [start]; exact le_refl (0 : Int)
  · intro c; rw [finish]; rfl
  · intro c; rw [finish]; rfl
  · exact fresh

end Blanc.V4.Proof
