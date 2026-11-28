import Blanc.Uniswap.V4.Proof.SegmentQuietAccounting

/-! Plain manager configuration slots are disjoint from the masked accounting records. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain

/-- Persistent words read through the finite mask agree, as do all transient words. -/
structure MaskedWordsEq (S : List Bytes) (w w' : World) : Prop where
  read : ∀ x ∈ S, ∀ j < 8, sload manager w' (hashSlot x j) = sload manager w (hashSlot x j)
  transient : ∀ k, tload manager w' k = tload manager w k

theorem MaskedWordsEq.of_plain {S : List Bytes} {w w' : World} (apart : PreApart (S ++ constantPres))
    (persistent : ∀ k, plainSlots ≤ k → k < 2 ^ 256 → sload manager w' k = sload manager w k)
    (transient : ∀ k, tload manager w' k = tload manager w k) : MaskedWordsEq S w w' := by
  refine ⟨fun x hx j hj => persistent _ ?_ (hashSlot_lt _ _), transient⟩
  exact Nat.le_of_not_gt (fun low => apart.2 x (List.mem_append_left _ hx) j (mem_slotOffsets hj) _ low rfl)

private theorem MaskedWordsEq.bitmap {S : List Bytes} {w w' : World} (h : MaskedWordsEq S w w')
    (key : PoolKey) (i : Int) : (if bitmapPre key i ∈ S then bitmapWord w' key i else 0) =
      (if bitmapPre key i ∈ S then bitmapWord w key i else 0) := by
  split <;> rename_i hx
  · exact h.read _ hx 0 (by decide)
  · rfl

private theorem MaskedWordsEq.ticks {S : List Bytes} {w w' : World} (h : MaskedWordsEq S w w')
    (key : PoolKey) (t : Int) : (if tickPre key t ∈ S then tickInfo w' key t else ⟨0, 0, 0, 0⟩) =
      (if tickPre key t ∈ S then tickInfo w key t else ⟨0, 0, 0, 0⟩) := by
  split <;> rename_i hx
  · unfold tickInfo
    rw [h.read _ hx 0 (by decide), h.read _ hx 1 (by decide), h.read _ hx 2 (by decide)]
  · rfl

theorem MaskedWordsEq.view {S : List Bytes} {w w' : World} (h : MaskedWordsEq S w w') (key : PoolKey) :
    viewOn S w' key = viewOn S w key := by
  have slot (hx : poolPre key ∈ S) : slot0 w' key = slot0 w key := h.read _ hx 0 (by decide)
  have liquid (hx : poolPre key ∈ S) : liquidity w' key = liquidity w key := by
    unfold liquidity
    rw [poolBase_add, h.read _ hx 3 (by decide)]
  have growth (hx : poolPre key ∈ S) (i : Fin 2) : feeGrowthGlobal w' key i = feeGrowthGlobal w key i := by
    unfold feeGrowthGlobal
    rw [Nat.add_assoc, poolBase_add, h.read _ hx (1 + i.val) (by omega)]
  unfold viewOn
  simp only [Blanc.CL.PoolView.mk.injEq]
  by_cases hx : poolPre key ∈ S
  · simp only [hx, ↓reduceIte, sqrtPrice, tick, lpFee, protocolFee, slot hx, liquid hx, growth hx,
      true_and]
    exact ⟨funext (h.bitmap key), funext (h.ticks key)⟩
  · simp only [hx, ↓reduceIte, true_and]
    exact ⟨funext (h.bitmap key), funext (h.ticks key)⟩

theorem MaskedWordsEq.poolStore {S : List Bytes} {w w' : World} (h : MaskedWordsEq S w w') (key : PoolKey) :
    poolStoreOn S w' key = poolStoreOn S w key := by
  unfold poolStoreOn
  rw [h.view]
  apply congrArg (Blanc.CL.Model.Store.mk _)
  funext k
  split <;> rename_i hx
  · unfold positionLast positionLiquidity
    rw [h.read _ hx 0 (by decide), h.read _ hx (1 + (0 : Fin 2).val) (by decide),
      h.read _ hx (1 + (1 : Fin 2).val) (by decide)]
  · rfl

theorem MaskedWordsEq.related {S : List Bytes} {w w' : World} (h : MaskedWordsEq S w w')
    {G : Ghost} (rel : RelOn S w G) : RelOn S w' G := by
  intro key hk
  rw [h.poolStore, h.view]
  exact rel key hk

theorem MaskedWordsEq.book_eq {S : List Bytes} {w w' : World} (h : MaskedWordsEq S w w') (G : Ghost) (c : Address) :
    book S w' G c = book S w G c := by
  have claim (a : Address) : (if claimOuterPre a c ∈ S then (claimBalance w' c a : ℚ) else 0) =
      (if claimOuterPre a c ∈ S then (claimBalance w c a : ℚ) else 0) := by
    split <;> rename_i hx
    · rw [claimBalance, claimBalance, h.read _ hx 0 (by decide)]
    · rfl
  have fees : (if feesPre c ∈ S then (protocolFeesAccrued w' c : ℚ) else 0) =
      (if feesPre c ∈ S then (protocolFeesAccrued w c : ℚ) else 0) := by
    split <;> rename_i hx
    · rw [protocolFeesAccrued, protocolFeesAccrued, h.read _ hx 0 (by decide)]
    · rfl
  unfold book delta
  simp only [claim, fees, h.transient]

/-- Configuration writes below the mapping slots preserve the entire segment accounting rule
when there are no boundary calls to charge. -/
theorem segment_plain_storage {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {S : List Bytes} {G : Ghost}
    (persistent : ∀ k, plainSlots ≤ k → k < 2 ^ 256 → sload manager (nodeWorldN m) k = sload manager (nodeWorldN n) k)
    (transient : ∀ k, tload manager (nodeWorldN m) k = tload manager (nodeWorldN n) k)
    (start : startSpawnN prev = none) (finish : nodeSpawn m = none)
    (apart : PreApart (S ++ segPreN n m ++ constantPres))
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n))
    (related : RelOn S (nodeWorldN n) G) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S prev n m G G' := by
  have reads := MaskedWordsEq.of_plain apart persistent transient
  obtain ⟨rel, book⟩ := extend_segment_book_of_words fresh parse related (WordsEq.refl _)
  apply quiet_segment_of_book transient (fun k bound hk => persistent k (Nat.le_of_not_gt (fun h => hk (Or.inl h))) bound)
    (fun k bound hk => persistent k (Nat.le_of_not_gt (fun h => hk (Or.inl h))) bound) (reads.related rel)
    (fun c => (reads.book_eq _ c).trans (book c))
  · intro c; rw [start]; exact le_refl (0 : Int)
  · intro c; rw [finish]; rfl
  · intro c; rw [finish]; rfl
  · exact fresh

end Blanc.V4.Proof
