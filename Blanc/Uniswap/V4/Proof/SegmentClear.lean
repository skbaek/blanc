import Blanc.Uniswap.V4.Proof.SegmentParseInput
import Blanc.Uniswap.V4.Proof.SolvencyDrop

/-! The accounting consequence of clearing a nonnegative caller delta and decrementing its count. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- The world effect of a successful `clear`, including the count's zero-amount case. -/
structure ClearWorldEffect (target currency : Address) (w w' : World) : Prop where
  unlocked : Unlocked w
  persistent : ∀ k, sload manager w' k = sload manager w k
  oldDelta : tload manager w (hashSlot (deltaPre target currency) 0) < 2 ^ 127
  newDelta : tload manager w' (hashSlot (deltaPre target currency) 0) = 0
  count : ((deltaCount w' : Int) - (deltaCount w : Int)) % 2 ^ 256 =
    (-(if tload manager w (hashSlot (deltaPre target currency) 0) = 0 then 0 else 1) : Int) % 2 ^ 256
  other : ∀ k < 2 ^ 256, k ≠ hashSlot (deltaPre target currency) 0 → k ≠ countSlot →
    tload manager w' k = tload manager w k

theorem mem_constantPres_of_name (s : String)
    (hs : s ∈ (["Unlocked", "NonzeroDeltaCount", "Currency", "ReservesOf"] : List String)) :
    asciiBytes s ∈ constantPres := List.mem_map_of_mem hs

theorem mem_slotOffsets_sub_one : 2 ^ 256 - 1 ∈ slotOffsets :=
  List.mem_append_right _ List.mem_cons_self

/-- Finite separation keeps an actual delta hash off every reserved transient slot. -/
theorem clear_delta_ne_const {T : List Bytes} {target currency : Address} {s : String}
    (apart : PreApart (T ++ constantPres)) (member : deltaPre target currency ∈ T)
    (hs : asciiBytes s ∈ constantPres) : hashSlot (deltaPre target currency) 0 ≠ stringSlot s := by
  intro eq
  have same := (apart.1 _ (List.mem_append_left _ member) _ (List.mem_append_right _ hs)
    0 (mem_slotOffsets (by decide)) (2 ^ 256 - 1) mem_slotOffsets_sub_one eq).1
  exact not_const (deltaPre_length target currency) (same ▸ hs)

private theorem clear_const_ne_count {T : List Bytes} (apart : PreApart (T ++ constantPres))
    (s : String) (hs : s = "Unlocked" ∨ s = "Currency" ∨ s = "ReservesOf") : stringSlot s ≠ countSlot := by
  have member : asciiBytes s ∈ constantPres := by
    apply mem_constantPres_of_name
    rcases hs with rfl | rfl | rfl <;> decide
  intro eq
  have countMem := mem_constantPres_of_name "NonzeroDeltaCount" (by decide)
  have same := (apart.1 _ (List.mem_append_right _ member) _ (List.mem_append_right _ countMem)
    _ mem_slotOffsets_sub_one _ mem_slotOffsets_sub_one eq).1
  have lengths := congrArg List.length same
  rcases hs with rfl | rfl | rfl <;> exact absurd lengths (by unfold asciiBytes; decide +kernel)

private theorem clear_delta_le {target currency a c : Address} {w w' : World} {T : List Bytes}
    (effect : ClearWorldEffect target currency w w') (apart : PreApart (T ++ constantPres))
    (written : deltaPre target currency ∈ T) (read : deltaPre a c ∈ T) :
    delta w' a c ≤ delta w a c := by
  unfold delta
  by_cases same : deltaPre a c = deltaPre target currency
  · rw [same, effect.newDelta, Nat.cast_zero, wrapI_zero]
    rw [Blanc.CL.wrapI_of_inI (by decide : 0 < 256)]
    · exact Int.natCast_nonneg _
    · unfold Blanc.CL.InI
      have old := effect.oldDelta
      omega
  · have distinct : hashSlot (deltaPre a c) 0 ≠ hashSlot (deltaPre target currency) 0 := by
      intro eq
      exact same ((apart.1 _ (List.mem_append_left _ read) _ (List.mem_append_left _ written)
        0 (mem_slotOffsets (by decide)) 0 (mem_slotOffsets (by decide)) eq).1)
    have count := clear_delta_ne_const apart read (mem_constantPres_of_name "NonzeroDeltaCount" (by decide))
    rw [effect.other _ (hashSlot_lt _ _) distinct count]

/-- Clearing a nonnegative delta does not raise the extended book. The persistent fields and
the pool ghost over the extended list are unchanged. -/
theorem ClearWorldEffect.book_le {target currency : Address} {S new : List Bytes} {w w' : World} {G : Ghost}
    (effect : ClearWorldEffect target currency w w') (apart : PreApart (S ++ new ++ constantPres))
    (written : deltaPre target currency ∈ S ++ new)
    (fresh : FreshZero S new w) (parse : ParseZero S (S ++ new) w) (related : RelOn S w G) :
    RelOn (S ++ new) w' (extendGhost S G) ∧
      ∀ c, book (S ++ new) w' (extendGhost S G) c ≤ book S w G c := by
  obtain ⟨ghost, bookAtStart⟩ := extend_segment_book_of_words fresh parse related (.refl w)
  refine ⟨relOn_sload effect.persistent ghost, fun c => ?_⟩
  rw [← bookAtStart c]
  have lees : ∀ a ∈ deltaAccountsOf (S ++ new) c, (delta w' a c : ℚ) ≤ (delta w a c : ℚ) := by
    intro a hm
    unfold deltaAccountsOf at hm
    obtain ⟨x, hx, shape, rfl⟩ := mem_filterMap_ite (List.mem_dedup.mp hm)
    exact_mod_cast clear_delta_le effect apart written (shape ▸ hx)
  have sums : ((deltaAccountsOf (S ++ new) c).map fun a => (delta w' a c : ℚ)).sum ≤
      ((deltaAccountsOf (S ++ new) c).map fun a => (delta w a c : ℚ)).sum := by
    have nd : (deltaAccountsOf (S ++ new) c).Nodup := List.nodup_dedup _
    rw [← List.sum_toFinset _ nd, ← List.sum_toFinset _ nd]
    exact Finset.sum_le_sum fun a hm => lees a (List.mem_toFinset.mp hm)
  unfold book claimBalance protocolFeesAccrued
  simp only [effect.persistent]
  exact add_le_add_right sums _


private theorem ClearWorldEffect.delta_filter_count {target currency : Address} {T : List Bytes} {w w' : World}
    (effect : ClearWorldEffect target currency w w') (apart : PreApart (T ++ constantPres))
    (written : deltaPre target currency ∈ T) :
    (nonzeroDeltas T w' : Int) - (nonzeroDeltas T w : Int) =
      -(if tload manager w (hashSlot (deltaPre target currency) 0) = 0 then 0 else 1) := by
  let pre := deltaPre target currency
  let ds := deltaPresOf T
  let before := ds.filter fun x => tload manager w (hashSlot x 0) ≠ 0
  let after := ds.filter fun x => tload manager w' (hashSlot x 0) ≠ 0
  have base : List.Nodup ds := List.nodup_dedup _
  have unchanged (x : Bytes) (hx : x ∈ ds) (hne : x ≠ pre) :
      tload manager w' (hashSlot x 0) = tload manager w (hashSlot x 0) := by
    have hT := mem_deltaPresOf hx
    have distinct : hashSlot x 0 ≠ hashSlot pre 0 := by
      intro eq
      exact hne ((apart.1 _ (List.mem_append_left _ hT) _ (List.mem_append_left _ written)
        0 (mem_slotOffsets (by decide)) 0 (mem_slotOffsets (by decide)) eq).1)
    obtain ⟨_, _, shape⟩ := mem_deltaPresOf_iff.mp hx
    have count := clear_delta_ne_const apart (shape ▸ hT) (mem_constantPres_of_name "NonzeroDeltaCount" (by decide))
    apply effect.other _ (hashSlot_lt _ _) distinct
    rwa [shape] at count
  have beforeMem (x : Bytes) : x ∈ before ↔ x ∈ ds ∧ tload manager w (hashSlot x 0) ≠ 0 := by
    rw [List.mem_filter, decide_eq_true_iff]
  have afterMem (x : Bytes) : x ∈ after ↔ x ∈ ds ∧ tload manager w' (hashSlot x 0) ≠ 0 := by
    rw [List.mem_filter, decide_eq_true_iff]
  have diff (x : Bytes) (hne : x ≠ pre) : x ∈ after ↔ x ∈ before := by
    rw [afterMem, beforeMem]
    by_cases hx : x ∈ ds
    · rw [unchanged x hx hne]
    · simp only [hx, false_and]
  have absent : pre ∉ after := fun hm => (afterMem _).mp hm |>.2 effect.newDelta
  change (after.length : Int) - (before.length : Int) = -(if tload manager w (hashSlot pre 0) = 0 then 0 else 1)
  by_cases zero : tload manager w (hashSlot pre 0) = 0
  · have heq : after.Perm before := by
      refine (List.perm_ext_iff_of_nodup (base.filter _) (base.filter _)).mpr fun x => ?_
      by_cases same : x = pre
      · subst x
        exact ⟨fun h => False.elim (absent h), fun h => False.elim ((beforeMem _).mp h |>.2 zero)⟩
      · exact diff x same
    rw [heq.length_eq, ite_eq_left zero]
    omega
  · have hp : pre ∈ before := (beforeMem _).mpr ⟨mem_deltaPresOf_of written rfl, zero⟩
    have heq : before.Perm (pre :: after) := by
      refine (List.perm_ext_iff_of_nodup (base.filter _)
        (List.nodup_cons.mpr ⟨absent, base.filter _⟩)).mpr fun x => ?_
      rw [List.mem_cons]
      by_cases same : x = pre
      · subst x
        exact ⟨fun _ => Or.inl rfl, fun _ => hp⟩
      · rw [or_iff_right same]
        exact (diff x same).symm
    rw [heq.length_eq, ite_eq_right zero, List.length_cons]
    omega

/-- The exact nonzero-count equation across a clear, including the prior prefix's fresh extension. -/
theorem ClearWorldEffect.segment_count {target currency : Address} {S new : List Bytes} {w w' : World}
    (effect : ClearWorldEffect target currency w w') (apart : PreApart (S ++ new ++ constantPres))
    (written : deltaPre target currency ∈ S ++ new) (fresh : FreshZero S new w) :
    ((deltaCount w' : Int) - (deltaCount w : Int)) % 2 ^ 256 =
      ((nonzeroDeltas (S ++ new) w' : Int) - (nonzeroDeltas S w : Int)) % 2 ^ 256 := by
  have hf : FreshIn S (S ++ new) w := by
    intro x hx notOld
    exact fresh x ((List.mem_append.mp hx).resolve_left notOld) notOld
  rw [← nonzeroDeltas_extend (fun x hx => List.mem_append_left new hx) hf,
    effect.delta_filter_count apart written]
  exact effect.count

/-- The checked world's clear effect supplies every accounting field of its entry-to-halt segment. -/
theorem ClearWorldEffect.segment {F m : Frame.Run.Node} {target currency : Address} {S : List Bytes} {G : Ghost}
    (effect : ClearWorldEffect target currency (nodeWorldN F) (nodeWorldN m))
    (nonspawn : nodeSpawn m = none)
    (apart : PreApart (S ++ segPreN F m ++ constantPres))
    (written : deltaPre target currency ∈ S ++ segPreN F m)
    (fresh : FreshZero S (segPreN F m) (nodeWorldN F))
    (parse : ParseZero S (S ++ segPreN F m) (nodeWorldN F)) (related : RelOn S (nodeWorldN F) G) :
    ∃ G', RelOn (S ++ segPreN F m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S none F m G G' := by
  obtain ⟨related', bookLe⟩ := effect.book_le apart written fresh parse related
  have keepsConst (s : String) (hs : s = "Unlocked" ∨ s = "Currency" ∨ s = "ReservesOf") :
      tload manager (nodeWorldN m) (stringSlot s) = tload manager (nodeWorldN F) (stringSlot s) := by
    have member : asciiBytes s ∈ constantPres := by
      apply mem_constantPres_of_name
      rcases hs with rfl | rfl | rfl <;> decide
    exact effect.other _ (by unfold stringSlot; exact Nat.mod_lt _ (by decide))
      (Ne.symm (clear_delta_ne_const apart written member)) (clear_const_ne_count apart s hs)
  have hsync : syncedCurrency (nodeWorldN m) = syncedCurrency (nodeWorldN F) :=
    congrArg wordAddr (keepsConst "Currency" (Or.inr (Or.inl rfl)))
  have hreserve : syncedReserve (nodeWorldN m) = syncedReserve (nodeWorldN F) :=
    keepsConst "ReservesOf" (Or.inr (Or.inr rfl))
  have endUnlocked : Unlocked (nodeWorldN m) := by
    unfold Unlocked
    rw [show unlockedSlot = stringSlot "Unlocked" from rfl, keepsConst "Unlocked" (Or.inl rfl)]
    exact effect.unlocked
  refine ⟨_, related', ⟨?_, ?_, fun h => False.elim (effect.unlocked h),
    fun _ h => False.elim (endUnlocked h), fun _ _ => endUnlocked, effect.segment_count apart written fresh,
    ?_, fun k _ _ => effect.persistent k,
    fun key _ h => by unfold sqrtPrice slot0; rwa [effect.persistent]⟩⟩
  · intro c
    have noCredit : 0 ≤ creditStatic F none F (nodeWorldN F) (nodeWorldN m) c := by
      unfold creditStatic startSpawnN
      rw [hsync]
      simp only [and_true, and_self, ne_eq, and_not_self, and_false, ite_false, add_zero]
      split
      · exact Nat.cast_nonneg _
      · exact le_refl _
    simp only [nonspawn, pendingOf, openedAllow, startSpawnN, Option.bind, Int.cast_zero, Nat.cast_zero, add_zero]
    exact le_trans (bookLe c) (le_add_of_nonneg_right noCredit)
  · intro c _ hc
    exact Or.inl ⟨hsync.symm.trans hc, hreserve⟩
  · intro k hk outside
    have notDelta : k ≠ hashSlot (deltaPre target currency) 0 := fun eq =>
      outside (Or.inr ⟨_, List.mem_append_left _ written, 0, mem_slotOffsets (by decide), eq⟩)
    have notCount : k ≠ countSlot := fun eq => outside (Or.inr ⟨asciiBytes "NonzeroDeltaCount",
      List.mem_append_right _ (mem_constantPres_of_name "NonzeroDeltaCount" (by decide)), _,
      mem_slotOffsets_sub_one, eq⟩)
    exact ⟨effect.persistent k, effect.other k hk notDelta notCount⟩

end Blanc.V4.Proof
