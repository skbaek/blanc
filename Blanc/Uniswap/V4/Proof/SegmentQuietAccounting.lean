import Blanc.Uniswap.V4.Proof.SegmentParseInput

/-! Accounting for manager segments that preserve the words and open no outgoing charge. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain

private theorem creditStatic_nonneg_of_words {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (h : WordsEq (nodeWorldN n) (nodeWorldN m)) (c : Address) :
    0 ≤ creditStatic F prev n (nodeWorldN n) (nodeWorldN m) c := by
  unfold creditStatic
  rw [syncedCurrency_words h]
  simp only [and_not_self, and_false, ↓reduceIte, add_zero]
  split
  · exact_mod_cast Nat.zero_le _
  · exact le_refl 0

/-- A segment that preserves the manager's words and leaves no after-hook liability or outgoing
allowance can keep its book. Freshly parsed pools receive the empty ghost. An incoming after-hook
charge must be nonnegative because a quiet segment does not post a negative one. -/
theorem quiet_segment_effect {F n m : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    {G : Ghost} (words : WordsEq (nodeWorldN n) (nodeWorldN m))
    (incoming : ∀ c, 0 ≤ pendingOf c F.start.context (startSpawnN prev))
    (pending : ∀ c, pendingOf c F.start.context (nodeSpawn m) = 0)
    (allowance : ∀ c, openedAllow c F.start.context (nodeSpawn m) = 0)
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n))
    (related : RelOn S (nodeWorldN n) G) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S prev n m G G' := by
  obtain ⟨hr, hb⟩ := extend_segment_book_of_words fresh parse related words
  have hf : FreshIn S (S ++ segPreN n m) (nodeWorldN n) := by
    intro x hx hS hc j hj
    exact fresh x ((List.mem_append.mp hx).resolve_left hS) hS hc j hj
  have count := (nonzeroDeltas_words words (S ++ segPreN n m)).trans <|
    nonzeroDeltas_extend (fun _ hx => List.mem_append_left _ hx) hf
  refine ⟨extendGhost S G, hr, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    rw [hb c, pending c, allowance c]
    have hi : (0 : ℚ) ≤ (pendingOf c F.start.context (startSpawnN prev) : ℚ) := by
      exact_mod_cast incoming c
    have hc := creditStatic_nonneg_of_words (F := F) (prev := prev) words c
    simp only [Int.cast_zero, Nat.cast_zero, add_zero]
    rw [add_assoc]
    exact le_add_of_nonneg_right (add_nonneg hi hc)
  · intro c _ hc
    exact Or.inl ⟨(syncedCurrency_words words).symm.trans hc, syncedReserve_words words⟩
  · intro _
    exact ⟨fun x _ => words.2 _, deltaCount_words words⟩
  · intro hu hl
    exact (hu ((locked_words words).mp hl)).elim
  · intro c h
    exact (h (pending c)).elim
  · rw [deltaCount_words words, count, sub_self, sub_self]
  · intro k _ _
    exact ⟨words.1 k, words.2 k⟩
  · intro k _ _
    exact words.1 k

/-- A segment that starts with nothing to post and ends without a call has no charges at its
boundaries. The freshly parsed fields are the only extra premise for arbitrary added hashes. -/
theorem quiet_segment_no_calls {F n m : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    {G : Ghost} (words : WordsEq (nodeWorldN n) (nodeWorldN m))
    (start : startSpawnN prev = none) (finish : nodeSpawn m = none)
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n))
    (related : RelOn S (nodeWorldN n) G) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S prev n m G G' :=
  quiet_segment_effect words
    (fun c => by rw [start]; exact le_refl (0 : Int))
    (fun c => by rw [finish]; rfl) (fun c => by rw [finish]; rfl) fresh parse related

/-- A segment with no new hashes requires neither freshness nor a new parse argument. -/
theorem quiet_segment_no_hashes {F n m : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    {G : Ghost} (words : WordsEq (nodeWorldN n) (nodeWorldN m))
    (start : startSpawnN prev = none) (finish : nodeSpawn m = none)
    (hashes : segPreN n m = []) (related : RelOn S (nodeWorldN n) G) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S prev n m G G' := by
  have fresh : FreshZero S (segPreN n m) (nodeWorldN n) := by
    rw [hashes]
    intro _ h
    cases h
  have parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n) := by
    rw [hashes, List.append_nil]
    exact ⟨fun _ hm hn => (hn hm).elim, fun _ hm hn => (hn hm).elim⟩
  exact quiet_segment_no_calls words start finish fresh parse related

end Blanc.V4.Proof
