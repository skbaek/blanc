import Blanc.Uniswap.V4.Proof.SessionPostings

/-! Accounting for manager segments that preserve the words and open no outgoing charge. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain

theorem creditStatic_nonneg_of_synced {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (h : syncedCurrency (nodeWorldN m) = syncedCurrency (nodeWorldN n)) (c : Address) :
    0 ≤ creditStatic F prev n (nodeWorldN n) (nodeWorldN m) c := by
  unfold creditStatic
  rw [h]
  simp only [and_not_self, and_false, ↓reduceIte, add_zero]
  split
  · exact_mod_cast Nat.zero_le _
  · exact le_refl 0

/-- An unchanged book, unchanged transient words and justified persistent writes give the quiet segment rule. -/
theorem quiet_segment_of_book {F n m : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    {G G' : Ghost}
    (transient : ∀ k, tload manager (nodeWorldN m) k = tload manager (nodeWorldN n) k)
    (unchanged : ∀ k < 2 ^ 256, ¬ Attributed (S ++ segPreN n m ++ constantPres) k →
      sload manager (nodeWorldN m) k = sload manager (nodeWorldN n) k)
    (origin : ∀ k < 2 ^ 256, ¬ StoreOrigin (S ++ segPreN n m) k →
      sload manager (nodeWorldN m) k = sload manager (nodeWorldN n) k)
    (price : ∀ key, poolPre key ∈ S → sqrtPrice (nodeWorldN n) key ≠ 0 → sqrtPrice (nodeWorldN m) key ≠ 0)
    (hr : RelOn (S ++ segPreN n m) (nodeWorldN m) G')
    (hb : ∀ c, book (S ++ segPreN n m) (nodeWorldN m) G' c = book S (nodeWorldN n) G c)
    (incoming : ∀ c, 0 ≤ pendingOf c F.start.context (startSpawnN prev))
    (pending : ∀ c, pendingOf c F.start.context (nodeSpawn m) = 0)
    (allowance : ∀ c, openedAllow c F.start.context (nodeSpawn m) = 0)
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n)) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SessionEffect F S prev n m G G' := by
  have hf : FreshIn S (S ++ segPreN n m) (nodeWorldN n) := by
    intro x hx hS hc j hj
    exact fresh x ((List.mem_append.mp hx).resolve_left hS) hS hc j hj
  have seen : nonzeroDeltas (S ++ segPreN n m) (nodeWorldN m) = nonzeroDeltas (S ++ segPreN n m) (nodeWorldN n) := by
    unfold nonzeroDeltas
    simp only [transient]
  have count := seen.trans (nonzeroDeltas_extend (fun _ hx => List.mem_append_left _ hx) hf)
  have synced : syncedCurrency (nodeWorldN m) = syncedCurrency (nodeWorldN n) := congrArg wordAddr (transient _)
  have countEq : deltaCount (nodeWorldN m) = deltaCount (nodeWorldN n) := transient _
  have locked : Locked (nodeWorldN m) ↔ Locked (nodeWorldN n) := by unfold Locked; rw [transient]
  refine ⟨G', hr, ?_⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, price⟩, .kept fun _ _ => transient _⟩
  · intro c
    rw [hb c, pending c, allowance c]
    have hi : (0 : ℚ) ≤ (pendingOf c F.start.context (startSpawnN prev) : ℚ) := by
      exact_mod_cast incoming c
    have hc := creditStatic_nonneg_of_synced (F := F) (prev := prev) synced c
    simp only [Int.cast_zero, Nat.cast_zero, add_zero]
    rw [add_assoc]
    exact le_add_of_nonneg_right (add_nonneg hi hc)
  · intro c _ hc
    exact Or.inl ⟨synced.symm.trans hc, transient _⟩
  · intro _
    exact ⟨fun x _ => transient _, countEq⟩
  · intro hu hl
    exact (hu (locked.mp hl)).elim
  · intro c h
    exact (h (pending c)).elim
  · rw [countEq, count, sub_self, sub_self]
  · intro k bound outside
    exact ⟨unchanged k bound outside, transient k⟩
  · exact origin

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
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SessionEffect F S prev n m G G' := by
  obtain ⟨hr, hb⟩ := extend_segment_book_of_words fresh parse related words
  exact quiet_segment_of_book words.2 (fun k _ _ => words.1 k) (fun k _ _ => words.1 k)
    (fun key _ h => by unfold sqrtPrice slot0; rwa [words.1]) hr hb incoming pending allowance fresh

/-- A segment that starts with nothing to post and ends without a call has no charges at its
boundaries. The freshly parsed fields are the only extra premise for arbitrary added hashes. -/
theorem quiet_segment_no_calls {F n m : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    {G : Ghost} (words : WordsEq (nodeWorldN n) (nodeWorldN m))
    (start : startSpawnN prev = none) (finish : nodeSpawn m = none)
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n))
    (related : RelOn S (nodeWorldN n) G) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SessionEffect F S prev n m G G' :=
  quiet_segment_effect words
    (fun c => by rw [start]; exact le_refl (0 : Int))
    (fun c => by rw [finish]; rfl) (fun c => by rw [finish]; rfl) fresh parse related

/-- A segment with no new hashes requires neither freshness nor a new parse argument. -/
theorem quiet_segment_no_hashes {F n m : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    {G : Ghost} (words : WordsEq (nodeWorldN n) (nodeWorldN m))
    (start : startSpawnN prev = none) (finish : nodeSpawn m = none)
    (hashes : segPreN n m = []) (related : RelOn S (nodeWorldN n) G) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SessionEffect F S prev n m G G' := by
  have fresh : FreshZero S (segPreN n m) (nodeWorldN n) := by
    rw [hashes]
    intro _ h
    cases h
  have parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n) := by
    rw [hashes, List.append_nil]
    exact ⟨fun _ hm hn => (hn hm).elim, fun _ hm hn => (hn hm).elim, fun _ _ _ _ hn hm => (hn hm).elim⟩
  exact quiet_segment_no_calls words start finish fresh parse related

end Blanc.V4.Proof
