import Blanc.Uniswap.V4.Proof.SegmentClear

/-! The segment accounting consequences of the two transient writes made by sync. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- Across sync's writes the manager keeps every persistent word and every transient
word outside the saved currency and reserve. -/
structure SyncWords (w w' : World) : Prop where
  persistent : ∀ k, sload manager w' k = sload manager w k
  other : ∀ k < 2^256, k ≠ syncedCurrencySlot → k ≠ syncedReserveSlot → tload manager w' k = tload manager w k

private theorem sync_other_constant {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {x y : String} (hx : asciiBytes x ∈ constantPres) (hy : asciiBytes y ∈ constantPres)
    (different : asciiBytes x ≠ asciiBytes y) : stringSlot x ≠ stringSlot y := by
  intro equal
  exact different ((apart.1 _ (List.mem_append_right _ hx) _ (List.mem_append_right _ hy) _ mem_slotOffsets_sub_one _ mem_slotOffsets_sub_one equal).1)

private theorem SyncWords.delta_kept {w w' : World} {T : List Bytes} (words : SyncWords w w')
    (apart : PreApart (T ++ constantPres)) {x : Bytes} (hx : x ∈ deltaPresOf T) :
    tload manager w' (hashSlot x 0) = tload manager w (hashSlot x 0) := by
  obtain ⟨member, _, shape⟩ := mem_deltaPresOf_iff.mp hx
  rw [← shape] at member ⊢
  exact words.other _ (hashSlot_lt _ _)
    (clear_delta_ne_const apart member (mem_constantPres_of_name _ (by decide : "Currency" ∈ _)))
    (clear_delta_ne_const apart member (mem_constantPres_of_name _ (by decide : "ReservesOf" ∈ _)))

/-- Clearing or setting the saved currency and reserve preserves the lock, the
touched delta words and their count, and every unattributed transient slot. -/
theorem SyncWords.accounting {w w' : World} {T : List Bytes} (words : SyncWords w w')
    (apart : PreApart (T ++ constantPres)) :
    deltaCount w' = deltaCount w ∧ tload manager w' unlockedSlot = tload manager w unlockedSlot ∧
    (∀ x ∈ deltaPresOf T, tload manager w' (hashSlot x 0) = tload manager w (hashSlot x 0)) ∧
    nonzeroDeltas T w' = nonzeroDeltas T w ∧
    (∀ k < 2 ^ 256, ¬ Attributed (T ++ constantPres) k → tload manager w' k = tload manager w k) := by
  have countConst := mem_constantPres_of_name _ (by decide : "NonzeroDeltaCount" ∈ _)
  have lockConst := mem_constantPres_of_name _ (by decide : "Unlocked" ∈ _)
  have currencyConst := mem_constantPres_of_name _ (by decide : "Currency" ∈ _)
  have reserveConst := mem_constantPres_of_name _ (by decide : "ReservesOf" ∈ _)
  have count : deltaCount w' = deltaCount w :=
    words.other _ (hashSlot_lt _ _) (sync_other_constant apart countConst currencyConst (by unfold asciiBytes; decide +kernel))
      (sync_other_constant apart countConst reserveConst (by unfold asciiBytes; decide +kernel))
  have lock : tload manager w' unlockedSlot = tload manager w unlockedSlot :=
    words.other _ (hashSlot_lt _ _) (sync_other_constant apart lockConst currencyConst (by unfold asciiBytes; decide +kernel))
      (sync_other_constant apart lockConst reserveConst (by unfold asciiBytes; decide +kernel))
  have kept (x : Bytes) (hx : x ∈ deltaPresOf T) := words.delta_kept apart hx
  have filterEq : nonzeroDeltas T w' = nonzeroDeltas T w := by
    unfold nonzeroDeltas
    apply congrArg List.length
    exact List.filter_congr fun x hx => by rw [kept x hx]
  have outside (s : String) (known : asciiBytes s ∈ constantPres) {k : Nat}
      (ha : ¬ Attributed (T ++ constantPres) k) : k ≠ stringSlot s :=
    fun e => ha (Or.inr ⟨_, List.mem_append_right _ known, _, mem_slotOffsets_sub_one, e⟩)
  exact ⟨count, lock, kept, filterEq, fun k hk ha =>
    words.other k hk (outside _ currencyConst ha) (outside _ reserveConst ha)⟩

/-- End-of-sync accounting, after the on-chain path has identified the optional balance
query and the two updated words. The saved reserve never changes the book of claims. -/
theorem SyncWords.segment {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node} {S : List Bytes} {G : Ghost}
    (words : SyncWords (nodeWorldN n) (nodeWorldN m))
    (apart : PreApart (S ++ segPreN n m ++ constantPres))
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n)) (rel : RelOn S (nodeWorldN n) G)
    (noCall : nodeSpawn m = none)
    (noPending : ∀ c, pendingOf c F.start.context (startSpawnN prev) = 0)
    (noCreditLoss : ∀ c, 0 ≤ creditStatic F prev n (nodeWorldN n) (nodeWorldN m) c)
    (synced : ∀ c, c ≠ 0 → syncedCurrency (nodeWorldN m) = c →
      ∃ sp amount, startSpawnN prev = some sp ∧ IsStaticBalanceQuery F.start.context c sp ∧
        decodedWord? sp.result = some amount ∧ syncedReserve (nodeWorldN m) = amount) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SessionEffect F S prev n m G G' := by
  let T := S ++ segPreN n m
  obtain ⟨extended, bookAt⟩ := extend_segment_book_of_words fresh parse rel (WordsEq.refl _)
  obtain ⟨count, lock, kept, filterEq, outside⟩ := words.accounting apart
  have oldCount := nonzeroDeltas_extend (S' := T) (fun _ hx => List.mem_append_left _ hx)
    (fun x hx notOld => fresh x ((List.mem_append.mp hx).resolve_left notOld) notOld)
  refine ⟨_, relOn_sload words.persistent extended, ?_⟩
  refine ⟨⟨?_, fun c hc hs => Or.inr (synced c hc hs), fun _ => ⟨kept, count⟩, ?_, ?_, ?_,
    fun k hk ha => ⟨words.persistent k, outside k hk ha⟩,
    fun k _ _ => words.persistent k,
    fun key _ h => by unfold sqrtPrice slot0; rwa [words.persistent]⟩, .kept kept⟩
  · intro c
    have hb := book_kept_deltas words.persistent kept (extendGhost S G) c
    rw [noPending c]
    simp only [noCall, pendingOf, openedAllow, Int.cast_zero, Nat.cast_zero, add_zero]
    change book T _ _ c ≤ _
    rw [hb, bookAt c]
    exact le_add_of_nonneg_right (noCreditLoss c)
  · intro unlocked locked
    exact (unlocked (lock ▸ locked)).elim
  · intro c pending
    rw [noCall] at pending
    exact (pending rfl).elim
  · rw [count, sub_self]
    change _ = ((nonzeroDeltas T _ : Int) - _) % _
    rw [filterEq, oldCount, sub_self]

end Blanc.V4.Proof
