import Blanc.Uniswap.V4.Proof.SegmentSyncDeployed
import Blanc.Uniswap.V4.Proof.SegmentQuietAccounting
import Blanc.Uniswap.V4.Proof.SegmentStart
import Blanc.Chain.DoneCallFacts
import Blanc.Lift.UniswapV4.PoolManager.UnlockEntry

/-! Accounting for the two sides of the public unlock callback. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift Blanc.Lift.UniswapV4.PoolManager

/-- The two unlock segments can change only the transient lock word. -/
private structure UnlockWords (w w' : World) : Prop where
  persistent : ∀ k, sload manager w' k = sload manager w k
  other : ∀ k < 2^256, k ≠ unlockedSlot → tload manager w' k = tload manager w k

private theorem unlock_words_segment {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {S : List Bytes} {G : Ghost} (words : UnlockWords (nodeWorldN n) (nodeWorldN m))
    (apart : PreApart (S ++ segPreN n m ++ constantPres))
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n)) (rel : RelOn S (nodeWorldN n) G)
    (lock : Locked F.start.state.world)
    (relock : Unlocked (nodeWorldN n) → Locked (nodeWorldN m) → deltaCount (nodeWorldN n) = 0)
    (start : ∀ c, pendingOf c F.start.context (startSpawnN prev) = 0)
    (pending : ∀ c, pendingOf c F.start.context (nodeSpawn m) = 0)
    (allowance : ∀ c, openedAllow c F.start.context (nodeSpawn m) = 0) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S prev n m G G' := by
  let T := S ++ segPreN n m
  have count : deltaCount (nodeWorldN m) = deltaCount (nodeWorldN n) :=
    words.other _ (hashSlot_lt _ _) (by decide +kernel)
  have sync : syncedCurrency (nodeWorldN m) = syncedCurrency (nodeWorldN n) :=
    congrArg wordAddr (words.other syncedCurrencySlot (hashSlot_lt _ _) (by decide +kernel))
  have reserve : syncedReserve (nodeWorldN m) = syncedReserve (nodeWorldN n) :=
    words.other _ (hashSlot_lt _ _) (by decide +kernel)
  have kept (x : Bytes) (hx : x ∈ deltaPresOf T) :
      tload manager (nodeWorldN m) (hashSlot x 0) = tload manager (nodeWorldN n) (hashSlot x 0) := by
    obtain ⟨mem, _, shape⟩ := mem_deltaPresOf_iff.mp hx
    rw [← shape] at mem ⊢
    exact words.other _ (hashSlot_lt _ _) (clear_delta_ne_const apart mem (mem_constantPres_of_name _ (by decide)))
  obtain ⟨extended, bookAt⟩ := extend_segment_book_of_words fresh parse rel (WordsEq.refl _)
  have filters : nonzeroDeltas T (nodeWorldN m) = nonzeroDeltas T (nodeWorldN n) :=
    congrArg List.length (List.filter_congr fun x hx => by rw [kept x hx])
  have oldCount := nonzeroDeltas_extend (S' := T) (fun _ hx => List.mem_append_left _ hx)
    (fun x hx notOld => fresh x ((List.mem_append.mp hx).resolve_left notOld) notOld)
  refine ⟨_, relOn_sload words.persistent extended, ?_⟩
  refine ⟨?_, fun c _ e => Or.inl ⟨sync.symm.trans e, reserve⟩, fun _ => ⟨kept, count⟩,
    fun hu hl => ⟨lock, relock hu hl, kept⟩, fun c h => (h (pending c)).elim, ?_, ?_,
    fun k _ _ => words.persistent k⟩
  · intro c
    have hb := book_kept_deltas words.persistent kept (extendGhost S G) c
    rw [pending c, allowance c, start c]
    simp only [Int.cast_zero, Nat.cast_zero, add_zero]
    change book T _ _ c ≤ _
    rw [hb, bookAt c]
    exact le_add_of_nonneg_right (creditStatic_nonneg_of_synced sync c)
  · rw [count, sub_self]
    change _ = ((nonzeroDeltas T _ : Int) - _) % _
    rw [filters, oldCount, sub_self]
  · intro k hk unattributed
    refine ⟨words.persistent k, words.other k hk (fun eq => unattributed (Or.inr ?_))⟩
    exact ⟨_, List.mem_append_right _ (mem_constantPres_of_name "Unlocked" (by decide)), _, mem_slotOffsets_sub_one, eq⟩

private theorem unlock_call_charges {ctx : CallContext} {sp : Spawn} (runs : RunsAs manager ctx = true)
    (kind : sp.child.message.kind = .call) (value : sp.child.message.context.value = 0)
    (sel : calldataSelector sp.child.message.context.calldata = 0x91dd7346) :
    (∀ c, pendingOf c ctx (some sp) = 0) ∧ ∀ c, openedAllow c ctx (some sp) = 0 := by
  have noSwap : (0x91dd7346 : Nat) ≠ selAfterSwap := by decide +kernel
  have noLiq : ¬ ((0x91dd7346 : Nat) = selAfterAdd ∨ 0x91dd7346 = selAfterRemove) := by decide +kernel
  have noTransfer : (0x91dd7346 : Nat) ≠ selTransfer := by decide +kernel
  refine ⟨fun c => ?_, fun c => ?_⟩
  · simp only [pendingOf, pendingAmount, runs, Bool.true_eq_false, ↓reduceIte, sel,
      ite_eq_right noSwap, ite_eq_right noLiq]
  · by_cases native : c = 0
    · simp only [openedAllow, native, ↓reduceIte, value, U256.toNat_zero, ite_self]
    · simp only [openedAllow, native, ↓reduceIte, transferAmount?, kind, sel, noTransfer,
        and_false, Option.getD_none]

end Blanc.V4.Proof
