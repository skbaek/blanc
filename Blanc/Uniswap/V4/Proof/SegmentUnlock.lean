import Blanc.Uniswap.V4.Proof.SegmentSyncDeployed
import Blanc.Uniswap.V4.Proof.SegmentQuietAccounting
import Blanc.Uniswap.V4.Proof.SegmentStart
import Blanc.Chain.DoneCallFacts
import Blanc.Lift.UniswapV4.PoolManager.UnlockEntry
import Blanc.Uniswap.V4.Proof.GrowthFrameWords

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
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SessionEffect F S prev n m G G' := by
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
  refine ⟨⟨?_, fun c _ e => Or.inl ⟨sync.symm.trans e, reserve⟩, fun _ => ⟨kept, count⟩,
    fun hu hl => ⟨lock, relock hu hl, kept⟩, fun c h => (h (pending c)).elim, ?_, ?_,
    fun k _ _ => words.persistent k,
    fun key _ h => by unfold sqrtPrice slot0; rwa [words.persistent]⟩, .kept kept⟩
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

private theorem toU256_ne_unlockedSlot {k : Nat} (hk : k < 2^256) (ne : k ≠ unlockedSlot) :
    k.toU256 ≠ unlockedSlotU256 := by
  intro eq
  apply ne
  have slots := congrArg U256.toNat (eq.trans unlockedSlotU256_eq)
  rwa [U256.toNat_toU256_of_lt hk, U256.toNat_toU256_of_lt
    (by unfold unlockedSlot stringSlot; exact Nat.mod_lt _ (by decide))] at slots

private theorem unlockWords_of_raised {ctx : CallContext} {W W' : World} (mgr : ctx.recipient = manager)
    (raised : UnlockRaised ctx W W') : UnlockWords W W' := by
  refine ⟨fun k => by unfold sload; rw [raised.persistent], fun k hk ne => ?_⟩
  unfold tload
  rw [← mgr, raised.otherKey _ (toU256_ne_unlockedSlot hk ne)]

private theorem locked_of_get {w : World} (h : (w.transientStorage.getD manager .empty).get unlockedSlotU256 = 0) :
    Locked w := by
  unfold Locked tload
  rw [← unlockedSlotU256_eq, h]
  rfl

/-- The segment that resumes after the callback (directly, or through a callback that finished at
entry) found the count zero and only lowered the lock. -/
private theorem unlock_after_words {n resumed m : Frame.Run.Node}
    (keep : WordsEq (nodeWorldN n) (nodeWorldN resumed))
    (mgr : resumed.start.context.recipient = manager) (words : UnlockReturnWords resumed m) :
    UnlockWords (nodeWorldN n) (nodeWorldN m) ∧ deltaCount (nodeWorldN n) = 0 := by
  dsimp only [UnlockReturnWords] at words
  rw [mgr] at words
  obtain ⟨count, persistent, _, other, _⟩ := words
  refine ⟨⟨fun k => ?_, fun k hk ne => ?_⟩, ?_⟩
  · refine Eq.trans ?_ (keep.1 k)
    unfold sload nodeWorldN
    rw [persistent]
  · refine Eq.trans ?_ (keep.2 k)
    unfold tload nodeWorldN
    rw [other _ (toU256_ne_unlockedSlot hk ne)]
  · rw [deltaCount, ← keep.2 countSlot]
    unfold tload nodeWorldN
    rw [← countSlotU256_eq, count]
    rfl

/-- The two segments of the deployed manager's public `unlock`: the entry segment raises the lock
and calls back, and the segment after the callback finds the count zero and relocks, whether the
callback ran code or finished at entry. Neither writes persistent storage. -/
private theorem unlock_segment_words {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (sel : managerSelectorWord F.start.context = Nat.toU256 0x48c89491) (frame : ManagerFrame F)
    (fin : Frame.rawFinished F.exit = true) (sized : FrameSized F) (start : SegStartDone F prev n)
    (finish : SegEndN n m) (code : ((nodeWorldN n).state.get manager).code.size ≠ 0) :
    Locked F.start.state.world ∧ UnlockWords (nodeWorldN n) (nodeWorldN m) ∧
      (Unlocked (nodeWorldN n) → Locked (nodeWorldN m) → deltaCount (nodeWorldN n) = 0) ∧
      (∀ c, pendingOf c F.start.context (startSpawnN prev) = 0) ∧
      (∀ c, pendingOf c F.start.context (nodeSpawn m) = 0) ∧
      ∀ c, openedAllow c F.start.context (nodeSpawn m) = 0 := by
  obtain ⟨out, sf, raw⟩ := rawFinished_form fin
  obtain ⟨_, lock0, site, sp, resumed, pre, spawn, kind, _, _, value, cdSel, _, raised, next, resume, _⟩ :=
    manager_unlock_callback frame fin sized sel
  have mgr : F.start.context.recipient = manager := eq_of_beq frame.runsAs
  have lock : Locked F.start.state.world := locked_of_get (mgr ▸ lock0)
  obtain ⟨pendingSp, allowSp⟩ := unlock_call_charges frame.runsAs kind value cdSel
  have called : IsCallNode site = true := isCallNode_of_spawn (v := bare site) spawn
  obtain ⟨P, splitF, quietP⟩ := pre
  have siteMem : site ∈ Frame.Run.spine F.run := by
    rw [← splitF]
    exact List.mem_append_right _ (List.mem_of_getElem? (Blanc.Chain.spine_zero site.run))
  have resumedMem : resumed ∈ Frame.Run.spine F.run := by
    rw [← splitF, spine_of_parentNext_some next]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_of_getElem? (Blanc.Chain.spine_zero resumed.run)))
  have tailQuiet := unlock_resume_no_call resume
  have resumedOk : resumed.exit = .ok (.finished out sf) := by
    obtain ⟨_, exitEq, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F resumed).mpr resumedMem
    exact exitEq.trans raw
  have resumedMgr : resumed.start.context.recipient = manager := by
    rw [Blanc.Chain.spine_context F.run resumed resumedMem]
    exact mgr
  have only : ∀ c ∈ Frame.Run.spine F.run, IsCallNode c = true → c = site := by
    intro c hc call
    rw [← splitF, List.mem_append, spine_of_parentNext_some next, List.mem_cons] at hc
    rcases hc with inP | rfl | inTail
    · have q := quietP c inP
      rw [call, Bool.true_or] at q
      cases q
    · rfl
    · rw [(tailQuiet c inTail).1] at call
      cases call
  -- After the callback the segment ends at the frame's finish.
  have after (inTail : m ∈ Frame.Run.spine resumed.run) :
      UnlockReturnWords resumed m ∧ nodeSpawn m = none := by
    have noCall := (tailQuiet m inTail).1
    have finFlag : IsFinishNode m = true := by
      have bound := finish.2.1
      rwa [noCall, Bool.false_or] at bound
    refine ⟨unlock_after_callback_words resume resumedOk inTail finFlag, ?_⟩
    unfold nodeSpawn spawnOf bare
    unfold IsCallNode at noCall
    cases hh : m.head <;> first | rfl | (rw [hh] at noCall; cases noCall)
  rcases segStartDone_of_one_call only start with ⟨rfl, rfl⟩ | ⟨rfl, _, nextN⟩ | ⟨rfl, rfl, done⟩
  · -- The entry segment raises the lock and ends at the callback.
    have endSite : m = site := by
      by_contra ne
      rcases finish.2.2.2 site siteMem (QuietPrefix.boundary ⟨P, splitF, quietP⟩ finish.1 finish.2.1)
        (Ne.symm ne) with quiet | ⟨eq, _⟩
      · rw [called, Bool.true_or] at quiet
        cases quiet
      · rw [eq, managerFrame_entry_not_call frame] at called
        cases called
    subst m
    exact ⟨lock, unlockWords_of_raised mgr raised, fun hu _ => (hu lock).elim, fun _ => rfl,
      fun c => by rw [spawn]; exact pendingSp c, fun c => by rw [spawn]; exact allowSp c⟩
  · -- The callback ran code: the segment starts at the resumption.
    obtain rfl : n = resumed := Option.some.inj (nextN.symm.trans next)
    obtain ⟨words, noSpawn⟩ := after finish.1
    obtain ⟨kept, zero⟩ := unlock_after_words (WordsEq.refl _) resumedMgr words
    exact ⟨lock, kept, fun _ _ => zero,
      fun c => by change pendingOf c _ (nodeSpawn site) = 0; rw [spawn]; exact pendingSp c,
      fun c => by rw [noSpawn]; rfl, fun c => by rw [noSpawn]; rfl⟩
  · -- The callback finished at entry: the segment starts at the call itself.
    have inTail : m ∈ Frame.Run.spine resumed.run := by
      have hm := finish.1
      rw [spine_of_parentNext_some next, List.mem_cons] at hm
      exact hm.resolve_left (fun eq => by
        have flag := finish.2.2.1 eq
        rw [eq, done] at flag
        cases flag)
    obtain ⟨words, noSpawn⟩ := after inTail
    have kept := parentNext_done_keeps done next (protected_of_code code)
    have keep : WordsEq (nodeWorldN n) (nodeWorldN resumed) := by
      refine ⟨fun k => ?_, fun k => ?_⟩
      · unfold sload nodeWorldN
        rw [kept.storage]
      · unfold tload nodeWorldN
        rw [kept.transient]
    obtain ⟨kept, zero⟩ := unlock_after_words keep resumedMgr words
    exact ⟨lock, kept, fun _ _ => zero,
      fun c => by change pendingOf c _ (nodeSpawn n) = 0; rw [spawn]; exact pendingSp c,
      fun c => by rw [noSpawn]; rfl, fun c => by rw [noSpawn]; rfl⟩

/-- Every segment of the deployed manager's public `unlock` obeys the accounting rule. -/
theorem segmentRulesAt_unlock {F : Frame.Run.Node}
    (sel : managerSelectorWord F.start.context = Nat.toU256 0x48c89491) : SessionRulesAt F := by
  intro S prev n m G frame fin _ sized start finish _ _ _ _ _ code apart fresh parse related
  obtain ⟨lock, words, relock, startSp, pending, allowance⟩ :=
    unlock_segment_words sel frame fin sized start finish code
  exact unlock_words_segment words apart fresh parse related lock relock startSp pending allowance

/-- The public `unlock` writes no persistent word, so it keeps the growth inside every range. -/
theorem growthFrameAt_unlockCase :
    ∀ F : Frame.Run.Node, managerSelectorWord F.start.context = Nat.toU256 0x48c89491 → GrowthFrameAt F :=
  fun _ sel => growthFrameAt_of_words fun _ _ _ _ frame fin sized start finish code _ =>
    .of_sload (unlock_segment_words sel frame fin sized start finish code).2.1.persistent

end Blanc.V4.Proof
