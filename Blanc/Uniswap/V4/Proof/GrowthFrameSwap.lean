import Blanc.Uniswap.V4.Proof.SwapFromEntry
import Blanc.Uniswap.V4.Proof.GrowthFramePool
import Blanc.Uniswap.V4.Proof.SegmentFeeConfig
import Blanc.Uniswap.V4.Proof.SolvencyStepOther
import Blanc.Lift.UniswapV4.PoolManager.SwapStoresFirst
import Blanc.Lift.UniswapV4.PoolManager.SwapStoreSlots

/-!
# The growth frame of the deployed `swap`

Every segment of a finished public `swap` frame keeps the fee growth inside every range of every
listed pool, except the update segment of the frame's own pool (`growthFrameAt_swapCase`).

* Another pool: every store of the frame writes a slot of the frame's pool or an accrued fee word
  (`swap_segment_poolStoreSlot`), which misses what the growth reader reads of another pool
  (`RangeReadsKept.of_poolStores`).
* The frame's own pool, at the entry segment: when the `beforeSwap` callback is called, the entry
  segment ends at its call, on the entry's world (`beforeSwap_enabled_call`); when it is skipped,
  the frame selects no callback (`swapSkipped_beforeCall_none`, with the pool view sane by the
  segment's ghost), so the entry segment is the update segment.
* The frame's own pool, at a later segment: every later segment start other than the update
  start lies after a call made after the `beforeSwap` helper returned, and from there on every
  store precedes every call (`swapResume_storesFirst`), so the segment stores nothing.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-- **Where a finished swap resumes after its `beforeSwap` helper**, with no call before it but
the callback's: either the callback is skipped and the resumption follows the entry quietly, or
it is called at `site`, the frame's first boundary, on the entry's world, and the resumption
follows its return quietly. -/
private theorem swap_resumes {F : Frame.Run.Node} (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : calldataSelector F.start.context.calldata = selSwap)
    {b : Frame.Run.Node} {before after : List Frame.Run.Node}
    (split : Frame.Run.spine F.run = before ++ b :: after) (bb : (IsCallNode b || IsFinishNode b) = true)
    (quietB : ∀ x ∈ before, (IsCallNode x || IsFinishNode x) = false) :
    ∃ fin, SFunc.RunSpine cert fin t_064e_c236 none ∧
      (((frameKey F).hooks.toU256.and mask160W = F.start.context.caller.toU256 ∨
          (frameKey F).hooks.toU256.and 128 = 0) ∧ QuietPrefix F fin ∨
        ∃ site sp resumed, QuietPrefix F site ∧ nodeSpawn site = some sp ∧
          calldataSelector sp.child.message.context.calldata = selBeforeSwap ∧
          site.parentNext = some resumed ∧ QuietPrefix resumed fin ∧
          site.start.state.world = F.start.state.world) := by
  have bF : b ∈ Frame.Run.spine F.run := by
    rw [split]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨nd, len, off, run, cx, st, words, small, world0, _, pre⟩ := manager_swap_input frame finished sized sel bF bb
  obtain ⟨hook, feeIn, _⟩ := words.modelFields
  by_cases skipB : (frameKey F).hooks.toU256.and mask160W = F.start.context.caller.toU256 ∨
      (frameKey F).hooks.toU256.and 128 = 0
  · have offHook : let h := mask160W.and (nd.start.state.memory.wordAt 0x120)
        h.and mask160W = F.start.context.caller.toU256 ∨ h.and 128 = 0 := by
      change mask160W.and _ = _ at hook
      dsimp only
      rw [hook]
      exact skipB
    refine outerSwap_toHookStep (R := BeforeBoundary F b _) run cx st (Memory.ByteEq.refl _) world0 ?_
      pre.suffix (pre.boundary bF bb) bb
    intro call run cx st mem world pos ahead boundary
    refine beforeSwap_skipped_call (F := F) (m := b) run cx st mem world offHook ?_ pos ahead boundary
    intro fin cont _ _ _ _ atFin afterFin _
    exact ⟨fin, cont, Or.inl ⟨skipB, quietPrefix_of_firstBoundary split quietB atFin afterFin⟩⟩
  · obtain ⟨other, enabled⟩ := not_or.mp skipB
    refine outerSwap_toHookStep (R := WithQuietPrefix F (BeforeBoundary F b _)) run cx st (Memory.ByteEq.refl _)
      world0 ?_ pre pre.suffix (pre.boundary bF bb) bb
    intro hsite call ctx stack mem world walked atSite later bnd
    change hsite.start.state.stack = _ :: mask160W.and (nd.start.state.memory.wordAt 0x120) :: _ at stack
    have hook' : mask160W.and (nd.start.state.memory.wordAt 0x120) = (frameKey F).hooks.toU256 := hook
    rw [hook'] at stack
    have member : hsite ∈ Frame.Run.spine F.run :=
      atSite.subset (List.mem_of_getElem? (Blanc.Chain.spine_zero hsite.run))
    obtain ⟨_, exitEq, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F hsite).mpr member
    obtain ⟨fin, cont, _, observation⟩ := beforeSwap_enabled_call (origin := F) (F := F) (m := b) call ctx
      stack mem world (exitEq ▸ finished) other enabled frame.noStateGas words.free small feeIn words.amount walked
      atSite later bnd
    obtain ⟨site, sp, _, _, _, _, preS, spawn, _, _, _, _, selB, ⟨resumed, next, _, post⟩,
      _, _, _, _, _, _, _, siteWorld⟩ := observation
    exact ⟨fin, cont, Or.inr ⟨site, sp, resumed, preS, spawn, selB, next, post, siteWorld⟩⟩

/-- A segment start lies on its frame's spine. -/
private theorem segStartAt_mem {F n : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (h : SegStartAt F prev n) : n ∈ Frame.Run.spine F.run := by
  rcases h with ⟨-, rfl⟩ | ⟨c, -, cF, -, next⟩ | ⟨-, nF, -⟩
  · exact spine_self_mem _
  · exact mem_spine_trans cF (by
      rw [spine_of_parentNext_some next]; exact List.mem_cons_of_mem _ (spine_self_mem _))
  · exact nF

/-- A ran call is not a call that finished at entry. -/
private theorem ranCall_not_done {c : Frame.Run.Node} (ran : IsRanCall c = true) : IsDoneCall c = false :=
  (isRanCall_isCallNode ran).2

/-- A frame whose first call is `site`, spawning with the `beforeSwap` selector, selects it. -/
private theorem beforeCall_of_site {F site resumed : Frame.Run.Node} {sp : Spawn} (preS : QuietPrefix F site)
    (spawn : nodeSpawn site = some sp) (selB : calldataSelector sp.child.message.context.calldata = selBeforeSwap)
    (next : site.parentNext = some resumed) : beforeCall F selBeforeSwap = some site := by
  have siteCall : IsCallNode site = true := isCallNode_of_spawn (v := bare site) spawn
  have first : firstCallNode F = some site := by
    unfold firstCallNode
    rw [preS.findCall, spine_of_parentNext_some next, List.find?_cons_of_pos siteCall]
  simp only [beforeCall, first, spawn, selB, ite_true]

/-- The listed key on the frame's own pool is the frame's key. -/
private theorem key_eq_frameKey {F m : Frame.Run.Node} {S : List Bytes} {key : PoolKey}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (sel : calldataSelector F.start.context.calldata = selSwap) (mF : m ∈ Frame.Run.spine F.run)
    (bound : (IsCallNode m || IsFinishNode m) = true) (apart : PreApart (S ++ segPreN F m ++ constantPres))
    (listed : key.idPre ∈ S) (same : poolPre key = poolPre (frameKey F)) : key = frameKey F := by
  have ids := poolPre_id_eq same
  have hashed := managerFrame_swapKey_hashed frame finished sel mF bound
  refine poolKey_idPre_inj (apart.1 _ (List.mem_append_left _ (List.mem_append_left _ listed)) _
    (List.mem_append_left _ (List.mem_append_right _ hashed)) 0 (mem_slotOffsets (by decide)) 0
    (mem_slotOffsets (by decide)) ?_).1
  unfold hashSlot
  unfold PoolKey.id at ids
  rw [ids]

/-- **The growth frame of the deployed `swap`**: every segment of a finished public `swap` frame
but the update segment of its own pool keeps the fee growth inside every listed range. -/
theorem growthFrameAt_swapCase :
    ∀ F, managerSelectorWord F.start.context = Nat.toU256 0xf3cd914c → GrowthFrameAt F := by
  intro F selW S prev n m G frame finished _ sized start finish prior code apart fresh related key r side hnot
    hk base lo hi _ _ _ _
  have sel : calldataSelector F.start.context.calldata = selSwap :=
    (calldataSelector_eq_of_managerSelectorWord (by decide) selW).trans selSwap_eq.symm
  have nF := segStartAt_mem start
  have mF : m ∈ Frame.Run.spine F.run := mem_spine_trans nF finish.1
  have baseT : poolPre key ∈ S ++ segPreN n m := List.mem_append_left _ base
  suffices reads : RangeReadsKept (S ++ segPreN n m) (nodeWorldN n) (nodeWorldN m) key from
    reads.growth side (List.mem_append_left _ lo) (List.mem_append_left _ hi)
  by_cases same : poolPre key = poolPre (frameKey F)
  swap
  · exact .of_poolStores apart finish code baseT same fun w hw _ store =>
      swap_segment_poolStoreSlot frame finished sel nF prior w hw store
  have notUpdate : ¬ IsUpdateStart F selBeforeSwap prev n := fun upd =>
    hnot ⟨(poolPre_id_eq same).symm, Or.inl ⟨sel, upd⟩⟩
  -- A segment starting after a call made after the helper's return stores nothing.
  have late : ∀ fin, SFunc.RunSpine cert fin t_064e_c236 none → ∀ c ∈ Frame.Run.spine fin.run,
      IsCallNode c = true → n ∈ Frame.Run.spine c.run →
      RangeReadsKept (S ++ segPreN n m) (nodeWorldN n) (nodeWorldN m) key := by
    intro fin run c cFin call nC
    have quiet := swapResume_storesFirst run c cFin call
    exact (RangeWordsKept.of_stores finish code fun w hw _ store =>
      (quiet w (spine_mem_spine_trans nC (List.mem_of_mem_take hw)) store).elim).reads baseT
  obtain ⟨b, before, after, split, bb, quietB, _⟩ := firstBoundary_split mF finish.2.1
  obtain ⟨fin, run, skip | ⟨site, sp, resumed, preS, spawn, selB, next, post, siteWorld⟩⟩ :=
    swap_resumes frame finished sized sel split bb quietB
  · -- The callback is skipped: every call of the frame follows the resumption.
    obtain ⟨skipB, pre⟩ := skip
    rcases start with ⟨rfl, rfl⟩ | ⟨c, rfl, cF, ran, nx⟩ | ⟨rfl, _, done⟩
    · refine absurd ?_ notUpdate
      have keyEq := key_eq_frameKey frame finished sel mF finish.2.1 apart
        (mem_poolKeysOf_iff.mp hk).1 same
      have absent := swapSkipped_beforeCall_none frame finished sized sel mF finish.2.1 apart (fun price => by
        rw [← keyEq] at price ⊢
        exact viewSane_of_relOn (mem_poolKeysOf_iff.mp hk).1 base related price) skipB
      simp only [IsUpdateStart, absent, and_self]
    · exact late fin run c (pre.boundary cF (by rw [(isRanCall_isCallNode ran).1, Bool.true_or]))
        (isRanCall_isCallNode ran).1 (by rw [spine_of_parentNext_some nx]; exact List.mem_cons_of_mem _ (spine_self_mem _))
    · exact late fin run n (pre.boundary nF (by rw [isDoneCall_isCall done, Bool.true_or])) (isDoneCall_isCall done)
        (spine_self_mem _)
  · -- The callback is called at `site`: its call is the update's place.
    have first := beforeCall_of_site preS spawn selB next
    have siteCall : IsCallNode site = true := isCallNode_of_spawn (v := bare site) spawn
    have siteF : site ∈ Frame.Run.spine F.run := preS.suffix.subset (spine_self_mem site)
    -- A call of the frame other than `site` follows the resumption.
    have after (c : Frame.Run.Node) (cF : c ∈ Frame.Run.spine F.run) (call : IsCallNode c = true) (ne : c ≠ site) :
        c ∈ Frame.Run.spine fin.run := by
      have h := preS.boundary cF (by rw [call, Bool.true_or])
      rw [spine_of_parentNext_some next, List.mem_cons] at h
      exact post.boundary (h.resolve_left ne) (by rw [call, Bool.true_or])
    rcases start with ⟨rfl, rfl⟩ | ⟨c, rfl, cF, ran, nx⟩ | ⟨rfl, _, done⟩
    · -- The entry segment ends at the call, on the entry's world.
      have mSite := preS.boundary finish.1 finish.2.1
      have endSite : m = site := by
        by_contra ne
        rcases finish.2.2.2 site siteF mSite (fun e => ne e.symm) with q | ⟨e, _⟩
        · rw [siteCall, Bool.true_or] at q; cases q
        · rw [e, managerFrame_entry_not_call frame] at siteCall; cases siteCall
      have world : nodeWorldN m = nodeWorldN n := by rw [endSite]; exact siteWorld
      exact .of_records (fun j _ => by rw [world]) (fun t _ j _ => by rw [world])
    · by_cases atSite : c = site
      · subst atSite
        refine absurd ?_ notUpdate
        simp only [IsUpdateStart, first, ran, ite_true, true_and]
        exact nx
      · exact late fin run c (after c cF (isRanCall_isCallNode ran).1 atSite) (isRanCall_isCallNode ran).1
          (by rw [spine_of_parentNext_some nx]; exact List.mem_cons_of_mem _ (spine_self_mem _))
    · by_cases atSite : n = site
      · subst atSite
        refine absurd ?_ notUpdate
        have notRan : IsRanCall n = false := by
          cases h : IsRanCall n
          · rfl
          · rw [ranCall_not_done h] at done; cases done
        simp only [IsUpdateStart, first, notRan, Bool.false_eq_true, ite_false, and_self]
      · exact late fin run n (after n nF (isDoneCall_isCall done) atSite) (isDoneCall_isCall done)
          (spine_self_mem _)

end Blanc.V4.Proof
