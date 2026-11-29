import Blanc.Uniswap.V4.Proof.F7SkipBefore
import Blanc.Uniswap.V4.Proof.SwapEndpoint

/-!
# F7's core for a frame that skips the before hook

`f7Core_skipBefore`: under `F7Statement`'s premises, a frame that skips the before hook satisfies
`F7Core` for its update segment's end, and on the path with no after hook its caller's posting is
the delta it returns (conjunct 3).

The update node is the node after the entry, in the entry's world (`liquidity_skip_update`). The
segment's join refines the model step (`modifyLiquidity_join_step`), read at the world by
`liquidityJoin_readers`. After the join either no after hook runs (`afterSkip_finish`: the segment
ends at the frame's `RETURN`, the tail posts nothing to the hook and only transient words move), or
the after hook is called (`afterHook_call`: the segment ends at the call, in the join's world, and
the tail after it posts the hook's and the caller's halves, which add up to the joined delta).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-- A word below `2^127` reads as its number. -/
theorem small_toInt {a : U256} (h : a.toNat < 2 ^ 127) : a.toInt = a.toNat := by
  unfold U256.toInt
  split <;> omega

/-- A word below `2^127` is an `int128`. -/
theorem small_inI {a : U256} (h : a.toNat < 2 ^ 127) : Blanc.CL.InI 128 a.toInt := by
  rw [small_toInt h]
  unfold Blanc.CL.InI
  norm_num only
  omega

/-- A test only calls pass, which a quiet prefix's end passes, finds that end. -/
theorem find_at_quiet_end {a b : Frame.Run.Node} {q : Frame.Run.Node → Bool} (h : QuietPrefix a b)
    (onlyCalls : ∀ x, q x = true → (IsCallNode x || IsFinishNode x) = true) (hb : q b = true) :
    (Frame.Run.spine a.run).find? q = some b := by
  rw [h.find_of_call onlyCalls]
  obtain ⟨t, ht⟩ := spine_cons_self b
  rw [ht]
  exact List.find?_cons_of_pos hb

/-- A test only calls pass finds nothing across a quiet prefix to a last node it fails. -/
theorem find_none_of_quiet_end {a b : Frame.Run.Node} {q : Frame.Run.Node → Bool} (h : QuietPrefix a b)
    (alone : Frame.Run.spine b.run = [b])
    (onlyCalls : ∀ x, q x = true → (IsCallNode x || IsFinishNode x) = true) (hb : q b = false) :
    (Frame.Run.spine a.run).find? q = none := by
  rw [h.find_of_call onlyCalls, alone, List.find?_cons_of_neg (by rw [hb]; decide), List.find?_nil]

/-- The after-callback test passes only calls. -/
theorem afterCallTest_call (F x : Frame.Run.Node)
    (h : (IsCallNode x && match nodeSpawn x with
      | some s => decide (calldataSelector s.child.message.context.calldata = liquidityAfterSel F)
      | none => false) = true) : (IsCallNode x || IsFinishNode x) = true := by
  rw [((Bool.and_eq_true _ _).mp h).1, Bool.true_or]

/-- **F7's core for a frame that skips the before hook**, and conjunct 3 when no after hook runs. -/
theorem f7Core_skipBefore {F : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    {n m last : Frame.Run.Node} {G : Ghost}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (skip : (frameKey F).hooks = F.start.context.caller ∨
      (UniswapV4.PoolManager.calldataWord F.start.context.calldata 132).and
        (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) = 0)
    (start : IsUpdateStart F (liquidityBeforeSel F) prev n) (finish : SegEndN n m) (final : finalNode F = some last)
    (prior : PriorFrameHashes F n S) (keepPrice : PriorKeepsPrice F n S)
    (apart : PreApart (S ++ segPreN n last ++ f7Cells F ++ constantPres))
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n)) (rel : RelOn S (nodeWorldN n) G) :
    F7Core F m ∧ (liquidityAfterCall F = none → (∀ i, callerPosted F i = liquidityReturned F 0 i) ∧
      ∀ u, liquidityUpdateNode F = some u → ∀ i,
        liquidityReturned F 1 i = (fees (nodeWorldN u) (sideCurrency (frameKey F) i) (liquidityPos F) : Int)) := by
  obtain ⟨-, hn, updateEq, entryWorld⟩ := liquidity_skip_update frame finished sized sel skip start
  subst n
  have member : m ∈ Frame.Run.spine F.run := finish.1
  have bound := finish.2.1
  obtain ⟨u, hu⟩ : ∃ u, F.parentNext = some u := by
    cases h : F.parentNext with
    | none =>
      exfalso
      rw [spine_of_parentNext_none h, List.mem_singleton] at member
      rw [member, managerFrame_entry_not_call frame, managerFrame_entry_not_finish frame] at bound
      cases bound
    | some u => exact ⟨u, rfl⟩
  have wuF : nodeWorldN u = nodeWorldN F := entryWorld u hu
  have updU : liquidityUpdateNode F = some u := updateEq.trans hu
  have recipient : F.start.context.recipient = manager := eq_of_beq frame.runsAs
  have hcode : F.start.context.code = code := frame.code.trans code_eq_managerCode.symm
  obtain ⟨addr, idSeen, baseSeen, price, -⟩ := manager_modifyLiquidity_before frame finished sized sel member bound
  obtain ⟨ne, nf, nj, off, len, liq, c0, c1, x, y, z, pd, Wf, Wc, J⟩ :=
    manager_modifyLiquidity_join frame finished sized sel member bound skip
  have ahead : m ∈ Frame.Run.spine nj.run := J.path.boundary member bound
  have njF : nj ∈ Frame.Run.spine F.run := J.path.suffix.subset (spine_self_mem nj)
  have JB := J.toB (manager_modifyLiquidity_body frame finished sized sel member bound J.skip)
  have lastM : last ∈ Frame.Run.spine m.run := last_mem_of_final member final
  have apartM : PreApart (S ++ segPreN F m ++ constantPres) := preApart_sub apart (by
    intro b hb
    rcases List.mem_append.mp hb with left | const
    · rcases List.mem_append.mp left with old | seen
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ old))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (segPreN_subset_end lastM seen)))
    · exact List.mem_append_right _ const)
  obtain ⟨transient, stepAll⟩ := modifyLiquidity_join_step F F ne nf nj 0x1c0 _ off len liq c0 c1 x y z pd Wf Wc
    frame finished sized sel rfl (Or.inl rfl) JB
  obtain ⟨G1, rel1, -, -, price1, s, s', I, R, stepM, -, R', -, base, lowSeen, upSeen, posSeen, keySeen, ck, paid⟩ :=
    stepAll S m G finish ahead prior keepPrice apartM fresh parse rel
  have listed : frameKey F ∈ poolKeysOf (S ++ segPreN F m) :=
    mem_poolKeysOf_iff.mpr ⟨List.mem_append_right _ idSeen, List.mem_append_right _ baseSeen⟩
  obtain ⟨-, -, ord⟩ := RelOn.frameKey_initialized (F := F) rel1 (fun base nz => price1 _ base nz) price listed
  have distinct : (frameKey F).currency0 ≠ (frameKey F).currency1 := fun same => by
    rw [same] at ord
    exact lt_irrefl _ ord
  obtain ⟨r1, r2, r6, r7, r4⟩ := liquidityJoin_readers I R stepM R' base lowSeen upSeen posSeen keySeen ck distinct
  obtain ⟨cast0, cast1⟩ := JB.casts ahead bound
  have joinPart (i : Fin 2) : balanceDeltaPart (liquidityJoinDelta pd c0 c1).toNat i =
      if i = 0 then (liquiditySum0 pd c0 c1).toInt else (liquiditySum1 pd c0 c1).toInt := by
    by_cases h : i = 0
    · subst h
      rw [ite_eq_left rfl, ← deltaHigh_toInt]
      exact feesDeltaWord_high _ (Blanc.CL.toInt128_some cast0).2
    · have h1 : i = 1 := by omega
      subst h1
      rw [ite_eq_right h, ← deltaLow_toInt]
      exact feesDeltaWord_low _ (Blanc.CL.toInt128_some cast1).2
  obtain ⟨cur0, cur1⟩ := J.currencies
  obtain ⟨hookWord, deltaWord⟩ := J.words
  let Mf := nf.start.state.memory
  have hookAddr : (Mf.wordAt 0x120).toAddress = (frameKey F).hooks := by rw [hookWord]; exact addr
  -- the listed read cells
  have cells (b : Bytes) (hb : b ∈ f7Cells F) : b ∈ S ++ segPreN F last ++ f7Cells F := List.mem_append_right _ hb
  have callerCell (i : Fin 2) : deltaPre F.start.context.caller (sideCurrency (frameKey F) i) ∈
      S ++ segPreN F last ++ f7Cells F := by
    apply cells
    unfold f7Cells sideCurrency
    by_cases h : i = 0
    · rw [ite_eq_left h]; exact List.mem_cons_self
    · rw [ite_eq_right h]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have hookCell (i : Fin 2) : deltaPre (frameKey F).hooks (sideCurrency (frameKey F) i) ∈
      S ++ segPreN F last ++ f7Cells F := by
    apply cells
    unfold f7Cells sideCurrency
    by_cases h : i = 0
    · rw [ite_eq_left h]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · rw [ite_eq_right h]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have callerCell0 := callerCell 0
  have callerCell1 := callerCell 1
  have hookCell0 := hookCell 0
  have hookCell1 := hookCell 1
  unfold sideCurrency at callerCell0 callerCell1 hookCell0 hookCell1
  rw [ite_eq_left rfl] at callerCell0 hookCell0
  rw [ite_eq_right (by decide)] at callerCell1 hookCell1
  rw [← cur0] at callerCell0 hookCell0
  rw [← cur1] at callerCell1 hookCell1
  -- the common conclusion, from the path's updated node, postings and world
  have common (updM : liquidityUpdatedNode F = some m)
      (persistent : ∀ k, sload manager (nodeWorldN m) k = sload manager (nodeWorldN nj) k)
      (shares : ∀ i, callerPosted F i + hookPosted F i = balanceDeltaPart (liquidityJoinDelta pd c0 c1).toNat i)
      (noAdjust : ¬ hookMayAdjust F → ∀ i, hookPosted F i = 0)
      (adjust : hookMayAdjust F → ∀ i, hookPosted F i = hookReturned F i) : F7Core F m := by
    refine ⟨u, updU, updM, fun i => ?_⟩
    have same := fun j => readers_of_sload persistent (frameKey F) (liquidityPos F) j
      (liquidityPos F).lo.val (liquidityPos F).hi.val
    dsimp only
    rw [wuF, (same i).1]
    refine ⟨r1, ?_, fun h => noAdjust h i, fun h => adjust h i, fun all => ?_, fun pos => ?_, fun _ => rfl⟩
    · rw [shares i, joinPart i]
      exact r2 i
    · rw [shares i, joinPart i]
      exact r6 all i
    · rw [(same i).2.1, (same i).2.2]
      exact r7 pos i
  by_cases called : F.start.context.caller.toU256 ≠ (Mf.wordAt 0x120).and mask160W ∧
      ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) ≠ 0
  · -- the after hook is called: the segment ends at the call
    obtain ⟨site, sp, out, hookDelta, callerDelta, resumed, last', toSite, atWorld, spawn, -, -, -, -, packet,
        nextSite, result, tail, ret, posted, zero, reply, sum, -, -, which⟩ :=
      J.afterHook_call finished ahead bound frame.noStateGas called
    have siteCall := (callNode_resumed_kind spawn nextSite).1
    have siteF : site ∈ Frame.Run.spine F.run := mem_spine_trans njF (toSite.suffix.subset (spine_self_mem site))
    have atSite : m = site := by
      rcases which with here | atLast
      · exact here
      · exfalso
        subst atLast
        have lastInSite : m ∈ Frame.Run.spine site.run := by
          rw [spine_of_parentNext_some nextSite]
          exact List.mem_cons_of_mem _ (tail.suffix.subset (spine_self_mem m))
        have differ : site ≠ m := fun same => runSpine_last_parentNext ret (same ▸ nextSite)
        rcases finish.2.2.2 site siteF lastInSite differ with quiet | ⟨entry, _⟩
        · rw [siteCall, Bool.true_or] at quiet
          cases quiet
        · rw [entry, managerFrame_entry_not_call frame] at siteCall
          cases siteCall
    subst atSite
    have resumedF : resumed ∈ Frame.Run.spine F.run := mem_spine_trans member (by
      rw [spine_of_parentNext_some nextSite]
      exact List.mem_cons_of_mem _ (spine_self_mem resumed))
    have lastF : last' ∈ Frame.Run.spine F.run := mem_spine_trans resumedF (tail.suffix.subset (spine_self_mem last'))
    have lastEq : last = last' := Option.some.inj (final.symm.trans (finalNode_of_last lastF (spine_of_runSpine_last ret)))
    subst lastEq
    have afterSome : liquidityAfterCall F = some m := by
      unfold liquidityAfterCall
      refine find_at_quiet_end (J.path.trans toSite) (afterCallTest_call F) ?_
      rw [siteCall, spawn, Bool.true_and, decide_eq_true_iff, packet.selector, deltaWord]
      rfl
    have startHook : hookPostStart F = some resumed := by
      unfold hookPostStart
      rw [afterSome]
      exact nextSite
    have hh := hookPosted_tail posted resumedF hcode recipient hookAddr cur0 cur1 distinct apart
      (fun _ => hookCell0) (fun _ => hookCell1) hookCell startHook (fun _ => rfl)
    obtain ⟨-, -, hc⟩ := callerPosted_tail posted resumedF hcode recipient final cur0 cur1 distinct apart
      (fun _ => callerCell0) (fun _ => callerCell1) callerCell
    have bitIff (k : Nat) (hk : k < 160) : hookHas (frameKey F).hooks k = true ↔
        ((Mf.wordAt 0x120).and mask160W).and (Nat.toU256 (2 ^ k)) ≠ 0 := by
      rw [← hookAddr, ← and_mask160W_toAddress]
      exact hookHas_toAddress_iff _ hk
    have afterFlag : liquidityAfterFlag (Mf.wordAt 0x180) =
        Nat.toU256 (2 ^ (if 0 < liquidityAsked F then 10 else 8)) := by
      rw [deltaWord, liquidityAfterFlag_eq]
      rfl
    have returnFlag : liquidityReturnFlag (Mf.wordAt 0x180) =
        Nat.toU256 (2 ^ (if 0 < liquidityAsked F then 1 else 0)) := by
      rw [deltaWord, liquidityReturnFlag_eq]
      rfl
    have callerNe : F.start.context.caller ≠ (frameKey F).hooks := fun same => called.1 (by
      rw [same, ← hookAddr, and_mask160W_eq])
    have afterBit : hookHas (frameKey F).hooks (if 0 < liquidityAsked F then 10 else 8) = true :=
      (bitIff _ (by split <;> decide)).mpr (by rw [← afterFlag]; exact called.2)
    refine ⟨common ?_ (fun k => by rw [show nodeWorldN m = nodeWorldN nj from atWorld]) (fun i => ?_)
      (fun na i => ?_) (fun ha i => ?_), fun none => by rw [afterSome] at none; cases none⟩
    · unfold liquidityUpdatedNode
      rw [updU]
      exact firstBoundary_of_quiet frame hu (J.path.trans toSite) bound
    · rw [hc i, hh i, add_comm]
      exact sum i
    · by_cases fr : ((Mf.wordAt 0x120).and mask160W).and (liquidityReturnFlag (Mf.wordAt 0x180)) = 0
      · rw [hh i, zero fr, balanceDeltaPart_zero]
      · exact absurd ⟨callerNe, afterBit, (bitIff _ (by split <;> decide)).mpr (by rw [← returnFlag]; exact fr)⟩ na
    · have fr : ((Mf.wordAt 0x120).and mask160W).and (liquidityReturnFlag (Mf.wordAt 0x180)) ≠ 0 := by
        rw [returnFlag]
        exact (bitIff _ (by split <;> decide)).mp ha.2.2
      obtain ⟨-, word⟩ := reply fr
      obtain ⟨g, meter, sub, trail, hr⟩ := result
      rw [hh i]
      unfold hookReturned
      rw [afterSome, Option.bind_some, spawn]
      dsimp only
      rw [hr]
      dsimp only [replyBytes?]
      rw [word]
  · -- no after hook: the segment ends at the frame's `RETURN`
    have skipAfter : F.start.context.caller.toU256 = (Mf.wordAt 0x120).and mask160W ∨
        ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) = 0 := by
      by_cases same : F.start.context.caller.toU256 = (Mf.wordAt 0x120).and mask160W
      · exact Or.inl same
      · exact Or.inr (by by_contra flag; exact called ⟨same, flag⟩)
    obtain ⟨first, toFirst, toM, ret, posted, -, -⟩ := J.afterSkip_finish finished ahead bound skipAfter
    have lastEq : last = m := Option.some.inj (final.symm.trans (finalNode_of_last member (spine_of_runSpine_last ret)))
    subst lastEq
    have firstF : first ∈ Frame.Run.spine F.run := mem_spine_trans njF (toFirst.suffix.subset (spine_self_mem first))
    obtain ⟨chain, -⟩ := LiquidityPosted.postings posted recipient firstF bound apartM
    have afterNone : liquidityAfterCall F = none := by
      unfold liquidityAfterCall
      refine find_none_of_quiet_end (J.path.trans toM) (spine_of_runSpine_last ret) (afterCallTest_call F) ?_
      rw [runSpine_last_isCallNode ret, Bool.false_and]
    have startHook : hookPostStart F = some u := by
      unfold hookPostStart
      rw [afterNone]
      exact updU
    have hh := hookPosted_tail posted firstF hcode recipient hookAddr cur0 cur1 distinct apart
      (fun _ => hookCell0) (fun _ => hookCell1) hookCell startHook (fun _ => by
        rw [wuF]
        show delta (nodeWorldN F) _ _ = delta (nodeWorldN nj) _ _
        unfold delta
        rw [transient])
    have zeroPosted (i : Fin 2) : hookPosted F i = 0 := by rw [hh i, balanceDeltaPart_zero]
    obtain ⟨-, -, hc⟩ := callerPosted_tail posted firstF hcode recipient final cur0 cur1 distinct apart
      (fun _ => callerCell0) (fun _ => callerCell1) callerCell
    have feesPart (i : Fin 2) : balanceDeltaPart (feesDeltaWord c0 c1).toNat i =
        ((if i = 0 then c0 else c1).toNat : Int) := by
      have owed := J.fees
      dsimp only at owed
      obtain ⟨-, -, small0, small1, -⟩ := owed
      by_cases h : i = 0
      · subst h
        rw [ite_eq_left rfl, ← deltaHigh_toInt, ← small_toInt small0]
        exact feesDeltaWord_high _ (small_inI small0)
      · have h1 : i = 1 := by omega
        subst h1
        rw [ite_eq_right h, ← deltaLow_toInt, ← small_toInt small1]
        exact feesDeltaWord_low _ (small_inI small1)
    refine ⟨common ?_ (fun k => chain.sload k) (fun i => ?_) (fun _ i => zeroPosted i) (fun _ i => ?_),
      fun _ => ⟨fun i => (hc i).trans (liquidityReturned_tail posted trivial finished final i).1.symm,
        fun u' hu' i => ?_⟩⟩
    · unfold liquidityUpdatedNode
      rw [updU]
      exact firstBoundary_of_quiet frame hu (J.path.trans toM) bound
    · rw [hc i, zeroPosted i, add_zero]
    · rw [zeroPosted i]
      unfold hookReturned
      rw [afterNone]
      rfl
    · cases Option.some.inj (hu'.symm.trans updU)
      rw [(liquidityReturned_tail posted trivial finished final i).2, feesPart i, paid i, wuF]
      exact congrArg Nat.cast (r4 i).symm

end Blanc.V4.Proof
