import Blanc.Uniswap.V4.Proof.F7Assembly
import Blanc.Uniswap.V4.Proof.ModifyLiquidityGross
import Blanc.Uniswap.V4.Proof.GrowthFrameModify
import Blanc.Uniswap.V4.Proof.FeeAccrualFacts
import Blanc.Uniswap.V4.Headline.FeesOwed
import Blanc.Lift.UniswapV4.PoolManager.LayoutBridgeSlices
import Blanc.Lift.UniswapV4.PoolManager.FeeSwapKeyFacts

/-!
# Helpers for the native Uniswap v4 fees-owed proof

* `modifyLiquidity_feesOwed`: F7 clauses 1 (liquidity change), 4 (second returned word = fees owed)
  and 7 (snapshot reset when holding liquidity after) together with `out.length = 64` and post-join
  store quietness (`SpineSStoreP m (fun _ => False)`), using only
  `PreApart (S ++ segPreN n m ++ constantPres)` without `f7Cells F`.
* `manager_modifyLiquidity_readPre_mem_frameHashes`: every preimage in `(liquidityPos F).readPre`
  lies in `frameHashes F`.
* `swapRefines_listed` and `swap_segment_listed`: mirror `swapRefines` and `swap_segment` while
  retaining `SwapCoreListed` from `swapAfterBeforeHook_return`.
* Small bridges between the call-view definitions in `Headline/FeesOwed.lean` and the bytecode-level
  readers (`positionNamed_eq_liquidityPos`, `liquidityAsked_eq`, `beforeSelOf_eq`,
  `settle_call_output`, `feesOwed_eq_fees`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-! ## 1. `modifyLiquidity` fees-owed core without `f7Cells` -/

/-- Fees-owed consequences of a `modifyLiquidity` update segment `R … m` from a delta join:
clauses 1, 4, 7, reply length 64, and store-quietness from `m` onward, using only
`PreApart (S ++ segPreN R m ++ constantPres)`. -/
private theorem modifyLiquidity_feesOwed_ofJoin {F R ne nf nj m : Frame.Run.Node}
    {S : List Bytes} {G : Ghost} {r : Nat} {off len liq c0 c1 x y z pd : U256} {Wf Wc : World}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (RF : R ∈ Frame.Run.spine F.run) (rcx : R.start.context = F.start.context)
    (start : R = F ∨ ∃ c ∈ Frame.Run.spine F.run, (IsCallNode c || IsFinishNode c) = true ∧ c.parentNext = some R)
    (Rquiet : IsCallNode R = false)
    (J : LiquidityJoinAtB R ne nf nj (frameKey F) (liquidityInputParams F.start.context.calldata) r off len liq
      c0 c1 x y z pd Wf Wc)
    (finish : SegEndN R m)
    (prior : PriorFrameHashes F R S) (keepPrice : PriorKeepsPrice F R S)
    (apartM : PreApart (S ++ segPreN R m ++ constantPres))
    (fresh : FreshZero S (segPreN R m) (nodeWorldN R))
    (parse : ParseZero S (S ++ segPreN R m) (nodeWorldN R)) (rel : RelOn S (nodeWorldN R) G)
    (listed : frameKey F ∈ poolKeysOf (S ++ segPreN R m))
    (priceR : sqrtPrice F.start.state.world (frameKey F) ≠ 0 → sqrtPrice (nodeWorldN R) (frameKey F) ≠ 0) :
    (positionLiquidity (nodeWorldN m) (liquidityPos F) : Int) =
        positionLiquidity (nodeWorldN R) (liquidityPos F) + liquidityAsked F ∧
      (0 < positionLiquidity (nodeWorldN m) (liquidityPos F) → ∀ i : Fin 2,
        positionLast (nodeWorldN m) (liquidityPos F) i =
          feeGrowthInsideAt (nodeWorldN m) (frameKey F) i (liquidityPos F).lo.val (liquidityPos F).hi.val) ∧
      (∃ out sf, F.exit = .ok (.finished out sf) ∧ out.length = 64 ∧
        ∀ i : Fin 2, balanceDeltaPart (replyWord out 1) i =
          (feesOwedToPosition (nodeWorldN R) (sideCurrency (frameKey F) i) (liquidityPos F) : Int)) ∧
      SpineSStoreP m (fun _ => False) ∧
      (frameKey F).currency0 ≠ (frameKey F).currency1 := by
  have member : m ∈ Frame.Run.spine F.run := mem_spine_trans RF finish.1
  have bound := finish.2.1
  obtain ⟨_, sameExit, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F R).mpr RF
  have finishedR : Frame.rawFinished R.exit = true := sameExit ▸ finished
  have rulesR : R.start.context.block.rules.stateGas = none := rcx ▸ frame.noStateGas
  have recipient : F.start.context.recipient = manager := eq_of_beq frame.runsAs
  obtain ⟨-, -, -, price, -⟩ := manager_modifyLiquidity_before frame finished sized sel member bound
  have ahead : m ∈ Frame.Run.spine nj.run := J.path.boundary finish.1 bound
  have quietM : SpineSStoreP m (fun _ => False) :=
    fun w hw store => liquidityJoin_noSStore J.run w (mem_spine_trans ahead hw) store
  obtain ⟨-, stepAll⟩ := modifyLiquidity_join_step F R ne nf nj r _ off len liq c0 c1 x y z pd Wf Wc
    frame finished sized sel rcx start J
  obtain ⟨G1, rel1, -, -, price1, s, s', I, Rf, stepM, -, R', -, base, lowSeen, upSeen, posSeen, keySeen, ck, paid⟩ :=
    stepAll S m G finish ahead prior keepPrice apartM fresh parse rel
  obtain ⟨-, -, ord⟩ := RelOn.frameKey_initialized (F := F) rel1 (fun base nz => price1 _ base (priceR nz)) price listed
  have distinct : (frameKey F).currency0 ≠ (frameKey F).currency1 := fun same => by
    rw [same] at ord
    exact lt_irrefl _ ord
  obtain ⟨r1, -, -, r7, r4⟩ := liquidityJoin_readers I Rf stepM R' base lowSeen upSeen posSeen keySeen ck distinct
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
  have mkReply {first last : Frame.Run.Node} {W : World} {hookDelta callerDelta : U256} {ok : Prop}
      (posted : LiquidityPosted F.start.context first last W (nf.start.state.memory.wordAt 0x120).toAddress
        (nf.start.state.memory.wordAt 0xa0) (nf.start.state.memory.wordAt 0xc0)
        hookDelta callerDelta (feesDeltaWord c0 c1) ok)
      (room : ok) (lastF : last ∈ Frame.Run.spine F.run) :
      ∃ out sf, F.exit = .ok (.finished out sf) ∧ out.length = 64 ∧
        ∀ i : Fin 2, balanceDeltaPart (replyWord out 1) i =
          (feesOwedToPosition (nodeWorldN R) (sideCurrency (frameKey F) i) (liquidityPos F) : Int) := by
    obtain ⟨_, sameLast, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F last).mpr lastF
    obtain ⟨out, sf, ex⟩ := exit_of_spine_finished (F := F) (nd := F) finished List.suffix_rfl
    have hout := posted.returns room out sf (sameLast.trans ex)
    have hlen : out.length = 64 := by
      rw [hout, List.length_append, U256.length_toBytes, U256.length_toBytes]
    have w1 : replyWord out 1 = (feesDeltaWord c0 c1).toNat := by
      rw [hout]
      unfold replyWord
      rw [show 32 * 1 = callerDelta.toBytes.length from (U256.length_toBytes _).symm,
        List.drop_left' rfl, List.take_left' (U256.length_toBytes _), U256.toU256_toBytes]
    refine ⟨out, sf, ex, hlen, fun i => ?_⟩
    rw [w1, feesPart i, paid i]
    exact congrArg Nat.cast (r4 i).symm
  have mkCore (persistent : ∀ k, sload manager (nodeWorldN m) k = sload manager (nodeWorldN nj) k) :
      (positionLiquidity (nodeWorldN m) (liquidityPos F) : Int) =
          positionLiquidity (nodeWorldN R) (liquidityPos F) + liquidityAsked F ∧
        (0 < positionLiquidity (nodeWorldN m) (liquidityPos F) → ∀ i : Fin 2,
          positionLast (nodeWorldN m) (liquidityPos F) i =
            feeGrowthInsideAt (nodeWorldN m) (frameKey F) i (liquidityPos F).lo.val (liquidityPos F).hi.val) := by
    have same := fun j => readers_of_sload persistent (frameKey F) (liquidityPos F) j
      (liquidityPos F).lo.val (liquidityPos F).hi.val
    refine ⟨by rw [(same 0).1]; exact r1, fun pos i => ?_⟩
    rw [(same 0).1] at pos
    rw [(same i).2.1, (same i).2.2]
    exact r7 pos i
  let Mf := nf.start.state.memory
  by_cases called : F.start.context.caller.toU256 ≠ (Mf.wordAt 0x120).and mask160W ∧
      ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) ≠ 0
  · obtain ⟨site, sp, out, hookDelta, callerDelta, resumed, last', toSite, atWorld, spawn, -, -, -, -, -,
        nextSite, result, tail, ret, posted, -, -, -, -, -, which⟩ :=
      J.afterHook_call finishedR ahead bound rulesR (rcx ▸ called)
    rw [rcx] at posted
    have siteCall := (callNode_resumed_kind spawn nextSite).1
    have siteR : site ∈ Frame.Run.spine R.run :=
      mem_spine_trans (J.path.suffix.subset (spine_self_mem nj)) (toSite.suffix.subset (spine_self_mem site))
    have atSite : m = site := by
      rcases which with here | atLast
      · exact here
      · exfalso
        subst atLast
        have lastInSite : m ∈ Frame.Run.spine site.run := by
          rw [spine_of_parentNext_some nextSite]
          exact List.mem_cons_of_mem _ (tail.suffix.subset (spine_self_mem m))
        have differ : site ≠ m := fun same => runSpine_last_parentNext ret (same ▸ nextSite)
        rcases finish.2.2.2 site siteR lastInSite differ with quiet | ⟨entry, _⟩
        · rw [siteCall, Bool.true_or] at quiet; cases quiet
        · rw [entry, Rquiet] at siteCall; cases siteCall
    subst atSite
    have resumedF : resumed ∈ Frame.Run.spine F.run := mem_spine_trans member (by
      rw [spine_of_parentNext_some nextSite]
      exact List.mem_cons_of_mem _ (spine_self_mem resumed))
    have lastF : last' ∈ Frame.Run.spine F.run := mem_spine_trans resumedF (tail.suffix.subset (spine_self_mem last'))
    obtain ⟨g, meter, sub, trail, hr⟩ := result
    have small : out.length < 2 ^ 63 :=
      sized.2 m member sp spawn out (by rw [hr]; rfl)
    obtain ⟨c1', c7'⟩ := mkCore (fun k => by rw [show nodeWorldN m = nodeWorldN nj from atWorld])
    exact ⟨c1', c7', mkReply posted small lastF, quietM, distinct⟩
  · have skipAfter : F.start.context.caller.toU256 = (Mf.wordAt 0x120).and mask160W ∨
        ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) = 0 := by
      by_cases same : F.start.context.caller.toU256 = (Mf.wordAt 0x120).and mask160W
      · exact Or.inl same
      · exact Or.inr (by by_contra flag; exact called ⟨same, flag⟩)
    obtain ⟨first, toFirst, -, -, posted, -, -⟩ := J.afterSkip_finish finishedR ahead bound (rcx ▸ skipAfter)
    rw [rcx] at posted
    have firstR : first ∈ Frame.Run.spine R.run :=
      mem_spine_trans (J.path.suffix.subset (spine_self_mem nj)) (toFirst.suffix.subset (spine_self_mem first))
    obtain ⟨chain, -⟩ := LiquidityPosted.postings posted recipient firstR bound apartM
    obtain ⟨c1', c7'⟩ := mkCore (fun k => chain.sload k)
    exact ⟨c1', c7', mkReply posted trivial member, quietM, distinct⟩

/-- **Fees-owed consequences of a `modifyLiquidity` update segment** (both before-hook and skip
paths), using only `PreApart (S ++ segPreN n m ++ constantPres)` — no `f7Cells F` required. -/
theorem modifyLiquidity_feesOwed {F : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    {n m : Frame.Run.Node} {G : Ghost}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (start : IsUpdateStart F (liquidityBeforeSel F) prev n) (finish : SegEndN n m)
    (prior : PriorFrameHashes F n S) (keepPrice : PriorKeepsPrice F n S)
    (apart : PreApart (S ++ segPreN n m ++ constantPres))
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n)) (rel : RelOn S (nodeWorldN n) G) :
    (∃ u, liquidityUpdateNode F = some u ∧ nodeWorldN u = nodeWorldN n) ∧
      (positionLiquidity (nodeWorldN m) (liquidityPos F) : Int) =
        positionLiquidity (nodeWorldN n) (liquidityPos F) + liquidityAsked F ∧
      (0 < positionLiquidity (nodeWorldN m) (liquidityPos F) → ∀ i : Fin 2,
        positionLast (nodeWorldN m) (liquidityPos F) i =
          feeGrowthInsideAt (nodeWorldN m) (frameKey F) i (liquidityPos F).lo.val (liquidityPos F).hi.val) ∧
      (∃ out sf, F.exit = .ok (.finished out sf) ∧ out.length = 64 ∧
        ∀ i : Fin 2, balanceDeltaPart (replyWord out 1) i =
          (feesOwedToPosition (nodeWorldN n) (sideCurrency (frameKey F) i) (liquidityPos F) : Int)) ∧
      SpineSStoreP m (fun _ => False) ∧
      (frameKey F).currency0 ≠ (frameKey F).currency1 := by
  by_cases runs : hookRunsBefore F
  · have mF : m ∈ Frame.Run.spine F.run := mem_spine_trans (isUpdateStart_mem start) finish.1
    obtain ⟨addr, -, -, -, -⟩ := manager_modifyLiquidity_before frame finished sized sel mF finish.2.1
    obtain ⟨other, enabled⟩ := (hookRunsBefore_iff addr).mp runs
    obtain ⟨_, _, _, skipped | ⟨_, _, child⟩⟩ :=
      manager_modifyLiquidity_firstChild frame finished sized sel mF finish.2.1
    · exact (skipped.1.elim other enabled).elim
    obtain ⟨site, sp, first, toSite, siteCall, -, spawn, -, -, recipient, -, selector⟩ := child
    obtain ⟨resumed, next, rcx, n1, x1, y1, len1, off1, keyMem, q1, run1, cx1, w1, small1, st1, decoded, pool1,
        free1⟩ := manager_modifyLiquidity_resume frame finished sized sel other enabled first
    have siteF : site ∈ Frame.Run.spine F.run := toSite.suffix.subset (spine_self_mem site)
    have siteBound : (IsCallNode site || IsFinishNode site) = true := by rw [siteCall, Bool.true_or]
    have resumedF : resumed ∈ Frame.Run.spine F.run := mem_spine_trans siteF (by
      rw [spine_of_parentNext_some next]
      exact List.mem_cons_of_mem _ (spine_self_mem _))
    have recipientF : F.start.context.recipient = manager := eq_of_beq frame.runsAs
    have isBefore : calldataSelector sp.child.message.context.calldata = liquidityBeforeSel F := by
      rw [selector]
      unfold liquidityBeforeSel liquidityAsked
      by_cases pos : 0 < (liquidityInputParams F.start.context.calldata).liquidityDelta.toInt
      · rw [ite_eq_left pos, decide_eq_true pos]; rfl
      · rw [ite_eq_right pos, decide_eq_false pos]; rfl
    have beforeIs : beforeCall F (liquidityBeforeSel F) = some site := by
      unfold beforeCall
      rw [first]; dsimp only; rw [spawn]; dsimp only; rw [ite_eq_left isBefore]
    have ran := beforeHook_ran frame siteF next spawn recipient runs
    unfold IsUpdateStart at start
    rw [beforeIs] at start; dsimp only at start; rw [ite_eq_left ran] at start
    obtain ⟨-, nextN⟩ := start
    cases Option.some.inj (nextN.symm.trans next)
    have resumedQuiet : IsCallNode n = false := by
      obtain ⟨pre, eq, quiet⟩ := id q1
      cases pre with
      | nil =>
        have same : n1 = n := by
          have a := Blanc.Chain.spine_zero n.run
          rw [← eq, List.nil_append, Blanc.Chain.spine_zero] at a
          exact Option.some.inj a
        subst same
        dsimp only [t_1587_c16] at run1
        cases run1 with
        | dest op _ _ _ =>
          cases call : IsCallNode n1 with
          | false => rfl
          | true =>
            obtain ⟨_, hx⟩ := isCallNode_getOp call
            rw [op] at hx; cases hx
      | cons a rest =>
        have same : a = n := by
          have z := Blanc.Chain.spine_zero n.run
          rw [← eq, List.cons_append] at z
          exact Option.some.inj z
        subst same
        have q := quiet a List.mem_cons_self
        cases call : IsCallNode a with
        | false => rfl
        | true => rw [call, Bool.true_or] at q; cases q
    obtain ⟨_, lo, hi, _⟩ := manager_modifyLiquidity_parameters frame finished sized sel
    have ck : frameKey n = frameKey F := by unfold frameKey; rw [rcx]
    obtain ⟨n0, off, len, B⟩ := LiquidityBodyAt.ofEntry (F := n) (m := m) q1 run1 (cx1.trans rcx.symm) w1
      small1 (by rw [ck]; exact st1) (by rw [rcx]; exact decoded) (by rw [rcx]; exact pool1) free1
      (by rw [rcx]; exact recipientF) (by rw [rcx]; exact lo) (by rw [rcx]; exact hi) finish.1 finish.2.1
    obtain ⟨ne, nf, nj, liq, c0, c1, x, y, z, pd, Wf, Wc, J⟩ := B.join finish.1 finish.2.1
    rw [ck, rcx] at J
    obtain ⟨-, idSite, baseSite, -, -⟩ := manager_modifyLiquidity_before frame finished sized sel siteF siteBound
    have beforeS : ∀ x ∈ segPreN F site, x ∈ S := PriorFrameHashes.segPreN_of_call siteF next prior
    have updU : liquidityUpdateNode F = some n := by
      unfold liquidityUpdateNode updateNode; rw [beforeIs]; exact next
    have res := modifyLiquidity_feesOwed_ofJoin frame finished sized sel resumedF rcx
      (Or.inr ⟨site, siteF, siteBound, next⟩) resumedQuiet J finish prior keepPrice apart fresh parse rel
      (mem_poolKeysOf_iff.mpr ⟨List.mem_append_left _ (beforeS _ idSite), List.mem_append_left _ (beforeS _ baseSite)⟩)
      (fun nz => keepPrice (beforeS _ baseSite) nz)
    exact ⟨⟨n, updU, rfl⟩, res⟩
  · have skip := liquidity_skip_of_not_before frame finished sized sel start finish runs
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
    obtain ⟨-, idSeen, baseSeen, -, -⟩ := manager_modifyLiquidity_before frame finished sized sel member bound
    obtain ⟨_, off, len, B⟩ := manager_modifyLiquidity_body frame finished sized sel member bound skip
    obtain ⟨ne, nf, nj, liq, c0, c1, x, y, z, pd, Wf, Wc, J⟩ := B.join member bound
    have updU : liquidityUpdateNode F = some u := updateEq.trans hu
    have res := modifyLiquidity_feesOwed_ofJoin frame finished sized sel (spine_self_mem F) rfl (Or.inl rfl)
      (managerFrame_entry_not_call frame) J finish prior keepPrice apart fresh parse rel
      (mem_poolKeysOf_iff.mpr ⟨List.mem_append_right _ idSeen, List.mem_append_right _ baseSeen⟩) id
    exact ⟨⟨u, updU, entryWorld u hu⟩, res⟩

/-! ## 2. Every preimage of `(liquidityPos F).readPre` is in `frameHashes F` -/

/-- Extends `manager_modifyLiquidity_tickSeeds` with `p.key.idPre` and `p.keyPre`: every preimage
in `(liquidityPos F).readPre` appears in `frameHashes F`. -/
theorem manager_modifyLiquidity_readPre_mem_frameHashes {F : Frame.Run.Node}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda) :
    ∀ b ∈ (liquidityPos F).readPre, b ∈ frameHashes F := by
  obtain ⟨R, last, _, _, _, _, seen, ctx, lastR, final, base, B⟩ :=
    manager_modifyLiquidity_body_at_finish frame finished sized sel
  have bound : (IsCallNode last || IsFinishNode last) = true := by rw [final, Bool.or_true]
  have lastF : last ∈ Frame.Run.spine F.run := mem_spine_trans seen lastR
  obtain ⟨-, idSeen, -, -, -⟩ := manager_modifyLiquidity_before frame finished sized sel lastF bound
  have idMem : (frameKey F).idPre ∈ frameHashes F :=
    List.filterMap_subset _ (List.take_subset _ _) idSeen
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, J⟩ := B.join lastR bound
  have pEq : liquidityPos R = liquidityPos F := by unfold liquidityPos frameKey; rw [ctx]
  have allHashes : ∀ x ∈ segPreN R last, x ∈ frameHashes F := by
    intro x hashed
    obtain ⟨node, member, hash⟩ := List.mem_filterMap.mp hashed
    exact List.mem_filterMap.mpr ⟨node, mem_spine_trans seen (List.mem_of_mem_take member), hash⟩
  obtain ⟨pos, lo, hi⟩ := J.tickRecordPreimages lastR bound
  have keyMem : (liquidityPos R).keyPre ∈ frameHashes F := by
    apply allHashes
    unfold liquidityPos
    rw [← positionKeyBytes_eq]
    exact J.record.keyHashed.mem_segPreN lastR bound
  have posMem : positionPre (liquidityPos F) ∈ frameHashes F := by rw [← pEq]; exact allHashes _ pos
  have loMem : tickPre (liquidityPos F).key (liquidityPos F).lo ∈ frameHashes F := by
    rw [← pEq]; exact allHashes _ lo
  have hiMem : tickPre (liquidityPos F).key (liquidityPos F).hi ∈ frameHashes F := by
    rw [← pEq]; exact allHashes _ hi
  have keyMem' : (liquidityPos F).keyPre ∈ frameHashes F := by rw [← pEq]; exact keyMem
  have idMem' : (liquidityPos F).key.idPre ∈ frameHashes F := idMem
  have baseMem' : poolPre (liquidityPos F).key ∈ frameHashes F := base
  intro b hb
  simp only [Pos.readPre, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact idMem'
  · exact baseMem'
  · exact loMem
  · exact hiMem
  · exact keyMem'
  · exact posMem

/-! ## 3. `swapRefines_listed` and `swap_segment_listed` -/

private theorem swapAfterBeforeHook_refinesEnd_listed {F n nd m : Frame.Run.Node} {S : List Bytes}
    {ctx : CallContext} {M : Memory} {W : World}
    {fee w1 amount off len limitPtr keyPtr pid hookPtr original : U256} {rest : List U256}
    (hF : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (sel : calldataSelector F.start.context.calldata = selSwap)
    (inside : n ∈ Frame.Run.spine F.run) (seg : SegEndN n m)
    (hs : SFunc.RunSpine cert nd t_064e_c236 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = fee :: w1 :: amount :: off :: len :: liftBase (frameKey F) ::
      limitPtr :: keyPtr :: pid :: hookPtr :: original :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (recipient : ctx.recipient = manager) (lo : 96 ≤ (M.wordAt 64).toNat)
    (sp : Blanc.CL.wrapI 24 (U256.signextend 2 (M.wordAt (keyPtr + Bytes.toU256 [96]).toNat)).toNat =
      (frameKey F).tickSpacing)
    (sane : ViewSane (poolView W (frameKey F))) (apart : PreApart (S ++ segPreN F m ++ constantPres)) :
    let key := frameKey F
    let applied : Blanc.CL.SwapParams := ⟨amount.toInt, decide (M.wordAt original.toNat ≠ 0),
      (M.wordAt limitPtr.toNat).toNat % 2^160, fee.toNat % 2^24⟩
    BeforeBoundary n m (∃ res, Blanc.CL.swap (poolView W key) applied = .ok res ∧
      SwapCoreListed (S ++ segPreN F m) key (poolView W key) applied ∧
      ViewAgreesOn (S ++ segPreN F m) key (poolView (nodeWorldN m) key) res.view ∧
      ∀ t, res.view.ticks t ≠ (poolView W key).ticks t → tickPre key t ∈ S ++ segPreN F m) nd none := by
  intro key applied loc ahead boundary
  obtain ⟨mid, a, res, _, cont, midCtx, stack, _, _, _, midHere, afterMid, swapEq, view, changed, _, listed, _⟩ :=
    swapAfterBeforeHook_return hF finished sel inside hs hc hst hm hw recipient lo sp sane apart loc ahead boundary
  have base := managerFrame_swapPool_hashed hF finished sel (mem_spine_trans inside seg.1) seg.2.1
  exact ⟨res, swapEq, listed, swapReturn_viewAtEnd cont midCtx stack recipient inside midHere seg afterMid apart
    (List.mem_append_right _ base) view, changed⟩

private theorem swapSkippedHook_refinesEnd_listed {F n nd m : Frame.Run.Node}
    {S : List Bytes} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {len limitPtr keyPtr pid off original : U256} {rest : List U256}
    (hF : ManagerFrame F) (hfin : Frame.rawFinished F.exit = true)
    (hsel : calldataSelector F.start.context.calldata = selSwap)
    (inside : n ∈ Frame.Run.spine F.run) (seg : SegEndN n m)
    (hs : SFunc.RunSpine cert nd t_0623_c236 none) (hc : nd.start.context = ctx)
    (stack : nd.start.state.stack = len :: liftBase (frameKey F) :: limitPtr :: keyPtr :: pid :: off ::
      original :: rest) (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (disabled : let hook := mask160W.and (M.wordAt (keyPtr + Bytes.toU256 [128]).toNat)
      hook.and mask160W = ctx.caller.toU256 ∨ hook.and 128 = 0)
    (direction : (M.wordAt original.toNat).toNat = Blanc.Chain.calldataWord F.start.context.calldata 5)
    (amount : (M.wordAt (original + Bytes.toU256 [32]).toNat).toNat =
      Blanc.Chain.calldataWord F.start.context.calldata 6)
    (limit : (M.wordAt limitPtr.toNat).toNat = Blanc.Chain.calldataWord F.start.context.calldata 7)
    (ha : ctx.recipient = manager) (lo : 96 ≤ (M.wordAt 64).toNat)
    (sp : Blanc.CL.wrapI 24 (U256.signextend 2 (M.wordAt (keyPtr + Bytes.toU256 [96]).toNat)).toNat =
      (frameKey F).tickSpacing)
    (sane : ViewSane (poolView W (frameKey F)))
    (apart : PreApart (S ++ segPreN F m ++ constantPres)) :
    let key := frameKey F
    BeforeBoundary n m (∃ q res, V4.swapParams F.start.context.calldata key none = some q ∧
      Blanc.CL.swap (poolView W key) q = .ok res ∧
      SwapCoreListed (S ++ segPreN F m) key (poolView W key) q ∧
      ViewAgreesOn (S ++ segPreN F m) key (poolView (nodeWorldN m) key) res.view ∧
      ∀ t, res.view.ticks t ≠ (poolView W key).ticks t → tickPre key t ∈ S ++ segPreN F m) nd none := by
  intro key loc ahead bound
  refine outerSwap_toHookStep (R := BeforeBoundary n m _) hs hc stack hm hw ?_ loc ahead bound
  intro call run cx st mem world pos later boundary
  refine beforeSwap_skipped_call (F := n) (m := m) run cx st mem world disabled ?_ pos later boundary
  intro fin cont finCtx finStack finMem finWorld atFin afterFin isBoundary
  obtain ⟨res, swapped, listed, view, changed⟩ := swapAfterBeforeHook_refinesEnd_listed hF hfin hsel inside seg
    cont finCtx finStack finMem finWorld ha lo sp sane apart atFin afterFin isBoundary
  exact ⟨_, res, swapParams_noHook direction amount limit, swapped, listed, view, changed⟩

private theorem swapEnabledHook_refinesEnd_listed {F nd n m u : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {S : List Bytes} {M : Memory} {W : World}
    {len off pid : U256} {rest : List U256}
    (hF : ManagerFrame F) (hfin : Frame.rawFinished F.exit = true)
    (hsel : calldataSelector F.start.context.calldata = selSwap)
    (hs : SFunc.RunSpine cert nd t_0623_c236 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = len :: liftBase (frameKey F) :: Nat.toU256 0x180 ::
      Nat.toU256 0xa0 :: pid :: off :: Nat.toU256 0x140 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (hook : mask160W.and (M.wordAt 0x120) = (frameKey F).hooks.toU256)
    (other : (frameKey F).hooks.toU256.and mask160W ≠ F.start.context.caller.toU256)
    (enabled : (frameKey F).hooks.toU256.and 128 ≠ 0)
    (free : M.wordAt 64 = Nat.toU256 0x1a0) (length : len.toNat < 2^64)
    (feeIn : (M.wordAt 0xe0).toNat % 2^24 = (frameKey F).fee.val)
    (direction : (M.wordAt 0x140).toNat = Blanc.Chain.calldataWord F.start.context.calldata 5)
    (amount : (M.wordAt 0x160).toNat = Blanc.Chain.calldataWord F.start.context.calldata 6)
    (limit : (M.wordAt 0x180).toNat = Blanc.Chain.calldataWord F.start.context.calldata 7)
    (spacing : Blanc.CL.wrapI 24 (U256.signextend 2 (M.wordAt 0x100)).toNat = (frameKey F).tickSpacing)
    (start : IsUpdateStart F selBeforeSwap prev n) (endSeg : SegEndN n m)
    (update : updateNode F selBeforeSwap = some u)
    (sane : ViewSane (poolView (nodeWorldN u) (frameKey F)))
    (apart : PreApart (S ++ segPreN F m ++ constantPres)) :
    let key := frameKey F
    QuietPrefix F nd → ∃ q res,
      V4.swapParams F.start.context.calldata key ((beforeSpawn F selBeforeSwap).map (·.result)) = some q ∧
      Blanc.CL.swap (poolView (nodeWorldN u) key) q = .ok res ∧
      SwapCoreListed (S ++ segPreN F m) key (poolView (nodeWorldN u) key) q ∧
      ViewAgreesOn (S ++ segPreN F m) key (poolView (nodeWorldN m) key) res.view ∧
      ∀ t, res.view.ticks t ≠ (poolView (nodeWorldN u) key).ticks t → tickPre key t ∈ S ++ segPreN F m := by
  intro key pre
  obtain ⟨fin, fee, delta, adj, cont, cx, st, settled, freeFin, spFine, qeq, _, finLoc, afterFin⟩ :=
    manager_beforeSwap_update hF hfin hs hc hst hm hw hook other enabled free length feeIn direction amount limit spacing start endSeg update pre
  obtain ⟨res, model, listed, view, changed⟩ := swapAfterBeforeHook_refinesEnd_listed hF hfin hsel
    (isUpdateStart_mem start) endSeg cont cx st (Memory.ByteEq.refl _) settled (eq_of_beq hF.runsAs)
    (by omega) spFine sane apart finLoc afterFin endSeg.2.1
  exact ⟨_, res, qeq, model, listed, view, changed⟩

/-- Mirrors `swapRefines`, keeping `SwapCoreListed (S ++ segPreN F m) (frameKey F) (poolView (nodeWorldN u) (frameKey F)) q`. -/
theorem swapRefines_listed {F n m u : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    (frame : ManagerFrame F) (finish : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : calldataSelector F.start.context.calldata = selSwap)
    (start : IsUpdateStart F selBeforeSwap prev n) (seg : SegEndN n m) (update : updateNode F selBeforeSwap = some u)
    (apart : PreApart (S ++ segPreN F m ++ constantPres))
    (sane : ViewSane (poolView (nodeWorldN u) (frameKey F)))
    (entry : (poolView (nodeWorldN F) (frameKey F)).sqrtPrice ≠ 0 → ViewSane (poolView (nodeWorldN F) (frameKey F))) :
    let key := frameKey F
    ∃ q, V4.swapParams F.start.context.calldata key ((beforeSpawn F selBeforeSwap).map (·.result)) = some q ∧
      ∃ res, Blanc.CL.swap (poolView (nodeWorldN u) key) q = .ok res ∧
        SwapCoreListed (S ++ segPreN F m) key (poolView (nodeWorldN u) key) q ∧
        ViewAgreesOn (S ++ segPreN F m) key (poolView (nodeWorldN m) key) res.view ∧
        ∀ t, res.view.ticks t ≠ (poolView (nodeWorldN u) key).ticks t → tickPre key t ∈ S ++ segPreN F m := by
  have absent : (frameKey F).hooks.toU256.and mask160W = F.start.context.caller.toU256 ∨
      (frameKey F).hooks.toU256.and 128 = 0 → beforeCall F selBeforeSwap = none := fun skip =>
    swapSkipped_beforeCall_none frame finish sized sel (mem_spine_trans (isUpdateStart_mem start) seg.1) seg.2.1
      apart entry skip
  have runSkipped (skip : (frameKey F).hooks.toU256.and mask160W = F.start.context.caller.toU256 ∨
      (frameKey F).hooks.toU256.and 128 = 0) :
      let key := frameKey F
      ∃ q, V4.swapParams F.start.context.calldata key ((beforeSpawn F selBeforeSwap).map (·.result)) = some q ∧
        ∃ res, Blanc.CL.swap (poolView (nodeWorldN u) key) q = .ok res ∧
          SwapCoreListed (S ++ segPreN F m) key (poolView (nodeWorldN u) key) q ∧
          ViewAgreesOn (S ++ segPreN F m) key (poolView (nodeWorldN m) key) res.view ∧
          ∀ t, res.view.ticks t ≠ (poolView (nodeWorldN u) key).ticks t → tickPre key t ∈ S ++ segPreN F m := by
    have noBefore := absent skip
    simp only [IsUpdateStart, noBefore] at start
    obtain ⟨_, same⟩ := start
    subst n
    simp only [updateNode, noBefore] at update
    have initial := managerFrame_entry_world frame update
    simp only [nodeWorldN, initial] at sane
    obtain ⟨nd, len, off, run, cx, st, words, _, world, _, pre⟩ :=
      manager_swap_input frame finish sized sel seg.1 seg.2.1
    obtain ⟨hook, _, spacing⟩ := words.modelFields
    have offHook : let h := mask160W.and (nd.start.state.memory.wordAt 0x120)
        h.and mask160W = F.start.context.caller.toU256 ∨ h.and 128 = 0 := by
      change mask160W.and _ = _ at hook; dsimp only; rw [hook]; exact skip
    obtain ⟨q, res, params, model, listed, view, changed⟩ := swapSkippedHook_refinesEnd_listed frame finish sel
      (spine_self_mem F) seg run cx st (Memory.ByteEq.refl _) world offHook words.direction words.amount words.limit
      (eq_of_beq frame.runsAs) (by rw [words.free]; decide) spacing sane apart pre.suffix
      (pre.boundary seg.1 seg.2.1) seg.2.1
    simp only [beforeSpawn, noBefore, Option.bind_none, nodeWorldN, initial]
    exact ⟨q, params, res, model, listed, view, changed⟩
  by_cases self : (frameKey F).hooks.toU256.and mask160W = F.start.context.caller.toU256
  · exact runSkipped (.inl self)
  by_cases clear : (frameKey F).hooks.toU256.and 128 = 0
  · exact runSkipped (.inr clear)
  · obtain ⟨nd, len, off, run, cx, st, words, small, world, _, pre⟩ :=
      manager_swap_input frame finish sized sel (mem_spine_trans (isUpdateStart_mem start) seg.1) seg.2.1
    obtain ⟨hook, fee, spacing⟩ := words.modelFields
    obtain ⟨q, res, input, model, listed, view, changed⟩ := swapEnabledHook_refinesEnd_listed frame finish sel
      run cx st (Memory.ByteEq.refl _) world hook self clear words.free small fee words.direction words.amount
      words.limit spacing start seg update sane apart pre
    exact ⟨q, input, res, model, listed, view, changed⟩

/-- Mirrors `swap_segment`, returning `SwapCoreListed` alongside the swap result and fee-growth
inside equation. -/
theorem swap_segment_listed {F n m u : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    {G G₀ : Ghost} {key : PoolKey} {r : TickRange}
    (hF : ManagerFrame F) (hrec : RecipientOK F.start) (hfin : Frame.rawFinished F.exit = true)
    (hst : AllStaticProtectedKept F)
    (hsz : FrameSized F) (hsel : calldataSelector F.start.context.calldata = selSwap)
    (hid : (frameKey F).id = key.id)
    (hus : IsUpdateStart F selBeforeSwap prev n) (hse : SegEndN n m)
    (hu : updateNode F selBeforeSwap = some u)
    (hap : PreApart (S ++ segPreN F m ++ constantPres))
    (hkS : key.idPre ∈ S) (hpS : poolPre key ∈ S)
    (hloS : tickPre key r.lo ∈ S) (hhiS : tickPre key r.hi ∈ S)
    (hrel : RelOn S (nodeWorldN n) G) (hrel₀ : RelOn S (nodeWorldN F) G₀)
    (hglo : 0 < (tickInfo (nodeWorldN n) key r.lo).liquidityGross)
    (hghi : 0 < (tickInfo (nodeWorldN n) key r.hi).liquidityGross) :
    ∃ q, V4.swapParams F.start.context.calldata key ((beforeSpawn F selBeforeSwap).map (·.result)) = some q ∧
      ∃ res, Blanc.CL.swap (poolView (nodeWorldN u) key) q = .ok res ∧
        SwapCoreListed (S ++ segPreN F m) key (poolView (nodeWorldN u) key) q ∧
        poolView (nodeWorldN u) key = poolView (nodeWorldN n) key ∧
        ∀ i : Fin 2, feeGrowthInsideAt (nodeWorldN m) key i r.lo r.hi =
          (feeGrowthInsideAt (nodeWorldN n) key i r.lo r.hi +
            if i = paidOf F.start.context.calldata then Blanc.CL.creditsIn r.lo r.hi res.credits else 0) % 2 ^ 256 := by
  have hfk : frameKey F = key :=
    key_eq_of_id keyOfPre_holds hap (List.mem_append_left _ (List.mem_append_right _
      (fee_swapKeyHashed F prev n m hF hfin hst hsz hsel hus hse)))
      (List.mem_append_left _ (List.mem_append_left _ hkS)) hid
  have hw := Owed.update_prefix_of_recipientOK hF hrec hus hu
  rcases hrel key (mem_poolKeysOf_iff.mpr ⟨hkS, hpS⟩) with ⟨I, R, -⟩ | ⟨hun, -⟩
  swap
  · have h0 : _ = 0 := congrArg Blanc.CL.TickInfo.liquidityGross (hun.ticks r.lo)
    rw [viewOn_ticks hloS] at h0
    omega
  have wf := I.1
  obtain ⟨vT, vP, vL, -, -, vS⟩ := viewOn_base (w := nodeWorldN n) hpS
  have eT := R.tick; have eP := R.sqrtPrice; have eL := R.liquidity; have eS := R.tickSpacing
  rw [poolStoreOn_view] at eT eP eL eS
  rw [vT] at eT; rw [vP] at eP; rw [vL] at eL; rw [vS] at eS
  have gLo : 0 < ((G key).ticks r.lo).gross := by
    have := R.gross r.lo r.lo.2; rw [poolStoreOn_view, viewOn_ticks hloS] at this; omega
  have gHi : 0 < ((G key).ticks r.hi).gross := by
    have := R.gross r.hi r.hi.2; rw [poolStoreOn_view, viewOn_ticks hhiS] at this; omega
  have hv : poolView (nodeWorldN u) key = poolView (nodeWorldN n) key := poolView_congr hw key
  have hsane : ViewSane (poolView (nodeWorldN u) (frameKey F)) := by
    rw [hfk, hv]; exact viewSane_of_refines hpS I R
  obtain ⟨q, hq, res, hres, listed, hagree, -⟩ :=
    swapRefines_listed hF hfin hsz hsel hus hse hu hap hsane
      (by rw [hfk]; exact viewSane_of_relOn hkS hpS hrel₀)
  rw [hfk] at hq hres listed hagree
  refine ⟨q, hq, res, hres, listed, hv, fun i => ?_⟩
  have hpr0 := wf.price; have htp := wf.tickPrice; have htr := wf.tickRange
  have H := Blanc.CL.swap_inside _ q res r.lo r.hi hres r.lo_lt_hi
    (by rw [hv, poolView_tickSpacing, eS]; exact wf.spacing.1)
    (by rw [hv, poolView_tickSpacing, eS]; exact wf.spacing.2)
    (fun x => by rw [hv, poolView_bitmap]; exact sload_lt _ _ _)
    (by rw [hv, poolView_bitmap, poolView_tickSpacing, eS]; exact bitSet_of_model wf R r.lo.2 gLo)
    (by rw [hv, poolView_bitmap, poolView_tickSpacing, eS]; exact bitSet_of_model wf R r.hi.2 gHi)
    (by rw [hv, poolView_tick, eT]; exact htr.1)
    (by rw [hv, poolView_tick, eT]; exact htr.2)
    (by rw [hv, poolView_sqrtPrice, eP]; exact hpr0.1)
    (by rw [hv, poolView_sqrtPrice, eP]; exact hpr0.2)
    (by rw [hv, poolView_tick, poolView_sqrtPrice, eT, eP]; exact htp.1)
    (by rw [hv, poolView_tick, poolView_sqrtPrice, eT, eP]; exact htp.2)
    (by rw [hv, poolView_liquidity, eL]; exact wf.activeLt) i
  rw [feeGrowthInsideAt_eq, feeGrowthInsideAt_eq,
    insideAt_of_agree hagree r.lo.2 r.hi.2 (List.mem_append_left _ hloS) (List.mem_append_left _ hhiS), H, hv,
    swapParams_zeroForOne hq]

/-! ## 4. Small bridges to `Headline/FeesOwed.lean` -/

theorem tickOf_eq_ofInt_bits (x : U256) :
    TickIndex.ofInt (bits x.toNat 0 24) = tickOf x := by
  apply Subtype.ext
  unfold TickIndex.ofInt tickOf
  dsimp only
  rw [toInt_signextend_two]
  have hb : (bits x.toNat 0 24 : Int) = (x.toNat : Int) % (2 ^ 24 : Int) := by
    unfold bits
    rw [Nat.pow_zero, Nat.div_one]
    exact Int.natCast_emod x.toNat (2 ^ 24)
  rw [hb]
  unfold Blanc.CL.wrapI Int.bmod
  have hmod : ((x.toNat : Int) % (2 ^ 24 : Int)) % (2 ^ 24 : Int) = (x.toNat : Int) % (2 ^ 24 : Int) :=
    Int.emod_emod _ _
  have h1 : (2 ^ 24 : Int) = 16777216 := by decide
  have h2 : (2 ^ (24 - 1) : Int) = 8388608 := by decide
  have h4 : (2 ^ 24 : Nat) = 16777216 := by decide
  rw [hmod]
  simp only [h1, h2, h4]
  split <;> split <;> omega

theorem wrapI256_toNat_eq_toInt (x : U256) : Blanc.CL.wrapI 256 x.toNat = x.toInt := by
  unfold Blanc.CL.wrapI U256.toInt
  have hlt : x.toNat < 2 ^ 256 := U256.toNat_lt x
  have hmod : (x.toNat : Int) % (2 ^ 256 : Int) = (x.toNat : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)
  rw [hmod]
  change (if (x.toNat : Int) < (2 ^ 255 : Nat) then (x.toNat : Int) else (x.toNat : Int) - (2 ^ 256 : Nat)) =
    if x.toNat < 2 ^ 255 then (x.toNat : Int) else (x.toNat : Int) - (2 ^ 256 : Nat)
  by_cases h : x.toNat < 2 ^ 255
  · rw [ite_eq_left (Int.ofNat_lt.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (Int.ofNat_lt.mp h')), ite_eq_right h]

theorem positionNamed_eq_liquidityPos {made : Call} {F : Frame.Run.Node}
    (hctx : made.message.context = F.start.context) :
    Blanc.V4.Headline.positionNamed made = liquidityPos F := by
  unfold Blanc.V4.Headline.positionNamed liquidityPos toPos frameKey liquidityInputParams
  rw [hctx]
  dsimp only
  have e5 : Blanc.Chain.calldataWord F.start.context.calldata 5 =
      (Blanc.Lift.UniswapV4.PoolManager.calldataWord F.start.context.calldata 164).toNat :=
    (calldataWord_eq F.start.context.calldata 5).symm
  have e6 : Blanc.Chain.calldataWord F.start.context.calldata 6 =
      (Blanc.Lift.UniswapV4.PoolManager.calldataWord F.start.context.calldata 196).toNat :=
    (calldataWord_eq F.start.context.calldata 6).symm
  have e8 : Blanc.Chain.calldataWord F.start.context.calldata 8 =
      (Blanc.Lift.UniswapV4.PoolManager.calldataWord F.start.context.calldata 260).toNat :=
    (calldataWord_eq F.start.context.calldata 8).symm
  rw [e5, e6, e8, tickOf_eq_ofInt_bits, tickOf_eq_ofInt_bits, toU256_toNat]

theorem liquidityAsked_eq {made : Call} {F : Frame.Run.Node}
    (hcd : made.message.context.calldata = F.start.context.calldata) :
    Blanc.CL.wrapI 256 (Blanc.Chain.calldataWord made.message.context.calldata 7) = liquidityAsked F := by
  unfold liquidityAsked liquidityInputParams
  rw [hcd, ← calldataWord_eq F.start.context.calldata 7]
  exact wrapI256_toNat_eq_toInt _

theorem beforeSelOf_eq_modify {made : Call} {F : Frame.Run.Node}
    (hcd : made.message.context.calldata = F.start.context.calldata)
    (hsel : calldataSelector F.start.context.calldata = Blanc.V4.Headline.selModifyLiquidity) :
    Blanc.V4.Headline.beforeSelOf made = some (liquidityBeforeSel F) := by
  have neSwap : Blanc.V4.Headline.selModifyLiquidity ≠ selSwap := by decide +kernel
  have neDonate : Blanc.V4.Headline.selModifyLiquidity ≠ selDonate := by decide +kernel
  have hAdd : Blanc.V4.Headline.selBeforeAdd = HookCallback.beforeAddLiquidity.selector := by decide +kernel
  have hRem : Blanc.V4.Headline.selBeforeRemove = HookCallback.beforeRemoveLiquidity.selector := by decide +kernel
  unfold Blanc.V4.Headline.beforeSelOf liquidityBeforeSel
  dsimp only
  rw [hcd, hsel, ite_eq_right neSwap, ite_eq_right neDonate, ite_eq_left rfl,
    ← liquidityAsked_eq hcd, hcd, hAdd, hRem]

theorem beforeSelOf_eq_swap {made : Call}
    (hsel : calldataSelector made.message.context.calldata = selSwap) :
    Blanc.V4.Headline.beforeSelOf made = some selBeforeSwap := by
  unfold Blanc.V4.Headline.beforeSelOf
  dsimp only
  rw [ite_eq_left hsel]

theorem beforeSelOf_eq_donate {made : Call}
    (hsel : calldataSelector made.message.context.calldata = selDonate) :
    Blanc.V4.Headline.beforeSelOf made = some selBeforeDonate := by
  have neSwap : selDonate ≠ selSwap := by decide +kernel
  unfold Blanc.V4.Headline.beforeSelOf
  dsimp only
  rw [hsel, ite_eq_right neSwap, ite_eq_left rfl]

theorem selModifyLiquidity_headline_eq :
    Blanc.V4.Headline.selModifyLiquidity = selModifyLiquidity := rfl

theorem settle_call_output {f : Frame} {raw : Except Fault Frame.Exit} {out : Bytes} {sf : Frame.State}
    (hex : raw = .ok (.finished out sf)) (hok : succeeded (raw >>= settle f) = true) :
    replyBytes? (raw >>= settle f) = some out := by
  rw [hex] at hok ⊢
  change succeeded (settle f (.finished out sf)) = true at hok
  change replyBytes? (settle f (.finished out sf)) = some out
  unfold settle at hok ⊢
  dsimp only at hok ⊢
  cases hkind : f.message.kind with
  | call => rfl
  | create =>
    rw [hkind] at hok
    cases hdep : depositCode f.message.context.block.rules f.message.context.recipient out
        (sf.recordTouch f.message.context.block.rules true f.message.context.recipient) with
    | ok s' => rfl
    | error e => rw [hdep] at hok; cases hok

theorem feesOwed_eq_fees {w : World} {x : Pos} {side : Side}
    (distinct : x.key.currency0 ≠ x.key.currency1) :
    Blanc.V4.Headline.feesOwed w x side = feesOwedToPosition w (sideCurrency x.key side.idx) x := by
  unfold Blanc.V4.Headline.feesOwed Blanc.V4.Headline.accruedGrowth feesOwedToPosition
  rw [side_sideCurrency distinct side.idx]
  dsimp only
  unfold Blanc.CL.feesOwed
  congr 2
  have lt1 : feeGrowthInsideAt w x.key side.idx x.lo x.hi < 2 ^ 256 := by
    unfold feeGrowthInsideAt Blanc.CL.getFeeGrowthInside
    split
    · exact Blanc.CL.subW_lt _ _
    · split <;> exact Blanc.CL.subW_lt _ _
  have lt2 : positionLast w x side.idx < 2 ^ 256 := sload_lt _ _ _
  have h1 : (feeGrowthInsideAt w x.key side.idx x.lo x.hi).toU256.toNat =
      feeGrowthInsideAt w x.key side.idx x.lo x.hi :=
    U256.toNat_toU256_of_lt lt1
  have h2 : (positionLast w x side.idx).toU256.toNat = positionLast w x side.idx :=
    U256.toNat_toU256_of_lt lt2
  rw [U256.toNat_sub, h1, h2]
  unfold Blanc.CL.subW Blanc.CL.wrapU Nat.lowBits
  generalize feeGrowthInsideAt w x.key side.idx x.lo x.hi = a at lt1 ⊢
  generalize positionLast w x side.idx = b at lt2 ⊢
  have heq : ((a : Int) - (b : Int)) % (2 ^ 256 : Int) = ((a + (2 ^ 256 - b)) % 2 ^ 256 : Nat) := by
    rw [Int.natCast_emod, Int.natCast_add, Int.natCast_sub (Nat.le_of_lt lt2),
      show (a : Int) + ((2 ^ 256 : Nat) - (b : Int)) = ((a : Int) - (b : Int)) + (2 ^ 256 : Int) by ring]
    exact (Int.add_emod_right _ _).symm
  rw [heq, Int.toNat_natCast, Nat.add_comm (2 ^ 256) a, Nat.add_sub_assoc (Nat.le_of_lt lt2)]

end Blanc.V4.Proof
