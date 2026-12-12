import Blanc.Uniswap.V4.Proof.SegmentModifyLiquidity

/-!
# Segment accounting for `modifyLiquidity` after an enabled before hook: the record-base-generic
statements

A frame whose before hook runs resumes after the hook's call into the position body with the
position record allocated at the free pointer `r` above the hook packet and reply, not at `0x1c0`.
The walks of `PM/ModifyLiquidity{Ticks,Upper,Inside,Position,Join}` are stated for any record base
(`LiquidityBodyAt`, `LiquidityJoinAtB`); this module states what the body's store refinement owes
for a join reached from a start node `R` with its record at `r` (`ModifyLiquidityRefinesB`), the
resumed counterpart of `ModifyLiquidityRefines`, and proves from it the segments after the hook
(`modifyLiquidityResumeRules_of`): the resumed node reaches the body's entry
(`manager_modifyLiquidity_resume`), then the join, then the after-hook call or the return
(`LiquidityJoinAtB.afterHook_call`, `LiquidityJoinAtB.afterSkip_finish`). A before hook that
finished at entry starts its segment at the call; the segment is carried to the resumed node on
the manager's unchanged words. `segmentRulesAt_modifyLiquidity_ofB` assembles every segment.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-- **The store refinement of `modifyLiquidity`'s body from a start node `R` with the record at
base `r`, to the delta join.** For a finished manager frame `F` of a public liquidity change, a
node `R` of its spine in its context, and the walk from `R` to the delta join `nj` with the record
at `r` (`LiquidityJoinAtB`, from `LiquidityBodyAt.join`):

* the body leaves the manager's transient words as they were at `R`;
* for a segment `R … m` (`m` ahead of the join), every list `S` and ghost `G` related at `R` under
  the segment's premises, some ghost is related at the join over the extended list, the book at the
  join plus the side of the caller's delta is at most the book at `R`, persistent words that are no
  typed store address are unchanged, and a nonzero price of a listed pool stays nonzero.

At `R = F` and `r = 0x1c0` it is `ModifyLiquidityRefines` (whose join is `LiquidityJoinAtB.toOld` of
this one); after an enabled before hook `R` is the node resuming after the hook's call. The start
is one of these two (`R = F`, or `R` resumes after a call `c` of the frame): only then are the
pool's preimages hashed before the segment and its entry price carried to `R`. The
statement is phrased only through `RelOn`, `book`, `StoreOrigin` and `sqrtPrice`, so it does not
depend on how `RelOn` masks the position records. -/
def ModifyLiquidityRefinesB : Prop :=
  ∀ (F R ne nf nj : Frame.Run.Node) (r : Nat) (p : ModifyLiquidityParams) (off len liq c0 c1 x y z pd : U256)
    (Wf Wc : World),
    ManagerFrame F → Frame.rawFinished F.exit = true → AllStaticProtectedKept F → FrameSized F →
    managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda →
    R ∈ Frame.Run.spine F.run → R.start.context = F.start.context →
    (R = F ∨ ∃ c ∈ Frame.Run.spine F.run, (IsCallNode c || IsFinishNode c) = true ∧ c.parentNext = some R) →
    LiquidityJoinAtB R ne nf nj (frameKey F) p r off len liq c0 c1 x y z pd Wf Wc →
    (∀ k, tload manager (nodeWorldN nj) k = tload manager (nodeWorldN R) k) ∧
    ∀ (S : List Bytes) (m : Frame.Run.Node) (G : Ghost),
      SegEndN R m → m ∈ Frame.Run.spine nj.run →
      PriorFrameHashes F R S → PriorKeepsPrice F R S →
      PreApart (S ++ segPreN R m ++ constantPres) →
      FreshZero S (segPreN R m) (nodeWorldN R) →
      ParseZero S (S ++ segPreN R m) (nodeWorldN R) →
      RelOn S (nodeWorldN R) G →
      ∃ G1, RelOn (S ++ segPreN R m) (nodeWorldN nj) G1 ∧
        (∀ c, book (S ++ segPreN R m) (nodeWorldN nj) G1 c + deltaSide (frameKey F) (liquidityJoinDelta pd c0 c1) c ≤
          book S (nodeWorldN R) G c) ∧
        (∀ k < 2 ^ 256, ¬ StoreOrigin (S ++ segPreN R m) k →
          sload manager (nodeWorldN nj) k = sload manager (nodeWorldN R) k) ∧
        (∀ key, poolPre key ∈ S ++ segPreN R m → sqrtPrice (nodeWorldN R) key ≠ 0 →
          sqrtPrice (nodeWorldN nj) key ≠ 0)

/-- The key's two currency words of the position record's memory at a join with its record at
`r`, reached from a start node `R` in the frame's context, are the frame key's currencies. -/
theorem _root_.Blanc.Lift.UniswapV4.PoolManager.LiquidityJoinAtB.currencies {F R ne nf nj : Frame.Run.Node}
    {p : ModifyLiquidityParams} {r : Nat} {off len liq c0 c1 x y z pd : U256} {Wf Wc : World}
    (J : LiquidityJoinAtB R ne nf nj (frameKey F) p r off len liq c0 c1 x y z pd Wf Wc)
    (cx : R.start.context = F.start.context) :
    (nf.start.state.memory.wordAt 0xa0).toAddress = (frameKey F).currency0 ∧
      (nf.start.state.memory.wordAt 0xc0).toAddress = (frameKey F).currency1 := by
  obtain ⟨keyMem, decoded, pool⟩ := J.record.entry.positionMemory.pool
  rw [cx] at decoded pool
  have low := J.record.entry.positionMemory.low
  have word (k : Nat) (lo : 0x80 + 32 ≤ k) (hi : k + 32 ≤ 0x140) :
      nf.start.state.memory.wordAt k = keyMem.wordAt k := by
    rw [Memory.wordAt_eq_of_agreeOn_off J.record.memory (by omega) (by omega),
      Memory.wordAt_eq_of_agreeOn_off pool (by omega) (by omega)]
    unfold liquidityPoolMemory
    dsimp only
    iterate 3 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; omega))]
    unfold liquidityInputMemory
    dsimp only
    iterate 4 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega))]
    exact Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; omega))
  refine ⟨?_, ?_⟩
  · rw [word 0xa0 (by decide) (by decide), decoded.currency0, ← wordAddr_eq_toAddress,
      show (UniswapV4.PoolManager.calldataWord F.start.context.calldata 4).toNat = Blanc.Chain.calldataWord F.start.context.calldata 0
        from calldataWord_eq _ 0]
    rfl
  · rw [word 0xc0 (by decide) (by decide), decoded.currency1, ← wordAddr_eq_toAddress,
      show (UniswapV4.PoolManager.calldataWord F.start.context.calldata 36).toNat = Blanc.Chain.calldataWord F.start.context.calldata 1
        from calldataWord_eq _ 1]
    rfl

/-- The spine prefix before the node a call resumes at is the prefix before the call, and the call. -/
private theorem prefix_through_call {F c r : Frame.Run.Node} {P Q : List Frame.Run.Node}
    (next : c.parentNext = some r) (hP : Frame.Run.spine F.run = P ++ Frame.Run.spine r.run)
    (hQ : Frame.Run.spine F.run = Q ++ Frame.Run.spine c.run) : P = Q ++ [c] := by
  rw [spine_of_parentNext_some next] at hQ
  have eq := hP.symm.trans hQ
  rw [← List.singleton_append, ← List.append_assoc] at eq
  exact List.append_cancel_right eq

/-- **The segments after an enabled before hook**, given the body's store refinement from the
node resuming after the hook (`ModifyLiquidityRefinesB`). The segment resuming from the before
hook (or starting at it, when it finished at entry) runs the body from the resumed node to the
delta join and then reaches the after-hook call or the return, as the entry segment of a frame
that skips the hook does (`modifyLiquidity_skip_entry_segment`); the segment after the after-hook
call posts the hook's delta and the caller's (`modifyLiquidity_skip_after_segment`). -/
theorem modifyLiquidityResumeRules_of (refineB : ModifyLiquidityRefinesB) {F : Frame.Run.Node}
    (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda) : ModifyLiquidityResumeRules F := by
  intro S prev n m G frame finished static sized other enabled start notNone finish prior keep keepPrice _ code
    apart fresh parse rel
  have nF := start.mem
  have mF : m ∈ Frame.Run.spine F.run := mem_spine_trans nF finish.1
  obtain ⟨_, _, _, skipped | ⟨_, _, child⟩⟩ :=
    manager_modifyLiquidity_firstChild frame finished sized sel mF finish.2.1
  · exact (skipped.1.elim other enabled).elim
  obtain ⟨site, sp, first, toSite, siteCall, siteWorld, spawn, -, -, -, value, selector⟩ := child
  obtain ⟨resumed, next, rcx, n1, x1, y1, len1, off1, keyMem, q1, run1, cx1, w1, small1, st1, decoded, pool1,
      free1⟩ := manager_modifyLiquidity_resume frame finished sized sel other enabled first
  have siteF : site ∈ Frame.Run.spine F.run := toSite.suffix.subset (spine_self_mem site)
  have resumedSite : resumed ∈ Frame.Run.spine site.run := by
    rw [spine_of_parentNext_some next]
    exact List.mem_cons_of_mem _ (spine_self_mem _)
  have resumedF : resumed ∈ Frame.Run.spine F.run := mem_spine_trans siteF resumedSite
  have siteNot := not_mem_next next
  have recipient : F.start.context.recipient = manager := eq_of_beq frame.runsAs
  obtain ⟨_, sameExit, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F resumed).mpr resumedF
  have finishedR : Frame.rawFinished resumed.exit = true := sameExit ▸ finished
  have rulesR : resumed.start.context.block.rules.stateGas = none := rcx ▸ frame.noStateGas
  -- the resumed node runs no call
  have resumedQuiet : IsCallNode resumed = false := by
    obtain ⟨pre, eq, quiet⟩ := id q1
    cases pre with
    | nil =>
      have same : n1 = resumed := by
        have a := Blanc.Chain.spine_zero resumed.run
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
          rw [op] at hx
          cases hx
    | cons a rest =>
      have same : a = resumed := by
        have z := Blanc.Chain.spine_zero resumed.run
        rw [← eq, List.cons_append] at z
        exact Option.some.inj z
      subst same
      have q := quiet a List.mem_cons_self
      cases call : IsCallNode a with
      | false => rfl
      | true => rw [call, Bool.true_or] at q; cases q
  -- every call of the frame is the before hook's or after its return
  have later {c : Frame.Run.Node} (cF : c ∈ Frame.Run.spine F.run) (call : IsCallNode c = true) :
      c = site ∨ c ∈ Frame.Run.spine resumed.run := by
    obtain ⟨pre, eq, quiet⟩ := id toSite
    rw [← eq, spine_of_parentNext_some next, List.mem_append, List.mem_cons] at cF
    rcases cF with inPre | here | after
    · have q := quiet c inPre
      rw [call, Bool.true_or] at q
      cases q
    · exact Or.inl here
    · exact Or.inr after
  obtain ⟨_, lo, hi, _⟩ := manager_modifyLiquidity_parameters frame finished sized sel
  have unlockedF : Unlocked (nodeWorldN F) := (manager_modifyLiquidity_parameters frame finished sized sel).1
  have unlockedSite : Unlocked (nodeWorldN site) := by
    unfold nodeWorldN
    rw [siteWorld]
    exact unlockedF
  obtain ⟨Q, splitR, siteQ⟩ := spine_prefix_of_call siteF next
  have unlockedR (hP : ∃ P, Frame.Run.spine F.run = P ++ Frame.Run.spine n.run ∧ site ∈ P) :
      Unlocked (nodeWorldN resumed) :=
    (keep site (Or.inl hP) siteCall).2 resumed next unlockedSite
  -- the walk from the resumed node to the delta join
  have ck : frameKey resumed = frameKey F := by unfold frameKey; rw [rcx]
  have joinAt {b : Frame.Run.Node} (bR : b ∈ Frame.Run.spine resumed.run)
      (bb : (IsCallNode b || IsFinishNode b) = true) :
      ∃ ne nf nj r off len liq c0 c1 x y z pd Wf Wc, LiquidityJoinAtB resumed ne nf nj (frameKey F)
        (liquidityInputParams F.start.context.calldata) r off len liq c0 c1 x y z pd Wf Wc := by
    obtain ⟨n0, off, len, B⟩ := LiquidityBodyAt.ofEntry (F := resumed) (m := b) q1 run1 (cx1.trans rcx.symm) w1
      small1 (by rw [ck]; exact st1) (by rw [rcx]; exact decoded) (by rw [rcx]; exact pool1) free1
      (by rw [rcx]; exact recipient) (by rw [rcx]; exact lo) (by rw [rcx]; exact hi) bR bb
    obtain ⟨ne, nf, nj, liq, c0, c1, x, y, z, pd, Wf, Wc, J⟩ := B.join bR bb
    rw [ck, rcx] at J
    exact ⟨ne, nf, nj, _, off, len, liq, c0, c1, x, y, z, pd, Wf, Wc, J⟩
  -- the frame's pool is listed and initialised before the hook call
  obtain ⟨_, idSite, baseSite, price, -⟩ :=
    manager_modifyLiquidity_before frame finished sized sel siteF (by rw [siteCall, Bool.true_or])
  have pendStart (hprev : prev = some site) (c : Address) :
      (pendingOf c F.start.context (startSpawnN prev) : ℚ) = 0 := by
    rw [hprev]
    change (pendingOf c F.start.context (nodeSpawn site) : ℚ) = 0
    rw [spawn, beforeLiquidity_pending_zero selector c _]
    rfl
  -- the segment from the hook's return to the after-hook call or the return
  have firstSeg (hprev : prev = some site) (resumedN : resumed ∈ Frame.Run.spine n.run)
      (words : WordsEq (nodeWorldN n) (nodeWorldN resumed)) (seg : segPreN n m = segPreN resumed m)
      (unlockedN : Unlocked (nodeWorldN n)) (endR : SegEndN resumed m)
      (priorR : PriorFrameHashes F resumed S) (keepR : PriorKeepsPrice F resumed S)
      (freshR : FreshZero S (segPreN resumed m) (nodeWorldN resumed))
      (parseR : ParseZero S (S ++ segPreN resumed m) (nodeWorldN resumed))
      (relR : RelOn S (nodeWorldN resumed) G) :
      ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SessionEffect F S prev n m G G' := by
    have apartR : PreApart (S ++ segPreN resumed m ++ constantPres) := seg ▸ apart
    obtain ⟨ne, nf, nj, r, off, len, liq, c0, c1, x, y, z, pd, Wf, Wc, J⟩ := joinAt endR.1 endR.2.1
    have ahead : m ∈ Frame.Run.spine nj.run := J.path.boundary endR.1 endR.2.1
    obtain ⟨transient, segment⟩ := refineB F resumed ne nf nj r _ off len liq c0 c1 x y z pd Wf Wc frame finished
      static sized sel resumedF rcx (Or.inr ⟨site, siteF, by rw [siteCall, Bool.true_or], next⟩) J
    obtain ⟨G1, rel1, book1, persistent1, price1⟩ :=
      segment S m G endR ahead priorR keepR apartR freshR parseR relR
    rw [← seg] at rel1 book1 persistent1 price1
    have beforeS : ∀ x ∈ segPreN F site, x ∈ S := PriorFrameHashes.segPreN_of_call siteF next priorR
    have listedS : frameKey F ∈ poolKeysOf S := mem_poolKeysOf_iff.mpr ⟨beforeS _ idSite, beforeS _ baseSite⟩
    have listed : frameKey F ∈ poolKeysOf (S ++ segPreN n m) :=
      mem_poolKeysOf_iff.mpr ⟨List.mem_append_left _ (beforeS _ idSite), List.mem_append_left _ (beforeS _ baseSite)⟩
    have priceR : ∀ key, poolPre key ∈ S → sqrtPrice (nodeWorldN n) key ≠ 0 →
        sqrtPrice (nodeWorldN resumed) key ≠ 0 := fun key _ nz => by
      unfold sqrtPrice slot0 at nz ⊢
      rwa [words.1]
    obtain ⟨-, -, ord⟩ := RelOn.frameKey_initialized (F := F) (n := nj) rel1
      (fun base nz => price1 _ base (keepR (mem_poolKeysOf_iff.mp listedS).2 nz)) price listed
    have distinct : (frameKey F).currency0 ≠ (frameKey F).currency1 := fun same => by
      rw [same] at ord
      exact lt_irrefl _ ord
    obtain ⟨cur0, cur1⟩ := J.currencies rcx
    have bookN : ∀ c, book (S ++ segPreN n m) (nodeWorldN nj) G1 c +
        deltaSide (frameKey F) (liquidityJoinDelta pd c0 c1) c ≤ book S (nodeWorldN n) G c := fun c => by
      rw [← book_words words]
      exact book1 c
    have transientN : ∀ k, tload manager (nodeWorldN nj) k = tload manager (nodeWorldN n) k :=
      fun k => (transient k).trans (words.2 k)
    have persistentN : ∀ k < 2 ^ 256, ¬ StoreOrigin (S ++ segPreN n m) k →
        sload manager (nodeWorldN nj) k = sload manager (nodeWorldN n) k :=
      fun k lt free => (persistent1 k lt free).trans (words.1 k)
    have priceN : ∀ key, poolPre key ∈ S → sqrtPrice (nodeWorldN n) key ≠ 0 →
        sqrtPrice (nodeWorldN nj) key ≠ 0 :=
      fun key base nz => price1 key (List.mem_append_left _ base) (priceR key base nz)
    let d := liquidityJoinDelta pd c0 c1
    let Mf := nf.start.state.memory
    by_cases called : F.start.context.caller.toU256 ≠ (Mf.wordAt 0x120).and mask160W ∧
        ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) ≠ 0
    · obtain ⟨site2, sp2, out, hookDelta, callerDelta, resumed2, last, toSite2, atWorld, spawn2, _, _, value2, _,
          packet, nextSite2, _, tail, ret, _, _, _, _, _, _, which⟩ :=
        J.afterHook_call finishedR ahead endR.2.1 rulesR (rcx ▸ called)
      rw [rcx] at packet
      have site2Call := (callNode_resumed_kind spawn2 nextSite2).1
      have site2R : site2 ∈ Frame.Run.spine resumed.run :=
        mem_spine_trans (J.path.suffix.subset (spine_self_mem nj)) (toSite2.suffix.subset (spine_self_mem site2))
      have atSite : m = site2 := by
        rcases which with here | atLast
        · exact here
        · exfalso
          subst atLast
          have lastIn : m ∈ Frame.Run.spine site2.run := by
            rw [spine_of_parentNext_some nextSite2]
            exact List.mem_cons_of_mem _ (tail.suffix.subset (spine_self_mem m))
          have differ : site2 ≠ m := fun same => runSpine_last_parentNext ret (same ▸ nextSite2)
          rcases endR.2.2.2 site2 site2R lastIn differ with quiet | ⟨same, _⟩
          · rw [site2Call, Bool.true_or] at quiet
            cases quiet
          · rw [same, resumedQuiet] at site2Call
            cases site2Call
      subst atSite
      have world : nodeWorldN m = nodeWorldN nj := atWorld
      have synced : syncedCurrency (nodeWorldN m) = syncedCurrency (nodeWorldN n) := by
        unfold syncedCurrency
        rw [world, transientN]
      refine ⟨G1, posting_tail_effect (L := []) rel1 bookN transientN (show Postings _ [] _ from world)
        (fun _ h => nomatch h) (by decide) unlockedN (fun c => ?_) (fun k lt free => world ▸ persistentN k lt free)
        (fun key base nz => world ▸ priceN key base nz) apart fresh⟩
      have pending := packet.pending_side (ctx := F.start.context) frame.runsAs cur0 cur1 c
      rw [← spawn2] at pending
      rw [pending, spawn2, packet.openedAllow_zero value2 c, pendStart hprev c]
      have credit := creditStatic_nonneg_of_synced (F := F) (prev := prev) synced c
      unfold postedSum
      simp only [List.map_nil, List.sum_nil, Nat.cast_zero, add_zero, zero_add]
      change deltaSide (frameKey F) d c ≤ deltaSide (frameKey F) d c + _
      linarith
    · have skipAfter : F.start.context.caller.toU256 = (Mf.wordAt 0x120).and mask160W ∨
          ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) = 0 := by
        by_cases same : F.start.context.caller.toU256 = (Mf.wordAt 0x120).and mask160W
        · exact Or.inl same
        · exact Or.inr (by by_contra flag; exact called ⟨same, flag⟩)
      obtain ⟨first', toFirst, _, ret, posted, _, _⟩ := J.afterSkip_finish finishedR ahead endR.2.1 (rcx ▸ skipAfter)
      rw [rcx] at posted
      have firstN : first' ∈ Frame.Run.spine n.run :=
        mem_spine_trans resumedN (mem_spine_trans (J.path.suffix.subset (spine_self_mem nj))
          (toFirst.suffix.subset (spine_self_mem first')))
      obtain ⟨chain, chainListed⟩ := LiquidityPosted.postings posted recipient firstN finish.2.1 apart
      rw [cur0, cur1] at chain chainListed
      have noSpawn := nodeSpawn_eq_none_of_not_call (runSpine_last_isCallNode ret)
      have synced : syncedCurrency (nodeWorldN m) = syncedCurrency (nodeWorldN n) := by
        unfold syncedCurrency syncedCurrencySlot
        rw [show nodeWorldN m = m.start.state.world from rfl,
          chain.const apart chainListed "Currency" (Or.inr (Or.inl rfl))]
        rw [show nj.start.state.world = nodeWorldN nj from rfl, transientN]
      refine ⟨G1, posting_tail_effect rel1 bookN transientN chain chainListed le_rfl unlockedN (fun c => ?_)
        (fun k lt free => (chain.sload k).trans (persistentN k lt free))
        (fun key base nz => by
          unfold sqrtPrice slot0
          rw [show nodeWorldN m = m.start.state.world from rfl, chain.sload]
          exact priceN key base nz) apart fresh⟩
      rw [postedSum_liquidityPostings_side distinct _ _ (d := d) (fun i => by rw [balanceDeltaPart_zero, zero_add]) c,
        noSpawn, pendStart hprev c]
      have credit := creditStatic_nonneg_of_synced (F := F) (prev := prev) synced c
      change deltaSide (frameKey F) d c + (0 : ℚ) + (0 : ℚ) ≤ deltaSide (frameKey F) d c + (0 : ℚ) + _
      linarith
  -- the segment after the after-hook call
  have afterSeg {c : Frame.Run.Node} (hprev : prev = some c) (cR : c ∈ Frame.Run.spine resumed.run)
      (kind : (IsRanCall c = true ∧ c.parentNext = some n) ∨ (IsDoneCall c = true ∧ c = n)) :
      ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SessionEffect F S prev n m G G' := by
    have cF : c ∈ Frame.Run.spine F.run := mem_spine_trans resumedF cR
    have cCall : IsCallNode c = true := by
      rcases kind with ⟨ran, _⟩ | ⟨done, _⟩
      · exact (isRanCall_isCallNode ran).1
      · exact isDoneCall_isCall done
    have cBound : (IsCallNode c || IsFinishNode c) = true := by rw [cCall, Bool.true_or]
    obtain ⟨ne, nf, nj, r, off, len, liq, c0, c1, x, y, z, pd, Wf, Wc, J⟩ := joinAt cR cBound
    have cAhead : c ∈ Frame.Run.spine nj.run := J.path.boundary cR cBound
    have notLast {l : HaltOp} (ret : SFunc.RunSpine cert c (.last l) none) : False := by
      rcases kind with ⟨_, next'⟩ | ⟨done, rfl⟩
      · exact runSpine_last_parentNext ret next'
      · have one := finish.1
        rw [spine_of_runSpine_last ret, List.mem_singleton] at one
        have notDone := finish.2.2.1 one
        rw [one] at notDone
        rw [notDone] at done
        cases done
    let Mf := nf.start.state.memory
    by_cases called : F.start.context.caller.toU256 ≠ (Mf.wordAt 0x120).and mask160W ∧
        ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) ≠ 0
    swap
    · have skipAfter : F.start.context.caller.toU256 = (Mf.wordAt 0x120).and mask160W ∨
          ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) = 0 := by
        by_cases same : F.start.context.caller.toU256 = (Mf.wordAt 0x120).and mask160W
        · exact Or.inl same
        · exact Or.inr (by by_contra flag; exact called ⟨same, flag⟩)
      obtain ⟨_, _, _, ret, _⟩ := J.afterSkip_finish finishedR cAhead cBound (rcx ▸ skipAfter)
      exact (notLast ret).elim
    obtain ⟨site2, sp2, out, hookDelta, callerDelta, resumed2, last, toSite2, atWorld, spawn2, _, _, _, _, packet,
        nextSite2, _, tail, ret, posted, _, _, sum, _, _, which⟩ :=
      J.afterHook_call finishedR cAhead cBound rulesR (rcx ▸ called)
    rw [rcx] at packet posted
    have isSite : c = site2 := which.resolve_right (fun atLast => notLast (atLast ▸ ret))
    subst isSite
    obtain ⟨transient, -⟩ := refineB F resumed ne nf nj r _ off len liq c0 c1 x y z pd Wf Wc frame finished
      static sized sel resumedF rcx (Or.inr ⟨site, siteF, by rw [siteCall, Bool.true_or], next⟩) J
    have nR : n ∈ Frame.Run.spine resumed.run := by
      rcases kind with ⟨_, next'⟩ | ⟨_, rfl⟩
      · refine mem_spine_trans cR ?_
        rw [spine_of_parentNext_some next']
        exact List.mem_cons_of_mem _ (spine_self_mem _)
      · exact cR
    obtain ⟨R', hR'⟩ := Keys.spine_split_of_mem nR
    have unlockedRes := unlockedR ⟨Q ++ R', by rw [splitR, hR', List.append_assoc], List.mem_append_left _ siteQ⟩
    have unlockedC : Unlocked (nodeWorldN c) := by
      unfold Unlocked at unlockedRes ⊢
      rw [show nodeWorldN c = nodeWorldN nj from atWorld, transient]
      exact unlockedRes
    -- the segment starts at the resumption, or at the call when it finished at entry
    have words : WordsEq (nodeWorldN n) resumed2.start.state.world := by
      rcases kind with ⟨_, next'⟩ | ⟨done, rfl⟩
      · cases Option.some.inj (next'.symm.trans nextSite2)
        exact WordsEq.refl _
      · exact WordsEq.of_kept (parentNext_done_keeps done nextSite2 (Or.inr code))
    have resumedIn : resumed2 ∈ Frame.Run.spine n.run := by
      rcases kind with ⟨_, next'⟩ | ⟨_, rfl⟩
      · cases Option.some.inj (next'.symm.trans nextSite2)
        exact spine_self_mem _
      · rw [spine_of_parentNext_some nextSite2]
        exact List.mem_cons_of_mem _ (spine_self_mem _)
    have atLast : m = last := by
      have inResumed : m ∈ Frame.Run.spine resumed2.run := by
        rcases kind with ⟨_, next'⟩ | ⟨done, rfl⟩
        · cases Option.some.inj (next'.symm.trans nextSite2)
          exact finish.1
        · have mem := finish.1
          rw [spine_of_parentNext_some nextSite2, List.mem_cons] at mem
          refine mem.resolve_left (fun same => ?_)
          have notDone := finish.2.2.1 same
          rw [same] at notDone
          rw [notDone] at done
          cases done
      have one := tail.boundary inResumed finish.2.1
      rwa [spine_of_runSpine_last ret, List.mem_singleton] at one
    subst atLast
    have unlockedN : Unlocked (nodeWorldN n) := by
      rcases kind with ⟨_, next'⟩ | ⟨_, rfl⟩
      · obtain ⟨P, split, member⟩ := spine_prefix_of_call cF next'
        exact (keep c (Or.inl ⟨P, split, member⟩) cCall).2 n next' unlockedC
      · exact unlockedC
    obtain ⟨_, idSeen, baseSeen, _, -⟩ := manager_modifyLiquidity_before frame finished sized sel cF cBound
    have before : ∀ x ∈ segPreN F c, x ∈ S := by
      rcases kind with ⟨_, next'⟩ | ⟨_, rfl⟩
      · exact PriorFrameHashes.segPreN_of_call cF next' prior
      · exact PriorFrameHashes.segPreN_of_doneCall cF cCall prior
    obtain ⟨-, -, ord⟩ := RelOn.frameKey_initialized rel keepPrice price
      (mem_poolKeysOf_iff.mpr ⟨before _ idSeen, before _ baseSeen⟩)
    have distinct : (frameKey F).currency0 ≠ (frameKey F).currency1 := fun same => by
      rw [same] at ord
      exact lt_irrefl _ ord
    obtain ⟨cur0, cur1⟩ := J.currencies rcx
    obtain ⟨chain, chainListed⟩ := LiquidityPosted.postings posted recipient resumedIn finish.2.1 apart
    rw [cur0, cur1] at chain chainListed
    have noSpawn := nodeSpawn_eq_none_of_not_call (runSpine_last_isCallNode ret)
    have synced : syncedCurrency (nodeWorldN m) = syncedCurrency (nodeWorldN n) := by
      unfold syncedCurrency syncedCurrencySlot
      rw [show nodeWorldN m = m.start.state.world from rfl,
        chain.const apart chainListed "Currency" (Or.inr (Or.inl rfl)), words.2]
    refine posting_segment_effect words chain chainListed le_rfl unlockedN (fun a => ?_) apart fresh parse rel
    have pending := packet.pending_side (ctx := F.start.context) frame.runsAs cur0 cur1 a
    rw [postedSum_liquidityPostings_side distinct _ _ sum a, noSpawn, hprev]
    change _ ≤ (pendingOf a F.start.context (nodeSpawn c) : ℚ) + _
    rw [spawn2, pending]
    have credit := creditStatic_nonneg_of_synced (F := F) (prev := some c) synced a
    change deltaSide (frameKey F) _ a + (0 : ℚ) + (0 : ℚ) ≤ deltaSide (frameKey F) _ a + _
    linarith
  rcases start with ⟨h, _⟩ | ⟨c, hprev, cF, ran, nextC⟩ | ⟨hprev, _, done⟩
  · exact (notNone h).elim
  · rcases later cF (isRanCall_isCallNode ran).1 with same | cR
    · rw [same] at hprev nextC
      have atR : n = resumed := Option.some.inj (nextC.symm.trans next)
      have words : WordsEq (nodeWorldN n) (nodeWorldN resumed) := by rw [atR]; exact WordsEq.refl _
      have seg : segPreN n m = segPreN resumed m := by rw [atR]
      have unlockedN : Unlocked (nodeWorldN n) := by
        rw [atR]
        exact unlockedR ⟨Q, by rw [splitR, atR], siteQ⟩
      rw [atR] at finish prior keepPrice fresh parse rel
      exact firstSeg hprev (by rw [atR]; exact spine_self_mem _) words seg unlockedN finish prior keepPrice
        fresh parse rel
    · exact afterSeg hprev cR (Or.inl ⟨ran, nextC⟩)
  · rcases later nF (isDoneCall_isCall done) with same | nR
    · have nextN : n.parentNext = some resumed := by rw [same]; exact next
      have nCall := isDoneCall_isCall done
      have words : WordsEq (nodeWorldN n) (nodeWorldN resumed) :=
        WordsEq.of_kept (parentNext_done_keeps done nextN (Or.inr code))
      have resumedN : resumed ∈ Frame.Run.spine n.run := by
        rw [spine_of_parentNext_some nextN]
        exact List.mem_cons_of_mem _ (spine_self_mem _)
      have mR : m ∈ Frame.Run.spine resumed.run := by
        have mem := finish.1
        rw [spine_of_parentNext_some nextN, List.mem_cons] at mem
        refine mem.resolve_left (fun e => ?_)
        have notDone := finish.2.2.1 e
        rw [e] at notDone
        rw [notDone] at done
        cases done
      obtain ⟨P1, h1⟩ := Keys.spine_split_of_mem nF
      have noneN : hashedAt? (bare n) = none := hashedAt_none_of_callNode nCall
      have fmR {P : List Frame.Run.Node} (hP : Frame.Run.spine F.run = P ++ Frame.Run.spine resumed.run) :
          P.filterMap (fun w => hashedAt? (bare w)) = P1.filterMap (fun w => hashedAt? (bare w)) := by
        rw [prefix_through_call nextN hP h1, List.filterMap_append,
          List.filterMap_cons_none (f := fun w => hashedAt? (bare w)) noneN, List.filterMap_nil, List.append_nil]
      have seg : segPreN n m = segPreN resumed m := by
        obtain ⟨T, hT⟩ := Keys.spine_split_of_mem mR
        have le : (Frame.Run.spine m.run).length ≤ (Frame.Run.spine resumed.run).length := by
          rw [hT, List.length_append]
          omega
        unfold segPreN segNodes
        rw [spine_of_parentNext_some nextN, List.length_cons, Nat.succ_sub le, List.take_succ_cons,
          List.filterMap_cons_none (f := fun w => hashedAt? (bare w)) noneN]
      have endR : SegEndN resumed m := by
        refine ⟨mR, finish.2.1, fun e => ?_, fun x xR mx ne => ?_⟩
        · rw [e]
          cases d : IsDoneCall resumed with
          | false => rfl
          | true => rw [isDoneCall_isCall d] at resumedQuiet; cases resumedQuiet
        · rcases finish.2.2.2 x (mem_spine_trans resumedN xR) mx ne with q | ⟨e, _⟩
          · exact Or.inl q
          · exact absurd (e ▸ xR) (not_mem_next nextN)
      have priorR : PriorFrameHashes F resumed S := fun P hP x hx => prior P1 h1 x (by rw [← fmR hP]; exact hx)
      have keepR : PriorKeepsPrice F resumed S := fun base nz => by
        have kept := keepPrice base nz
        unfold sqrtPrice slot0 at kept ⊢
        rwa [words.1]
      have freshR : FreshZero S (segPreN resumed m) (nodeWorldN resumed) := fun x hx nS nC j hj => by
        obtain ⟨a, b⟩ := fresh x (seg ▸ hx) nS nC j hj
        exact ⟨(words.1 _).trans a, (words.2 _).trans b⟩
      have parseR : ParseZero S (S ++ segPreN resumed m) (nodeWorldN resumed) := by
        obtain ⟨p1, p2, p3⟩ := parse
        rw [seg] at p1 p2 p3
        refine ⟨fun h hT hS c pre => ?_, fun key hT hS => ?_, fun key hT k a b c' j hj => ?_⟩
        · have zero := p1 h hT hS c pre
          unfold claimBalance at zero ⊢
          rw [words.1]
          exact zero
        · rw [viewOn_words words, poolStoreOn_words words]
          exact p2 key hT hS
        · rw [words.1]
          exact p3 key hT k a b c' j hj
      exact firstSeg (by rw [hprev, same]) resumedN words seg (by rw [same]; exact unlockedSite) endR priorR keepR
        freshR parseR (relOn_words words rel)
    · exact afterSeg hprev nR (Or.inr ⟨done, rfl⟩)

/-- **Every finished `PoolManager.modifyLiquidity` frame satisfies `SessionRulesAt F`**, given the
body's store refinement from the frame entry (`ModifyLiquidityRefines`) and from the node resuming
after an enabled before hook (`ModifyLiquidityRefinesB`): `segmentRulesAt_modifyLiquidity_of` with
the resumed segments of `modifyLiquidityResumeRules_of`. -/
theorem segmentRulesAt_modifyLiquidity_ofB {F : Frame.Run.Node} (refine : ModifyLiquidityRefines)
    (refineB : ModifyLiquidityRefinesB) (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda) :
    SessionRulesAt F :=
  segmentRulesAt_modifyLiquidity_of refine (modifyLiquidityResumeRules_of refineB sel) sel

end Blanc.V4.Proof
