import Blanc.Uniswap.V4.Proof.F7SkipBefore
import Blanc.Uniswap.V4.Proof.SwapEndpoint

/-!
# F7's core and output from a delta join

`f7Core_ofJoin`: under `F7Statement`'s premises for an update segment starting at a node `R` (the
frame entry, or the node resuming after the before hook), with the delta join reached from `R`
(`LiquidityJoinAtB`), the frame satisfies `F7Core` for the segment's end, its caller's posting is
the first word it returns (conjunct 3), and the second is the fees at the update node
(conjunct 4). `f7Core_skipBefore` is the case of a frame that skips the before hook, at `R = F`.

The segment's join refines the model step (`modifyLiquidity_join_step`), read at the world by
`liquidityJoin_readers`. After the join either no after hook runs (`afterSkip_finish`: the segment
ends at the frame's `RETURN`, the tail posts nothing to the hook and only transient words move), or
the after hook is called (`afterHook_call`: the segment ends at the call, in the join's world, and
the tail after it posts the hook's and the caller's halves, which add up to the joined delta). On
both paths the tail's room condition holds (after the hook, because its reply is below `2^63`
bytes, `FrameSized`), so the output is the caller's delta and the fees (`liquidityReturned_tail`).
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

/-- The after-callback test of `liquidityAfterCall`. -/
def afterCallTest (F x : Frame.Run.Node) : Bool :=
  IsCallNode x && match nodeSpawn x with
    | some s => decide (calldataSelector s.child.message.context.calldata = liquidityAfterSel F)
    | none => false

theorem liquidityAfterCall_eq (F : Frame.Run.Node) :
    liquidityAfterCall F = (Frame.Run.spine F.run).find? (afterCallTest F) := rfl

/-- The hook word and the change word of the record's memory at a join with its record at `r`,
reached from a start node `R` in the frame's context. -/
theorem _root_.Blanc.Lift.UniswapV4.PoolManager.LiquidityJoinAtB.words {F R ne nf nj : Frame.Run.Node}
    {p : ModifyLiquidityParams} {r : Nat} {off len liq c0 c1 x y z pd : U256} {Wf Wc : World}
    (J : LiquidityJoinAtB R ne nf nj (frameKey F) p r off len liq c0 c1 x y z pd Wf Wc)
    (cx : R.start.context = F.start.context) :
    nf.start.state.memory.wordAt 0x120 = UniswapV4.PoolManager.calldataWord F.start.context.calldata 132 ∧
      nf.start.state.memory.wordAt 0x180 = (liquidityInputParams F.start.context.calldata).liquidityDelta := by
  obtain ⟨keyMem, decoded, pool⟩ := J.record.entry.positionMemory.pool
  rw [cx] at decoded pool
  have low := J.record.entry.positionMemory.low
  have word (k : Nat) (lo : 0x80 + 32 ≤ k) (hi : k + 32 ≤ 0x1c0) :
      nf.start.state.memory.wordAt k = (liquidityPoolMemory keyMem F.start.context.calldata).wordAt k := by
    rw [Memory.wordAt_eq_of_agreeOn_off J.record.memory (by omega) (by omega),
      Memory.wordAt_eq_of_agreeOn_off pool (by omega) (by omega)]
  refine ⟨?_, ?_⟩
  · rw [word 0x120 (by decide) (by decide)]
    unfold liquidityPoolMemory
    dsimp only
    iterate 3 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; omega))]
    unfold liquidityInputMemory
    dsimp only
    iterate 4 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega))]
    rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; omega))]
    exact decoded.hooks
  · rw [word 0x180 (by decide) (by decide)]
    unfold liquidityPoolMemory
    dsimp only
    iterate 3 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; omega))]
    unfold liquidityInputMemory
    dsimp only
    rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), Memory.wordAt_write_self]

/-- **F7's core and output from a delta join**, reached from a start node `R` of the frame: the
frame entry (when it skips the before hook) or the node resuming after the before hook. The update
node `u` has `R`'s world, the updated node is the first boundary from `R`, the after-callback is
found from `R`, and the update segment `R … m` carries the segment premises; then `F7Core F m`
holds, the caller's posting is the first returned word, and the second is the fees at `u`. -/
theorem f7Core_ofJoin {F R u ne nf nj : Frame.Run.Node} {S : List Bytes} {m last : Frame.Run.Node} {G : Ghost}
    {r : Nat} {off len liq c0 c1 x y z pd : U256} {Wf Wc : World}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (RF : R ∈ Frame.Run.spine F.run) (rcx : R.start.context = F.start.context)
    (start : R = F ∨ ∃ c ∈ Frame.Run.spine F.run, (IsCallNode c || IsFinishNode c) = true ∧ c.parentNext = some R)
    (Rquiet : IsCallNode R = false)
    (J : LiquidityJoinAtB R ne nf nj (frameKey F) (liquidityInputParams F.start.context.calldata) r off len liq
      c0 c1 x y z pd Wf Wc)
    (updU : liquidityUpdateNode F = some u) (wu : nodeWorldN u = nodeWorldN R)
    (entryWorld : ¬ hookRunsBefore F → nodeWorldN R = nodeWorldN F)
    (updated : ∀ b, QuietPrefix R b → (IsCallNode b || IsFinishNode b) = true → liquidityUpdatedNode F = some b)
    (afterFrom : (Frame.Run.spine F.run).find? (afterCallTest F) = (Frame.Run.spine R.run).find? (afterCallTest F))
    (finish : SegEndN R m) (final : finalNode F = some last)
    (prior : PriorFrameHashes F R S) (keepPrice : PriorKeepsPrice F R S)
    (apart : PreApart (S ++ segPreN R last ++ f7Cells F ++ constantPres))
    (fresh : FreshZero S (segPreN R m) (nodeWorldN R))
    (parse : ParseZero S (S ++ segPreN R m) (nodeWorldN R)) (rel : RelOn S (nodeWorldN R) G)
    (listed : frameKey F ∈ poolKeysOf (S ++ segPreN R m))
    (priceR : sqrtPrice F.start.state.world (frameKey F) ≠ 0 → sqrtPrice (nodeWorldN R) (frameKey F) ≠ 0) :
    F7Core F m ∧ (∀ i, callerPosted F i = liquidityReturned F 0 i) ∧
      ∀ u, liquidityUpdateNode F = some u → ∀ i,
        liquidityReturned F 1 i = (feesOwedToPosition (nodeWorldN u) (sideCurrency (frameKey F) i) (liquidityPos F) : Int) := by
  have member : m ∈ Frame.Run.spine F.run := mem_spine_trans RF finish.1
  have bound := finish.2.1
  obtain ⟨_, sameExit, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F R).mpr RF
  have finishedR : Frame.rawFinished R.exit = true := sameExit ▸ finished
  have rulesR : R.start.context.block.rules.stateGas = none := rcx ▸ frame.noStateGas
  have recipient : F.start.context.recipient = manager := eq_of_beq frame.runsAs
  have hcode : F.start.context.code = Blanc.Lift.UniswapV4.PoolManager.code := frame.code.trans code_eq_managerCode.symm
  obtain ⟨addr, -, -, price, -⟩ := manager_modifyLiquidity_before frame finished sized sel member bound
  have ahead : m ∈ Frame.Run.spine nj.run := J.path.boundary finish.1 bound
  have lastM : last ∈ Frame.Run.spine m.run := last_mem_of_final member final
  have apartM : PreApart (S ++ segPreN R m ++ constantPres) := preApart_sub apart (by
    intro b hb
    rcases List.mem_append.mp hb with left | const
    · rcases List.mem_append.mp left with old | seen
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ old))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (segPreN_subset_end lastM seen)))
    · exact List.mem_append_right _ const)
  obtain ⟨transient, stepAll⟩ := modifyLiquidity_join_step F R ne nf nj r _ off len liq c0 c1 x y z pd Wf Wc
    frame finished sized sel rcx start J
  obtain ⟨G1, rel1, -, -, price1, s, s', I, Rf, stepM, -, R', -, base, lowSeen, upSeen, posSeen, keySeen, ck, paid⟩ :=
    stepAll S m G finish ahead prior keepPrice apartM fresh parse rel
  obtain ⟨-, -, ord⟩ := RelOn.frameKey_initialized (F := F) rel1 (fun base nz => price1 _ base (priceR nz)) price listed
  have distinct : (frameKey F).currency0 ≠ (frameKey F).currency1 := fun same => by
    rw [same] at ord
    exact lt_irrefl _ ord
  obtain ⟨r1, r2, r6, r7, r4⟩ := liquidityJoin_readers I Rf stepM R' base lowSeen upSeen posSeen keySeen ck distinct
  obtain ⟨cast0, cast1⟩ := J.casts ahead bound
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
  obtain ⟨cur0, cur1⟩ := J.currencies rcx
  obtain ⟨hookWord, deltaWord⟩ := J.words rcx
  let Mf := nf.start.state.memory
  have hookAddr : (Mf.wordAt 0x120).toAddress = (frameKey F).hooks := by rw [hookWord]; exact addr
  -- the listed read cells
  have cells (b : Bytes) (hb : b ∈ f7Cells F) : b ∈ S ++ segPreN R last ++ f7Cells F := List.mem_append_right _ hb
  have callerCell (i : Fin 2) : deltaPre F.start.context.caller (sideCurrency (frameKey F) i) ∈
      S ++ segPreN R last ++ f7Cells F := by
    apply cells
    unfold f7Cells sideCurrency
    by_cases h : i = 0
    · rw [ite_eq_left h]; exact List.mem_cons_self
    · rw [ite_eq_right h]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have hookCell (i : Fin 2) : deltaPre (frameKey F).hooks (sideCurrency (frameKey F) i) ∈
      S ++ segPreN R last ++ f7Cells F := by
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
    rw [wu, (same i).1]
    refine ⟨r1, ?_, fun h => noAdjust h i, fun h => adjust h i, fun all => ?_, fun pos => ?_, entryWorld⟩
    · rw [shares i, joinPart i]
      exact r2 i
    · rw [shares i, joinPart i]
      exact r6 all i
    · rw [(same i).2.1, (same i).2.2]
      exact r7 pos i
  -- the output, from the tail's caller delta and its room
  have output {first : Frame.Run.Node} {W : World} {hookDelta callerDelta : U256} {ok : Prop}
      (posted : LiquidityPosted F.start.context first last W (Mf.wordAt 0x120).toAddress
        (Mf.wordAt 0xa0) (Mf.wordAt 0xc0) hookDelta callerDelta (feesDeltaWord c0 c1) ok) (room : ok)
      (firstF : first ∈ Frame.Run.spine F.run) :
      (∀ i, callerPosted F i = liquidityReturned F 0 i) ∧
        ∀ u', liquidityUpdateNode F = some u' → ∀ i,
          liquidityReturned F 1 i = (feesOwedToPosition (nodeWorldN u') (sideCurrency (frameKey F) i) (liquidityPos F) : Int) := by
    obtain ⟨-, -, hc⟩ := callerPosted_tail posted firstF hcode recipient final cur0 cur1 distinct apart
      (fun _ => callerCell0) (fun _ => callerCell1) callerCell
    refine ⟨fun i => (hc i).trans (liquidityReturned_tail posted room finished final i).1.symm, fun u' hu' i => ?_⟩
    cases Option.some.inj (hu'.symm.trans updU)
    rw [(liquidityReturned_tail posted room finished final i).2, feesPart i, paid i, wu]
    exact congrArg Nat.cast (r4 i).symm
  by_cases called : F.start.context.caller.toU256 ≠ (Mf.wordAt 0x120).and mask160W ∧
      ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) ≠ 0
  · -- the after hook is called: the segment ends at the call
    obtain ⟨site, sp, out, hookDelta, callerDelta, resumed, last', toSite, atWorld, spawn, -, -, -, -, packet,
        nextSite, result, tail, ret, posted, zero, reply, sum, -, -, which⟩ :=
      J.afterHook_call finishedR ahead bound rulesR (rcx ▸ called)
    rw [rcx] at packet posted
    have siteCall := (callNode_resumed_kind spawn nextSite).1
    have siteR : site ∈ Frame.Run.spine R.run :=
      mem_spine_trans (J.path.suffix.subset (spine_self_mem nj)) (toSite.suffix.subset (spine_self_mem site))
    have siteF : site ∈ Frame.Run.spine F.run := mem_spine_trans RF siteR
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
        · rw [siteCall, Bool.true_or] at quiet
          cases quiet
        · rw [entry, Rquiet] at siteCall
          cases siteCall
    subst atSite
    have resumedF : resumed ∈ Frame.Run.spine F.run := mem_spine_trans member (by
      rw [spine_of_parentNext_some nextSite]
      exact List.mem_cons_of_mem _ (spine_self_mem resumed))
    have lastF : last' ∈ Frame.Run.spine F.run := mem_spine_trans resumedF (tail.suffix.subset (spine_self_mem last'))
    have lastEq : last = last' := Option.some.inj (final.symm.trans (finalNode_of_last lastF (spine_of_runSpine_last ret)))
    subst lastEq
    have afterSome : liquidityAfterCall F = some m := by
      rw [liquidityAfterCall_eq, afterFrom]
      refine find_at_quiet_end (J.path.trans toSite) (afterCallTest_call F) ?_
      unfold afterCallTest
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
    obtain ⟨g, meter, sub, trail, hr⟩ := result
    have small : out.length < 2 ^ 63 :=
      sized.2 m member sp spawn out (by rw [hr]; rfl)
    refine ⟨common ?_ (fun k => by rw [show nodeWorldN m = nodeWorldN nj from atWorld]) (fun i => ?_)
      (fun na i => ?_) (fun ha i => ?_), output posted small resumedF⟩
    · exact updated m (J.path.trans toSite) bound
    · rw [hc i, hh i, add_comm]
      exact sum i
    · by_cases fr : ((Mf.wordAt 0x120).and mask160W).and (liquidityReturnFlag (Mf.wordAt 0x180)) = 0
      · rw [hh i, zero fr, balanceDeltaPart_zero]
      · exact absurd ⟨callerNe, afterBit, (bitIff _ (by split <;> decide)).mpr (by rw [← returnFlag]; exact fr)⟩ na
    · have fr : ((Mf.wordAt 0x120).and mask160W).and (liquidityReturnFlag (Mf.wordAt 0x180)) ≠ 0 := by
        rw [returnFlag]
        exact (bitIff _ (by split <;> decide)).mp ha.2.2
      obtain ⟨-, word⟩ := reply fr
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
    obtain ⟨first, toFirst, toM, ret, posted, -, -⟩ := J.afterSkip_finish finishedR ahead bound (rcx ▸ skipAfter)
    rw [rcx] at posted
    have lastEq : last = m := Option.some.inj (final.symm.trans (finalNode_of_last member (spine_of_runSpine_last ret)))
    subst lastEq
    have firstR : first ∈ Frame.Run.spine R.run :=
      mem_spine_trans (J.path.suffix.subset (spine_self_mem nj)) (toFirst.suffix.subset (spine_self_mem first))
    have firstF : first ∈ Frame.Run.spine F.run := mem_spine_trans RF firstR
    obtain ⟨chain, -⟩ := LiquidityPosted.postings posted recipient firstR bound apartM
    have afterNone : liquidityAfterCall F = none := by
      rw [liquidityAfterCall_eq, afterFrom]
      refine find_none_of_quiet_end (J.path.trans toM) (spine_of_runSpine_last ret) (afterCallTest_call F) ?_
      unfold afterCallTest
      rw [runSpine_last_isCallNode ret, Bool.false_and]
    have startHook : hookPostStart F = some u := by
      unfold hookPostStart
      rw [afterNone]
      exact updU
    have hh := hookPosted_tail posted firstF hcode recipient hookAddr cur0 cur1 distinct apart
      (fun _ => hookCell0) (fun _ => hookCell1) hookCell startHook (fun _ => by
        rw [wu]
        show delta (nodeWorldN R) _ _ = delta (nodeWorldN nj) _ _
        unfold delta
        rw [transient])
    have zeroPosted (i : Fin 2) : hookPosted F i = 0 := by rw [hh i, balanceDeltaPart_zero]
    obtain ⟨-, -, hc⟩ := callerPosted_tail posted firstF hcode recipient final cur0 cur1 distinct apart
      (fun _ => callerCell0) (fun _ => callerCell1) callerCell
    refine ⟨common ?_ (fun k => chain.sload k) (fun i => ?_) (fun _ i => zeroPosted i) (fun _ i => ?_),
      output posted trivial firstF⟩
    · exact updated _ (J.path.trans toM) bound
    · rw [hc i, zeroPosted i, add_zero]
    · rw [zeroPosted i]
      unfold hookReturned
      rw [afterNone]
      rfl

/-- **F7's core and output for a frame that skips the before hook.** -/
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
    F7Core F m ∧ (∀ i, callerPosted F i = liquidityReturned F 0 i) ∧
      ∀ u, liquidityUpdateNode F = some u → ∀ i,
        liquidityReturned F 1 i = (feesOwedToPosition (nodeWorldN u) (sideCurrency (frameKey F) i) (liquidityPos F) : Int) := by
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
  exact f7Core_ofJoin frame finished sized sel (spine_self_mem F) rfl (Or.inl rfl)
    (managerFrame_entry_not_call frame) J updU (entryWorld u hu) (fun _ => rfl)
    (fun b path bb => by
      unfold liquidityUpdatedNode
      rw [updU]
      exact firstBoundary_of_quiet frame hu path bb)
    rfl finish final prior keepPrice apart fresh parse rel
    (mem_poolKeysOf_iff.mpr ⟨List.mem_append_right _ idSeen, List.mem_append_right _ baseSeen⟩) id

/-! ## The after-callback, when the update segment ends at a call, is the frame's last call -/

/-- **F7's walk fact (a1)** for a frame `F` and the end `m` of its update segment: if `m` is a call,
it is the after-callback (`liquidityAfterCall`), and no node after it on the frame's spine calls. -/
def F7AfterLast (F m : Frame.Run.Node) : Prop :=
  IsCallNode m = true → liquidityAfterCall F = some m ∧
    ∀ x ∈ Frame.Run.spine m.run, x ≠ m → IsCallNode x = false

/-- **The walk fact (a1) from a delta join**, reached from a start node `R` of the frame (as in
`f7Core_ofJoin`): after the join, either the after hook is called, at the segment's end, and the
frame then runs quietly to its `RETURN`, or the segment ends at the `RETURN`, which is no call. -/
theorem afterLast_ofJoin {F R ne nf nj m : Frame.Run.Node}
    {r : Nat} {off len liq c0 c1 x y z pd : U256} {Wf Wc : World}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (RF : R ∈ Frame.Run.spine F.run) (rcx : R.start.context = F.start.context)
    (J : LiquidityJoinAtB R ne nf nj (frameKey F) (liquidityInputParams F.start.context.calldata) r off len liq
      c0 c1 x y z pd Wf Wc)
    (afterFrom : (Frame.Run.spine F.run).find? (afterCallTest F) = (Frame.Run.spine R.run).find? (afterCallTest F))
    (ahead : m ∈ Frame.Run.spine R.run) (bound : (IsCallNode m || IsFinishNode m) = true) : F7AfterLast F m := by
  intro mCall
  obtain ⟨_, sameExit, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F R).mpr RF
  have finishedR : Frame.rawFinished R.exit = true := sameExit ▸ finished
  have rulesR : R.start.context.block.rules.stateGas = none := rcx ▸ frame.noStateGas
  have aheadJ : m ∈ Frame.Run.spine nj.run := J.path.boundary ahead bound
  obtain ⟨-, deltaWord⟩ := J.words rcx
  by_cases called : F.start.context.caller.toU256 ≠ (nf.start.state.memory.wordAt 0x120).and mask160W ∧
      ((nf.start.state.memory.wordAt 0x120).and mask160W).and
        (liquidityAfterFlag (nf.start.state.memory.wordAt 0x180)) ≠ 0
  · obtain ⟨site, sp, -, -, -, resumed, last', toSite, -, spawn, -, -, -, -, packet, nextSite, -, tail, ret,
        -, -, -, -, -, -, which⟩ := J.afterHook_call finishedR aheadJ bound rulesR (rcx ▸ called)
    rw [rcx] at packet
    have siteCall := (callNode_resumed_kind spawn nextSite).1
    have atSite : m = site := by
      rcases which with here | atLast
      · exact here
      · subst atLast
        rw [runSpine_last_isCallNode ret] at mCall
        cases mCall
    subst atSite
    refine ⟨?_, fun x hx differ => ?_⟩
    · rw [liquidityAfterCall_eq, afterFrom]
      refine find_at_quiet_end (J.path.trans toSite) (afterCallTest_call F) ?_
      unfold afterCallTest
      rw [siteCall, spawn, Bool.true_and, decide_eq_true_iff, packet.selector, deltaWord]
      rfl
    · rw [spine_of_parentNext_some nextSite, List.mem_cons] at hx
      rcases hx with same | hx
      · exact absurd same differ
      obtain ⟨pre, eq, quiet⟩ := tail
      rw [← eq, spine_of_runSpine_last ret, List.mem_append, List.mem_singleton] at hx
      rcases hx with early | atLast
      · cases call : IsCallNode x with
        | false => rfl
        | true =>
          have q := quiet x early
          rw [call, Bool.true_or] at q
          cases q
      · rw [atLast]
        exact runSpine_last_isCallNode ret
  · have skipAfter : F.start.context.caller.toU256 = (nf.start.state.memory.wordAt 0x120).and mask160W ∨
        ((nf.start.state.memory.wordAt 0x120).and mask160W).and
          (liquidityAfterFlag (nf.start.state.memory.wordAt 0x180)) = 0 := by
      by_cases same : F.start.context.caller.toU256 = (nf.start.state.memory.wordAt 0x120).and mask160W
      · exact Or.inl same
      · exact Or.inr (by by_contra flag; exact called ⟨same, flag⟩)
    obtain ⟨-, -, -, ret, -, -, -⟩ := J.afterSkip_finish finishedR aheadJ bound (rcx ▸ skipAfter)
    rw [runSpine_last_isCallNode ret] at mCall
    cases mCall

/-- **The walk fact (a1) for a frame that skips the before hook.** -/
theorem afterLast_skipBefore {F : Frame.Run.Node} {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (skip : (frameKey F).hooks = F.start.context.caller ∨
      (UniswapV4.PoolManager.calldataWord F.start.context.calldata 132).and
        (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) = 0)
    (start : IsUpdateStart F (liquidityBeforeSel F) prev n) (ahead : m ∈ Frame.Run.spine n.run)
    (bound : (IsCallNode m || IsFinishNode m) = true) : F7AfterLast F m := by
  obtain ⟨-, hn, -, -⟩ := liquidity_skip_update frame finished sized sel skip start
  subst n
  obtain ⟨_, _, _, B⟩ := manager_modifyLiquidity_body frame finished sized sel ahead bound skip
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, J⟩ := B.join ahead bound
  exact afterLast_ofJoin frame finished (spine_self_mem F) rfl J rfl ahead bound

end Blanc.V4.Proof
