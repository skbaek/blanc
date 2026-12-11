import Blanc.Uniswap.V4.Proof.F7SkipCore

/-!
# The reply when the hook takes no share, without the hook's delta cells

Prep for the additions and removals headlines (the price sheet of 2026-12-11, gap "hook delta
cells"): F7's conjunct 2 reads the hook's posting (`hookPosted`), so `F7Statement` lists the hook's
two delta cells among its separated preimages, and the headlines' `PositionSlotsApart` does not list
them. When the hook may not adjust (`¬ hookMayAdjust`), the manager posts nothing to the hook (the
hook's halves are posted only when nonzero, `LiquidityPosted`), and the first word the call returns
is the joined delta itself. `f7_reply_noShare` proves it from the delta join exactly as
`f7Core_ofJoin` does, but reads the reply (`liquidityReturned_tail`) instead of the postings: no
delta cell is read, so its hash premise is the join step's, `S ++ segPreN R m ++ constantPres`.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-- **The reply when the hook takes no share**: under the premises of `f7Core_ofJoin` with the join
step's hash premise (no delta cell listed), if the hook may not adjust the call's delta, then on each
side the first word the call returns is the principal of the asked change at the price in the world of
`u` (any node with `R`'s world, such as the update node) plus the fees owed there, and the second is
those fees. Serves the additions and removals headlines'
exact charge and credit (`Charged`, `Credited`) on the path where the hook takes no share. -/
theorem f7_reply_noShare {F R u ne nf nj : Frame.Run.Node} {S : List Bytes} {m : Frame.Run.Node} {G : Ghost}
    {r : Nat} {off len liq c0 c1 x y z pd : U256} {Wf Wc : World}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (RF : R ∈ Frame.Run.spine F.run) (rcx : R.start.context = F.start.context)
    (start : R = F ∨ ∃ c ∈ Frame.Run.spine F.run, (IsCallNode c || IsFinishNode c) = true ∧ c.parentNext = some R)
    (J : LiquidityJoinAtB R ne nf nj (frameKey F) (liquidityInputParams F.start.context.calldata) r off len liq
      c0 c1 x y z pd Wf Wc)
    (wu : nodeWorldN u = nodeWorldN R)
    (finish : SegEndN R m)
    (prior : PriorFrameHashes F R S) (keepPrice : PriorKeepsPrice F R S)
    (apart : PreApart (S ++ segPreN R m ++ constantPres))
    (fresh : FreshZero S (segPreN R m) (nodeWorldN R))
    (parse : ParseZero S (S ++ segPreN R m) (nodeWorldN R)) (rel : RelOn S (nodeWorldN R) G)
    (listed : frameKey F ∈ poolKeysOf (S ++ segPreN R m))
    (priceR : sqrtPrice F.start.state.world (frameKey F) ≠ 0 → sqrtPrice (nodeWorldN R) (frameKey F) ≠ 0)
    (noShare : ¬ hookMayAdjust F) (i : Fin 2) :
    liquidityReturned F 0 i =
        Blanc.CL.principalSigned i (liquidityAsked F) (liquidityPos F).lo.val (liquidityPos F).hi.val
          (sqrtPrice (nodeWorldN u) (frameKey F)) (tick (nodeWorldN u) (frameKey F)) +
          (feesOwedToPosition (nodeWorldN u) (sideCurrency (frameKey F) i) (liquidityPos F) : Int) ∧
      liquidityReturned F 1 i = (feesOwedToPosition (nodeWorldN u) (sideCurrency (frameKey F) i) (liquidityPos F) : Int) := by
  have member : m ∈ Frame.Run.spine F.run := mem_spine_trans RF finish.1
  have bound := finish.2.1
  obtain ⟨_, sameExit, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F R).mpr RF
  have finishedR : Frame.rawFinished R.exit = true := sameExit ▸ finished
  have rulesR : R.start.context.block.rules.stateGas = none := rcx ▸ frame.noStateGas
  obtain ⟨addr, -, -, price, -⟩ := manager_modifyLiquidity_before frame finished sized sel member bound
  have ahead : m ∈ Frame.Run.spine nj.run := J.path.boundary finish.1 bound
  obtain ⟨-, stepAll⟩ := modifyLiquidity_join_step F R ne nf nj r _ off len liq c0 c1 x y z pd Wf Wc
    frame finished sized sel rcx start J
  obtain ⟨G1, rel1, -, -, price1, s, s', I, Rf, stepM, -, R', -, base, lowSeen, upSeen, posSeen, keySeen, ck, paid⟩ :=
    stepAll S m G finish ahead prior keepPrice apart fresh parse rel
  obtain ⟨-, -, ord⟩ := RelOn.frameKey_initialized (F := F) rel1 (fun base nz => price1 _ base (priceR nz)) price listed
  have distinct : (frameKey F).currency0 ≠ (frameKey F).currency1 := fun same => by
    rw [same] at ord
    exact lt_irrefl _ ord
  obtain ⟨-, r2, -, -, r4⟩ := liquidityJoin_readers I Rf stepM R' base lowSeen upSeen posSeen keySeen ck distinct
  obtain ⟨cast0, cast1⟩ := J.casts ahead bound
  have joinPart : balanceDeltaPart (liquidityJoinDelta pd c0 c1).toNat i =
      if i = 0 then (liquiditySum0 pd c0 c1).toInt else (liquiditySum1 pd c0 c1).toInt := by
    by_cases h : i = 0
    · subst h
      rw [ite_eq_left rfl, ← deltaHigh_toInt]
      exact feesDeltaWord_high _ (Blanc.CL.toInt128_some cast0).2
    · have h1 : i = 1 := by omega
      subst h1
      rw [ite_eq_right h, ← deltaLow_toInt]
      exact feesDeltaWord_low _ (Blanc.CL.toInt128_some cast1).2
  have feesPart : balanceDeltaPart (feesDeltaWord c0 c1).toNat i = ((if i = 0 then c0 else c1).toNat : Int) := by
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
  obtain ⟨hookWord, deltaWord⟩ := J.words rcx
  let Mf := nf.start.state.memory
  have hookAddr : (Mf.wordAt 0x120).toAddress = (frameKey F).hooks := by rw [hookWord]; exact addr
  -- the reply, from a tail that returns the caller's delta equal to the joined delta
  have reply {first last : Frame.Run.Node} {W : World} {hookDelta callerDelta : U256} {ok : Prop}
      (posted : LiquidityPosted F.start.context first last W (Mf.wordAt 0x120).toAddress
        (Mf.wordAt 0xa0) (Mf.wordAt 0xc0) hookDelta callerDelta (feesDeltaWord c0 c1) ok)
      (room : ok) (final : finalNode F = some last)
      (joined : balanceDeltaPart callerDelta.toNat i = balanceDeltaPart (liquidityJoinDelta pd c0 c1).toNat i) :
      liquidityReturned F 0 i =
          Blanc.CL.principalSigned i (liquidityAsked F) (liquidityPos F).lo.val (liquidityPos F).hi.val
            (sqrtPrice (nodeWorldN u) (frameKey F)) (tick (nodeWorldN u) (frameKey F)) +
            (feesOwedToPosition (nodeWorldN u) (sideCurrency (frameKey F) i) (liquidityPos F) : Int) ∧
        liquidityReturned F 1 i =
          (feesOwedToPosition (nodeWorldN u) (sideCurrency (frameKey F) i) (liquidityPos F) : Int) := by
    obtain ⟨out0, out1⟩ := liquidityReturned_tail posted room finished final i
    rw [out0, joined, joinPart, wu, out1, feesPart, paid i]
    exact ⟨r2 i, congrArg Nat.cast (r4 i).symm⟩
  by_cases called : F.start.context.caller.toU256 ≠ (Mf.wordAt 0x120).and mask160W ∧
      ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) ≠ 0
  · -- the after hook is called: with no share it posts nothing, and the caller gets the joined delta
    obtain ⟨site, sp, out, hookDelta, callerDelta, resumed, last', toSite, -, spawn, -, -, -, -, -,
        nextSite, result, tail, ret, posted, zero, -, sum, -, -, -⟩ :=
      J.afterHook_call finishedR ahead bound rulesR (rcx ▸ called)
    rw [rcx] at posted
    have siteR : site ∈ Frame.Run.spine R.run :=
      mem_spine_trans (J.path.suffix.subset (spine_self_mem nj)) (toSite.suffix.subset (spine_self_mem site))
    have siteF : site ∈ Frame.Run.spine F.run := mem_spine_trans RF siteR
    have resumedF : resumed ∈ Frame.Run.spine F.run := mem_spine_trans siteF (by
      rw [spine_of_parentNext_some nextSite]
      exact List.mem_cons_of_mem _ (spine_self_mem resumed))
    have lastF : last' ∈ Frame.Run.spine F.run := mem_spine_trans resumedF (tail.suffix.subset (spine_self_mem last'))
    have final := finalNode_of_last lastF (spine_of_runSpine_last ret)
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
    have fr : ((Mf.wordAt 0x120).and mask160W).and (liquidityReturnFlag (Mf.wordAt 0x180)) = 0 := by
      by_contra fr
      exact noShare ⟨callerNe, afterBit, (bitIff _ (by split <;> decide)).mpr (by rw [← returnFlag]; exact fr)⟩
    have noHook := zero fr
    subst noHook
    have joined := sum i
    rw [balanceDeltaPart_zero, zero_add] at joined
    obtain ⟨g, meter, sub, trail, hr⟩ := result
    have small : out.length < 2 ^ 63 := sized.2 site siteF sp spawn out (by rw [hr]; rfl)
    exact reply posted small final joined
  · -- no after hook: the tail posts the joined delta to the caller
    have skipAfter : F.start.context.caller.toU256 = (Mf.wordAt 0x120).and mask160W ∨
        ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) = 0 := by
      by_cases same : F.start.context.caller.toU256 = (Mf.wordAt 0x120).and mask160W
      · exact Or.inl same
      · exact Or.inr (by by_contra flag; exact called ⟨same, flag⟩)
    obtain ⟨first, -, toM, ret, posted, -, -⟩ := J.afterSkip_finish finishedR ahead bound (rcx ▸ skipAfter)
    rw [rcx] at posted
    exact reply posted trivial (finalNode_of_last member (spine_of_runSpine_last ret)) rfl

end Blanc.V4.Proof
