import Blanc.Uniswap.V4.Proof.RemovesAsAsked

/-!
# The manager's liquidity accounting at a liquidity call (WP7's `ManagerRemovalMoves`)

Internal lemmas for `v4_removes_as_asked_headline` and `v4_adds_as_asked_headline`: for the
position manager's liquidity call `c`, a call on a frame's spine that ran a seeded manager frame
for `modifyLiquidity` and succeeded, entered with books over the seeds, with no liquidity call on
the position it names inside the manager's frame:

* `liquidity_before_call`: the position's liquidity where `c` reads the pool is its liquidity
  where `c` was sent (the before-hook's call leaves it, by `OpChain.position_untouched`);
* `liquidity_at_call`: where the caller resumes, it is that plus the change asked, of either sign
  (the twin of `feesAfresh_at_call`; the after-stretch is `positionReader_after_updated_of`);
* `liquidity_zero_nonempty_at_call`: a change of zero was asked of a nonempty position
  (`CannotUpdateEmptyPosition`, through `liquidity_updated_frame`);
* `reply_length_at_call`: the reply is two words (`modifyLiquidity_feesOwed`'s reply conjunct).

`managerRemovalMoves` proves WP7's antecedent `ManagerRemovalMoves` from them, with
`managerSide_core` for the seeds.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager

/-- **A reader of the manager's words of a position, from the updated node to the call's
return**: as `positionLast_after_updated_of`, for any reader `f` of the world that depends only on
the manager's words and that an `OpChain` of operations that are not liquidity calls on `p`
keeps. -/
theorem positionReader_after_updated_of {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) {key : PoolKey} (idListed : key.idPre ∈ listed)
    {liq : CallMade} {F m : Frame.Run.Node}
    (view : ManagerCallOnView liq.call F) (facts : FrameEntryFacts F) (seeded : HashedAmong S₀ (did F.run))
    (updated : liquidityUpdatedNode F = some m)
    (afterLast : IsCallNode m = true → liquidityAfterCall F = some m ∧
      ∀ x ∈ Frame.Run.spine m.run, x ≠ m → IsCallNode x = false)
    (afterWords : ∀ e, F.exit = .ok e → ∀ k, sload manager liq.after k = sload manager e.state.world k)
    (booksM : ∃ G, RelOn (S₀ ++ listed) (nodeWorldN m) G)
    (quietM : SpineSStoreP m (fun _ => False))
    {p : Pos} (f : World → Nat)
    (fWords : ∀ w w', (∀ k < 2 ^ 256, sload manager w k = sload manager w' k) → f w = f w')
    (fChain : ∀ w₁ w₂ ops, OpChain (S₀ ++ listed) key w₁ w₂ ops → (∀ op ∈ ops, ¬ op.IsLiquidityCallOn p) →
      f w₂ = f w₁)
    (untouched : ∀ op ∈ opsOf key (nodeRawItems m), ¬ op.IsLiquidityCallOn p) :
    f liq.after = f (nodeWorldN m) := by
  obtain ⟨u, hu, hm⟩ := liquidityUpdatedNode_spec updated
  have mF : m ∈ Frame.Run.spine F.run := mem_spine_trans (liquidityUpdateNode_mem hu) (List.mem_of_find?_eq_some hm)
  have bound : (IsCallNode m || IsFinishNode m) = true :=
    List.find?_some (p := fun x => IsCallNode x || IsFinishNode x) hm
  obtain ⟨e, exited⟩ := rawFinished_ok view.finished
  have toExit : f liq.after = f e.state.world := fWords _ _ fun k _ => afterWords e exited k
  rw [toExit]
  cases mCall : IsCallNode m with
  | false =>
    have fin : IsFinishNode m = true := by rw [mCall, Bool.false_or] at bound; exact bound
    exact fWords _ _ fun k _ => ((finishNode_managerKept' facts mF fin exited).sload_eq k)
  | true =>
    have quietAfter := (afterLast mCall).2
    obtain ⟨u', hu'⟩ := callNode_resumes view.finished mF mCall
    have u'M : u' ∈ Frame.Run.spine m.run := by
      rw [spine_of_parentNext_some hu']; exact List.mem_cons_of_mem _ (spine_self_mem u')
    have u'F : u' ∈ Frame.Run.spine F.run := mem_spine_trans mF u'M
    have restQuiet : ∀ x ∈ Frame.Run.spine u'.run, IsCallNode x = false := fun x hx =>
      quietAfter x (mem_spine_trans u'M hx) (fun eq => not_mem_next hu' (eq ▸ hx))
    obtain ⟨_, sameExit, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F u').mpr u'F
    obtain ⟨fin, atEnd, finFin⟩ := spine_last_finish u'.run (sameExit ▸ view.finished)
    have finU : fin ∈ Frame.Run.spine u'.run := List.mem_of_getLast? atEnd
    have finF : fin ∈ Frame.Run.spine F.run := mem_spine_trans u'F finU
    have seg : SegEndN u' fin := by
      refine ⟨finU, by rw [finFin, Bool.or_true], fun _ => ?_, fun x hx hfx hne => Or.inl ?_⟩
      · cases hd : IsDoneCall fin with
        | false => rfl
        | true =>
          have notCall := (finishNode_shape finFin).2
          rw [isDoneCall_isCall hd] at notCall
          cases notCall
      · rw [restQuiet x hx, Bool.false_or]
        cases hf : IsFinishNode x with
        | false => rfl
        | true =>
          rw [spine_of_parentNext_none (finishNode_shape hf).1, List.mem_singleton] at hfx
          exact absurd hfx.symm hne
    have quietU' : SpineSStoreP u' (fun _ => False) := fun w hw store => quietM w (mem_spine_trans u'M hw) store
    have tail : ∀ k < 2 ^ 256, sload manager (nodeWorldN fin) k = sload manager (nodeWorldN u') k :=
      fun k hk => sload_after_quiet seg (facts.spineHasCode' u'F) (spine_self_mem u') finU quietU' hk
    have child : f (nodeWorldN u') = f (nodeWorldN m) := by
      cases ran : IsRanCall m with
      | true =>
        obtain ⟨G, books⟩ := booksM
        exact fChain _ _ _ (seeded_resumeStep apart idListed facts seeded m mF u' hu' ran G books).2 untouched
      | false =>
        rcases parentNext_head hu' with ⟨pc, st, head, _⟩ | ⟨fr, res, pc, st, head, _⟩ |
          ⟨fr, cr, raw, pc, st, head, _⟩
        · unfold IsCallNode at mCall; rw [head] at mCall; cases mCall
        · have done : IsDoneCall m = true := by rw [IsDoneCall, head]
          exact fWords _ _ fun k _ =>
            ((parentNext_done_keeps done hu' (protected_of_code (facts.spineHasCode' mF))).sload_eq k)
        · rw [IsRanCall, head] at ran; cases ran
    rw [← child]
    exact fWords _ _ fun k hk => ((finishNode_managerKept' facts finF finFin exited).sload_eq k).trans (tail k hk)

/-- `positionLiquidity` reads only the manager's words. -/
theorem positionLiquidity_words {w w' : World} (p : Pos)
    (same : ∀ k < 2 ^ 256, sload manager w k = sload manager w' k) :
    positionLiquidity w p = positionLiquidity w' p := by
  unfold positionLiquidity
  rw [same _ (hashSlot_lt _ _)]

/-- **The position's liquidity where the call reads the pool is its liquidity where the call was
sent**: for a call `c` on a frame's spine that ran a seeded manager frame for `modifyLiquidity` and
succeeded, entered with books over the seeds, if no operation inside the manager's frame is a
liquidity call on the position `c` names, the before-hook's call (when the frame makes one) leaves
that position's liquidity. -/
theorem liquidity_before_call {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) {key : PoolKey} (idListed : key.idPre ∈ listed)
    {P : Frame.Run.Node} {i : Nat} (c : RanAt P i) {G₀ : Ghost}
    (coded : ((nodeWorldN c.node).state.get manager).code.size ≠ 0)
    (view : ManagerCallOnView c.made c.childNode) (facts : FrameEntryFacts c.childNode)
    (seeded : HashedAmong S₀ (did c.child)) (hpoolId : (frameKey c.childNode).id = key.id)
    (hsel : calldataSelector c.childNode.start.context.calldata = selModifyLiquidity)
    (initial : RelOn (S₀ ++ listed) c.cr.state.world G₀)
    (untouched : ∀ m ∈ Frame.Run.spine c.childNode.run, ∀ op ∈ opsOf key (nodeRawItems m),
      ¬ op.IsLiquidityCallOn (positionNamed c.made)) :
    positionLiquidity (readsPoolIn c.made (did c.child)) (positionNamed c.made) =
      positionLiquidity (nodeWorldN c.node) (positionNamed c.made) := by
  let F := c.childNode
  have ctxEq : c.made.message.context = F.start.context := (Frame.enter_run_context c.entered).symm
  have reply : ∀ out sf, F.exit = .ok (.finished out sf) → replyBytes? c.made.result = some out :=
    fun _ _ hex => settle_call_output hex view.success
  obtain ⟨n, m, u, hu, -, updated, -⟩ := liquidity_updated_frame apart idListed view facts seeded hsel initial
  obtain ⟨-, -, keyed, tracked, -⟩ := updated_books_quiet apart idListed view facts ctxEq reply seeded hpoolId hsel
    initial updated
  have head : c.node.head = .callRan c.f c.cr c.raw c.pc c.state := rfl
  have entry : positionLiquidity (nodeWorldN F) (positionNamed c.made) =
      positionLiquidity (nodeWorldN c.node) (positionNamed c.made) :=
    positionLiquidity_words _ fun k _ => (callRan_entry_words head coded).1 k
  have reads : readsPoolIn c.made (did c.child) = nodeWorldN u := readsPoolIn_eq_liquidityUpdateNode view hsel hu
  rw [reads, ← entry]
  have selW : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda :=
    managerSelectorWord_of_selector (by decide) (hsel.trans selModifyLiquidity_eq)
  cases hbc : beforeCall F (liquidityBeforeSel F) with
  | none =>
    have hu' : F.parentNext = some u := by
      unfold liquidityUpdateNode updateNode at hu; rw [hbc] at hu; exact hu
    unfold nodeWorldN
    rw [managerFrame_entry_world view.frame hu']
  | some cb =>
    have hcNext : cb.parentNext = some u := by
      unfold liquidityUpdateNode updateNode at hu; rw [hbc] at hu; exact hu
    obtain ⟨hworld, hcRan⟩ := modifyLiquidity_beforeCall_world_ran view.frame view.finished facts.sized' selW
      hbc hcNext
    have hcMem : cb ∈ Frame.Run.spine F.run := List.mem_of_find?_eq_some (firstCallNode_of_beforeCall hbc)
    have books : RelOn (S₀ ++ listed) (nodeWorldN cb) G₀ := by rw [hworld]; exact initial
    have chain := (seeded_resumeStep apart idListed facts seeded cb hcMem u hcNext hcRan G₀ books).2
    rw [(chain.position_untouched keyed tracked (untouched cb hcMem)).1, hworld]

/-- **The position's liquidity where the caller resumes is its liquidity where the call reads the
pool plus the change asked**, of either sign: for a call `c` on a frame's spine that ran a seeded
manager frame for `modifyLiquidity` and succeeded, entered with books over the seeds, if no
operation inside the manager's frame is a liquidity call on the position `c` names. The twin of
`feesAfresh_at_call`. -/
theorem liquidity_at_call {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) {key : PoolKey} (idListed : key.idPre ∈ listed)
    {P : Frame.Run.Node} {i : Nat} (c : RanAt P i) {G₀ : Ghost}
    (coded : ((nodeWorldN c.node).state.get manager).code.size ≠ 0)
    (view : ManagerCallOnView c.made c.childNode) (facts : FrameEntryFacts c.childNode)
    (seeded : HashedAmong S₀ (did c.child)) (hpoolId : (frameKey c.childNode).id = key.id)
    (hsel : calldataSelector c.childNode.start.context.calldata = selModifyLiquidity)
    (initial : RelOn (S₀ ++ listed) c.cr.state.world G₀)
    (untouched : ∀ m ∈ Frame.Run.spine c.childNode.run, ∀ op ∈ opsOf key (nodeRawItems m),
      ¬ op.IsLiquidityCallOn (positionNamed c.made)) :
    (positionLiquidity c.state.world (positionNamed c.made) : Int) =
      positionLiquidity (readsPoolIn c.made (did c.child)) (positionNamed c.made) +
        (⟨c.made, did c.child, c.state.world⟩ : PoolOp).liquidityAsked := by
  let F := c.childNode
  have ctxEq : c.made.message.context = F.start.context := (Frame.enter_run_context c.entered).symm
  have reply : ∀ out sf, F.exit = .ok (.finished out sf) → replyBytes? c.made.result = some out :=
    fun _ _ hex => settle_call_output hex view.success
  obtain ⟨n, m, u, hu, hwu, updated, moved, -⟩ := liquidity_updated_frame apart idListed view facts seeded hsel initial
  obtain ⟨booksM, quietM, keyed, tracked, -⟩ := updated_books_quiet apart idListed view facts ctxEq reply seeded
    hpoolId hsel initial updated
  have named : positionNamed c.made = liquidityPos F := positionNamed_eq_liquidityPos ctxEq
  have asked : (⟨c.made, did c.child, c.state.world⟩ : PoolOp).liquidityAsked = liquidityAsked F :=
    liquidityAsked_eq view.calldata
  obtain ⟨u', hu', hm⟩ := liquidityUpdatedNode_spec updated
  have mF : m ∈ Frame.Run.spine F.run :=
    mem_spine_trans (liquidityUpdateNode_mem hu') (List.mem_of_find?_eq_some hm)
  have head : c.node.head = .callRan c.f c.cr c.raw c.pc c.state := rfl
  have after : positionLiquidity c.state.world (positionNamed c.made) =
      positionLiquidity (nodeWorldN m) (positionNamed c.made) :=
    positionReader_after_updated_of (liq := ⟨c.made, did c.child, c.state.world⟩) apart idListed view facts
      seeded updated (liquidity_afterLast_of_updated view.frame view.finished facts.sized' hsel updated)
      (callRan_afterWords head coded (c.callMade_mem view.success) view.success) booksM quietM
      (fun w => positionLiquidity w (positionNamed c.made)) (fun _ _ same => positionLiquidity_words _ same)
      (fun _ _ _ chain clear => (chain.position_untouched keyed tracked clear).1) (untouched m mF)
  have reads : readsPoolIn c.made (did c.child) = nodeWorldN n :=
    (readsPoolIn_eq_liquidityUpdateNode view hsel hu).trans hwu
  rw [after, reads, asked, named]
  exact moved

/-- **A change of zero was asked of a nonempty position**: for a call `c` on a frame's spine that
ran a seeded manager frame for `modifyLiquidity` and succeeded, entered with books over the seeds,
when the change asked is zero the position `c` names holds liquidity where `c` reads the pool
(`CannotUpdateEmptyPosition`). -/
theorem liquidity_zero_nonempty_at_call {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) {key : PoolKey} (idListed : key.idPre ∈ listed)
    {P : Frame.Run.Node} {i : Nat} (c : RanAt P i) {G₀ : Ghost}
    (view : ManagerCallOnView c.made c.childNode) (facts : FrameEntryFacts c.childNode)
    (seeded : HashedAmong S₀ (did c.child))
    (hsel : calldataSelector c.childNode.start.context.calldata = selModifyLiquidity)
    (initial : RelOn (S₀ ++ listed) c.cr.state.world G₀)
    (zero : (⟨c.made, did c.child, c.state.world⟩ : PoolOp).liquidityAsked = 0) :
    0 < positionLiquidity (readsPoolIn c.made (did c.child)) (positionNamed c.made) := by
  have ctxEq : c.made.message.context = c.childNode.start.context := (Frame.enter_run_context c.entered).symm
  obtain ⟨n, m, u, hu, hwu, -, moved, -, -, lift⟩ :=
    liquidity_updated_frame apart idListed view facts seeded hsel initial
  have asked : liquidityAsked c.childNode = 0 := (liquidityAsked_eq view.calldata).symm.trans zero
  have holds := lift (le_of_eq asked.symm)
  have reads : readsPoolIn c.made (did c.child) = nodeWorldN n :=
    (readsPoolIn_eq_liquidityUpdateNode view hsel hu).trans hwu
  rw [reads, positionNamed_eq_liquidityPos ctxEq]
  rw [asked] at moved
  omega

/-- **A manager frame that ran `modifyLiquidity` and returned replies with two words**: for a
seeded manager frame entered with books over the seeds, the frame finishes with output of 64
bytes (`modifyLiquidity_feesOwed`'s reply conjunct). -/
theorem liquidity_reply_frame {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) {key : PoolKey} (idListed : key.idPre ∈ listed)
    {made : Call} {F : Frame.Run.Node} {G₀ : Ghost}
    (view : ManagerCallOnView made F) (facts : FrameEntryFacts F)
    (seeded : HashedAmong S₀ (did F.run))
    (hsel : calldataSelector F.start.context.calldata = selModifyLiquidity)
    (initial : RelOn (S₀ ++ listed) F.start.state.world G₀) :
    ∃ out sf, F.exit = .ok (.finished out sf) ∧ out.length = 64 := by
  let S := S₀ ++ listed
  have selW : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda :=
    managerSelectorWord_of_selector (by decide) (hsel.trans selModifyLiquidity_eq)
  obtain ⟨prev, n, m, -, Gs, -, segStart, finish, updStart, -, -, -, bs, -, keep⟩ :=
    liquidity_updateSegment_books apart idListed view facts seeded hsel initial
  have track : ∀ b ∈ segPreN n m, b ∈ S := fun b hb => by
    obtain ⟨w, within, hashed⟩ := List.mem_filterMap.mp hb
    exact List.mem_append_left _ (spine_hashes_mem_seeds seeded view.frame.runsAs w
      (mem_spine_trans segStart.mem (List.mem_of_mem_take within)) b hashed)
  have apartM : PreApart (S ++ segPreN n m ++ constantPres) := preApart_sub apart fun b hb => by
    rcases List.mem_append.mp hb with left | c
    · exact List.mem_append_left _ ((List.mem_append.mp left).elim id (track b))
    · exact List.mem_append_right _ c
  have parseM : ParseZero S (S ++ segPreN n m) (nodeWorldN n) := by
    have same (b : Bytes) : b ∈ S ++ segPreN n m ↔ b ∈ S :=
      ⟨fun h => (List.mem_append.mp h).elim id (track b), List.mem_append_left _⟩
    exact ⟨fun a ha new => (new (mem_claimHoldersOf_iff.mpr ((same _).mp (mem_claimHoldersOf_iff.mp ha)))).elim,
      fun k hk new => (new ((mem_poolKeysOf_congr same k).mp hk)).elim,
      fun _ _ _ _ new hm => (new ((same _).mp hm)).elim⟩
  obtain ⟨-, -, -, ⟨out, sf, exited, long, -⟩, -, -⟩ := modifyLiquidity_feesOwed view.frame view.finished
    facts.sized' selW updStart finish (priorFrameHashes_of_seeds seeded view.frame.runsAs listed)
    (fun hb nz => keep (frameKey F) hb nz) apartM (fun b hb absent => (absent (track b hb)).elim) parseM bs
  exact ⟨out, sf, exited, long⟩

/-- **The manager's reply to a liquidity call is two words**, at the call (G3). -/
theorem reply_length_at_call {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) {key : PoolKey} (idListed : key.idPre ∈ listed)
    {P : Frame.Run.Node} {i : Nat} (c : RanAt P i) {G₀ : Ghost}
    (view : ManagerCallOnView c.made c.childNode) (facts : FrameEntryFacts c.childNode)
    (seeded : HashedAmong S₀ (did c.child))
    (hsel : calldataSelector c.childNode.start.context.calldata = selModifyLiquidity)
    (initial : RelOn (S₀ ++ listed) c.cr.state.world G₀)
    {out : Bytes} (reply : replyBytes? c.made.result = some out) :
    out.length = 64 := by
  obtain ⟨out', sf, exited, long⟩ := liquidity_reply_frame apart idListed view facts seeded hsel initial
  have same := (settle_call_output exited view.success).symm.trans reply
  rw [← Option.some.inj same]
  exact long

/-- **WP7's antecedent `ManagerRemovalMoves`, proved**: the manager's liquidity accounting at a
liquidity call, from `managerSide_core`'s seeds and the four lemmas above. -/
theorem managerRemovalMoves : ManagerRemovalMoves := by
  intro hist freshAt posmFreshAt readAt forks placed blk inBlk P i c factsP itemIn coded toManager hsel kept
    after t a apart named _record untouched
  obtain ⟨apartP, idListed, view, facts, ctx, -, seeded, hselF, ⟨G₀, initial⟩, -⟩ :=
    managerSide_core forks placed inBlk c factsP itemIn toManager hsel kept
      (noSlotCollision_of_positionSlotsApart apart) named
  have hpoolId : (frameKey c.childNode).id = (positionNamed c.made).key.id := by
    rw [positionNamed_eq_liquidityPos ctx]; rfl
  exact ⟨liquidity_before_call apartP idListed c coded view facts seeded hpoolId hselF initial untouched,
    liquidity_at_call apartP idListed c coded view facts seeded hpoolId hselF initial untouched,
    liquidity_zero_nonempty_at_call apartP idListed c view facts seeded hselF initial,
    fun _ reply => (reply_length_at_call apartP idListed c view facts seeded hselF initial reply).ge⟩

end Blanc.V4.Proof
