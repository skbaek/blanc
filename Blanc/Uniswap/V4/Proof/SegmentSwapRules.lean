import Blanc.Uniswap.V4.Proof.SwapFromEntry
import Blanc.Uniswap.V4.Proof.SegmentSwap
import Blanc.Uniswap.V4.Proof.SwapDeltaParts
import Blanc.Uniswap.V4.Proof.LiquidityPostings

/-!
# Segment rules for `swap`: the amounts the walk's tail posts and suspends

The walk (`swap_walk_fromEntry`) describes a swap's tail by the hook's delta and the caller's,
posted by four checked `_accountDelta` steps (`SwapPosted`), and, when the `afterSwap` callback
runs, by the callback's calldata. This module reads them in the segment rules' terms: the postings
as a listed chain (`SwapPosted.postings`) whose signed sum in each currency is the swap's pending
amount (`postedSum_swapTail`), and the callback's amount left unposted at its call
(`pendingOf_afterSwap`), with no allowance opened there.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-! ## The tail's postings as a chain -/

/-- A hashed delta preimage's slot is not the count slot. -/
private theorem deltaSlot_ne_count {T : List Bytes} {target : Address} {c : U256}
    (apart : PreApart (T ++ constantPres)) (hashed : deltaPre target c.toAddress ∈ T) :
    deltaSlotU256 target.toU256 c ≠ countSlotU256 := by
  refine deltaSlotU256_ne_count apart ?_
  rw [mask160_and_toAddress_toU256, toAddress_toU256]
  exact hashed

/-- **The tail's postings as a chain.** For a segment `n … last` through the tail's first node, the
four steps of `SwapPosted` are a chain of postings in the key's currencies, each nonzero one listed
in the segment's extended list. -/
theorem SwapPosted.postings {ctx : CallContext} {first last n : Frame.Run.Node} {W : World} {key : PoolKey}
    {hook : Address} {c0 c1 hookDelta callerDelta : U256} {T : List Bytes}
    (posted : SwapPosted ctx first last W hook c0 c1 hookDelta callerDelta)
    (cur0 : c0.toAddress = key.currency0) (cur1 : c1.toAddress = key.currency1)
    (recipient : ctx.recipient = manager) (inFrame : first ∈ Frame.Run.spine n.run)
    (bound : (IsCallNode last || IsFinishNode last) = true)
    (apart : PreApart (T ++ segPreN n last ++ constantPres)) :
    let L := swapPostings key hook ctx.caller (deltaHigh hookDelta) (deltaLow hookDelta)
      (deltaHigh callerDelta) (deltaLow callerDelta)
    Postings W L last.start.state.world ∧ PostingsListed (T ++ segPreN n last) L := by
  intro L
  obtain ⟨h0, h1, h2, h3⟩ := posted.hashed n inFrame bound
  have listed : PostingsListed (T ++ segPreN n last) L := by
    intro p mem nz
    simp only [L, swapPostings, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact List.mem_append_right _ (cur0 ▸ h0 nz)
    · exact List.mem_append_right _ (cur1 ▸ h1 nz)
    · exact List.mem_append_right _ (cur0 ▸ h2 nz)
    · exact List.mem_append_right _ (cur1 ▸ h3 nz)
  have apartT : PreApart ((T ++ segPreN n last) ++ constantPres) := apart
  have count {t : Address} {c : U256} (hashed : deltaPre t c.toAddress ∈ segPreN n last) :
      deltaSlotU256 t.toU256 c ≠ countSlotU256 :=
    deltaSlot_ne_count apartT (List.mem_append_right _ hashed)
  obtain ⟨w1, w2, w3, s0, s1, s2, s3⟩ := posted.steps (fun nz => count (h0 nz)) (fun nz => count (h1 nz))
    (fun nz => count (h2 nz)) (fun nz => count (h3 nz))
  rw [recipient] at s0 s1 s2 s3
  rw [deltaSlotU256_toAddress _ c0, cur0] at s0 s2
  rw [deltaSlotU256_toAddress _ c1, cur1] at s1 s3
  exact ⟨⟨w1, s0, w2, s1, w3, s2, _, s3, rfl⟩, listed⟩

/-- **The tail posts the swap's pending amount in each currency**: the hook's and the caller's
halves add up to the swap's delta, half by half. -/
theorem postedSum_swapTail {key : PoolKey} {hook caller : Address} {hookDelta callerDelta : U256}
    {v : Blanc.CL.PoolView} {q : Blanc.CL.SwapParams} {res : Blanc.CL.SwapResult}
    (distinct : key.currency0 ≠ key.currency1) (swapped : Blanc.CL.swap v q = .ok res)
    (sum : ∀ i : Fin 2, balanceDeltaPart hookDelta.toNat i + balanceDeltaPart callerDelta.toNat i =
      balanceDeltaPart (swapDeltaWord res.delta).toNat i) (c : Address) :
    postedSum (swapPostings key hook caller (deltaHigh hookDelta) (deltaLow hookDelta)
      (deltaHigh callerDelta) (deltaLow callerDelta)) c = (swapPending key res c : ℚ) := by
  obtain ⟨i1, i2⟩ := swap_delta_int128 swapped
  obtain ⟨p0, p1⟩ := swapDeltaWord_parts i1 i2
  refine postedSum_swapPostings distinct ?_ ?_ c
  · rw [deltaHigh_toInt, deltaHigh_toInt, sum 0, p0]
  · rw [deltaLow_toInt, deltaLow_toInt, sum 1, p1]

/-! ## The amounts at the `afterSwap` call -/

/-- **What the `afterSwap` call leaves unposted** is the swap's pending amount: the call's calldata
names the key's currencies and carries the swap's packed delta. -/
theorem pendingOf_afterSwap {ctx : CallContext} {sp : Spawn} {key : PoolKey} {res : Blanc.CL.SwapResult}
    {v : Blanc.CL.PoolView} {q : Blanc.CL.SwapParams} (runs : RunsAs manager ctx = true)
    (swapped : Blanc.CL.swap v q = .ok res)
    (sel : calldataSelector sp.child.message.context.calldata = selAfterSwap)
    (w1 : wordAddr (Blanc.Chain.calldataWord sp.child.message.context.calldata 1) = key.currency0)
    (w2 : wordAddr (Blanc.Chain.calldataWord sp.child.message.context.calldata 2) = key.currency1)
    (w9 : Blanc.Chain.calldataWord sp.child.message.context.calldata 9 = (swapDeltaWord res.delta).toNat)
    (c : Address) : pendingOf c ctx (some sp) = swapPending key res c := by
  obtain ⟨i1, i2⟩ := swap_delta_int128 swapped
  obtain ⟨p0, p1⟩ := swapDeltaWord_parts i1 i2
  unfold pendingOf pendingAmount
  dsimp only
  rw [if_neg (by rw [runs]; decide), if_pos sel, w9]
  unfold swapPending PoolKey.side calldataKey
  rw [w1, w2]
  by_cases h0 : c = key.currency0
  · rw [if_pos h0]
    exact p0
  · rw [if_neg h0]
    dsimp only
    by_cases h1 : c = key.currency1
    · rw [if_pos h1]
      exact p1
    · rw [if_neg h1]

/-- A call with value zero whose selector is not `transfer` opens no allowance. -/
theorem openedAllow_zero_of_value {ctx : CallContext} {sp : Spawn}
    (value : sp.child.message.context.value = 0)
    (sel : calldataSelector sp.child.message.context.calldata ≠ selTransfer) (c : Address) :
    openedAllow c ctx (some sp) = 0 := by
  unfold openedAllow
  dsimp only
  by_cases zero : c = 0
  · rw [if_pos zero, value]
    split <;> rfl
  · rw [if_neg zero]
    unfold transferAmount?
    dsimp only
    split
    · rfl
    · rw [if_neg (fun h => sel h.2.2.2.2)]
      rfl

/-! ## The update segment and the posting segment -/

/-- The two hook boundaries leave the fee word alone. The update boundary
retains the checked swap and its actual tail, even if the fee word wraps. -/
inductive SwapFeeStep (F : Frame.Run.Node) (S : List Bytes) (prev : Option Frame.Run.Node)
    (n m : Frame.Run.Node) : Prop where
  | unchanged (same : ∀ c, protocolFeesAccrued (nodeWorldN m) c = protocolFeesAccrued (nodeWorldN n) c)
  | updated {W Wev : World} {q : Blanc.CL.SwapParams} {res : Blanc.CL.SwapResult}
      {cur : Address} {L : List Posting}
      (words : WordsEq (nodeWorldN n) W)
      (upd : SwapUpdateAt (S ++ segPreN n m) (frameKey F) W Wev q res cur)
      (listed : frameKey F ∈ poolKeysOf (S ++ segPreN n m))
      (distinct : (frameKey F).currency0 ≠ (frameKey F).currency1)
      (initialized : (poolView W (frameKey F)).sqrtPrice ≠ 0)
      (posted : Postings Wev L (nodeWorldN m)) (postings : PostingsListed (S ++ segPreN n m) L)
      (amounts : ∀ c, postedSum L c + (pendingOf c F.start.context (nodeSpawn m) : ℚ) +
          (openedAllow c F.start.context (nodeSpawn m) : ℚ) ≤
        (swapPending (frameKey F) res c : ℚ) + (pendingOf c F.start.context (startSpawnN prev) : ℚ) +
          creditStatic F prev n (nodeWorldN n) (nodeWorldN m) c)

/-- **The update segment of a swap, from the walk's facts at the event.** The segment `n … m`
starts on words equal to the update world `W`'s; the walk's update facts hold at the event world
`Wev` over the preimages hashed from the frame's entry to `m`, which have the members of
`S ++ segPreN n m`; a chain of listed postings leads from `Wev` to the segment's end. The stored
price of every hashed pool stays nonzero: the frame's pool ends in `[MIN_SQRT_PRICE,
MAX_SQRT_PRICE)` and the swap writes no other pool's first word. -/
theorem swap_update_rule {F n m : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node} {G : Ghost}
    {W Wev : World} {q : Blanc.CL.SwapParams} {res : Blanc.CL.SwapResult} {cur : Address} {L : List Posting}
    (words : WordsEq (nodeWorldN n) W)
    (sub : ∀ x ∈ S ++ segPreN F m, x ∈ S ++ segPreN n m) (sub' : ∀ x ∈ S ++ segPreN n m, x ∈ S ++ segPreN F m)
    (upd : SwapUpdateAt (S ++ segPreN F m) (frameKey F) W Wev q res cur)
    (listed : frameKey F ∈ poolKeysOf (S ++ segPreN n m))
    (distinct : (frameKey F).currency0 ≠ (frameKey F).currency1)
    (initialized : (poolView W (frameKey F)).sqrtPrice ≠ 0)
    (posted : Postings Wev L (nodeWorldN m)) (postedListed : PostingsListed (S ++ segPreN n m) L)
    (countBound : L.length ≤ 4)
    (unlocked : Unlocked (nodeWorldN n))
    (amounts : ∀ c, postedSum L c + (pendingOf c F.start.context (nodeSpawn m) : ℚ) +
        (openedAllow c F.start.context (nodeSpawn m) : ℚ) ≤
      (swapPending (frameKey F) res c : ℚ) + (pendingOf c F.start.context (startSpawnN prev) : ℚ) +
        creditStatic F prev n (nodeWorldN n) (nodeWorldN m) c)
    (persistent : ∀ k < 2 ^ 256, ¬ StoreOrigin (S ++ segPreN n m) k →
      sload manager (nodeWorldN m) k = sload manager (nodeWorldN n) k)
    (apart : PreApart (S ++ segPreN n m ++ constantPres))
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n))
    (related : RelOn S (nodeWorldN n) G) :
    (∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SessionEffect F S prev n m G G') ∧
      SwapFeeStep F S prev n m := by
  let key := frameKey F
  have pool : poolPre key ∈ S ++ segPreN n m := (mem_poolKeysOf_iff.mp listed).2
  have agrees := viewAgreesOn_anti upd.agrees sub'
  have reads := swapCoreListed_mono upd.reads sub
  have kept := upd.kept.mono sub
  have accrued : feesPre cur ∈ S ++ segPreN n m →
      protocolFeesAccrued Wev cur ≤ protocolFeesAccrued W cur + res.amountToProtocol :=
    fun seen => (upd.accrued (sub' _ seen)).trans_le (Nat.mod_le _ _)
  have transient (k : Nat) : tload manager Wev k = tload manager W k := by
    unfold Blanc.Chain.tload
    rw [upd.transient]
  obtain ⟨rel0, -⟩ := extend_segment_book_of_words fresh parse related words
  obtain ⟨-, -, -, range, -⟩ := swapUpdate_book apart listed distinct rel0 initialized upd.lo upd.hi reads
    upd.swapped agrees upd.protocol upd.lp kept upd.input accrued transient
  have endPrice (k : PoolKey) : sqrtPrice (nodeWorldN m) k = sqrtPrice Wev k := by
    unfold sqrtPrice slot0
    rw [posted.sload]
  have priceKept : ∀ key', poolPre key' ∈ S → sqrtPrice (nodeWorldN n) key' ≠ 0 →
      sqrtPrice (nodeWorldN m) key' ≠ 0 := by
    intro k hk nz
    rw [endPrice]
    by_cases same : poolPre k = poolPre key
    · have eq : sqrtPrice Wev k = sqrtPrice Wev key := by
        unfold sqrtPrice slot0 poolBase
        rw [same]
      rw [eq]
      intro zero
      have low := range.1
      rw [zero] at low
      exact absurd low (by decide)
    · rw [SwapKept.sqrtPrice_other kept apart pool (List.mem_append_left _ hk) same]
      have eq : sqrtPrice W k = sqrtPrice (nodeWorldN n) k := by
        unfold sqrtPrice slot0
        rw [words.1]
      rw [eq]
      exact nz
  obtain ⟨G', rel, effect, -⟩ := swap_update_segment_effect words listed distinct initialized upd.lo upd.hi reads
    upd.swapped agrees upd.protocol upd.lp kept upd.input accrued transient posted postedListed countBound unlocked amounts
    persistent priceKept apart fresh parse related
  have step : SwapUpdateAt (S ++ segPreN n m) (frameKey F) W Wev q res cur :=
    ⟨upd.swapped, upd.lo, upd.hi, reads, agrees, kept, upd.protocol, upd.lp, upd.input,
      fun seen => upd.accrued (sub' _ seen), upd.transient⟩
  exact ⟨⟨G', rel, effect⟩, .updated words step listed distinct initialized posted postedListed amounts⟩

/-! ## The hook calls' amounts -/

private theorem hookSelectors :
    selBeforeSwap ≠ selAfterSwap ∧ selBeforeSwap ≠ selAfterAdd ∧ selBeforeSwap ≠ selAfterRemove ∧
      selBeforeSwap ≠ selTransfer ∧ selBeforeSwap ≠ selBalanceOf ∧ selAfterSwap ≠ selTransfer ∧
      selAfterSwap ≠ selBalanceOf := by
  decide +kernel

/-- A call whose selector is none of the after-hooks' leaves nothing unposted. -/
theorem pendingOf_zero_of_selector {ctx : CallContext} {sp : Spawn}
    (h1 : calldataSelector sp.child.message.context.calldata ≠ selAfterSwap)
    (h2 : calldataSelector sp.child.message.context.calldata ≠ selAfterAdd)
    (h3 : calldataSelector sp.child.message.context.calldata ≠ selAfterRemove) (c : Address) :
    pendingOf c ctx (some sp) = 0 := by
  unfold pendingOf pendingAmount
  dsimp only
  by_cases hrun : RunsAs manager ctx = false
  · rw [if_pos hrun]
  · rw [if_neg hrun, if_neg h1, if_neg (fun h => Or.elim h h2 h3)]

/-- A segment resumed from a call that is not a balance query has no credit. -/
theorem creditStatic_zero_of_resumed (F n : Frame.Run.Node) {prev : Option Frame.Run.Node} {c : Frame.Run.Node}
    {sp : Spawn} (w0 w1 : World) (tok : Address) (hprev : prev = some c) (hsp : nodeSpawn c = some sp)
    (hsel : calldataSelector sp.child.message.context.calldata ≠ selBalanceOf) :
    creditStatic F prev n w0 w1 tok = 0 := by
  rw [hprev]
  unfold creditStatic startSpawnN
  dsimp only [Option.bind]
  rw [hsp]
  dsimp only
  rw [if_neg (fun h => nomatch h.2.1)]
  split
  · have notStatic : ¬ IsStaticBalanceQuery F.start.context tok sp := fun h => hsel h.1.2.2.2.1
    cases decodedWord? sp.result
    · exact zero_add 0
    · dsimp only
      rw [if_neg notStatic]
      exact zero_add 0
  · exact zero_add 0

/-- **The entry segment of a swap that calls `beforeSwap`**: from the entry to the call, on the
entry's words, with nothing suspended or opened at the call. -/
theorem swap_entry_rule {F m : Frame.Run.Node} {S : List Bytes} {G : Ghost} {sp : Spawn}
    (world : nodeWorldN m = nodeWorldN F) (spawn : nodeSpawn m = some sp)
    (value : sp.child.message.context.value = 0)
    (sel : calldataSelector sp.child.message.context.calldata = selBeforeSwap)
    (fresh : FreshZero S (segPreN F m) (nodeWorldN F))
    (parse : ParseZero S (S ++ segPreN F m) (nodeWorldN F))
    (related : RelOn S (nodeWorldN F) G) :
    ∃ G', RelOn (S ++ segPreN F m) (nodeWorldN m) G' ∧ SessionEffect F S none F m G G' := by
  obtain ⟨n1, n2, n3, n4, -, -, -⟩ := hookSelectors
  have words : WordsEq (nodeWorldN F) (nodeWorldN m) := by
    rw [world]
    exact WordsEq.refl _
  refine quiet_segment_effect words (fun c => le_refl (0 : Int)) (fun c => ?_) (fun c => ?_) fresh parse related
  · rw [spawn]
    exact pendingOf_zero_of_selector (sel ▸ n1) (sel ▸ n2) (sel ▸ n3) c
  · rw [spawn]
    exact openedAllow_zero_of_value value (sel ▸ n4) c

/-- **The posting segment of a swap**: resumed from the `afterSwap` call `site` on words equal to
`W0`, the tail posts the hook's and the caller's deltas from `W0` and finishes at `m`; what it posts
in each currency is what the call left unposted. -/
theorem swap_posting_rule {F n m site first : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    {G : Ghost} {sp : Spawn} {W0 : World} {hook : Address} {c0 c1 hookDelta callerDelta : U256}
    {v : Blanc.CL.PoolView} {q : Blanc.CL.SwapParams} {res : Blanc.CL.SwapResult}
    (frame : ManagerFrame F) (words : WordsEq (nodeWorldN n) W0) (hprev : prev = some site)
    (spawn : nodeSpawn site = some sp)
    (sel : calldataSelector sp.child.message.context.calldata = selAfterSwap)
    (w1 : wordAddr (Blanc.Chain.calldataWord sp.child.message.context.calldata 1) = (frameKey F).currency0)
    (w2 : wordAddr (Blanc.Chain.calldataWord sp.child.message.context.calldata 2) = (frameKey F).currency1)
    (w9 : Blanc.Chain.calldataWord sp.child.message.context.calldata 9 = (swapDeltaWord res.delta).toNat)
    (swapped : Blanc.CL.swap v q = .ok res) (distinct : (frameKey F).currency0 ≠ (frameKey F).currency1)
    (posted : SwapPosted F.start.context first m W0 hook c0 c1 hookDelta callerDelta)
    (cur0 : c0.toAddress = (frameKey F).currency0) (cur1 : c1.toAddress = (frameKey F).currency1)
    (sum : ∀ i : Fin 2, balanceDeltaPart hookDelta.toNat i + balanceDeltaPart callerDelta.toNat i =
      balanceDeltaPart (swapDeltaWord res.delta).toNat i)
    (inN : first ∈ Frame.Run.spine n.run) (bound : (IsCallNode m || IsFinishNode m) = true)
    (endNone : nodeSpawn m = none) (unlocked : Unlocked (nodeWorldN n))
    (apart : PreApart (S ++ segPreN n m ++ constantPres))
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n))
    (related : RelOn S (nodeWorldN n) G) :
    (∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SessionEffect F S prev n m G G') ∧
      SwapFeeStep F S prev n m := by
  obtain ⟨-, -, -, -, -, -, n7⟩ := hookSelectors
  have recipient : F.start.context.recipient = manager := eq_of_beq frame.runsAs
  obtain ⟨chain, listed⟩ := SwapPosted.postings (T := S) posted cur0 cur1 recipient inN bound apart
  have same (c : Address) : protocolFeesAccrued (nodeWorldN m) c = protocolFeesAccrued (nodeWorldN n) c :=
    (chain.sload _).trans (words.1 _)
  refine ⟨?_, .unchanged same⟩
  refine posting_segment_effect words chain listed le_rfl unlocked (fun c => ?_) apart fresh parse related
  have pend : pendingOf c F.start.context (startSpawnN prev) = swapPending (frameKey F) res c := by
    rw [hprev]
    unfold startSpawnN
    dsimp only [Option.bind]
    rw [spawn]
    exact pendingOf_afterSwap frame.runsAs swapped sel w1 w2 w9 c
  rw [endNone, pend, creditStatic_zero_of_resumed F n _ _ c hprev spawn (sel ▸ n7),
    postedSum_swapTail distinct swapped sum c]
  have z1 : pendingOf c F.start.context none = 0 := rfl
  have z2 : openedAllow c F.start.context none = 0 := rfl
  rw [z1, z2, Int.cast_zero, Nat.cast_zero]
  linarith

end Blanc.V4.Proof
