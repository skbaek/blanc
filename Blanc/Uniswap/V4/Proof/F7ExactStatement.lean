import Blanc.Uniswap.V4.Proof.SegmentModifyLiquidityResume
import Blanc.Uniswap.V4.RuleBookCalls
import Blanc.CL.Principal

/-!
# Outcome F7: v4 liquidity calls are exact, at the manager's level (the statement)

Goal `blanc-uniswap-line-v1`, outcome F7 (internal, not a headline; owed in the form its row
states, section 0 item 8). This module states the lemma as `F7Statement`, conjunct by conjunct
against the row, with the definitions it reads. Nothing here is proved; the proof is owed by the
modules `F7Exact*`.

## The row, clause by clause, and its reading here

A frame `F` of the manager whose calldata selects `modifyLiquidity` and that returns
(`Frame.rawFinished`), with the caller `F.start.context.caller` as the owner (row: "The owner in
this outcome is the account that calls the manager"), the calldata's key `frameKey F`, the position
`liquidityPos F` and the asked change `liquidityAsked F`.

1. *"changes the position's recorded liquidity by exactly the amount asked, up or down"* —
   `positionLiquidity` at the updated world is that at the update world plus `liquidityAsked F`.
2. *"charges or credits the owner and the hook, between them, exactly the formula amount for that
   change (rounded up for an addition, down for a removal) plus the position's uncollected fees,
   all measured where the books are updated. The two shares are signed"* — the caller's share
   plus the hook's share is `Blanc.CL.principalSigned` at the update world's price and tick plus
   `Blanc.V4.feesOwedToPosition` at the update world, side by side.
3. *"The caller's share is pinned twice: it is the amount the call returns, and it is the amount
   the manager posts to the caller's account in this call's own steps, and the two are equal"* —
   the caller's share is the first returned word's side (`liquidityReturned F 0`), and
   `callerPosted F` (defined at a program point, below) equals it.
4. *"the second value the call returns: the fees accrued equal the position's uncollected fees,
   side by side"* — `liquidityReturned F 1 i = fees` at the update world.
5. *"The hook's share is the amount the manager posts to the hook's account in this call ...
   Without the bit nothing is posted to the hook; with it, what is posted is what the hook
   returned"* — `hookPosted F` (program point, below); zero unless `hookMayAdjust F`, and under
   it `hookReturned F`, the hook's reply word 1 (what `Hooks.callHookWithReturnDelta` parses),
   never the reply when the bit is clear.
6. *"when a removal takes all the position holds there, what is credited is its claim"* — when
   `liquidityAsked F` is minus the liquidity at the update world, the two shares sum to
   `Blanc.V4.owedToPosition` at the update world.
7. *"when the position holds liquidity after the call, its fee snapshot equals the growth inside
   its range as the books then stand"* — at the updated world, positive liquidity implies
   `positionLast = feeGrowthInsideAt` on each side.
8. *"Where no hook runs before the call the books are those at the call's entry"* — without
   `hookRunsBefore F`, the update world is the entry world.

## The places, and the postings, as definitions

* **The update world** ("where the books are updated", draft 5's `V4.updateWorld`): the world at
  `liquidityUpdateNode F`, which is `updateNode F` (`Proof/Interface`) for the before-callback the
  direction selects: the node the frame resumes at after its before-callback, or the node after
  the entry when there is none.
* **The updated world** (draft 5's `V4.updatedWorld`, "the world just after that update, before
  any after-callback"): the world at `liquidityUpdatedNode F`, the first node from the update node
  on that calls out or finishes: the after-callback's call node (its world is the one before the
  call runs), or the frame's `RETURN` when no after-callback is made. Between the update and that
  node the manager writes no persistent word (it builds the event and the hook's packet, and
  without an after-callback it posts, which writes only transient words); every reader the
  conjuncts apply to it (`positionLiquidity`, `positionLast`, `feeGrowthInsideAt`) reads
  persistent words.
* **The caller's posting** (K13: "defined at the program points that make them"): the change of
  the caller's posted delta (`Blanc.V4.delta`) from the last visit of the program point
  `callerPostPc` (`0x1857`, the `JUMPDEST` of the block that calls
  `_accountPoolBalanceDelta(key, callerDelta, msg.sender)`) to the frame's last node. In that
  window the frame makes no call, so every step is the frame's own.
* **The hook's posting**: the change of the hook's posted delta from the node after the
  after-callback returns (or, without an after-callback, the update node) to the same program
  point `callerPostPc`. That window holds the frame's `_accountPoolBalanceDelta(key, hookDelta,
  hooks)` and none of the caller's posting, so the two are apart even when the caller is the hook
  and both postings would read one slot (K13); and it starts after every callback, so nothing a
  hook does in its own frames is counted.

## Readings where the row is ambiguous (for the master)

* *Where the recorded liquidity is read after the call.* The row says "all measured where the
  books are updated". The liquidity after the call is read at the updated world, not at the
  frame's end: the after-callback runs other frames of the manager, and the row's own snapshot
  conjunct is read "as the books then stand", before it. A hook cannot move the caller's position
  (positions are keyed by their owner, the hook's calls into the manager post as the hook), but
  that is a fact about other frames and is not claimed here.
* *The premises.* The row has "None of its own"; draft 5 lists `Rooted` and HASH for the
  position's words. At the manager's level these are carried as the update segment's premises
  that F4's history supplies at every segment start, as for `SwapRefines` and
  `ModifyLiquidityRefinesB`: the ghost related to the world there (`RelOn`, with C2's invariant;
  it is what makes the fees read at the update world equal those the contract reads after it
  initialises the ticks), the prior hashes and price, fresh and parsed words reading zero, and
  hash separation over the frame's hashes from the update segment's start to its end
  (`PreApart`, which also keeps the delta slots apart in the tail). The separation list also
  names the four delta cells conjuncts 3 and 5 read (the caller's and the hook's, in each of the
  key's currencies): when one half of a delta is zero, `_accountDelta` returns before hashing that
  cell, so the frame need not hash it, yet the posting is read there; without these four the
  read cell could share a slot with a cell the frame writes, and conjuncts 3 and 5 would not
  follow.
* *`hookMayAdjust`.* Draft 5: "the hook's address has the return-delta bit for this direction
  and the caller is not the hook". The manager also needs the after-liquidity bit to make the
  call at all (`Hooks.afterModifyLiquidity`); for a pool that `initialize` accepted the
  return-delta bit implies it (`isValidHookAddress`), but this frame-level statement does not
  know the pool was accepted, so the after bit is part of the condition. Without it nothing is
  posted, which conjunct 5 states.
* *Zero change.* A call that asks for zero counts as a removal (the before and after bits are the
  removal ones), as it does in the manager.
* *The returned values* are read from the frame's output as `BalanceDelta` words
  (`balanceDeltaPart`: side 0 the high 128 bits, side 1 the low 128, each `int128`), the first
  word the caller's delta and the second the fees accrued.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift.UniswapV4.PoolManager

noncomputable section

/-- The change the call asks for, `params.liquidityDelta` read as an `int256`. -/
def liquidityAsked (F : Frame.Run.Node) : Int :=
  (liquidityInputParams F.start.context.calldata).liquidityDelta.toInt

/-- The position the call names: the calldata's key, the caller as owner, its two ticks and salt. -/
def liquidityPos (F : Frame.Run.Node) : Pos :=
  let prm := liquidityInputParams F.start.context.calldata
  toPos (frameKey F) F.start.context.caller prm.tickLower prm.tickUpper prm.salt

/-- The currency on side `i` of a key. -/
def sideCurrency (k : PoolKey) (i : Fin 2) : Address := if i = 0 then k.currency0 else k.currency1

/-- The before-callback's selector for the call's direction (a zero change is a removal). -/
def liquidityBeforeSel (F : Frame.Run.Node) : Nat :=
  if 0 < liquidityAsked F then HookCallback.beforeAddLiquidity.selector
  else HookCallback.beforeRemoveLiquidity.selector

/-- The after-callback's selector for the call's direction. -/
def liquidityAfterSel (F : Frame.Run.Node) : Nat :=
  if 0 < liquidityAsked F then selAfterAdd else selAfterRemove

/-- **A hook runs before the call**: the caller is not the hook and the hook's address has the
before-liquidity bit for the direction (`BEFORE_ADD_LIQUIDITY_FLAG = 1 << 11`,
`BEFORE_REMOVE_LIQUIDITY_FLAG = 1 << 9`). -/
def hookRunsBefore (F : Frame.Run.Node) : Prop :=
  F.start.context.caller ≠ (frameKey F).hooks ∧
    hookHas (frameKey F).hooks (if 0 < liquidityAsked F then 11 else 9) = true

/-- **The hook may adjust the deltas**: the caller is not the hook, and the hook's address has the
after-liquidity bit (`1 << 10`, `1 << 8`) and the return-delta bit (`1 << 1`, `1 << 0`) for the
direction. -/
def hookMayAdjust (F : Frame.Run.Node) : Prop :=
  F.start.context.caller ≠ (frameKey F).hooks ∧
    hookHas (frameKey F).hooks (if 0 < liquidityAsked F then 10 else 8) = true ∧
    hookHas (frameKey F).hooks (if 0 < liquidityAsked F then 1 else 0) = true

/-- **The update node**: the node the books are updated from, `updateNode` for the direction's
before-callback. -/
def liquidityUpdateNode (F : Frame.Run.Node) : Option Frame.Run.Node :=
  updateNode F (liquidityBeforeSel F)

/-- The first node from `n` on (`n` included) that calls out or finishes. -/
def firstBoundary (n : Frame.Run.Node) : Option Frame.Run.Node :=
  (Frame.Run.spine n.run).find? fun x => IsCallNode x || IsFinishNode x

/-- **The updated node**: the first node from the update node on that calls out or finishes (the
after-callback's call, or the frame's `RETURN`). -/
def liquidityUpdatedNode (F : Frame.Run.Node) : Option Frame.Run.Node :=
  (liquidityUpdateNode F).bind firstBoundary

/-- **The after-callback**: the frame's first call whose calldata selects the direction's
after-liquidity callback. -/
def liquidityAfterCall (F : Frame.Run.Node) : Option Frame.Run.Node :=
  (Frame.Run.spine F.run).find? fun c =>
    IsCallNode c && match nodeSpawn c with
      | some s => decide (calldataSelector s.child.message.context.calldata = liquidityAfterSel F)
      | none => false

/-- **What the hook returned**, on side `i`: word 1 of the after-callback's reply as a
`BalanceDelta` (the word `Hooks.callHookWithReturnDelta` parses); zero without a successful
after-callback. -/
def hookReturned (F : Frame.Run.Node) (i : Fin 2) : Int :=
  match (liquidityAfterCall F).bind nodeSpawn with
  | some sp =>
    match replyBytes? sp.result with
    | some out => balanceDeltaPart (replyWord out 1) i
    | none => 0
  | none => 0

/-- **The values the call returns**: word `k` of the frame's output, side `i`, as a
`BalanceDelta` (`k = 0` the caller's delta, `k = 1` the fees accrued); zero unless it returns. -/
def liquidityReturned (F : Frame.Run.Node) (k : Nat) (i : Fin 2) : Int :=
  match F.exit with
  | .ok (.finished out _) => balanceDeltaPart (replyWord out k) i
  | _ => 0

/-- **The caller's posting site**: the `JUMPDEST` at `0x1857` in the deployed manager, the block
`t_1857_c22` that calls `_accountPoolBalanceDelta(key, callerDelta, msg.sender)` (the next node
pushes the caller). -/
def callerPostPc : Nat := 0x1857

/-- The last node of the frame's spine at the caller's posting site. -/
def callerPostNode (F : Frame.Run.Node) : Option Frame.Run.Node :=
  (Frame.Run.spine F.run).reverse.find? fun x => decide (x.start.pc = callerPostPc)

/-- The frame's last node. -/
def finalNode (F : Frame.Run.Node) : Option Frame.Run.Node := (Frame.Run.spine F.run).getLast?

/-- The start of the window of the hook's posting: the node after the after-callback returns, or
the update node when no after-callback is made. -/
def hookPostStart (F : Frame.Run.Node) : Option Frame.Run.Node :=
  match liquidityAfterCall F with
  | some c => c.parentNext
  | none => liquidityUpdateNode F

/-- `target`'s posted delta in `c` at a node (zero for no node). -/
def deltaAtNode (n : Option Frame.Run.Node) (target c : Address) : Int :=
  match n with
  | some x => delta (nodeWorldN x) target c
  | none => 0

/-- **What the manager posts to the caller's account in this call**, on side `i`: the change of
the caller's delta from the caller's posting site to the frame's last node. -/
def callerPosted (F : Frame.Run.Node) (i : Fin 2) : Int :=
  deltaAtNode (finalNode F) F.start.context.caller (sideCurrency (frameKey F) i) -
    deltaAtNode (callerPostNode F) F.start.context.caller (sideCurrency (frameKey F) i)

/-- **What the manager posts to the hook's account in this call**, on side `i`: the change of the
hook's delta from the start of the hook's posting window to the caller's posting site. -/
def hookPosted (F : Frame.Run.Node) (i : Fin 2) : Int :=
  deltaAtNode (callerPostNode F) (frameKey F).hooks (sideCurrency (frameKey F) i) -
    deltaAtNode (hookPostStart F) (frameKey F).hooks (sideCurrency (frameKey F) i)

/-- **Outcome F7: liquidity calls are exact, at the manager's level.** For a returning frame `F`
of the manager whose calldata selects `modifyLiquidity`, with its update segment `n … m`
(`IsUpdateStart` for the direction's before-callback) and its last node `last`, under the update
segment's premises (the ghost `G` related to the world at `n` over `S`, prior hashes and price,
fresh and parsed words zero, hash separation from `n` to the frame's end together with the four
delta cells the postings are read at): the update node `u`
exists, `m` is the updated node, and on each side `i`, with `key`, `p`, `d` the call's key,
position and asked change, `wu`, `wm` the update and updated worlds and `c` the side's currency,
the module doc's conjuncts 1 to 8 hold, in that order. -/
def F7Statement : Prop :=
  ∀ (F : Frame.Run.Node) (S : List Bytes) (prev : Option Frame.Run.Node) (n m last : Frame.Run.Node)
    (G : Ghost),
    ManagerFrame F → Frame.rawFinished F.exit = true → AllStaticProtectedKept F → FrameSized F →
    managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda →
    IsUpdateStart F (liquidityBeforeSel F) prev n → SegEndN n m → finalNode F = some last →
    PriorFrameHashes F n S → PriorKeepsPrice F n S →
    PreApart (S ++ segPreN n last ++
      [deltaPre F.start.context.caller (frameKey F).currency0, deltaPre F.start.context.caller (frameKey F).currency1,
        deltaPre (frameKey F).hooks (frameKey F).currency0, deltaPre (frameKey F).hooks (frameKey F).currency1] ++
      constantPres) →
    FreshZero S (segPreN n m) (nodeWorldN n) →
    ParseZero S (S ++ segPreN n m) (nodeWorldN n) →
    RelOn S (nodeWorldN n) G →
    ∃ u, liquidityUpdateNode F = some u ∧ liquidityUpdatedNode F = some m ∧
      ∀ i : Fin 2,
        let key := frameKey F
        let p := liquidityPos F
        let d := liquidityAsked F
        let wu := nodeWorldN u
        let wm := nodeWorldN m
        let c := sideCurrency key i
        -- 1. the recorded liquidity changes by exactly the amount asked
        ((positionLiquidity wm p : Int) = positionLiquidity wu p + d) ∧
        -- 2. the two signed shares sum to the formula amount plus the uncollected fees
        (liquidityReturned F 0 i + hookPosted F i =
          Blanc.CL.principalSigned i d p.lo.val p.hi.val (sqrtPrice wu key) (tick wu key) +
            (feesOwedToPosition wu c p : Int)) ∧
        -- 3. the caller's share, returned, is what is posted to the caller
        callerPosted F i = liquidityReturned F 0 i ∧
        -- 4. the second returned value is the uncollected fees
        liquidityReturned F 1 i = (feesOwedToPosition wu c p : Int) ∧
        -- 5. the hook's share: nothing without the bit, what it returned with it
        (¬ hookMayAdjust F → hookPosted F i = 0) ∧
        (hookMayAdjust F → hookPosted F i = hookReturned F i) ∧
        -- 6. a removal of everything is credited what is owed to the position
        (d = -(positionLiquidity wu p : Int) →
          liquidityReturned F 0 i + hookPosted F i = (owedToPosition wu c p : Int)) ∧
        -- 7. a position that keeps liquidity has its snapshot at the growth inside its range
        (0 < positionLiquidity wm p → positionLast wm p i = feeGrowthInsideAt wm key i p.lo.val p.hi.val) ∧
        -- 8. with no hook before, the books are the entry's
        (¬ hookRunsBefore F → wu = nodeWorldN F)

end

end Blanc.V4.Proof
