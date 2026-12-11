import Blanc.Uniswap.V4.Proof.AddsAsAskedClosed
import Blanc.Uniswap.V4.Proof.IsolationMintRequest

/-!
# The owner facts of the additions and removals assemblies, closed (WP5, R6)

Goal `blanc-uniswap-line-v1`, WP5 (request isolation), item (c) and (e). The four owner facts the
assemblies take, from the liquidity round's walk (`LiquidityRoundCalls`):

* `RequestKeepsOwnerBefore`, `RequestKeepsOwnerAfter`: `requestKeepsOwnerBefore`,
  `requestKeepsOwnerAfter` (`IsolationRequestOwner`);
* `MintOwnerBefore`, `MintKeepsOwnerAfter`: `mintOwnerBefore_of_rounds`,
  `mintKeepsOwnerAfter_of_rounds`, both from `mintRequest_frame_owner`'s one frame (so
  `MintFrameFacts` and the owner facts are of the same frame).

With WSL's proof of `LiquidityRoundCalls` (`RoundCallsRequest.liquidityRoundCalls`) and WSL's
assemblies (`AddsAsAskedClosed`), the removals headline takes no input
(`v4_removes_as_asked_closed`) and the additions headline only `UnmintedEmpty`
(`v4_adds_as_asked_owners_closed`).
-/

namespace Blanc.V4.Proof

/-- **A token owned where a mint request starts stays owned across the request's own action frame**
(`MintOwnerBefore`), from the liquidity round's walk: `mintRequest_frame_owner` with
`mintAfterCallQuiet`. -/
theorem mintOwnerBefore_of_rounds (rounds : LiquidityRoundCalls) : MintOwnerBefore := by
  intro hist freshAt posmFreshAt readAt forks placed entry pay key lo hi owner ask settles short blk member
    made inside after hm posm request kept nonzero apart
  obtain ⟨A, scope, frame, fin, data, shortA, i, c, toManager, sel, keptC, liq, only, facts, -, ownedAll⟩ :=
    mintRequest_frame_owner forks placed rounds mintAfterCallQuiet settles entry short member hm posm request
      kept nonzero apart
  refine ⟨A, scope, frame, fin, data, shortA, i, c, toManager, sel, keptC, liq, only, facts,
    fun owned g gm => ?_⟩
  rw [ownedAll owned g gm]
  exact owned

/-- **The owner of the minted token where a mint request returns is as where its liquidity call
starts** (`MintKeepsOwnerAfter`), from the liquidity round's walk: `mintRequest_frame_owner`, whose
liquidity call is the request's only one. -/
theorem mintKeepsOwnerAfter_of_rounds (rounds : LiquidityRoundCalls) : MintKeepsOwnerAfter := by
  intro hist freshAt posmFreshAt readAt forks placed entry pay key lo hi owner ask settles short blk member
    made inside after hm posm request kept nonzero apart lc ins w liqEq
  obtain ⟨A, -, -, -, -, -, i, c, -, -, -, liq, -, -, ownerAfter, -⟩ :=
    mintRequest_frame_owner forks placed rounds mintAfterCallQuiet settles entry short member hm posm request
      kept nonzero apart
  have same := liqEq.symm.trans liq
  simp only [List.cons.injEq, and_true] at same
  cases same
  exact ownerAfter

/-- **Request isolation in the removal assembly's form**, its owner facts from the liquidity round's
walk. -/
theorem removalRequestIsolated_of_rounds (rounds : LiquidityRoundCalls) : RemovalRequestIsolated :=
  removalRequestIsolated rounds (requestKeepsOwnerBefore rounds) (requestKeepsOwnerAfter rounds)

/-- **A mint request is isolated**, its owner facts from the liquidity round's walk. -/
theorem mintRequestIsolated_of_rounds (rounds : LiquidityRoundCalls) : MintRequestIsolated :=
  mintRequestIsolated (mintKeepsOwnerAfter_of_rounds rounds) (mintOwnerBefore_of_rounds rounds)

/-- **The removals headline**, with no input: WSL's assembly (`v4_removes_as_asked_of_owner`) with
`requestKeepsOwnerAfter` of WSL's `liquidityRoundCalls`. -/
theorem v4_removes_as_asked_closed : Headline.v4_removes_as_asked_headline :=
  v4_removes_as_asked_of_owner (requestKeepsOwnerAfter RoundCallsRequest.liquidityRoundCalls)

/-- **The additions headline**, with no owner input: WSL's assembly (`v4_adds_as_asked`) with the
owner facts of WSL's `liquidityRoundCalls`. `UnmintedEmpty` awaits the user's decision on the mint
premise. -/
theorem v4_adds_as_asked_owners_closed (empty : UnmintedEmpty) : Headline.v4_adds_as_asked_headline :=
  let rounds := RoundCallsRequest.liquidityRoundCalls
  v4_adds_as_asked (requestKeepsOwnerAfter rounds) (mintKeepsOwnerAfter_of_rounds rounds)
    (mintOwnerBefore_of_rounds rounds) empty

end Blanc.V4.Proof
